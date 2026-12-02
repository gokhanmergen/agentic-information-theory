#!/usr/bin/env python3
"""Certify coherent information after a finite Fock cutoff with an erasure flag."""

import argparse
import json
from math import comb
from pathlib import Path

from flint import acb, acb_mat, arb, ctx


def fock_amplitudes(p, input_levels, output_levels):
    """Loss amplitudes indexed by (input, lost), and gain by (input, output)."""
    sqrt_tau = (1 - p).sqrt()
    sqrt_loss = p.sqrt()
    inverse_gain = (1 - 2 * p) / (1 - p)
    sqrt_inverse_gain = inverse_gain.sqrt()
    sqrt_added = (1 - inverse_gain).sqrt()
    loss = [
        [arb(comb(s, lost)).sqrt() * sqrt_tau ** (s - lost) * sqrt_loss ** lost
         for lost in range(s + 1)]
        for s in range(input_levels)
    ]
    gain = [
        {r: arb(comb(r, s)).sqrt() * sqrt_inverse_gain ** (s + 1) * sqrt_added ** (r - s)
         for r in range(s, output_levels)}
        for s in range(input_levels)
    ]
    return loss, gain


def output_blocks(p, integer_rows, levels):
    """Return the retained blocks and the erasure blocks for RB and B."""
    rank = len(integer_rows)
    size = len(integer_rows[0])
    norm = sum(re * re + im * im for row in integer_rows for re, im in row)
    if not norm or any(len(row) != size for row in integer_rows):
        raise ValueError('expected a nonzero rectangular amplitude matrix')
    rows = [[acb(re, im) for re, im in row] for row in integer_rows]
    loss, gain = fock_amplitudes(p, size, levels)

    rb = acb_mat(rank * levels, rank * levels)
    ref = acb_mat(rank, rank)
    for s in range(size):
        for t in range(size):
            # Loss and amplification act with the same Kraus indices on ket and bra.
            # Consequently r-c=s-t, where r and c are the output levels.
            shift = s - t
            products = [[row[s] * other[t].conjugate() / norm for other in rows]
                        for row in rows]
            if s == t:
                for i in range(rank):
                    for j in range(rank):
                        ref[i, j] += products[i][j]
            for r in range(max(0, shift), min(levels, levels + shift)):
                c = r - shift
                coefficient = sum(
                    loss[s][lost] * loss[t][lost] * gain[s - lost][r] * gain[t - lost][c]
                    for lost in range(max(0, s - r), min(s, t) + 1)
                )
                for i in range(rank):
                    for j in range(rank):
                        rb[i * levels + r, j * levels + c] += products[i][j] * coefficient

    b = acb_mat(levels, levels)
    for r in range(levels):
        for c in range(levels):
            b[r, c] = sum(rb[i * levels + r, i * levels + c] for i in range(rank))
    # The exact marginal of R is unchanged by the channel. Subtracting the
    # retained marginal computes the entire infinite tail, including coherences on R.
    for i in range(rank):
        for j in range(rank):
            ref[i, j] -= sum(rb[i * levels + r, j * levels + r] for r in range(levels))
    erased = acb_mat([[sum(ref[i, i] for i in range(rank))]])
    return rb, ref, b, erased


def entropy_bounds(matrix):
    """Entropy interval for a positive subnormalized block, in bits."""
    ln2 = arb(2).log()
    turning_point = arb(-1).exp()
    lower = arb(0)
    upper = arb(0)

    def eta(x):
        return -x * x.log() / ln2 if x > 0 else arb(0)

    eigenvalues = matrix.eig(multiple=True, algorithm='rump')
    if len(eigenvalues) != matrix.nrows():
        raise ArithmeticError('incomplete eigenvalue enclosure')
    for eigenvalue in eigenvalues:
        if not eigenvalue.real.is_finite() or not eigenvalue.imag.contains(0):
            raise ArithmeticError('failed to enclose a real eigenvalue')
        # The exact output is PSD with total trace one, so these intersections
        # preserve all true eigenvalues, including the erased block's zeros.
        lo = max(arb(0), eigenvalue.real.lower())
        hi = min(arb(1), eigenvalue.real.upper())
        if lo > hi:
            raise ArithmeticError('eigenvalue enclosure misses [0, 1]')
        left, right = eta(lo), eta(hi)
        lower += min(left.lower(), right.lower())
        if lo > turning_point.upper() or hi < turning_point.lower():
            upper += max(left.upper(), right.upper())
        else:
            upper += (turning_point / ln2).upper()
    return lower.lower().union(upper.upper())


def verify(path, bits):
    ctx.prec = bits
    certificate = json.loads(path.read_text())
    numerator, denominator = certificate['p']
    if not 0 < 2 * numerator < denominator:
        raise ValueError('expected 0 < p < 1/2')
    levels = certificate['output_levels']
    if levels < 1:
        raise ValueError('expected at least one retained output level')
    rb, r_tail, b, b_tail = output_blocks(arb(numerator) / denominator,
                                          certificate['amplitudes'], levels)
    # Check trace consistency before computing the four subnormalized entropies.
    for retained, tail in ((rb, r_tail), (b, b_tail)):
        trace = sum(matrix[i, i] for matrix in (retained, tail)
                    for i in range(matrix.nrows()))
        if not trace.contains(1):
            raise ArithmeticError('output trace enclosure misses one')
    result = entropy_bounds(b) + entropy_bounds(b_tail) - entropy_bounds(rb) - entropy_bounds(r_tail)
    print(f'p={numerator}/{denominator}, retained levels={levels}, precision={bits} bits')
    print(f'Erasure probability: {b_tail[0, 0].real.str(12)}')
    print(f'Coherent information (bits): {result.str(25)}')
    if not result > 0:
        raise ArithmeticError('strict positivity not certified')
    print('CERTIFIED POSITIVE')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('certificate', type=Path)
    parser.add_argument('--bits', type=int, default=160)
    args = parser.parse_args()
    verify(args.certificate, args.bits)
