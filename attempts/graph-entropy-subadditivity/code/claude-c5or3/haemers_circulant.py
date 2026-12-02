"""Haemers fitting matrices of G = C5^{v3} that are circulant (translation-invariant on Z_5^3).

Fitting (for the bound Theta(G) <= rank M): M_xx != 0 and M_xy = 0 whenever x != y are NON-adjacent
in G, i.e. y - x in D = {0,+-2}^3 \\ 0.  Circulant: M_xy = f(y - x), so f(0) != 0, f|_D = 0.

Part 1 (p = 2, 3, 7, all p with ord_5(p) = 4).  Over the splitting field F_{p^4} the circulant is
diagonalised by characters, rank M = |supp fhat|, and fhat(p.xi) = fhat(xi)^p, so supp fhat is a
union of punctured lines {k.xi : k in Z_5^*} (4 characters each) plus possibly xi = 0.  Hence
rank M in {4L, 4L+1}.  We compute, for L = 1, 2, 3, whether some f supported (in Fourier) on L
punctured lines (+0) fits, i.e. the exact circulant minrank over F_p.  The functions with fhat
supported on lines l_1..l_L (incl. 0) are spanned by d -> [xi_j . d = t], t in Z_5.
Part 2 (p = 2, 3, 5, 7).  Exhaustive over all f invariant under the full stabiliser
{+-1}^3 x| S3 (7 free values: f(0) and the 6 edge-orbits), rank computed exactly with FLINT.
Run: python haemers_circulant.py   (about 1-3 min)
"""
import itertools, sys
import numpy as np
import flint

PTS = list(itertools.product(range(5), repeat=3))
D = [d for d in PTS if any(d) and all(a in (0, 2, 3) for a in d)]
LINES = []
seen = set()
for xi in PTS:
    if not any(xi) or xi in seen:
        continue
    ln = [tuple((k * a) % 5 for a in xi) for k in range(1, 5)]
    seen.update(ln)
    LINES.append(xi)
assert len(LINES) == 31


def rank_mod(rows, p):
    if not rows:
        return 0
    m = flint.nmod_mat(len(rows), len(rows[0]), [int(v) % p for r in rows for v in r], p)
    return m.rank()


def fits_on_lines(lines, p, zero_sum):
    """Is there f with fhat supported on the given lines (+0, or not if zero_sum) fitting G?"""
    # basis functions phi_{j,t}(d) = [xi_j . d == t]
    basis = []
    for xi in lines:
        for t in range(5):
            basis.append([1 if sum(a * b for a, b in zip(xi, d)) % 5 == t else 0 for d in PTS])
    # unknown coefficients c (len(basis)); constraints: f(d) = 0, d in D ; (sum_d f(d) = 0 if zero_sum)
    cons = [[b[PTS.index(d)] for b in basis] for d in D]
    if zero_sum:
        cons.append([sum(b) for b in basis])
    target = [b[0] for b in basis]  # f(0)
    # f(0) can be nonzero iff target not in row space of cons
    return rank_mod(cons + [target], p) > rank_mod(cons, p)


def part1():
    for p in (2, 3, 7):
        best = None
        for L in (1, 2, 3):
            for lines in itertools.combinations(LINES, L):
                for zs in (True, False):
                    if fits_on_lines(list(lines), p, zs):
                        r = 4 * L + (0 if zs else 1)
                        if best is None or r < best:
                            best = r
            print(f"p={p}: after L<={L} punctured lines, min circulant fitting rank found = {best}")
            sys.stdout.flush()
            if best is not None and best <= 4 * (L + 1):
                break


def part2():
    CLS = {0: 0, 1: 1, 4: 1, 2: 2, 3: 2}
    otype = lambda d: tuple(sorted(CLS[a] for a in d))
    types = sorted(set(otype(d) for d in PTS))
    edge_types = [t for t in types if 1 in t]
    assert len(edge_types) == 6
    tid = {t: i for i, t in enumerate(types)}
    DIFF = np.array([[tid[otype(tuple((y[i] - x[i]) % 5 for i in range(3)))] for y in PTS] for x in PTS])
    zero_t = tid[(0, 0, 0)]
    for p in (2, 3, 5, 7):
        best = 10 ** 9
        hist = {}
        for vals in itertools.product(range(p), repeat=6):
            fv = np.zeros(len(types), dtype=np.int64)
            for t, v in zip(edge_types, vals):
                fv[tid[t]] = v
            fv[zero_t] = 1
            Mx = fv[DIFF]
            r = flint.nmod_mat(Mx.tolist(), p).rank()
            hist[r] = hist.get(r, 0) + 1
            best = min(best, r)
        print(f"p={p}: Aut-invariant circulants (f(0)=1, {p**6} choices): min rank = {best}; "
              f"smallest ranks: {sorted(hist.items())[:4]}")
        sys.stdout.flush()


def part1_fast(Lmax, primes):
    """Same as part1 but vectorised; p = 0 means the rationals Q (FLINT fmpz_mat rank).
    Over Q the same Galois argument applies (Gal(Q(zeta5)/Q) = Z_5^*), so rational circulant
    fitting matrices also have rank 4L or 4L+1 with supp fhat a union of punctured lines (+0)."""
    blocks = {}
    for xi in LINES:
        B = np.array([[1 if sum(a * b for a, b in zip(xi, d)) % 5 == t else 0 for t in range(5)] for d in D])
        blocks[xi] = B  # 26 x 5 ; f(0) row of this block is e_0 (xi.0 = 0) ; column sums are 25
    for p in primes:
        found = {}
        for L in range(1, Lmax + 1):
            for lines in itertools.combinations(LINES, L):
                C = np.hstack([blocks[x] for x in lines])
                tgt = np.tile([1, 0, 0, 0, 0], L)
                for zs in (True, False):
                    rows = C.tolist() + ([[25] * (5 * L)] if zs else [])
                    if p == 0:
                        r1 = flint.fmpz_mat(rows).rank(); r2 = flint.fmpz_mat(rows + [tgt.tolist()]).rank()
                    else:
                        r1 = flint.nmod_mat(rows, p).rank(); r2 = flint.nmod_mat(rows + [tgt.tolist()], p).rank()
                    if r2 > r1:
                        r = 4 * L + (0 if zs else 1)
                        found[r] = found.get(r, 0) + 1
            print(f"{'Q' if p == 0 else 'F_%d' % p}: L<={L}: fitting circulants found by rank: {dict(sorted(found.items()))}")
            sys.stdout.flush()
            if found:
                break


if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] == "fast":
        part1_fast(int(sys.argv[2]), [int(a) for a in sys.argv[3:]])
    else:
        part1()
        part2()
