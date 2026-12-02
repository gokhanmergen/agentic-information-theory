"""Interval-certified I_c for a rank-two Sym^n input through the Clifford-rotated two-Pauli channel
    N'_p = (1-p) id + (p/2) X.X + (p/2) Y.Y        (Pauli weights (1-p, p/2, p/2, 0)),
which is N_p = (1-p) id + (p/2)(X.X + Z.Z) conjugated by the single-qubit Clifford C = exp(-i pi/4 X)
(C Y C^dag = Z, C Z C^dag = -Y).  Hence I_c(rho, N'^{(x)n}) = I_c(C^{dag(x)n} rho C^{(x)n}, N^{(x)n}) and
Q(N'_p) = Q(N_p).

This is a thin wrapper around the exact/interval machinery of
attempts/quantum-capacity-depolarizing/code/symmetric-rank2-cert/cert.py (exact_blocks = exact Gaussian-integer Schur
blocks for a general integer Pauli weight vector W; eta_bounds = rigorous bounds on -x log2 x over an Arb ball).
The only changes: the weight vector is W = (2b-2a, a, a, 0) for p = a/b (sum 2b), asserted by the checker,
and the input JSON stores 'channel': 'two-pauli-rotated'.

usage:
  python cert_pauli.py make  state.npy n a b out.json
  python cert_pauli.py check cert.json [prec_bits]
"""
import sys, os, json
import numpy as np
from math import comb
from fractions import Fraction
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)),
                                '../../../quantum-capacity-depolarizing/code/symmetric-rank2-cert'))
from cert import exact_blocks, eta_bounds  # noqa: E402


def weights(a, b):
    assert 0 <= 2 * a <= b
    return (2 * b - 2 * a, a, a, 0)


def make(state_file, n, a, b, out):
    psi = np.load(state_file)
    assert psi.shape == (2, n + 1)
    psi = psi / np.linalg.norm(psi)
    u = psi / np.sqrt(np.array([float(comb(n, s)) for s in range(n + 1)]))[None, :]
    fr = [[(Fraction(float(z.real)), Fraction(float(z.imag))) for z in row] for row in u]
    den = max([1] + [x.denominator for row in fr for x, _ in row] + [y.denominator for row in fr for _, y in row])
    E = den.bit_length() - 1
    assert 2 ** E == den
    UR = [[str(int(x * den)) for x, _ in row] for row in fr]
    UI = [[str(int(y * den)) for _, y in row] for row in fr]
    json.dump(dict(channel='two-pauli-rotated (1-p, p/2, p/2, 0)', n=n, a=a, b=b, W=list(weights(a, b)), E=E, UR=UR, UI=UI,
                   note="p=a/b; N'_p = sum_P (W_P/sum W) P.P with W=(2b-2a,a,a,0); u_i[s]=(UR+i*UI)/2^E; "
                        "psi_i[s]=sqrt(C(n,s))*u_i[s] (Dicke basis, s = number of |1>); rho=sum_i|psi_i><psi_i|/Z"),
              open(out, 'w'), indent=1)
    print('wrote', out)


def check(cert_file, prec=256):
    from flint import arb, acb, acb_mat, ctx
    ctx.prec = prec
    C = json.load(open(cert_file))
    n, a, b = C['n'], C['a'], C['b']
    UR = [[int(v) for v in r] for r in C['UR']]; UI = [[int(v) for v in r] for r in C['UI']]
    W = tuple(int(w) for w in C['W'])
    assert W == weights(a, b), 'weights do not match the rotated two-Pauli channel at p=a/b'
    Zint = sum(comb(n, s) * (UR[i][s] ** 2 + UI[i][s] ** 2) for i in range(2) for s in range(n + 1))
    Sw = sum(W)
    scale_int = Zint * Sw ** n
    SB_lo = arb(0); SB_hi = arb(0); SRB_lo = arb(0); SRB_hi = arb(0)
    trace_exact = Fraction(0)
    for k, dk, KR, KI in exact_blocks(n, W, UR, UI):
        m1 = KR[0][0].shape[0]; m = m1 - 1
        trace_exact += Fraction(dk * sum(KR[0][0][r, r] + KR[1][1][r, r] for r in range(m1)), scale_int)
        sq = [arb(comb(m, r)).sqrt() for r in range(m1)]

        def ent(i, j, r, c):
            return acb(arb(int(KR[i][j][r, c])), arb(int(KI[i][j][r, c]))) * (sq[c] / sq[r]) / scale_int
        Bm = acb_mat(m1, m1); RB = acb_mat(2 * m1, 2 * m1)
        for r in range(m1):
            for c in range(m1):
                Bm[r, c] = ent(0, 0, r, c) + ent(1, 1, r, c)
                for i in range(2):
                    for j in range(2):
                        RB[i * m1 + r, j * m1 + c] = ent(i, j, r, c)
        for M, tag in ((Bm, 'B'), (RB, 'RB')):
            try:
                ev = M.eig(algorithm='rump')
            except Exception:
                ev = M.eig(multiple=True, algorithm='rump')
            lo = arb(0); hi = arb(0)
            for z in ev:
                assert abs(z.imag).upper() < arb(10) ** (-30)
                l, h = eta_bounds(z.real)
                lo += l; hi += h
            if tag == 'B':
                SB_lo += dk * lo; SB_hi += dk * hi
            else:
                SRB_lo += dk * lo; SRB_hi += dk * hi
        print(f'k={k:2d} m={m:2d} d_k={dk}  done', flush=True)
    assert trace_exact == 1, trace_exact
    Ic_lo = (SB_lo - SRB_hi).lower(); Ic_hi = (SB_hi - SRB_lo).upper()
    print(f'channel: rotated two-Pauli, W = {W}')
    print(f'n={n}  p={a}/{b} = {a/b!r}')
    print('exact trace check: sum_k d_k Tr B_k == 1  OK')
    print(f'S(B)  in [{SB_lo.lower().str(25, radius=False)}, {SB_hi.upper().str(25, radius=False)}]')
    print(f'S(RB) in [{SRB_lo.lower().str(25, radius=False)}, {SRB_hi.upper().str(25, radius=False)}]')
    print(f'I_c   in [{Ic_lo.str(20, radius=False)}, {Ic_hi.str(20, radius=False)}]  bits')
    print(f'certified lower bound I_c >= {Ic_lo.str(30, radius=False)};  enclosure width {(Ic_hi - Ic_lo).str(3, radius=False)}')
    print('CERTIFIED POSITIVE' if Ic_lo > 0 else 'NOT CERTIFIED')
    return Ic_lo, Ic_hi


if __name__ == '__main__':
    if sys.argv[1] == 'make':
        make(sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), sys.argv[6])
    else:
        check(sys.argv[2], int(sys.argv[3]) if len(sys.argv) > 3 else 256)
