"""Interval-certified lower bound on I_c(rho, D_p^{(x)n}) for a rank-two Sym^n input, D_p the qubit depolarizing
channel D_p(rho) = (1-p) rho + (p/3)(X rho X + Y rho Y + Z rho Z).
Adapted from attempts/quantum-capacity-two-pauli/code/symmetric-rank2/cert.py; only the channel polynomials change
(general Pauli channel with integer weights, see paulicoh.channel_polys).

usage:
  python cert.py make  state.npy n a b out.json   # freeze a float state into an exact certificate file (p = a/b)
  python cert.py check cert.json [prec_bits]       # rigorous check (needs python-flint)

Certificate file: p = a/b (exact rational); integer Pauli weights W = (3b-3a, a, a, a) with sum S = 3b, i.e.
D_p = sum_P (W_P/S) P.P; u_i[s] = (UR_i[s] + i UI_i[s]) / 2^E (Gaussian dyadic rationals).
The input state is rho = sum_i |psi_i><psi_i| / Z' with psi_i = sum_s sqrt(C(n,s)) u_i[s] |D^n_s> (Dicke states),
so the exact state is fixed by integers; no rounding enters its definition.

Exact part (Python integers): with A' = S*A, B' = S*B, det' = S^2 det (integer polynomials, paulicoh.channel_polys
evaluated on the integer weights),
  K_ij^{(k)}[r,c] = sum_{s,t} U_i[s] conj(U_j[t]) coeff_{e1^r y^s b^t}(det'^k A'^{m-c} B'^c),
and the Schur block of (id_R (x) D_p^{(x)n})(|Psi><Psi|) for lambda = (n-k,k) is
  B_ij^{(k)} = Dm^{-1} K_ij^{(k)} Dm / (Zint S^n),  Dm = diag(sqrt C(m,r)),  Zint = sum_{i,s} C(n,s)|U_i[s]|^2,
with multiplicity d_k = C(n,k) - C(n,k-1).
Interval part (arb balls via python-flint): entries of B^{(k)} = B_00+B_11 and RB^{(k)} = [B_ij] are enclosed,
eigenvalues are enclosed rigorously with acb_mat.eig (Rump's method / multiple-eigenvalue variant), and
-sum lambda log2 lambda is bounded on each enclosure (clipping at 0, valid since the true matrices are PSD).
Output: certified interval for I_c = S(B) - S(RB) in bits.
"""
import sys, json
import numpy as np
from math import comb
from fractions import Fraction


def int_polys(W):
    """Integer coefficient arrays of S*A, S*B (shape 2x2x2 [e1,y,b]) and S^2*det (3x3 [y,b]), S = sum(W)."""
    from paulicoh import channel_polys
    A, B, D = channel_polys(tuple(int(w) for w in W))
    return A, B, D


def depol_int_weights(a, b):
    assert 0 <= 4 * a <= 3 * b
    return (3 * b - 3 * a, a, a, a)


def mul3(P, Q):
    r, s, t = P.shape
    out = np.zeros((r + 1, s + 1, t + 1), dtype=object); out[...] = 0
    for (i, j, l), v in np.ndenumerate(Q):
        if v != 0:
            out[i:i + r, j:j + s, l:l + t] += v * P
    return out


def poly2_pow(D, k):
    R = np.zeros((1, 1), dtype=object); R[0, 0] = 1
    for _ in range(k):
        s, t = R.shape
        out = np.zeros((s + 2, t + 2), dtype=object); out[...] = 0
        for (i, j), v in np.ndenumerate(D):
            if v != 0:
                out[i:i + s, j:j + t] += v * R
        R = out
    return R


def exact_blocks(n, W, UR, UI):
    """Yield (k, d_k, KR, KI) with KR/KI[i][j] integer (m+1)x(m+1) object arrays (real/imag of K_ij)."""
    A, B, D = int_polys(W)
    U = [[(int(UR[i][s]), int(UI[i][s])) for s in range(n + 1)] for i in range(2)]
    row = [np.full((1, 1, 1), 1, dtype=object)]
    for m in range(0, n + 1):
        if m > 0:
            new = [mul3(row[c], A) if c < m else mul3(row[c - 1], B) for c in range(m + 1)]
            row = new
        if (n - m) % 2:
            continue
        k = (n - m) // 2
        Dk = poly2_pow(D, k)  # shape (2k+1, 2k+1)
        P = np.stack(row, axis=1)  # [r, c, s', t'], each index 0..m
        # W_ij[s',t'] = sum_{sig,tau} Dk[sig,tau] U_i[s'+sig] conj(U_j[t'+tau])  (complex, as (re, im))
        KR = [[None, None], [None, None]]; KI = [[None, None], [None, None]]
        Pf = P.reshape((m + 1) ** 2, (m + 1) ** 2)
        for i in range(2):
            for j in range(2):
                WR = np.zeros((m + 1, m + 1), dtype=object); WR[...] = 0
                WI = np.zeros((m + 1, m + 1), dtype=object); WI[...] = 0
                for (sg, ta), v in np.ndenumerate(Dk):
                    if v == 0:
                        continue
                    xr = np.array([U[i][sg + s][0] for s in range(m + 1)], dtype=object)
                    xi = np.array([U[i][sg + s][1] for s in range(m + 1)], dtype=object)
                    yr = np.array([U[j][ta + t][0] for t in range(m + 1)], dtype=object)
                    yi = np.array([-U[j][ta + t][1] for t in range(m + 1)], dtype=object)
                    WR += v * (np.outer(xr, yr) - np.outer(xi, yi))
                    WI += v * (np.outer(xr, yi) + np.outer(xi, yr))
                KR[i][j] = Pf.dot(WR.reshape(-1)).reshape(m + 1, m + 1)
                KI[i][j] = Pf.dot(WI.reshape(-1)).reshape(m + 1, m + 1)
        dk = comb(n, k) - (comb(n, k - 1) if k > 0 else 0)
        yield k, dk, KR, KI


def make(state_file, n, a, b, out):
    psi = np.load(state_file)
    assert psi.shape == (2, n + 1)
    u = psi / np.sqrt(np.array([float(comb(n, s)) for s in range(n + 1)]))[None, :]
    E = 0
    fr = [[(Fraction(float(z.real)), Fraction(float(z.imag))) for z in row] for row in u]
    den = 1
    for row in fr:
        for x, y in row:
            den = max(den, x.denominator, y.denominator)
    E = den.bit_length() - 1
    assert 2 ** E == den
    UR = [[int(x * den) for x, _ in row] for row in fr]
    UI = [[int(y * den) for _, y in row] for row in fr]
    json.dump(dict(channel='depolarizing', n=n, a=a, b=b, W=list(depol_int_weights(a, b)), E=E, UR=[[str(v) for v in r] for r in UR],
                   UI=[[str(v) for v in r] for r in UI],
                   note="p=a/b; D_p = sum_P (W_P/sum W) P.P; u_i[s]=(UR+i*UI)/2^E; psi_i[s]=sqrt(C(n,s))*u_i[s]; rho=sum_i|psi_i><psi_i|/Z"),
              open(out, 'w'), indent=1)
    print('wrote', out)


def eta_bounds(lam_ball):
    """Return (lo, hi) arb bounds for -x log2 x over x in the ball intersected with [0, 1]."""
    from flint import arb
    ln2 = arb(2).log()
    lo_x = lam_ball.lower(); hi_x = lam_ball.upper()
    if hi_x > 1:
        raise ValueError('eigenvalue enclosure exceeds 1')
    if lo_x < 0:
        lo_x = arb(0)
    def eta(x):  # x is an exact arb point
        if x == 0:
            return arb(0)
        return -x * x.log() / ln2
    e_lo, e_hi = eta(lo_x), eta(hi_x)
    inv_e = arb(-1).exp()
    # eta concave, max at 1/e: min over interval is at an endpoint, max at endpoint or 1/e
    lo = e_lo if e_lo.lower() < e_hi.lower() else e_hi
    lo = lo.lower()
    if hi_x < inv_e.lower() or lo_x > inv_e.upper():
        hi = max(e_lo.upper(), e_hi.upper())
    else:
        hi = (inv_e / ln2).upper()
    return lo, hi


def check(cert_file, prec=256):
    from flint import arb, acb, acb_mat, ctx
    ctx.prec = prec
    C = json.load(open(cert_file))
    n, a, b, E = C['n'], C['a'], C['b'], C['E']
    UR = [[int(v) for v in r] for r in C['UR']]; UI = [[int(v) for v in r] for r in C['UI']]
    Zint = sum(comb(n, s) * (UR[i][s] ** 2 + UI[i][s] ** 2) for i in range(2) for s in range(n + 1))
    W = tuple(int(w) for w in C['W'])
    assert W == depol_int_weights(a, b), 'weights do not match depolarizing p=a/b'
    Sw = sum(W)
    scale_int = Zint * Sw ** n
    SB_lo = arb(0); SB_hi = arb(0); SRB_lo = arb(0); SRB_hi = arb(0)
    trace_exact = Fraction(0)
    for k, dk, KR, KI in exact_blocks(n, W, UR, UI):
        m1 = KR[0][0].shape[0]; m = m1 - 1
        # exact trace check: sum_k d_k Tr(B00 + B11) must equal 1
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
