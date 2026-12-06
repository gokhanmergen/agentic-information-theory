"""Rigorous (ball-arithmetic) certificate that Q1(D_p (x) A_{1/2}) > 0 at rational p.

D_p(rho) = (1-p) rho + (p/3)(X rho X + Y rho Y + Z rho Z)   (qubit depolarizing)
A_{1/2}: amplitude damping, Kraus |0><0| + sqrt(1/2)|1><1|,  sqrt(1/2)|0><1|
         (degradable AND antidegradable, so Q(A_{1/2}) = 0).
Steps: (1) float search for an input rho on C^2 (x) C^2 by continuation in p from
p = 0.19; (2) round the factor M of rho = M M^dag / tr to rationals with denominator
10^9 (so rho is EXACTLY positive semidefinite and trace one); (3) evaluate
I_c = S(B) - S(E) with python-flint arb/acb balls (200 bits): Kraus square roots are
balls, eigenvalues are rigorous enclosures (acb_mat.eig(multiple=True)), and
-x log2 x on a ball touching 0 is bounded using monotonicity on [0, 1/e].
Usage: python certify_pair.py 203/1000 [2035/10000 ...]   (needs numpy, scipy, python-flint)
"""
import sys
from fractions import Fraction as F
import numpy as np
from flint import arb, acb, acb_mat, ctx

sys.path.insert(0, __file__.rsplit("/", 1)[0])
from product_coherent_info import dep, ampdamp, tensor_kraus, q1  # noqa: E402

ctx.prec = 200
LN2 = arb(2).log()


def kron(A, B):
    ra, ca, rb, cb = A.nrows(), A.ncols(), B.nrows(), B.ncols()
    return acb_mat([[A[i // rb, j // cb] * B[i % rb, j % cb] for j in range(ca * cb)] for i in range(ra * rb)])


def kraus_balls(p, k=1):
    """Exact-ball Kraus operators of D_p (x) A_{1/2}^{(x) k} (acb matrices)."""
    s0 = (1 - arb(p.numerator) / p.denominator).sqrt()
    s1 = (arb(p.numerator) / (3 * p.denominator)).sqrt()
    h = (arb(1) / 2).sqrt()
    I = [[acb(1), acb(0)], [acb(0), acb(1)]]
    X = [[acb(0), acb(1)], [acb(1), acb(0)]]
    Y = [[acb(0), acb(0, -1)], [acb(0, 1), acb(0)]]
    Z = [[acb(1), acb(0)], [acb(0), acb(-1)]]
    Dk = [[[s0 * e for e in r] for r in I]] + [[[s1 * e for e in r] for r in P] for P in (X, Y, Z)]
    Ak = [[[acb(1), acb(0)], [acb(0), acb(h)]], [[acb(0), acb(h)], [acb(0), acb(0)]]]
    out = [acb_mat(a) for a in Dk]
    for _ in range(k):
        out = [kron(a, acb_mat(b)) for a in out for b in Ak]
    return out


def ent_bits(Mat):
    """Rigorous enclosure of von Neumann entropy (bits) of a Hermitian PSD acb_mat."""
    s = arb(0)
    for lam in Mat.eig(multiple=True, algorithm="rump"):
        x = lam.real
        assert abs(lam.imag) < arb("1e-40") or lam.imag.contains(0)
        lo, hi = x.lower(), x.upper()
        if lo > 0:
            s -= x * x.log()
        else:
            # eigenvalue in [0, hi] (PSD), hi small: -x ln x in [0, -hi ln hi] if hi <= 1/e
            assert hi < arb(1) / arb(1).exp()
            hiv = arb(hi)
            s += arb(0).union(-hiv * hiv.log()) if hiv > 0 else arb(0)
    return s / LN2


def certify(p, rho_float, k=1):
    # factor rho = M M^dag, round M to rationals
    d = rho_float.shape[0]
    w, V = np.linalg.eigh(rho_float)
    w = np.where(w < 1e-13, 0.0, w)   # drop numerically-zero eigenvalues (still a valid input)
    Mf = V @ np.diag(np.sqrt(w))
    den = 10 ** 9
    Mq = [[(F(round(Mf[i, j].real * den), den), F(round(Mf[i, j].imag * den), den)) for j in range(d)] for i in range(d)]
    M = acb_mat([[acb(arb(a.numerator) / a.denominator, arb(b.numerator) / b.denominator) for (a, b) in row] for row in Mq])
    Mh = acb_mat([[M[j, i].conjugate() for j in range(d)] for i in range(d)])
    R = M * Mh
    tr = sum((R[i, i] for i in range(d)), acb(0))
    R = R * (1 / tr)
    K = kraus_balls(p, k)
    Kh = [acb_mat([[kk[j, i].conjugate() for j in range(d)] for i in range(d)]) for kk in K]
    B = acb_mat(d, d)
    for kk, kh in zip(K, Kh):
        B += kk * R * kh
    n = len(K)
    E = acb_mat(n, n)
    for i in range(n):
        KR = K[i] * R
        for j in range(n):
            P = KR * Kh[j]
            E[i, j] = sum((P[t, t] for t in range(d)), acb(0))
    Ic = ent_bits(B) - ent_bits(E)
    return Ic


if __name__ == "__main__":
    targets = [F(a) for a in sys.argv[1:]] or [F(203, 1000)]
    prev = []
    for pf in np.arange(0.19, float(max(targets)) + 1e-12, 0.0025).tolist() + [float(t) for t in targets]:
        val, rho = q1(tensor_kraus(dep(pf), ampdamp(0.5)), 4, restarts=4, seed=5, extra_starts=prev)
        prev = [rho]
        if any(abs(pf - float(t)) < 1e-15 for t in targets):
            t = [t for t in targets if abs(pf - float(t)) < 1e-15][0]
            Ic = certify(t, rho)
            print(f"p = {t} : float I_c = {val:.6e} ; certified I_c in {Ic.str(10)} bits ; positive: {Ic > 0}")
