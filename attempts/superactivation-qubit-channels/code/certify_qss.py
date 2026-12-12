"""Rigorous (ball-arithmetic) certificate that the SSW Lemma-1 integrand of D_p is positive:

    f(rho_{A At F}) = S(BF) - S(ABF) - S(EF) + S(AEF) = I(A;B|F) - I(A;E|F) > 0,

hence Q_ss(D_p) >= f/2 > 0 (Smith-Smolin-Winter, IEEE TIT 54 (2008), Lemma 1 + Thm 2).

Input: a float factor M saved by qss_continuation.py.  M is rounded entrywise to rationals
with denominator 10^9, rho = M M^dag / tr(M M^dag) is then an EXACT density matrix; all
further arithmetic is in 200-bit arb/acb balls (Kraus square roots are balls; eigenvalue
enclosures via acb_mat.eig(multiple=True, algorithm='rump'), with a Gershgorin fallback;
both taken from certify_pair.py).

Usage: python3 certify_qss.py p_num/p_den path/to/qss_M_....npy      (needs python-flint)
"""
import os
import sys
from fractions import Fraction as F
import numpy as np
from flint import arb, acb, acb_mat, ctx

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from certify_pair import kraus_balls, ent_bits  # noqa: E402

ctx.prec = 200


def ptrace(M, dims, keep):
    n = len(dims)
    keep = sorted(keep)
    dk = [dims[i] for i in keep]
    Dk = int(np.prod(dk))
    tr = [i for i in range(n) if i not in keep]
    dt = [dims[i] for i in tr]
    out = acb_mat(Dk, Dk)
    strides = [int(np.prod(dims[i + 1:])) for i in range(n)]
    for a in np.ndindex(*dk):
        for b in np.ndindex(*dk):
            s = acb(0)
            for t in np.ndindex(*dt) if dt else [()]:
                ia = ib = 0
                for pos, i in enumerate(keep):
                    ia += a[pos] * strides[i]
                    ib += b[pos] * strides[i]
                for pos, i in enumerate(tr):
                    ia += t[pos] * strides[i]
                    ib += t[pos] * strides[i]
                s += M[ia, ib]
            ka = int(np.ravel_multi_index(a, dk)) if dk else 0
            kb = int(np.ravel_multi_index(b, dk)) if dk else 0
            out[ka, kb] = s
    return out


def certify(p, Mf, dA, dF):
    n, r = Mf.shape
    den = 10 ** 9
    M = acb_mat([[acb(arb(int(round(Mf[i, j].real * den))) / den, arb(int(round(Mf[i, j].imag * den))) / den)
                  for j in range(r)] for i in range(n)])
    Mh = acb_mat([[M[j, i].conjugate() for j in range(n)] for i in range(r)])
    R = M * Mh
    tr = sum((R[i, i] for i in range(n)), acb(0))
    R = R * (1 / tr)
    K = kraus_balls(p, 0, "dep")  # 4 Kraus operators of D_p as 2x2 acb balls
    nE = len(K)
    # Stinespring V: At -> B (x) E ; W = I_A (x) V (x) I_F ;  rho ordering A At F
    dim_in = dA * 2 * dF
    dim_out = dA * 2 * nE * dF
    W = acb_mat(dim_out, dim_in)
    for a in range(dA):
        for f in range(dF):
            for at in range(2):
                col = (a * 2 + at) * dF + f
                for b in range(2):
                    for e in range(nE):
                        row = ((a * 2 + b) * nE + e) * dF + f
                        W[row, col] = K[e][b, at]
    Wh = acb_mat([[W[j, i].conjugate() for j in range(dim_out)] for i in range(dim_in)])
    om = W * R * Wh
    dims = [dA, 2, nE, dF]  # A B E F
    S = lambda keep: ent_bits(ptrace(om, dims, keep))  # noqa: E731
    return S([1, 3]) - S([0, 1, 3]) - S([2, 3]) + S([0, 2, 3])


if __name__ == "__main__":
    p = F(sys.argv[1])
    path = sys.argv[2]
    Mf = np.load(path)
    base = os.path.basename(path)
    dA = int(base.split("_dA")[1].split("_")[0])
    dF = int(base.split("_dF")[1].split("_")[0])
    f = certify(p, Mf, dA, dF)
    print(f"p = {p} ({float(p)}), dA={dA}, dF={dF}: certified f = I(A;B|F)-I(A;E|F) in {f.str(10)} bits;"
          f" Q_ss lower bound f/2 > 0: {f > 0}")
