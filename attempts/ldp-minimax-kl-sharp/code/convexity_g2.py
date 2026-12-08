"""Test convexity of g(A) = V(A^{-1}) on 2x2 positive-definite precision matrices A.

V(Sigma) = inf_v sup_{u in R_+^2} E_{X~N(u,Sigma)} sum_a phi(u_a, v_a(X)) is computed with the
sparse-prior solver of vgeneral.py (Gauss-Hermite G=24; reported value = Bayes risk B of the
final prior, a lower bound; Rmax = max risk of its Bayes rule on the candidate grid).
For each random segment A(t) = (1-t) A0 + t A1 we evaluate g at t = 0, 1/2, 1 and report the
midpoint Jensen gap  J = (g(A0)+g(A1))/2 - g(A(1/2))  (convexity predicts J >= 0) and the
quasi-convexity gap  Q = max(g(A0),g(A1)) - g(A(1/2)).
Usage: python3 convexity_g2.py [nseg] [seed]
"""
import sys, json
import numpy as np
from vgeneral import solve_general


def g(A, G=24):
    S = np.linalg.inv(A)
    B, R, _ = solve_general(S, G=G, rounds=30, outer=5, cstep=0.25)
    return B, R


def rand_prec(rng, cmax=12.0):
    # random 2x2 PD matrix with trace 2 and condition number <= cmax
    th = rng.uniform(0, np.pi)
    lam = np.exp(rng.uniform(0, np.log(cmax)))
    U = np.array([[np.cos(th), -np.sin(th)], [np.sin(th), np.cos(th)]])
    A = U @ np.diag([lam, 1.0]) @ U.T
    return 2 * A / np.trace(A)


if __name__ == "__main__":
    nseg = int(sys.argv[1]) if len(sys.argv) > 1 else 20
    seed = int(sys.argv[2]) if len(sys.argv) > 2 else 0
    rng = np.random.default_rng(seed)
    out = []
    for i in range(nseg):
        A0 = rand_prec(rng)
        # half of the segments join A0 to its coordinate swap (the symmetrisation case)
        A1 = A0[::-1, ::-1].copy() if i % 2 == 0 else rand_prec(rng) * np.exp(rng.uniform(-1, 1))
        Am = 0.5 * (A0 + A1)
        (b0, r0), (b1, r1), (bm, rm) = g(A0), g(A1), g(Am)
        J = 0.5 * (b0 + b1) - bm
        Q = max(b0, b1) - bm
        gaps = max(r0 - b0, r1 - b1, rm - bm)
        rec = dict(A0=A0.tolist(), A1=A1.tolist(), g0=b0, g1=b1, gm=bm, J=J, Q=Q, kkt=gaps)
        out.append(rec)
        print("%2d swap=%d g0=%.7f g1=%.7f gm=%.7f  Jensen=%.3e  quasi=%.3e  kkt=%.1e"
              % (i, i % 2 == 0, b0, b1, bm, J, Q, gaps), flush=True)
    json.dump(out, open("data/convexity_g2_seed%d.json" % seed, "w"), indent=1)
