"""Exact certificates for the claims of
attempts/shannon-capacity-complement-product/2026-11-30-claude-opus-5-5-small-n-search.md

Everything printed as CERTIFIED is checked in exact arithmetic (integers mod p, or Fractions):
  * Haemers bound:  Theta(G) <= rank_F(M) for M fitting G (M_uu != 0, M_uv = 0 for u != v
    non-adjacent).  Ranks computed exactly over F_p.
  * Lovasz bound via the dual:  theta(H) <= lambda_max(Y) for every real symmetric Y with
    Y_uu = 1 and Y_uv = 1 whenever u != v are NON-adjacent in H (Lovasz 1979, Thm 4 / Knuth's
    'theta_3').  We certify  t I - Y  positive (semi)definite exactly.
  * alpha (independence numbers) by exhaustive clique search (networkx), used only for
    lower bounds / exactness remarks.

Run:  python3 certify.py
"""
import itertools
import os
import sys
from fractions import Fraction

import networkx as nx
import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cplib import complement, fits_mod_p, rank_mod_p, schlafli_intersection  # noqa: E402
from puncture_search import pg2_orthogonality  # noqa: E402


def alpha(A):
    return max(len(c) for c in nx.find_cliques(nx.from_numpy_array(complement(A))))


def is_pd_exact(B):
    """Exact positive-definiteness test of a symmetric Fraction matrix by LDL^T (no pivoting):
    B is PD iff every pivot is > 0."""
    n = len(B)
    B = [row[:] for row in B]
    for k in range(n):
        piv = B[k][k]
        if piv <= 0:
            return False
        for i in range(k + 1, n):
            f = B[i][k] / piv
            if f:
                for j in range(k + 1, n):
                    B[i][j] -= f * B[k][j]
    return True


def theta_dual_ok(H, Y, t):
    """Check Y is a valid dual matrix for theta(H) and t*I - Y is PD exactly => theta(H) < t."""
    n = len(H)
    for i in range(n):
        for j in range(n):
            if (i == j or H[i, j] == 0) and Y[i][j] != 1:
                return False
            if Y[i][j] != Y[j][i]:
                return False
    B = [[(t if i == j else 0) - Y[i][j] for j in range(n)] for i in range(n)]
    return is_pd_exact(B)


def numerical_dual(H):
    """Solve min lambda_max(Y) over valid Y (cvxpy), return numpy Y."""
    import cvxpy as cp
    n = len(H)
    Y = cp.Variable((n, n), symmetric=True)
    cons = [Y[i, j] == 1 for i in range(n) for j in range(i, n) if i == j or H[i, j] == 0]
    prob = cp.Problem(cp.Minimize(cp.lambda_max(Y)), cons)
    prob.solve(solver=cp.CLARABEL)
    return Y.value, prob.value


def rational_dual(H, denom=10000, slack=Fraction(1, 1000)):
    Yn, val = numerical_dual(H)
    n = len(H)
    Y = [[Fraction(1) if (i == j or H[i, j] == 0) else Fraction(round(Yn[i, j] * denom), denom)
          for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(i):
            Y[i][j] = Y[j][i]
    lam = max(np.linalg.eigvalsh(np.array([[float(x) for x in r] for r in Y])))
    t = Fraction(int(np.ceil((lam + float(slack)) * 1000)), 1000)
    return Y, t, val


def main():
    ok = True
    # ------------------------------------------------------------------ Schlafli
    Abar, _ = schlafli_intersection()          # srg(27,10,1,5) = complement of Schlafli
    S = complement(Abar)                        # Schlafli graph srg(27,16,10,8)
    n = 27
    assert set(Abar.sum(1)) == {10} and set(S.sum(1)) == {16}
    M2 = (np.eye(n, dtype=np.int64) + Abar) % 2  # = I - Abar mod 2
    assert fits_mod_p(M2, Abar, 2)
    r = rank_mod_p(M2, 2)
    print(f"[Schlafli] (I+A(Sbar)) mod 2 fits Sbar, rank_F2 = {r}")
    ok &= r == 7
    # theta(S) <= 3: Y = J - (3/2) A_S ; 3I - Y PSD (singular). Use t = 3 + 1/10^6 for strict PD,
    # and separately the exact spectral identity for t = 3.
    Y = [[Fraction(1) if (i == j or S[i, j] == 0) else Fraction(-1, 2) for j in range(n)] for i in range(n)]
    ok &= theta_dual_ok(S, Y, Fraction(3) + Fraction(1, 10 ** 6))
    # exact: (3I - Y) = (3I - J + 3/2 A_S); its eigenvalues are 0 (on 1), 9, 0 -- verify
    # (3I-Y)^2 = 9 (3I-Y) exactly, i.e. (3I-Y)/9 is an orthogonal projection, hence PSD.
    B = np.array([[3 * (i == j) - Y[i][j] for j in range(n)] for i in range(n)], dtype=object)
    ok &= bool(np.all(B.dot(B) == 9 * B))
    print("[Schlafli] theta(S) <= 3 certified (3I - Y is 9 x an orthogonal projection)")
    # every induced subgraph on 22 vertices
    W = list(range(22))
    rW = rank_mod_p(M2[np.ix_(W, W)], 2)
    aS, aSb = alpha(S[np.ix_(W, W)]), alpha(Abar[np.ix_(W, W)])
    print(f"[Schlafli-22] W = first 22 lines: rank_F2(M[W,W]) = {rW}; alpha(S[W]) = {aS}, "
          f"alpha(Sbar[W]) = {aSb};  {aS * aSb} <= Theta(H)Theta(Hbar) <= 3*{rW} = {3 * rW} < 22")
    ok &= 3 * rW < 22
    # ------------------------------------------------------------------ PG(2,5)
    P, Gram, A = pg2_orthogonality(5)
    n5 = len(P)
    assert fits_mod_p(Gram, A, 5)
    r5 = rank_mod_p(Gram, 5)
    a5, a5b = alpha(A), alpha(complement(A))
    Hb = complement(A)
    Y, t, val = rational_dual(Hb)
    good = theta_dual_ok(Hb, Y, t)
    ok &= good and r5 == 3 and 3 * t < n5
    print(f"[PG(2,5)] n = {n5}; Gram mod 5 fits G, rank_F5 = {r5}; alpha(G) = {a5} => Theta(G) = 3;")
    print(f"          theta(Gbar) ~ {val:.6f}; exact dual certificate: theta(Gbar) < {t} = {float(t):.4f} ({good})")
    print(f"          alpha(Gbar) = {a5b};  {a5 * a5b} <= Theta(G)Theta(Gbar) < 3*{t} = {float(3 * t):.4f} < {n5}")
    with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "pg25_theta_dual.txt"), "w") as fh:
        fh.write(f"# PG(2,5) orthogonality graph Gbar, n={n5}; points (row order):\n")
        fh.write("# " + " ".join("".join(map(str, p)) for p in P) + "\n")
        fh.write(f"# t = {t}; Y rational (denominator 10000), t I - Y is PD (exact LDL)\n")
        for row in Y:
            fh.write(" ".join(str(x) for x in row) + "\n")
    # ------------------------------------------------------------------ VT graph X24 (census hit)
    X24 = "WsaCC@OIHHCSGWK?H@yGmOep@\\B???^AC]AEFPA_uOcAyCO"   # alltrans24_k=07.gz, line index 54
    G = nx.from_graph6_bytes(X24.encode())
    A = nx.to_numpy_array(G, dtype=np.int64, nodelist=range(24))
    n24 = 24
    M = (A + np.eye(n24, dtype=np.int64)) % 2
    assert fits_mod_p(M, A, 2)
    r24 = rank_mod_p(M, 2)
    Hb = complement(A)
    Y, t, val = rational_dual(Hb)
    good = theta_dual_ok(Hb, Y, t)
    a, ab = alpha(A), alpha(Hb)
    print(f"[X24] n=24, 7-regular triangle-free VT; (A+I) mod 2 fits X, rank_F2 = {r24}; alpha(X) = {a}")
    print(f"      theta(Xbar) ~ {val:.6f}; exact dual: theta(Xbar) < {t} ({good}); alpha(Xbar) = {ab}")
    print(f"      {a * ab} <= Theta(X)Theta(Xbar) < {r24}*{float(t):.4f} = {float(r24 * t):.4f} < 24 (and < 23 for any 23-vertex induced subgraph)")
    ok &= good and r24 == 8 and r24 * t < 23
    W = [v for v in range(n24) if v not in (3, 21)]
    HbW = Hb[np.ix_(W, W)]
    YW, tW, valW = rational_dual(HbW)
    goodW = theta_dual_ok(HbW, YW, tW)
    rW = rank_mod_p(M[np.ix_(W, W)], 2)
    print(f"[X24 - {{3,21}}] n=22: rank_F2 = {rW}; theta ~ {valW:.6f} < {tW} ({goodW}); "
          f"product < {float(rW * tW):.4f} < 22")
    ok &= goodW and rW * tW < 22
    print("ALL CERTIFIED" if ok else "SOME CHECK FAILED")


if __name__ == "__main__":
    main()
