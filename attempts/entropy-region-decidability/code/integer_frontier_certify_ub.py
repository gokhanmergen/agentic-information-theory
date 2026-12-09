"""Certify that the integer tight polymatroid  h15 = r + v1 + v5 + v6 + v7 + 2 v8 + 2 v9 + v10
(rank h15(N) = 15, Ingleton defect -J = 1) is almost entropic.

Witness: the 4-atom law on (X_i,X_j,X_k,X_l) in {0,1}^4 with support
  0001 : p0,  0111 : p1,  1000 : p2,  1101 : p3      (rational weights below).
* The law is tight (each coordinate is a function of the other three), so h(p) is tight and
  h(p) = (-J) r + sum_s coords_s v_s  exactly (duality checked in integer_frontier_core).
* coords_2 = I(k;l|ij), coords_3 = I(k;l|i), coords_4 = I(k;l|j) vanish EXACTLY: given (i,j)
  the atom is unique; given i=0 or j=1, l=1; given i=1 or j=0, k=0.
* The remaining seven coordinates satisfy coords_s < d_s * (-J) with d = (1,.,.,.,1,1,1,2,2,1);
  checked below in 60-digit decimal arithmetic (Decimal.ln is correctly rounded; total rounding
  error < 1e-50, while every slack exceeds 1e-6 bit, so the strict inequalities are certified).
Then h15 = h(p)/(-J) + sum_s (d_s - coords_s/(-J)) v_s is a nonnegative combination of an
entropic vector and the (linearly representable, hence almost entropic) rank functions v_s,
so h15 lies in the closed convex cone cl(Gamma*_4).
"""
from fractions import Fraction as F
from decimal import Decimal, getcontext
from integer_frontier_core import J, coords, point, RANKS

getcontext().prec = 60
LN2 = Decimal(2).ln()
ATOMS = [(0, 0, 0, 1), (0, 1, 1, 1), (1, 0, 0, 0), (1, 1, 0, 1)]
D = [1, 0, 0, 0, 1, 1, 1, 2, 2, 1]


def ent_iv(weights):
    H = []
    for S in range(16):
        marg = {}
        for a, w in zip(ATOMS, weights):
            key = tuple(a[t] for t in range(4) if S >> t & 1)
            marg[key] = marg.get(key, F(0)) + w
        tot = Decimal(0)
        for q in marg.values():
            if q:
                qi = Decimal(q.numerator) / Decimal(q.denominator)
                tot -= qi * qi.ln() / LN2
        H.append(tot)
    return H


def tight_check():
    for t in range(4):
        seen = {}
        for a in ATOMS:
            key = tuple(a[u] for u in range(4) if u != t)
            assert seen.setdefault(key, a[t]) == a[t]
    return True


def certify(weights):
    assert sum(weights) == 1 and all(w > 0 for w in weights)
    assert tight_check()
    H = ent_iv(weights)
    mJ = -J(H)
    cs = coords(H)
    assert mJ > Decimal('0.01'), mJ
    worst = None
    for s in range(10):
        if D[s] == 0:
            assert s in (1, 2, 3)  # exact zeros, argued structurally
            continue
        slack = D[s] * mJ - cs[s]
        assert slack > Decimal('1e-6'), (s, slack)
        worst = slack if worst is None else min(worst, slack)
    return mJ, cs, worst


if __name__ == "__main__":
    w = [F(9, 40), F(13, 40), F(13, 40), F(5, 40)]
    import sys
    if len(sys.argv) > 1:
        w = [F(x) for x in sys.argv[1].split(",")]
    mJ, cs, worst = certify(w)
    print("weights", [str(x) for x in w])
    print("-J in", mJ)
    print("c_s = coords/(-J) ~", [round(float(c / mJ), 4) for c in cs])
    print("min slack d_s(-J)-coords_s >", float(worst))
    print("target point:", point(1, D), " rank", 4 + sum(a * b for a, b in zip(D, RANKS)))
    print("CERTIFIED: r + v1 + v5 + v6 + v7 + 2v8 + 2v9 + v10 is almost entropic")
