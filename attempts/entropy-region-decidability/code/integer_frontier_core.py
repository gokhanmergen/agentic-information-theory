"""Core objects for the integer-frontier computation on the 4-variable Ingleton chamber.

Subsets of N={0,1,2,3} are 4-bit masks (bit a <-> variable a).  Labels: i=0, j=1, k=2, l=3.
J(h) = I(k;l|i) + I(k;l|j) + I(i;j) - I(k;l)   (Ingleton: J >= 0).

The tight subspace T = {h : h(0)=0, h(N)=h(N-a) for all a} has dimension 11.  It is spanned by
r (the exceptional ray) and the ten rank functions v_1..v_10, and the eleven functionals
(-J, c_1..c_10) form the dual basis (checked exactly in check_duality()).
"""
from fractions import Fraction as F
from itertools import combinations

N = 15
I_, J_, K_, L_ = 1, 2, 4, 8  # singleton masks for i, j, k, l


def popcount(x):
    return bin(x).count("1")


def h_rank(a, loops):
    return [min(a, popcount(S & ~loops & 15)) for S in range(16)]


def r_vec():
    out = []
    for S in range(16):
        p = popcount(S)
        if p == 0:
            out.append(0)
        elif p == 1:
            out.append(2)
        elif p == 2:
            out.append(4 if S == I_ | J_ else 3)
        else:
            out.append(4)
    return out


V_SPECS = [(1, 0), (3, 0), (1, I_), (1, J_), (2, K_), (2, L_),
           (1, I_ | K_), (1, J_ | K_), (1, I_ | L_), (1, J_ | L_)]
V = [h_rank(a, L) for a, L in V_SPECS]
RANKS = [a for a, _ in V_SPECS]          # v_s(N)
R = r_vec()


def mi(h, A, B, C=0):
    """I(A;B|C) = h(AC)+h(BC)-h(ABC)-h(C) as a coefficient-free evaluation."""
    return h[A | C] + h[B | C] - h[A | B | C] - h[C]


def J(h):
    return mi(h, K_, L_, I_) + mi(h, K_, L_, J_) + mi(h, I_, J_) - mi(h, K_, L_)


def coords(h):
    """Chamber coordinates (unnormalised) d_s = c_s(h) * (-J(h))."""
    return [mi(h, I_, J_), mi(h, K_, L_, I_ | J_), mi(h, K_, L_, I_), mi(h, K_, L_, J_),
            mi(h, I_, J_, L_), mi(h, I_, J_, K_), mi(h, J_, L_, K_), mi(h, I_, L_, K_),
            mi(h, J_, K_, L_), mi(h, I_, K_, L_)]


def tighten(h):
    return [h[S] - sum(h[N] - h[N & ~(1 << a)] for a in range(4) if S >> a & 1)
            for S in range(16)]


def point(m, d):
    """m*r + sum_s d_s v_s (a tight polymatroid)."""
    return [m * R[S] + sum(d[s] * V[s][S] for s in range(10)) for S in range(16)]


def check_duality():
    gens = [R] + V
    for g_idx, g in enumerate(gens):
        vals = [-J(g)] + coords(g)
        want = [1 if t == g_idx else 0 for t in range(11)]
        assert vals == want, (g_idx, vals)
        tg = tighten(g)
        assert tg == g, g_idx  # each generator is tight
    return True


def elemental(n):
    """Elemental Shannon inequalities on n variables, as dicts mask->coef (>=0 form)."""
    full = (1 << n) - 1
    ineqs = []
    for a in range(n):
        ineqs.append({full: 1, full & ~(1 << a): -1})
    for a, b in combinations(range(n), 2):
        rest = [c for c in range(n) if c not in (a, b)]
        for k in range(len(rest) + 1):
            for Ks in combinations(rest, k):
                Km = sum(1 << c for c in Ks)
                d = {}
                for S, cf in ((Km | 1 << a, 1), (Km | 1 << b, 1), (Km | 1 << a | 1 << b, -1), (Km, -1)):
                    if S:
                        d[S] = d.get(S, 0) + cf
                ineqs.append(d)
    return ineqs


if __name__ == "__main__":
    print("duality ok:", check_duality())
    print("r =", R, "J(r) =", J(R))
    print("ranks:", RANKS)
