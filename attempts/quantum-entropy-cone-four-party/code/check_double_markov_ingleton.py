"""Checks for 2026-12-07-claude-opus-5-5-double-markov-ingleton.md.

Exact (integer / sympy) checks:
  1. The identity I(C:D) - I(C:AB) = Ing(A,B;C,D) - I(A:B|D) - I(A:C|B) - I(B:C|A)
     as an identity of linear forms in the 15 joint entropies.
  2. On Linden-Winter rays I and II: the double-Markov CMIs, I(A:B|C), I(A:B|D), Ing,
     and the value of the k-th four-variable Matus inequality (Kaced-Romashchenko form,
     relabelled) as an exact function of k.
  3. Conditional entropies S(X | X^c) and S(ABCD) - max(S(X), S(X^c)) over all bipartitions.
Floating-point check:
  4. The Kaced-Romashchenko (2013, Claim 4) binary family, relabelled: double-Markov CMIs,
     I(A:B|D) and Ing(A,B;C,D) for eps = 10^-1 ... 10^-4 (classical, hence diagonal quantum).
Run: python3 attempts/quantum-entropy-cone-four-party/code/check_double_markov_ingleton.py
"""
import itertools
import math
from fractions import Fraction
from collections import defaultdict


class Lin(dict):
    """Linear form in the joint entropies: subset -> integer coefficient."""
    def __add__(self, o):
        if isinstance(o, int):
            assert o == 0
            return self
        r = Lin(self)
        for s, c in o.items():
            r[s] = r.get(s, 0) + c
        return Lin({s: c for s, c in r.items() if c})
    __radd__ = __add__
    def __neg__(self):
        return Lin({s: -c for s, c in self.items()})
    def __sub__(self, o):
        return self + (-o if isinstance(o, Lin) else -o)
    def __rsub__(self, o):
        return (-self) + o

P = "ABCD"
SUBSETS = [frozenset(s) for r in range(1, 5) for s in itertools.combinations(P, r)]
sym = {s: Lin({s: 1}) for s in SUBSETS}


def H(h, X):
    X = frozenset(X)
    return 0 if not X else h[X]


def MI(h, X, Y):
    return H(h, X) + H(h, Y) - H(h, set(X) | set(Y))


def CMI(h, X, Y, Z):
    return H(h, set(X) | set(Z)) + H(h, set(Y) | set(Z)) - H(h, Z) - H(h, set(X) | set(Y) | set(Z))


def ing(h):  # Ing(A,B;C,D) = I(A:B|C) + I(A:B|D) + I(C:D) - I(A:B)
    return CMI(h, "A", "B", "C") + CMI(h, "A", "B", "D") + MI(h, "C", "D") - MI(h, "A", "B")


def matus_kr(h):
    """KR (2013) Thm 2 (i) with E = D, relabelled (A,B,C,D)_KR -> (C,D,A,B):
    Ing(A,B;C,D) + I(C:A|B) + (1/k) I(A:B|C) + ((k-1)/2) (I(C:B|A) + I(C:A|B)).
    Returned as (constant part, coefficient of 1/k, coefficient of (k-1)/2)."""
    return (ing(h) + CMI(h, "C", "A", "B"), CMI(h, "A", "B", "C"),
            CMI(h, "C", "B", "A") + CMI(h, "C", "A", "B"))


# 1. identity
lhs = MI(sym, "C", "D") - MI(sym, "C", "AB")
rhs = ing(sym) - CMI(sym, "A", "B", "D") - CMI(sym, "A", "C", "B") - CMI(sym, "B", "C", "A")
assert not (lhs - rhs)
print("[1] identity I(C:D)-I(C:AB) = Ing - I(A:B|D) - I(A:C|B) - I(B:C|A): OK")

# 2. rays
order = ["A", "B", "C", "D", "AB", "AC", "AD", "BC", "BD", "CD", "ABC", "ABD", "ACD", "BCD", "ABCD"]
rays = {
    "I": [3, 3, 2, 2, 4, 3, 3, 3, 3, 4, 4, 4, 3, 3, 2],
    "II": [3, 3, 3, 3, 4, 4, 4, 4, 4, 6, 5, 5, 5, 5, 2],
    "CLW-e": [5, 5, 2, 4, 6, 5, 5, 5, 5, 6, 6, 6, 5, 5, 4],  # Cadney-Linden-Winter 2012, Sec. V
}
for name, vals in rays.items():
    h = {frozenset(s): v for s, v in zip(order, vals)}
    out = dict(
        IACgB=CMI(h, "A", "C", "B"), IBCgA=CMI(h, "B", "C", "A"), IABgC=CMI(h, "A", "B", "C"),
        IABgD=CMI(h, "A", "B", "D"), ICD=MI(h, "C", "D"), ICAB=MI(h, "C", "AB"), Ing=ing(h),
        matus_parts=matus_kr(h))
    print(f"[2] ray {name}: {out}")
    if name in ("I", "II"):
        assert out["IACgB"] == out["IBCgA"] == out["IABgC"] == out["IABgD"] == 0
        assert out["Ing"] == -2 and out["matus_parts"] == (-2, 0, 0)
        # 3. conditional entropies and bipartition monotonicity
        full = h[frozenset(P)]
        conds = {x: full - h[frozenset(P) - {x}] for x in P}
        gaps = []
        for r in (1, 2):
            for X in itertools.combinations(P, r):
                X = frozenset(X); Y = frozenset(P) - X
                gaps.append((full - max(h[X], h[Y]), "".join(sorted(X)) + "|" + "".join(sorted(Y))))
        print(f"[3] ray {name}: S(x|rest) = {conds}; max over cuts of S(ABCD)-max(S(X),S(Y)) = {max(gaps)}")
        assert all(c < 0 for c in conds.values()) and max(gaps)[0] < 0


# 4. Kaced-Romashchenko Claim 4 family, relabelled KR (A,B,C,D) -> ours (C,D,A,B)
def entropies(p):
    h = {}
    for S in SUBSETS:
        idx = [P.index(c) for c in sorted(S)]
        marg = {}
        for x, q in p.items():
            key = tuple(x[i] for i in idx)
            marg[key] = marg.get(key, 0.0) + q
        h[S] = -sum(q * math.log2(q) for q in marg.values() if q > 0)
    return h


for e in [1e-1, 1e-2, 1e-3, 1e-4]:
    kr = {(0, 0, 0, 0): e, (1, 1, 0, 0): e, (0, 1, 1, 0): 0.25, (1, 1, 1, 0): 0.25 - e,
          (0, 0, 0, 1): 0.25 - e, (1, 0, 0, 1): 0.25}
    # ours: A=KR C, B=KR D, C=KR A, D=KR B
    p = {(c, d, a, b): q for (a, b, c, d), q in kr.items()}
    h = entropies(p)
    dm = CMI(h, "A", "C", "B") + CMI(h, "B", "C", "A")
    print(f"[4] eps={e:.0e}: I(A:C|B)+I(B:C|A)={dm:.3e}  I(A:B|D)={CMI(h,'A','B','D'):.3e}  "
          f"Ing={ing(h):.3e}  -(2/ln2)eps^2={-2/math.log(2)*e*e:.3e}")
print("all exact assertions passed")
