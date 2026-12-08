"""Group-level check of the affine quadruple (2026-12-08 claude-opus-5-5 attempt).

G = S x| H acts on S by x -> c*x + t (c in H = <a,b> <= S^x, t in S).  Elements are pairs (c,t),
(c,t)(c',t') = (c c', c t' + t).  Subgroups:
  G1 = {(c,t): c in <a>, t in U},  G2 = {(c,t): c in <b>, t in V},
  G3 = Stab(0) = {(c,0)},           G4 = Stab(1) = {(c, 1-c)}.
The Ingleton ratio of (G1,G2,G3,G4), in the orientation of SatisfiesGroupIngleton, is computed
from explicit intersections and compared with |H|/|U+V|.
"""
from fractions import Fraction
from unit_span_check import Ring, cyclic, span

def quad(R, a, b):
    one = R.one(); zero = R.zero()
    A = cyclic(R, a); B = cyclic(R, b)
    U = span(R, [R.sub(x, one) for x in A]); V = span(R, [R.sub(x, one) for x in B])
    H = {R.mul(s, t) for s in A for t in B}
    G1 = {(c, t) for c in A for t in U}
    G2 = {(c, t) for c in B for t in V}
    G3 = {(c, zero) for c in H}
    G4 = {(c, R.sub(one, c)) for c in H}
    def mul(x, y):
        return (R.mul(x[0], y[0]), R.add(R.mul(x[0], y[1]), x[1]))
    for K in (G1, G2, G3, G4):           # closure check on a sample (finite + closed => subgroup)
        L = list(K)[:60]
        for x in L:
            for y in L:
                assert mul(x, y) in K
    n = lambda *Ks: len(set.intersection(*Ks))
    lhs = n(G1, G2) * n(G1, G3) * n(G1, G4) * n(G2, G3) * n(G2, G4)
    rhs = len(G1) * len(G2) * n(G3, G4) * n(G1, G2, G3) * n(G1, G2, G4)
    W = span(R, list(U) + list(V))
    return Fraction(lhs, rhs), Fraction(len(H), len(W)), len(H) * len(R.elems())

def find_unit(R, order):
    for x in R.elems():
        P = cyclic(R, x)
        if P is not None and len(P) == order:
            return x

if __name__ == "__main__":
    F27 = Ring([(3, [2, 2, 0, 1])])
    print("F3[t]/(t^3-t-1) unit count:", sum(1 for x in F27.elems() if cyclic(F27, x)), "(26 => field)")
    cases = [
        ("F64 (even control)", Ring([(2, [1, 1, 0, 0, 0, 0, 1])]), 3, 7),
        ("F27", F27, 13, 13),
        ("Z/31 x Z/31", Ring([(31, [0, 1])] * 2), 3, 5),
        ("F125", Ring([(5, [1, 1, 0, 1])]), 31, 31),
        ("GR(9,2)", Ring([(9, [1, 0, 1])]), 3, 3),
        ("Z/9", Ring([(9, [0, 1])]), 3, 3),
    ]
    for name, R, m, n in cases:
        a = find_unit(R, m); b = find_unit(R, n)
        r, pred, order = quad(R, a, b)
        print(f"{name:20s} |G|={order:7d} ord(a)={m} ord(b)={n}  Ingleton ratio={r}  |H|/|U+V|={pred}")
        assert r == pred
    # F27 x F27 twisted pair a=(al, al^3), b=(al, al^9): H = C13 x C13 non-cyclic, ratio 169/243
    R = Ring([(3, [2, 2, 0, 1])] * 2)
    al = find_unit(F27, 13)
    p3 = lambda x: F27.mul(F27.mul(x, x), x)
    a = al + p3(al); b = al + p3(p3(al))
    r, pred, order = quad(R, a, b)
    print(f"{'F27xF27 twisted':20s} |G|={order:7d} Ingleton ratio={r}  |H|/|U+V|={pred}")
    assert r == pred
