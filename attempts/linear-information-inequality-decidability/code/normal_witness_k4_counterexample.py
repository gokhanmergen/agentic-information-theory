"""Exact check (integer arithmetic, no dependencies) of the (3,3) counterexample to the
normal-witness criterion for two-negative-coefficient inequalities.

    c(h) = h(014) + h(245) + h(123) + h(035) - h(012) - 2 h(345)

on six variables 0..5.  Negative support {B, C} with B = {0,1,2}, C = {3,4,5} (disjoint).

(1) c . r_U >= 0 for every nonempty U subset of {0..5}, where r_U(S) = 1[S meets U]
    (one fair bit shared by the variables in U).  Hence c >= 0 on every normal polymatroid.
(2) For the GF(2)-linear representation of M(K4) (complete quadrilateral)
        0=100, 1=010, 2=001, 3=011, 4=110, 5=111,
    with X_i = <v_i, Z>, Z uniform on GF(2)^3, H(X_S) = rank{v_i : i in S} bits and
    c(h) = 2+2+2+2-3-2*3 = -1 < 0.  So c is INVALID, although it is nonnegative on all
    normal polymatroids.
(3) The same is checked for the 7-variable form found by the search,
    h(014)+h(245)+h(0126)+h(1236)+h(0356)-2h(012)-2h(3456), with X_6 constant.

Run: python3 normal_witness_k4_counterexample.py
"""
from itertools import combinations


def mask(s):
    return sum(1 << int(ch) for ch in s)


def rank_gf2(vecs):
    basis = []
    for v in vecs:
        for b in basis:
            v = min(v, v ^ b)
        if v:
            basis.append(v)
    return len(basis)


def check(n, terms, reps):
    subsets = range(1, 1 << n)
    worst = min(sum(coef for coef, S in terms if S & U) for U in subsets)
    small = min(sum(coef for coef, S in terms if S & U)
                for U in subsets if bin(U).count("1") <= 2)
    h = {S: rank_gf2([reps[i] for i in range(n) if S >> i & 1]) for S in subsets}
    val = sum(coef * h[S] for coef, S in terms)
    return worst, small, val


reps = [0b100, 0b010, 0b001, 0b011, 0b110, 0b111, 0b000]

c6 = [(1, mask("014")), (1, mask("245")), (1, mask("123")), (1, mask("035")),
      (-1, mask("012")), (-2, mask("345"))]
w, s, v = check(6, c6, reps)
print("6-variable form: min_U c.r_U =", w, "| min over |U|<=2 =", s, "| value at M(K4) =", v)
assert w == 0 and s == 0 and v == -1

c7 = [(1, mask("014")), (1, mask("245")), (1, mask("0126")), (1, mask("1236")),
      (1, mask("0356")), (-2, mask("012")), (-2, mask("3456"))]
w, s, v = check(7, c7, reps)
print("7-variable form: min_U c.r_U =", w, "| min over |U|<=2 =", s, "| value at M(K4)+loop =", v)
assert w == 0 and v == -1

# M(K4) facts used in the text
r = lambda s: rank_gf2([reps[int(ch)] for ch in s])
assert [r(x) for x in ("014", "245", "123", "035")] == [2, 2, 2, 2]
assert r("012") == 3 and r("345") == 3 and r("012345") == 3
print("all exact checks passed")
