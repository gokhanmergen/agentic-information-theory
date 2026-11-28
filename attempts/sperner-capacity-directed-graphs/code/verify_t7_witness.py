"""Exact check of the witness C(T7) >= sqrt(18) > 4 = t(T7).

T7 is the quadratic-residue tournament Q23 restricted to V = {0,1,2,3,9,14,18}: u -> v iff
v - u is a nonzero square mod 23.

D is the digraph on V^2 with u -> v iff (u_i, v_i) in E(T7) for some i. Then C(D) = C(T7)^2,
because a Sperner code of D^k is exactly a Sperner code of T7^(2k). Suppose S is a subset of
V^2 and S has a linear order in which every earlier -> later pair is an arc of D. Then D[S]
contains a transitive tournament on |S| vertices. Capacity is monotone under adding arcs and
taking induced subgraphs, and C(transitive tournament on m vertices) = m (Alon 1998), so
C(T7)^2 >= |S|.

This script checks the 18-element S found by t7_lower_bound.py exactly. It also recomputes
t(T7) = 4 by brute force.
"""
import itertools

sq = {(x * x) % 23 for x in range(1, 23)}
V = [0, 1, 2, 3, 9, 14, 18]
E = {(a, b) for a in V for b in V if a != b and (b - a) % 23 in sq}
assert all(((a, b) in E) != ((b, a) in E) for a in V for b in V if a != b), "not a tournament"


def transitive(S):
    return sorted(sum((u, v) in E for v in S) for u in S) == list(range(len(S)))


t = max(k for k in range(1, 8) for S in itertools.combinations(V, k) if transitive(S))
assert t == 4, t

S = [(0, 1), (0, 3), (1, 0), (1, 18), (2, 9), (2, 14), (3, 0), (3, 1), (3, 3), (3, 18),
     (9, 0), (9, 18), (14, 1), (14, 3), (14, 9), (14, 14), (18, 1), (18, 3)]
assert len(set(S)) == 18 and all(a in V and b in V for a, b in S)


def arc(u, v):
    return any((u[i], v[i]) in E for i in range(2))


# a topological order of the one-way arcs: it is a valid order iff every earlier->later pair is an arc
order, rest = [], list(S)
while rest:
    src = [u for u in rest if not any(arc(v, u) and not arc(u, v) for v in rest if v != u)]
    assert src, "one-way arcs contain a cycle"
    order.append(src[0])
    rest.remove(src[0])
assert all(arc(order[i], order[j]) for i in range(18) for j in range(i + 1, 18))
print("t(T7) = 4; witness of size 18 verified: C(T7) >= sqrt(18) =", 18 ** 0.5)
