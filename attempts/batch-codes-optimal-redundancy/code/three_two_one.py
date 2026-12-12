"""3+2+1 requests (3xP, 2xQ, 1xR) in C(p,5) by finite schemes, no global parity:
 S1: dir(PQ) stored (class j0), R not on line PQ:
     {L_i(P) for three classes i != j0, dir(PR)} + {x_Q, line PQ (for Q, reads x_P)} + {x_R}
 S2: triangle lemma (a,b,c), dir(PQ) not in {a,b,c}, plus x_R with R outside all data sets.
Every certificate is rebuilt as coordinate sets and checked by column XOR (independent of the derivation).
Usage: python three_two_one.py pmax"""
import sys, itertools
from three_three_linear import geom, triangle_config

DIRS = [(0, 1), (1, 0), (1, 1), (1, 2), (1, 3)]


def check_recs(p, recs, ell, pts):
    """recs: list of (lines, data_points, target).  Verify disjointness and column XOR."""
    used_lines, used_pts = set(), set()
    for lines, data, target in recs:
        acc = {}
        for L in lines:
            assert L not in used_lines
            used_lines.add(L)
            for X in pts(L):
                acc[X] = acc.get(X, 0) ^ 1
        for X in data:
            assert X not in used_pts
            used_pts.add(X)
            acc[X] = acc.get(X, 0) ^ 1
        if {X for X, v in acc.items() if v} != {target}:
            return False
    return True


def data_of(lines, target, pts):
    acc = {}
    for L in lines:
        for X in pts(L):
            acc[X] = acc.get(X, 0) ^ 1
    acc[target] = acc.get(target, 0) ^ 1
    return {X for X, v in acc.items() if v}


def cls(p, X, Y):
    d = ((Y[0] - X[0]) % p, (Y[1] - X[1]) % p)
    for k, (a, b) in enumerate(DIRS):
        if (a * d[1] - b * d[0]) % p == 0:
            return k
    return None


def serve(p, P, Q, R):
    dirs, ell, meet, pts = geom(p)
    L = lambda k, X: (k, ell(k, X))
    j0 = cls(p, P, Q)
    if j0 is not None and cls(p, Q, R) != j0:
        free = [i for i in range(5) if i != j0 and i != cls(p, P, R)][:3]
        recs = [([L(i, P)], data_of([L(i, P)], P, pts), P) for i in free]
        recs += [([], {Q}, Q), ([L(j0, Q)], data_of([L(j0, Q)], Q, pts), Q), ([], {R}, R)]
        if check_recs(p, recs, ell, pts):
            return "S1"
    for a, b, c in itertools.permutations(range(5), 3):
        if b > c or j0 in (a, b, c):
            continue
        s = None
        # triangle_config uses P=(0,0), Q=(1,s) / (0,1); we call it with matching s
        if Q == (0, 1):
            s = None
        else:
            s = Q[1]
        P0, Q0, A1, A2, B1 = triangle_config(p, s, a, b, c)
        assert (P0, Q0) == (P, Q)
        recs = [([], {P}, P), (A1, data_of(A1, P, pts), P), (A2, data_of(A2, P, pts), P),
                ([], {Q}, Q), (B1, data_of(B1, Q, pts), Q), ([], {R}, R)]
        try:
            if check_recs(p, recs, ell, pts):
                return "S2"
        except AssertionError:
            pass
    return None


if __name__ == "__main__":
    pmax = int(sys.argv[1])
    for p in [q for q in range(7, pmax + 1) if all(q % d for d in range(2, q))]:
        fails = []
        for Q in [(0, 1)] + [(1, s) for s in range(p)]:
            for R in [(x, y) for x in range(p) for y in range(p)]:
                if R in ((0, 0), Q):
                    continue
                if serve(p, (0, 0), Q, R) is None:
                    fails.append((Q, R))
        print(p, "3+2+1 unserved by S1/S2:", len(fails), fails[:12], flush=True)
