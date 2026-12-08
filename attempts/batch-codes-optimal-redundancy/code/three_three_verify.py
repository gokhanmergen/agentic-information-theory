"""Independent check: build the six recovery sets of the 3+3 construction in C(p,5) as coordinate
sets and verify disjointness and that each set's generator columns XOR to e_target."""
import sys, itertools
from three_three_linear import geom, triangle_config, solve_E

def build_code(p):
    dirs, ell, meet, pts = geom(p)
    # coordinates: ('d',X) data, ('l',k,v) line parity, ('g',) global
    def column(coord):
        if coord[0] == 'd': return {coord[1]}
        if coord[0] == 'g': return {(x, y) for x in range(p) for y in range(p)}
        return set(pts((coord[1], coord[2])))
    return column, ell, pts

def construct(p, s, a, b, c):
    E = solve_E(p, s, a, b, c)
    if not isinstance(E, set): return None
    column, ell, pts = build_code(p)
    P, Q, A1, A2, B1 = triangle_config(p, s, a, b, c)
    used = set(A1 + A2 + B1)
    rest = [k for k in range(5) if k not in (a, b, c)]
    T = {a, b, c, rest[0]}; nonT = rest[1]
    def rec_from_lines(lines, target, glob=False, extra=()):
        coords = [('l',) + L for L in lines] + list(extra)
        if glob: coords.append(('g',))
        acc = {}
        for co in coords:
            for X in column(co): acc[X] = acc.get(X, 0) ^ 1
        for X in [X for X, v in acc.items() if v]:
            pass
        odd = {X for X, v in acc.items() if v}
        dataneeded = odd ^ {target}
        return coords + [('d', X) for X in dataneeded]
    virt = used | {L for L in E if L[0] in T}
    B2lines = [(k, v) for k in T for v in range(p) if (k, v) not in virt] + [L for L in E if L[0] == nonT]
    recs = [([('d', P)], P), ([('d', Q)], Q),
            (rec_from_lines(A1, P), P), (rec_from_lines(A2, P), P),
            (rec_from_lines(B1, Q), Q), (rec_from_lines(B2lines, Q, glob=True), Q)]
    return recs, column

def check(p, s, a, b, c):
    r = construct(p, s, a, b, c)
    if r is None: return None
    recs, column = r
    seen = set()
    for coords, target in recs:
        acc = {}
        for co in coords:
            assert co not in seen, ("overlap", co)
            seen.add(co)
            for X in column(co): acc[X] = acc.get(X, 0) ^ 1
        assert {X for X, v in acc.items() if v} == {target}, "bad recovery"
    return [len(co) for co, _ in recs]

if __name__ == "__main__":
    p, s = int(sys.argv[1]), int(sys.argv[2])
    for a, b, c in itertools.permutations(range(5), 3):
        if b > c: continue
        print((a, b, c), check(p, s, a, b, c))
