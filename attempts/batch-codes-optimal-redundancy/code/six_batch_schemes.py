"""Explicit recovery schemes for every 6-request type of C(p,5) EXCEPT 3+3, exactly as in the proof of
Claims 1-5 of 2026-12-12-claude-opus-5-5-six-batch-reduction.md, plus an independent verifier.

Code C(p,5): data x_X, X in F_p^2; one XOR parity per line in the classes (0,1),(1,0),(1,1),(1,2),(1,3);
global parity g.  A recovery is (lines, uses_g, data_points, target); it is valid iff the XOR of its
columns is e_target; a request is served iff the recoveries are valid and pairwise coordinate-disjoint.

Usage: python six_batch_schemes.py p [types...]
  exhaustively checks all requests of the given multiplicity types with P=(0,0) and Q normalised by a
  dilation (translations and dilations fix every class, so this is all requests up to symmetry)."""
import sys, itertools

W = [(0, 1), (1, 0), (1, 1), (1, 2), (1, 3)]


class Geo:
    def __init__(self, p):
        self.p = p
        self.allpts = [(x, y) for x in range(p) for y in range(p)]

    def lab(self, k, X):  # label of the class-k line through X
        a, b = W[k]
        return (b * X[0] - a * X[1]) % self.p

    def L(self, k, X):
        return (k, self.lab(k, X))

    def pts(self, line):
        k, v = line
        a, b = W[k]
        p = self.p
        # a point on the line: solve b*x - a*y = v
        X0 = ((v * pow(b, p - 2, p)) % p, 0) if b % p else (0, (-v * pow(a, p - 2, p)) % p)
        return [((X0[0] + t * a) % p, (X0[1] + t * b) % p) for t in range(p)]

    def cls(self, X, Y):
        d = ((Y[0] - X[0]) % self.p, (Y[1] - X[1]) % self.p)
        for k, (a, b) in enumerate(W):
            if (a * d[1] - b * d[0]) % self.p == 0:
                return k
        return None

    def meet(self, L1, L2):
        S = set(self.pts(L2))
        r = [X for X in self.pts(L1) if X in S]
        assert len(r) == 1
        return r[0]

    def rec(self, lines, target, g=False):
        acc = {}
        if g:
            for X in self.allpts:
                acc[X] = 1
        for Ln in lines:
            for X in self.pts(Ln):
                acc[X] = acc.get(X, 0) ^ 1
        acc[target] = acc.get(target, 0) ^ 1
        return (tuple(lines), g, frozenset(X for X, v in acc.items() if v), target)


def verify(G, recs, request):
    """Independent check: disjoint coordinates, column XOR = e_target, targets = request multiset."""
    used_lines, used_pts, g_used = set(), set(), False
    for lines, g, data, target in recs:
        acc = {}
        if g:
            if g_used:
                return False
            g_used = True
            for X in G.allpts:
                acc[X] = 1
        for Ln in lines:
            if Ln in used_lines:
                return False
            used_lines.add(Ln)
            for X in G.pts(Ln):
                acc[X] = acc.get(X, 0) ^ 1
        for X in data:
            if X in used_pts:
                return False
            used_pts.add(X)
            acc[X] = acc.get(X, 0) ^ 1
        if {X for X, v in acc.items() if v} != {target}:
            return False
    return sorted(t for *_, t in recs) == sorted(request)


def single(X):
    return ((), False, frozenset([X]), X)


def lines_through(G, X, avoid, m):
    """m classes k whose line through X contains no point of avoid."""
    ks = [k for k in range(5) if all(G.cls(X, Y) != k for Y in avoid)]
    return ks[:m] if len(ks) >= m else None


def triangle(G, P, Q, a, b, c):
    A1, A2, Sa = G.L(b, P), G.L(c, P), G.L(a, Q)
    Vb, Vc = G.meet(Sa, A1), G.meet(Sa, A2)
    Sc, Sb = G.L(c, Vb), G.L(b, Vc)
    return [G.rec([A1], P), G.rec([A2], P), G.rec([Sa, Sb, Sc], Q)], [A1, A2, Sa, Sb, Sc]


def scheme(G, mult):
    """mult: list of (point, multiplicity).  Returns a list of recoveries following the proof."""
    mult = sorted(mult, key=lambda t: -t[1])
    ms = [m for _, m in mult]
    pts = [X for X, _ in mult]
    req = [X for X, m in mult for _ in range(m)]
    others = lambda X: [Y for Y in pts if Y != X]
    if ms[0] == 1:  # 1^6
        return [single(X) for X in pts]
    if ms.count(1) == len(ms) - 1:  # m+1+...+1 with m>=2: x_P and m-1 clean lines through P
        P = pts[0]
        ks = lines_through(G, P, others(P), ms[0] - 1)
        return [single(X) for X in pts] + [G.rec([G.L(k, P)], P) for k in ks]
    if ms == [2, 2, 2]:
        P, Q, R = pts
        k = [k for k in range(5) if k not in (G.cls(P, Q), G.cls(P, R), G.cls(Q, R))][0]
        return [single(X) for X in pts] + [G.rec([G.L(k, X)], X) for X in pts]
    if ms == [2, 2, 1, 1]:
        P, Q, R, S = pts
        blocked = {G.cls(P, Q), G.cls(P, R), G.cls(P, S), G.cls(Q, R), G.cls(Q, S)}
        free = [k for k in range(5) if k not in blocked]
        if free:
            k = free[0]
            return [single(X) for X in pts] + [G.rec([G.L(k, P)], P), G.rec([G.L(k, Q)], Q)]
        j0 = G.cls(P, Q)
        return [single(P), single(R), single(S), G.rec([G.L(j0, P)], P),
                G.rec([G.L(G.cls(P, R), Q)], Q), G.rec([G.L(G.cls(P, S), Q)], Q)]
    if ms == [4, 2]:
        P, Q = pts
        j0 = G.cls(P, Q)
        if j0 is not None:
            return [G.rec([G.L(k, P)], P) for k in range(5) if k != j0] + [single(Q), G.rec([G.L(j0, Q)], Q)]
        a, b, c, d = 0, 1, 2, 3
        fin, used = triangle(G, P, Q, a, b, c)
        B2 = [G.L(k, X) for k in (a, b, c, d) for X in [(0, t) for t in range(G.p)] + [(t, 0) for t in range(G.p)]]
        B2 = sorted({Ln for Ln in B2} - set(used))
        assert len(B2) == 4 * G.p - 5
        return [single(P), single(Q)] + fin + [G.rec(B2, P, g=True)]
    if ms == [3, 2, 1]:
        P, Q, R = pts
        j0 = G.cls(P, Q)
        if j0 is not None and G.cls(P, R) != j0:
            ks = [k for k in range(5) if k not in (j0, G.cls(P, R))][:3]
            return [G.rec([G.L(k, P)], P) for k in ks] + [single(Q), G.rec([G.L(j0, Q)], Q), single(R)]
        # triangle lemma; the proof shows some (a,b,c) works: search them in the order of the proof
        for a, b, c in itertools.permutations(range(5), 3):
            if b > c or j0 in (a, b, c):
                continue
            fin, _ = triangle(G, P, Q, a, b, c)
            recs = [single(P), single(Q), single(R)] + fin
            if verify(G, recs, req):
                return recs
        return None
    raise ValueError("type not handled: %s" % ms)


TYPES = {"6": [6], "5+1": [5, 1], "4+2": [4, 2], "4+1+1": [4, 1, 1], "3+2+1": [3, 2, 1],
         "3+1+1+1": [3, 1, 1, 1], "2+2+2": [2, 2, 2], "2+2+1+1": [2, 2, 1, 1]}


def requests(G, ms):
    """All placements: P=(0,0) and the second point normalised to (0,1) or (1,s) by dilation."""
    p = G.p
    P = (0, 0)
    if len(ms) == 1:
        yield [(P, ms[0])]
        return
    Qs = [(0, 1)] + [(1, s) for s in range(p)]
    rest = [X for X in G.allpts if X != P]
    for Q in Qs:
        for tail in itertools.permutations([X for X in rest if X != Q], len(ms) - 2):
            pts = [P, Q] + list(tail)
            # canonical: equal multiplicities need not be ordered (permutations double-count harmlessly)
            yield list(zip(pts, ms))


TYPES.update({"2+1+1+1+1": [2, 1, 1, 1, 1], "1+1+1+1+1+1": [1] * 6})


def sampled(p, name, trials, seed=1):
    """Random placements (with P=(0,0)); additionally all fully blocked 2+2+1+1 placements."""
    import random
    G = Geo(p)
    rng = random.Random(seed)
    ms = TYPES[name]
    bad = 0
    insts = []
    for _ in range(trials):
        pts = [(0, 0)]
        while len(pts) < len(ms):
            X = (rng.randrange(p), rng.randrange(p))
            if X not in pts:
                pts.append(X)
        insts.append(list(zip(pts, ms)))
    if name == "2+2+1+1":
        from blocked2211 import blocked
        insts += [list(zip([P, Q, R, S], ms)) for _, P, Q, R, S in blocked(p)]
    for mult in insts:
        req = [X for X, m in mult for _ in range(m)]
        recs = scheme(G, mult)
        if recs is None or not verify(G, recs, req):
            bad += 1
    print("p=%d type %s: %d sampled/structured requests checked, %d failures" % (p, name, len(insts), bad), flush=True)


if __name__ == "__main__":
    if sys.argv[1] == "sample":  # python six_batch_schemes.py sample p trials types...
        for name in sys.argv[4:]:
            sampled(int(sys.argv[2]), name, int(sys.argv[3]))
        sys.exit(0)
    p = int(sys.argv[1])
    G = Geo(p)
    names = sys.argv[2:] or list(TYPES)
    for name in names:
        ms = TYPES[name]
        cnt = bad = 0
        for mult in requests(G, ms):
            req = [X for X, m in mult for _ in range(m)]
            recs = scheme(G, mult)
            cnt += 1
            if recs is None or not verify(G, recs, req):
                bad += 1
                if bad <= 3:
                    print("  FAIL", mult)
        print("p=%d type %s: %d requests checked, %d failures" % (p, name, cnt, bad), flush=True)
