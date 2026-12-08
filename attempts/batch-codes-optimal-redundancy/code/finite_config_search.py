"""Finite line-configuration search for the 3+3 request in the planar line array C(p,c).
Recoveries: {x_P}, {x_Q} singletons + 2 P-recoveries + 2 Q-recoveries, each a set of stored
line parities (no global parity), data = points of odd coverage (target excluded).
Only lines from a depth-limited pool are allowed.  Usage: config_search.py p c s depth"""
import sys, itertools
import pycryptosat

def setup(p, c):
    dirs = [(0, 1), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5)][:c]
    def ell(k, X):
        a, b = dirs[k]; return (b * X[0] - a * X[1]) % p
    def meet(L, M):
        (k1, v1), (k2, v2) = L, M
        a1, b1 = dirs[k1]; a2, b2 = dirs[k2]
        # b1 x - a1 y = v1 ; b2 x - a2 y = v2
        det = (-b1 * a2 + a1 * b2) % p
        inv = pow(det, p - 2, p)
        x = ((-a2) * v1 + a1 * v2) * inv % p
        y = ((-b2) * v1 + b1 * v2) * inv % p
        return (x, y)
    return dirs, ell, meet

def pool(p, c, P, Q, depth):
    dirs, ell, meet = setup(p, c)
    pts = {P, Q}; lines = set()
    for d in range(depth):
        lines |= {(k, ell(k, X)) for X in pts for k in range(c)}
        if d == depth - 1: break
        L = sorted(lines)
        pts = {meet(A, B) for A, B in itertools.combinations(L, 2) if A[0] != B[0]}
    return sorted(lines), ell, meet

def solve(p, c, s, depth, gi=None, T=(), tl=600):
    P, Q = (0, 0), (1, s % p)
    lines, ell, meet = pool(p, c, P, Q, depth)
    targets = [P, P, Q, Q]
    R = len(targets)
    lid = {L: i for i, L in enumerate(lines)}
    nv = [0]
    def new():
        nv[0] += 1; return nv[0]
    u = [[new() for _ in lines] for _ in range(R)]
    S = pycryptosat.Solver(time_limit=tl)
    for j in range(len(lines)):
        others = [a for a in range(R) if not (a == gi and lines[j][0] in T)]
        for a, b in itertools.combinations(others, 2):
            S.add_clause([-u[a][j], -u[b][j]])
        if gi is not None and lines[j][0] in T:
            # u[gi][j] = virtual (NOT consumed); other recs may use j only if virtual
            for a in others: S.add_clause([-u[a][j], u[gi][j]])
    # incidence: points on >= 2 pool lines
    inc = {}
    for A, B in itertools.combinations(lines, 2):
        if A[0] != B[0]:
            X = meet(A, B)
            inc.setdefault(X, set()).update([lid[A], lid[B]])
    for X in (P, Q):
        inc.setdefault(X, set()).update(lid[(k, ell(k, X))] for k in range(c) if (k, ell(k, X)) in lid)
    for X, Ls in inc.items():
        hs = []
        for i in range(R):
            h = new(); hs.append(h)
            rhs = (X == targets[i]) ^ (i == gi and len(T) % 2 == 0)  # XOR(u..) + [X==t] = h  <=> XOR(u.., h) = [X==t]
            S.add_xor_clause([u[i][j] for j in Ls] + [h], rhs)
        if X in (P, Q):
            for h in hs: S.add_clause([-h])
        else:
            for a, b in itertools.combinations(hs, 2): S.add_clause([-a, -b])
    # nontrivial: P-recs must have odd coverage at P (forced by h=0 at P and target), same Q.
    sat, sol = S.solve()
    if not sat:
        return sat, None, len(lines), len(inc)
    used = [[lines[j] for j in range(len(lines)) if sol[u[i][j]]] for i in range(R)]
    return sat, used, len(lines), len(inc)

if __name__ == "__main__":
    p, c, s, depth = map(int, sys.argv[1:5])
    gi = int(sys.argv[5]) if len(sys.argv) > 5 else None
    T = tuple(int(t) for t in sys.argv[6].split(',')) if len(sys.argv) > 6 else ()
    sat, used, nl, npts = solve(p, c, s, depth, gi, T)
    print("p", p, "c", c, "s", s, "depth", depth, "lines", nl, "multipoints", npts, "->", sat)
    if used:
        for i, U in enumerate(used): print(i, len(U), U)
