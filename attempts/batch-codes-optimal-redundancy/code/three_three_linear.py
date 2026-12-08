"""3+3 request in C(p,5): A1=L_b(P), A2=L_c(P), B1=triangle(a,b,c) through Q, B2 = g + complement.
Solve the F2-linear system for the extra pattern E.  Usage: linear_E.py p s  (Q=(1,s); s=None means Q=(0,1))"""
import sys, itertools
DIRS = [(0, 1), (1, 0), (1, 1), (1, 2), (1, 3)]

def geom(p, c=5):
    dirs = DIRS[:c]
    ell = lambda k, X: (dirs[k][1] * X[0] - dirs[k][0] * X[1]) % p
    def meet(L, M):
        (k1, v1), (k2, v2) = L, M
        a1, b1 = dirs[k1]; a2, b2 = dirs[k2]
        inv = pow((a1 * b2 - a2 * b1) % p, p - 2, p)
        return (((-a2) * v1 + a1 * v2) * inv % p, ((-b2) * v1 + b1 * v2) * inv % p)
    def pts(L):
        k, v = L; a, b = dirs[k]
        # parametrize the line from any point on it
        for x in range(p):
            for y in range(p):
                if ell(k, (x, y)) == v:
                    return [((x + t * a) % p, (y + t * b) % p) for t in range(p)]
    return dirs, ell, meet, pts

def triangle_config(p, s, a, b, c):
    dirs, ell, meet, pts = geom(p)
    P, Q = (0, 0), ((1, s % p) if s is not None else (0, 1))
    LbP, LcP, LaQ = (b, ell(b, P)), (c, ell(c, P)), (a, ell(a, Q))
    Vb = meet(LaQ, LbP); Vc = meet(LaQ, LcP)
    side_c = (c, ell(c, Vb)); side_b = (b, ell(b, Vc))
    A1, A2, B1 = [LbP], [LcP], [LaQ, side_b, side_c]
    return P, Q, A1, A2, B1

def data(p, rec, target, pts):
    cov = {}
    for L in rec:
        for X in pts(L): cov[X] = cov.get(X, 0) ^ 1
    return {X for X, v in cov.items() if v and X != target}, cov

def solve_E(p, s, a, b, c, C=5):
    dirs, ell, meet, pts = geom(p)
    P, Q, A1, A2, B1 = triangle_config(p, s, a, b, c)
    used = set(A1 + A2 + B1)
    if len(used) < 5: return None
    DA1, _ = data(p, A1, P, pts); DA2, _ = data(p, A2, P, pts); DB1, covB = data(p, B1, Q, pts)
    if DA1 & DA2 or DA1 & DB1 or DA2 & DB1 or P in DB1 or Q in DA1 | DA2 or covB.get(Q, 0) != 1:
        return "base-config-invalid"
    var = {}
    for k in range(C):
        for v in range(p):
            if (k, v) not in used: var[(k, v)] = len(var)
    rows = []
    def row(X, rhs):
        r = 0
        for k in range(C):
            L = (k, ell(k, X))
            if L in var: r ^= 1 << var[L]
        rows.append(r | (rhs << len(var)))
    for X in DA1 | DA2 | DB1: row(X, 0)
    row(P, 1); row(Q, 1)
    # Gaussian elimination
    nv = len(var); piv = {}
    for r in rows:
        for col, pr in piv.items():
            if r >> col & 1: r ^= pr
        low = r & ((1 << nv) - 1)
        if low == 0:
            if r >> nv & 1: return False
            continue
        col = low.bit_length() - 1
        for c2 in list(piv):
            if piv[c2] >> col & 1: piv[c2] ^= r
        piv[col] = r
    sol = {L for L, i in var.items() if i in piv and piv[i] >> nv & 1}
    return sol

if __name__ == "__main__":
    p, s = int(sys.argv[1]), int(sys.argv[2])
    for a, b, c in itertools.permutations(range(5), 3):
        if b > c: continue
        r = solve_E(p, s, a, b, c)
        print((a, b, c), r if r in (None, False, "base-config-invalid") else ("E size", len(r)))

def any_choice(p, s, C=5):
    for a, b, c in itertools.permutations(range(C), 3):
        if b > c: continue
        r = solve_E(p, s, a, b, c, C)
        if isinstance(r, set): return (a, b, c)
    return None
