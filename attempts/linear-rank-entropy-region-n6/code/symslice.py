"""Exact description of G-symmetric slices of the closed 6-variable linear rank cone.

For a Young subgroup G = S_{b1} x ... x S_{bk} of S_6, the G-fixed slice of cl(L_6) equals the
G-average (projection) of cl(L_6); coordinates are the count tuples (|S cap B_j|)_j.
If cl(L_6) were polyhedral, every such slice would be polyhedral.

Loop (cutting plane / witness search):
  P := Shannon cone restricted to the slice.
  repeat: V := extreme rays of P (cddlib, float, then rationalised and checked exactly).
     for each ray r: (a) look for a representable h with avg(h) proportional to r
                         (rank vectors of point configurations over GF(2), GF(3), GF(5), GF(7));
                     (b) otherwise search a common-information cut: for disjoint A,B subsets,
                         LP-separate lift(r) from {h : exists Z = A^B common info, 7-var Shannon}.
                         Each such cut is a valid linear rank inequality (Z = V_A cap V_B).
  until every ray has a witness (=> slice = P, proved) or some ray has neither.
"""
import itertools, sys, random
from fractions import Fraction
import numpy as np
import cdd
from scipy.optimize import linprog

N = 6
FULL = (1 << N) - 1
MASKS = list(range(1, 1 << N))


def popc(x):
    return bin(x).count("1")


# ---------- groups / orbit coordinates ----------
def make_blocks(sizes):
    blocks, s = [], 0
    for b in sizes:
        blocks.append(sum(1 << i for i in range(s, s + b)))
        s += b
    return blocks


class Slice:
    def __init__(self, sizes):
        self.sizes = sizes
        self.blocks = make_blocks(sizes)
        self.keys = sorted({self.key(m) for m in MASKS})
        self.idx = {k: i for i, k in enumerate(self.keys)}
        self.d = len(self.keys)
        self.cnt = np.zeros(self.d)
        for m in MASKS:
            self.cnt[self.idx[self.key(m)]] += 1

    def key(self, m):
        return tuple(popc(m & b) for b in self.blocks)

    def restrict_ineq(self, c):  # c: dict mask->coef on full space -> slice coefficients
        v = [Fraction(0)] * self.d
        for m, a in c.items():
            if m:
                v[self.idx[self.key(m)]] += Fraction(a)
        return v

    def avg(self, h):  # h: dict/array over masks (index m) -> averaged slice vector
        v = np.zeros(self.d)
        for m in MASKS:
            v[self.idx[self.key(m)]] += h[m]
        return v / self.cnt

    def lift(self, f):
        h = np.zeros(1 << N)
        for m in MASKS:
            h[m] = f[self.idx[self.key(m)]]
        return h


def shannon_ineqs(n):
    full = (1 << n) - 1
    out = []
    for i in range(n):
        out.append({full: 1, full & ~(1 << i): -1})
    for i, j in itertools.combinations(range(n), 2):
        rest = [k for k in range(n) if k not in (i, j)]
        for r in range(len(rest) + 1):
            for K in itertools.combinations(rest, r):
                k = sum(1 << x for x in K)
                c = {}
                for m, a in ((k | 1 << i, 1), (k | 1 << j, 1), (k | 1 << i | 1 << j, -1), (k, -1)):
                    c[m] = c.get(m, 0) + a
                out.append(c)
    return out


def normalise(v):
    v = [Fraction(x) for x in v]
    g = max(abs(x) for x in v)
    if g == 0:
        return None
    # scale to make primitive integer vector
    from math import gcd
    den = 1
    for x in v:
        den = den * x.denominator // gcd(den, x.denominator)
    w = [int(x * den) for x in v]
    gg = 0
    for x in w:
        gg = gcd(gg, abs(x))
    return tuple(x // gg for x in w)


# ---------- extreme rays ----------
def extreme_rays(ineqs, d):
    rows = [[0.0] + [float(x) for x in c] for c in ineqs]
    mat = cdd.matrix_from_array(rows, rep_type=cdd.RepType.INEQUALITY)
    poly = cdd.polyhedron_from_matrix(mat)
    gen = cdd.copy_generators(poly)
    rays = []
    for row in gen.array:
        if abs(row[0]) < 1e-9 and any(abs(x) > 1e-9 for x in row[1:]):
            rays.append(rationalise(row[1:], ineqs, d))
    return rays


def rationalise(x, ineqs, d):
    """Find exact rational ray: tight set of ineqs, solve nullspace exactly."""
    x = np.array(x)
    x = x / np.max(np.abs(x))
    tight = [c for c in ineqs if abs(sum(float(a) * b for a, b in zip(c, x))) < 1e-7]
    # exact nullspace of tight rows
    import sympy
    M = sympy.Matrix([[sympy.Rational(a) for a in c] for c in tight])
    ns = M.nullspace()
    assert len(ns) == 1, f"tight nullity {len(ns)}"
    v = [Fraction(int(sympy.fraction(t)[0]), int(sympy.fraction(t)[1])) for t in ns[0]]
    if sum(float(a) * b for a, b in zip(v, x)) < 0:
        v = [-a for a in v]
    # exact feasibility
    for c in ineqs:
        assert sum(Fraction(a) * b for a, b in zip(c, v)) >= 0
    return normalise(v)


# ---------- representable witnesses ----------
def rank_mod_p(vecs, p):
    rows = [list(v) for v in vecs]
    r = 0
    if not rows:
        return 0
    ncol = len(rows[0])
    for c in range(ncol):
        piv = None
        for i in range(r, len(rows)):
            if rows[i][c] % p:
                piv = i
                break
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        inv = pow(rows[r][c], p - 2, p)
        rows[r] = [x * inv % p for x in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c] % p:
                f = rows[i][c]
                rows[i] = [(a - f * b) % p for a, b in zip(rows[i], rows[r])]
        r += 1
    return r


class Config:
    """A configuration of points in GF(p)^dim; rank of subsets cached."""

    def __init__(self, pts, p):
        self.pts, self.p, self.cache = pts, p, {}

    def rank(self, mask):
        if mask not in self.cache:
            self.cache[mask] = rank_mod_p([self.pts[i] for i in range(len(self.pts)) if mask >> i & 1], self.p)
        return self.cache[mask]

    def hvec(self, assign):  # assign: list of 6 point-masks
        h = np.zeros(1 << N)
        for m in MASKS:
            u = 0
            for i in range(N):
                if m >> i & 1:
                    u |= assign[i]
            h[m] = self.rank(u)
        return h


def proj_points(p, dim):
    pts = []
    for v in itertools.product(range(p), repeat=dim):
        if any(v):
            first = next(x for x in v if x)
            if first == 1:
                pts.append(v)
    return pts


# ---------- common-information separation ----------
SH7 = None


def ci_cut(hfull, A, B):
    """Find c on 6-var coords valid for {h: exists Z common info of A,B} with c.h < 0 (or None)."""
    global SH7
    n = 7
    if SH7 is None:
        SH7 = shannon_ineqs(7)
    Z = 1 << 6
    full7 = 127
    E = np.zeros((len(SH7), 128))
    for r, c in enumerate(SH7):
        for m, a in c.items():
            E[r, m] += a
    rowsF = []
    for terms in ([(Z | A, 1), (A, -1)], [(Z | B, 1), (B, -1)], [(Z, 1), (A, -1), (B, -1), (A | B, 1)]):
        v = np.zeros(128)
        for m, a in terms:
            v[m] += a
        rowsF.append(v)
    F = np.array(rowsF)
    aux = [m for m in range(1, 128) if m & Z]
    base = [m for m in range(1, 64)]
    ny, nw = E.shape[0], F.shape[0]
    # c = E^T y + F^T w ; c[aux]=0 ; minimise c[base].h ; sum y = 1
    Aeq = np.zeros((len(aux) + 1, ny + nw))
    Aeq[:len(aux), :ny] = E[:, aux].T
    Aeq[:len(aux), ny:] = F[:, aux].T
    Aeq[-1, :ny] = 1
    beq = np.zeros(len(aux) + 1)
    beq[-1] = 1
    hb = hfull[base]
    obj = np.concatenate([E[:, base] @ hb, F[:, base] @ hb])
    res = linprog(obj, A_eq=Aeq, b_eq=beq, bounds=[(0, None)] * ny + [(None, None)] * nw, method="highs")
    if res.status != 0 or res.fun > -1e-9:
        return None
    y, w = res.x[:ny], res.x[ny:]
    c = E.T @ y + F.T @ w
    return {m: c[m] for m in base if abs(c[m]) > 1e-10}


# ---------- generic-point (truncated coverage) witnesses ----------
def coverage_pool(sl, samples, seed=0, mmax=10):
    """h(S) = min(d, |U_{i in S} T_i|): rank vector of spans of subsets of m generic points in F^d
    (realisable over any field of size >= m+1 > needed; we certify realisations over GF(101) later).
    Variables in a block are drawn with shared structure (copies / common core) to reach symmetric rays."""
    import random
    rng = random.Random(seed)
    pool = {}
    for _ in range(samples):
        m = rng.randint(2, mmax)
        d = rng.randint(1, m)
        T = [0] * N
        for bm in sl.blocks:
            members = [i for i in range(N) if bm >> i & 1]
            mode = rng.random()
            core = sum(1 << j for j in rng.sample(range(m), rng.randint(0, min(3, m))))
            k = rng.randint(0, 3)
            for i in members:
                if mode < 0.25:
                    t = core
                elif mode < 0.6:
                    t = core | sum(1 << j for j in rng.sample(range(m), min(k, m)))
                else:
                    t = sum(1 << j for j in rng.sample(range(m), rng.randint(0, min(4, m))))
                T[i] = t
        h = np.zeros(1 << N)
        for msk in MASKS:
            u = 0
            for i in range(N):
                if msk >> i & 1:
                    u |= T[i]
            h[msk] = min(d, bin(u).count("1"))
        v = normalise([Fraction(int(round(x))) for x in sl.avg(h) * sl.cnt.prod()]) if False else None
        f = sl.avg(h)
        # exact: avg = sum / cnt ; scale by lcm of counts
        L = int(np.lcm.reduce(sl.cnt.astype(int)))
        v = normalise([Fraction(int(round(x * L))) for x in f])
        if v is not None and v not in pool:
            pool[v] = ("generic", m, d, list(T))
    return pool


def coverage_witness(sl, r, kmax=6):
    """Find G-invariant Venn multiplicities n_U (U nonempty subset of [6]) and d with
    min(d, sum_{U meets S} n_U) = k * lift(r)(S) for all S.  Returns (k, d, {orbitkey: n}) or None.
    Such h is the rank vector of spans of points on the moment curve over Q (any d independent)."""
    from scipy.optimize import milp, LinearConstraint, Bounds
    d_orb = sl.d
    for k in range(1, kmax + 1):
        h = sl.lift(np.array(r, float)) * k
        d = h[FULL]
        A, lo, hi = [], [], []
        for S in MASKS:
            row = np.zeros(d_orb)
            for U in MASKS:
                if U & S:
                    row[sl.idx[sl.key(U)]] += 1
            A.append(row)
            if h[S] < d - 1e-9:
                lo.append(h[S]); hi.append(h[S])
            else:
                lo.append(d); hi.append(np.inf)
        res = milp(c=np.ones(d_orb), constraints=LinearConstraint(np.array(A), lo, hi),
                   integrality=np.ones(d_orb), bounds=Bounds(0, 50))
        if res.status == 0:
            n = np.round(res.x).astype(int)
            return k, int(d), {sl.keys[i]: int(n[i]) for i in range(d_orb) if n[i]}
    return None


def flat_pool(sl, samples, seed=0, cfgs=((3, 5), (3, 7), (4, 3), (4, 5), (4, 7), (5, 3))):
    """Points drawn from a few random lines/planes of PG(d-1,p) (prime p only; (3,4) skipped)."""
    import random
    rng = random.Random(seed)
    confs = [Config(proj_points(p, d), p) for d, p in cfgs if p in (2, 3, 5, 7, 11, 13)]
    L = int(np.lcm.reduce(sl.cnt.astype(int)))
    pool = {}
    for t in range(samples):
        c = confs[t % len(confs)]
        P = len(c.pts)
        flats = []
        for _ in range(rng.randint(1, 3)):
            gens = rng.sample(range(P), rng.choice([2, 2, 3]))
            gm = sum(1 << j for j in gens)
            rk = c.rank(gm)
            pts = [j for j in range(P) if c.rank(gm | 1 << j) == rk]
            flats.append(pts)
        cand = sorted(set(sum(flats, [])) | set(rng.sample(range(P), 2)))
        assign, bsz, bsrc = [], {}, {}
        for i in range(N):
            b = next(j for j, bm in enumerate(sl.blocks) if bm >> i & 1)
            bsz.setdefault(b, rng.randint(0, 3))
            bsrc.setdefault(b, rng.choice(flats + [cand]))
            k = bsz[b] if rng.random() < 0.85 else rng.randint(0, 3)
            src = bsrc[b] if rng.random() < 0.85 else rng.choice(flats + [cand])
            assign.append(sum(1 << j for j in rng.sample(src, min(k, len(src)))))
        h = c.hvec(assign)
        v = normalise([Fraction(int(round(x * L))) for x in sl.avg(h)])
        if v is not None and v not in pool:
            pool[v] = (c.p, len(c.pts[0]), assign)
    return pool


_SH = {}


def multi_ci_cut(hfull, pairs):
    """pairs: list of (A,B) masks over 6+k variables; aux var 6+j is CI of pairs[j] (A,B may use
    earlier aux vars).  Returns float cut on the 63 base coords, valid on the projection, or None."""
    n = 6 + len(pairs)
    if n not in _SH:
        Sh = shannon_ineqs(n)
        E = np.zeros((len(Sh), 1 << n))
        for r, c in enumerate(Sh):
            for m, a in c.items():
                E[r, m] += a
        _SH[n] = E
    E = _SH[n]
    rowsF = []
    for j, (A, B) in enumerate(pairs):
        Z = 1 << (6 + j)
        for terms in ([(Z | A, 1), (A, -1)], [(Z | B, 1), (B, -1)], [(Z, 1), (A, -1), (B, -1), (A | B, 1)]):
            v = np.zeros(1 << n)
            for m, a in terms:
                v[m] += a
            rowsF.append(v)
    F = np.array(rowsF)
    aux = [m for m in range(1, 1 << n) if m >> 6]
    base = list(range(1, 64))
    ny, nw = E.shape[0], F.shape[0]
    Aeq = np.zeros((len(aux) + 1, ny + nw))
    Aeq[:len(aux), :ny] = E[:, aux].T
    Aeq[:len(aux), ny:] = F[:, aux].T
    Aeq[-1, :ny] = 1
    beq = np.zeros(len(aux) + 1); beq[-1] = 1
    hb = hfull[base]
    obj = np.concatenate([E[:, base] @ hb, F[:, base] @ hb])
    res = linprog(obj, A_eq=Aeq, b_eq=beq, bounds=[(0, None)] * ny + [(None, None)] * nw, method="highs")
    if res.status != 0 or res.fun > -1e-9:
        return None
    c = E.T @ res.x[:ny] + F.T @ res.x[ny:]
    return {m: c[m] for m in base if abs(c[m]) > 1e-10}


def asym_coverage_witness(sl, r, kmax=8, nmax=6, time_limit=20):
    """MILP: Venn multiplicities n_U >= 0 (U nonempty), d, h(S) = min(d, cov(S)) (big-M with
    binaries), and sum_{S in orbit o} h(S) = k * r_o * |o|.  Returns (k, d, n) or None."""
    from scipy.optimize import milp, LinearConstraint, Bounds
    M = 6 * nmax * 63
    nU, nS = 63, 63
    # variable layout: n_U (63) | h_S (63) | z_S (63) | d (1)
    nv = nU + 2 * nS + 1
    iN = lambda U: U - 1
    iH = lambda S: nU + S - 1
    iZ = lambda S: nU + nS + S - 1
    iD = nv - 1
    for k in range(1, kmax + 1):
        rows, lo, hi = [], [], []
        def add(coef, l, u):
            v = np.zeros(nv)
            for j, a in coef:
                v[j] += a
            rows.append(v); lo.append(l); hi.append(u)
        for S in MASKS:
            cov = [(iN(U), 1) for U in MASKS if U & S]
            add([(iH(S), 1)] + [(j, -a) for j, a in cov], -np.inf, 0)          # h <= cov
            add([(iH(S), 1), (iD, -1)], -np.inf, 0)                               # h <= d
            add([(iH(S), 1)] + [(j, -a) for j, a in cov] + [(iZ(S), M)], 0, np.inf)   # h >= cov - M z
            add([(iH(S), 1), (iD, -1), (iZ(S), -M)], -M, np.inf)                  # h >= d - M(1-z)
        for o, key in enumerate(sl.keys):
            Ss = [S for S in MASKS if sl.key(S) == key]
            tgt = k * r[o] * len(Ss)
            add([(iH(S), 1) for S in Ss], tgt, tgt)
        lb = np.zeros(nv); ub = np.full(nv, np.inf)
        ub[:nU] = nmax; ub[nU + nS:nU + 2 * nS] = 1; ub[iD] = 6 * nmax
        res = milp(c=np.zeros(nv), constraints=LinearConstraint(np.array(rows), lo, hi),
                   integrality=np.ones(nv), bounds=Bounds(lb, ub), options={"time_limit": time_limit})
        if res.status == 0 and res.x is not None:
            x = np.round(res.x).astype(int)
            return k, int(x[iD]), {U: int(x[iN(U)]) for U in MASKS if x[iN(U)]}
    return None


def rank_np(M, p=101):
    M = M.copy() % p
    r = 0
    rows, cols = M.shape
    for c in range(cols):
        piv = np.nonzero(M[r:, c])[0]
        if len(piv) == 0:
            continue
        i = r + piv[0]
        M[[r, i]] = M[[i, r]]
        M[r] = M[r] * pow(int(M[r, c]), p - 2, p) % p
        f = M[:, c].copy(); f[r] = 0
        M = (M - np.outer(f, M[r])) % p
        r += 1
        if r == rows:
            break
    return r


def recipe_pool(sl, samples, seed=0, p=101):
    import random
    rng = random.Random(seed)
    nrng = np.random.default_rng(seed)
    L = int(np.lcm.reduce(sl.cnt.astype(int)))
    pool = {}
    for _ in range(samples):
        d = rng.randint(2, 6)
        glob = [nrng.integers(0, p, d) for _ in range(rng.randint(0, 3))]
        Vs = [None] * N
        for bm in sl.blocks:
            members = [i for i in range(N) if bm >> i & 1]
            shared = [g for g in glob if rng.random() < 0.5] + [nrng.integers(0, p, d) for _ in range(rng.randint(0, 2))]
            base = glob + shared + [nrng.integers(0, p, d) for _ in range(rng.randint(0, 2))]
            R = [v for v in base if rng.random() < 0.6] or base[:1]
            nown = rng.randint(0, 2)
            kinds = [rng.random() < 0.5 for _ in range(nown)]
            for i in members:
                own = []
                for onspan in kinds:
                    if onspan and R:
                        coef = nrng.integers(1, p, len(R))
                        own.append(sum(c * v for c, v in zip(coef, R)) % p)
                    else:
                        own.append(nrng.integers(0, p, d))
                Vs[i] = shared + own
        h = np.zeros(1 << N)
        for msk in MASKS:
            vecs = [v for i in range(N) if msk >> i & 1 for v in Vs[i]]
            h[msk] = rank_np(np.array(vecs, dtype=np.int64), p) if vecs else 0
        v = normalise([Fraction(int(round(x * L))) for x in sl.avg(h)])
        if v is not None and v not in pool:
            pool[v] = ("recipe", d, [[list(map(int, x)) for x in Vs[i]] for i in range(N)])
    return pool


def recipe2_pool(sl, samples, seed=0, p=101):
    import random
    rng = random.Random(seed)
    nrng = np.random.default_rng(seed)
    L = int(np.lcm.reduce(sl.cnt.astype(int)))
    pool = {}
    fresh = lambda d: nrng.integers(0, p, d)
    for _ in range(samples):
        d = rng.randint(2, 6)
        made = [fresh(d) for _ in range(rng.randint(0, 2))]
        Vs = [None] * N
        order = list(range(len(sl.blocks)))
        rng.shuffle(order)
        for bi in order:
            bm = sl.blocks[bi]
            members = [i for i in range(N) if bm >> i & 1]
            avail = list(made)
            R = [v for v in avail if rng.random() < 0.5] + [fresh(d) for _ in range(rng.randint(0, 2))]
            def pt(kind):
                if kind and R:
                    return sum(c * v for c, v in zip(nrng.integers(1, p, len(R)), R)) % p
                return fresh(d)
            shared = [pt(rng.random() < 0.5) for _ in range(rng.randint(0, 2))]
            kinds = [rng.random() < 0.5 for _ in range(rng.randint(0, 3))]
            for i in members:
                Vs[i] = shared + [pt(k) for k in kinds]
                made += Vs[i]
        h = np.zeros(1 << N)
        for msk in MASKS:
            vecs = [v for i in range(N) if msk >> i & 1 for v in Vs[i]]
            h[msk] = rank_np(np.array(vecs, dtype=np.int64), p) if vecs else 0
        v = normalise([Fraction(int(round(x * L))) for x in sl.avg(h)])
        if v is not None and v not in pool:
            pool[v] = ("recipe", d, [[list(map(int, x)) for x in Vs[i]] for i in range(N)])
    return pool
