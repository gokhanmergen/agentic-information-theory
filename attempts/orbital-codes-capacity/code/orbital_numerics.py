"""Numerics for attempts/orbital-codes-capacity/2026-12-01-claude-opus-5-5-giant-groups.md

Sections (run: python3 orbital_numerics.py):
  A. Exact I(X;Y)/s for X uniform on a weight-w type class (orbit of S_s) through BSC(p)^s,
     compared with C = 1-h(p) and with the bound of Claim 3.
  B. Max over v of I(X;Y)/s for X uniform on the orbit of v under the cyclic group Z_s
     (exhaustive, s <= 12): the abelian/regular case, for contrast.
  C. The threshold R_giant(p) = inf_tau max(1-h(tau), 8 tau log2(1/Z)), Z = 2 sqrt(p(1-p)),
     of Claim 5, against C(p); the crossing point p*.
  D. Brute-force checks (exact ML error by enumerating all outputs) of Claim 1 (subgroup
     monotonicity) and Claim 2 (disjoint-support product bound) on random small instances.
Only numpy / scipy are needed.  Everything is deterministic (fixed seeds).
"""
import itertools, math, random
import numpy as np
from scipy.optimize import brentq

def h(x):
    if x <= 0 or x >= 1:
        return 0.0
    return -x*math.log2(x) - (1-x)*math.log2(1-x)

def C(p):
    return 1 - h(p)

# ---------------- A. type classes ----------------
def typeclass_MI(s, w, p):
    """I(X;Y) in bits, X uniform on weight-w words of length s, BSC(p)^s.
    Y is exchangeable, hence uniform given its weight: H(Y) = H(W) + E log2 binom(s,W)."""
    # distribution of W = wt(Y): Bin(w,1-p) + Bin(s-w,p)
    a = np.array([math.comb(w, k)*(1-p)**k*p**(w-k) for k in range(w+1)])
    b = np.array([math.comb(s-w, k)*p**k*(1-p)**(s-w-k) for k in range(s-w+1)])
    W = np.convolve(a, b)
    HY = 0.0
    for k, q in enumerate(W):
        if q > 0:
            HY += q*(-math.log2(q) + math.log2(math.comb(s, k)))
    return HY - s*h(p)

def section_A():
    print("A. X uniform on a type class (orbit of S_s); I/s maximised over w; C = 1-h(p)")
    for p in [0.01, 0.05, 0.11, 0.2]:
        row = []
        for s in [2, 4, 8, 16, 32, 64, 128, 256, 1024]:
            best = max(typeclass_MI(s, w, p) for w in range(s+1))
            lb = (s*C(p) - math.log2(s+1) - 2)/s
            row.append((s, best/s, lb))
        print(f"  p={p}: C={C(p):.4f}")
        for s, r, lb in row:
            print(f"     s={s:5d}  max_w I/s={r:.4f}  gap C-I/s={C(p)-r:.4f}  Claim-3 lower bound (w=s/2)={lb:.4f}")

# ---------------- B. cyclic orbits ----------------
def bsc_matrix(s, p):
    """W[x,y] for all x,y in {0,1}^s (as integers)."""
    N = 1 << s
    xs = np.arange(N)
    d = np.array([[bin(x ^ y).count("1") for y in range(N)] for x in range(N)])
    return (p**d)*((1-p)**(s-d))

def MI_uniform(code, Wm):
    rows = Wm[list(code)]
    py = rows.mean(axis=0)
    with np.errstate(divide="ignore", invalid="ignore"):
        t = np.where(rows > 0, rows*np.log2(rows/py), 0.0)
    return t.sum()/len(code)

def rot(x, s, k):
    return ((x << k) | (x >> (s-k))) & ((1 << s)-1)

def section_B():
    print("B. max over v of I/s, X uniform on the orbit of v under the cyclic group Z_s")
    for p in [0.05, 0.11]:
        print(f"  p={p}: C={C(p):.4f}")
        for s in range(2, 13):
            Wm = bsc_matrix(s, p)
            seen, best = set(), 0.0
            for v in range(1 << s):
                orb = frozenset(rot(v, s, k) for k in range(s))
                if orb in seen:
                    continue
                seen.add(orb)
                best = max(best, MI_uniform(orb, Wm))
            print(f"     s={s:2d}  max I/s={best/s:.4f}   (log2 s)/s={math.log2(s)/s:.4f}")

# ---------------- C. threshold of Claim 5 ----------------
def R_giant(p):
    Z = 2*math.sqrt(p*(1-p))
    L = 8*math.log2(1/Z)
    # 1-h(tau) decreasing, L*tau increasing on (0,1/2): the inf of the max is at the crossing
    f = lambda t: (1 - h(t)) - L*t
    if f(0.5 - 1e-12) > 0:
        return 1 - h(0.5)  # never happens for p<1/2
    tau = brentq(f, 1e-15, 0.5 - 1e-12)
    return 1 - h(tau), tau

def section_C():
    print("C. R_giant(p) = inf_tau max(1-h(tau), 8 tau log2(1/Z)) versus C(p)")
    for p in [1e-4, 1e-3, 0.01, 0.02, 0.03, 0.04, 0.05, 0.06, 0.07, 0.08, 0.09, 0.1, 0.11]:
        R, tau = R_giant(p)
        print(f"  p={p:<7} C={C(p):.4f}  R_giant={R:.4f}  tau*={tau:.4f}  gap={C(p)-R:+.4f}")
    g = lambda p: C(p) - R_giant(p)[0]
    pstar = brentq(g, 0.01, 0.2)
    print(f"  crossing p* = {pstar:.6f}  (R_giant(p) < C(p) exactly for p < p*)")

# ---------------- D. brute-force checks of Claims 1-2 ----------------
def min_error(code, Wm):
    """Exact minimum average error (ML decoding, uniform over distinct codewords)."""
    code = sorted(set(code))
    rows = Wm[code]
    return 1 - rows.max(axis=0).sum()/len(code)

def apply_perm(x, perm, n):
    # (x sigma)_i = x_{sigma(i)}
    bits = [(x >> i) & 1 for i in range(n)]
    return sum(bits[perm[i]] << i for i in range(n))

def compose(a, b):
    # (x a) b = x (a b): ((x a) b)_i = (x a)_{b(i)} = x_{a(b(i))}
    return tuple(a[b[i]] for i in range(len(a)))

def generate(gens, n):
    idt = tuple(range(n))
    G, frontier = {idt}, [idt]
    while frontier:
        new = []
        for g in frontier:
            for s in gens:
                h_ = compose(g, s)
                if h_ not in G:
                    G.add(h_); new.append(h_)
        frontier = new
    return G

def orbit(v, G, n):
    return {apply_perm(v, g, n) for g in G}

def beta(d, p):
    return sum(math.comb(d, k)*min(p**k*(1-p)**(d-k), p**(d-k)*(1-p)**k) for k in range(d+1))

def hd(x, y):
    return bin(x ^ y).count("1")

def section_D(trials=300, seed=1):
    print("D. brute-force checks of Claim 1 (monotonicity) and Claim 2 (product bound)")
    rng = random.Random(seed)
    worst1, worst2, n1, n2 = 1.0, 1.0, 0, 0
    for _ in range(trials):
        n = rng.randint(4, 9)
        p = rng.choice([0.05, 0.1, 0.2, 0.3])
        Wm = bsc_matrix(n, p)
        v = rng.randrange(1 << n)
        gens = []
        for _ in range(rng.randint(1, 3)):
            perm = list(range(n)); rng.shuffle(perm); gens.append(tuple(perm))
        G = generate(gens, n)
        if len(G) > 50000:
            continue
        sub = generate(gens[:1], n)
        e_G, e_K = min_error(orbit(v, G, n), Wm), min_error(orbit(v, sub, n), Wm)
        worst1 = min(worst1, e_G - e_K + 1); n1 += 1
        assert e_G >= e_K - 1e-12, (n, v, gens)
        # Claim 2: random disjoint transpositions/3-cycles inside a symmetric group
        pts = list(range(n)); rng.shuffle(pts)
        elems, i = [], 0
        while i + 1 < n and rng.random() < 0.8:
            L = 2 if (i + 2 >= n or rng.random() < 0.6) else 3
            cyc = pts[i:i+L]; i += L
            perm = list(range(n))
            for j in range(L):
                perm[cyc[j]] = cyc[(j+1) % L]
            elems.append(tuple(perm))
        if not elems:
            continue
        Gfull = generate(elems + [tuple(np.random.RandomState(rng.randrange(10**6)).permutation(n))], n)
        if len(Gfull) > 50000:
            Gfull = generate(elems, n)
        bound = 1.0
        for g in elems:
            d = hd(v, apply_perm(v, g, n))
            if d > 0:
                bound *= 1 - beta(d, p)/2
        e = min_error(orbit(v, Gfull, n), Wm)
        assert e >= 1 - bound - 1e-12, (n, v, elems)
        worst2 = min(worst2, e - (1 - bound) + 1); n2 += 1
    print(f"  Claim 1 checked on {n1} instances, min slack {worst1-1:.3e} (>=0 required)")
    print(f"  Claim 2 checked on {n2} instances, min slack {worst2-1:.3e} (>=0 required)")

if __name__ == "__main__":
    section_A(); print(); section_B(); print(); section_C(); print(); section_D()
