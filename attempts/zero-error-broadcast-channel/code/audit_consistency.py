"""Independent consistency checks for the no-free-lunch claim rho*(C5) = 0.

Written for attempts/zero-error-broadcast-channel/2026-11-28-claude-opus-5-5-disproof-audit.md.
Runtime: about 40 s, single-threaded (numpy + scipy.optimize.milp).

Part A. Hu-Shayevitz Example 6 lists three independent families of C5^2 (labels 1..5, edges
        12,23,34,45,51). Check each one: disjoint, and no edge or shared vertex between parts.
Part B. Exact alpha_k(C5^2) for k = 2..10 by integer programming (k = 1 is Lovasz).
        Compare with Bound A of the no-free-lunch attempt, M2 <= 5^{n/2} (1 + (k-1) g) / k,
        and with the threshold bound M2 <= 5^{n/2} min_j [sum_{i<j} C(n,i)(2g)^i + (k-1) g^j] / k
        (j = 1 is Bound A).
Part C. Asymptotic curves on 0 <= rho <= log2 5:
        new upper bound   UB(rho) = min(log2 5 - rho, 1/2 log2 5 - gap(rho)), where
                          gap(rho) = max_{0<q<=q*} min(rho - h(q) - q log2(2g), q log2(1/g));
        Hu-Shayevitz Theorem 4 (valid for 0.580 < rho < 1.545);
        lower bounds: time sharing between (0, 1/2 log2 5) and (log2 5, 0), and Theorem 2 of
        Hu-Shayevitz with the valid Example 6 families (per two channel uses).
        Check that every lower bound stays below UB, and report the gap at a few rho.
What this establishes: the new upper bound does not contradict any known construction, and at
n = 2 Bound A is attained. It does not check the Lean proof (the kernel does that).
"""
import itertools
import math

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp

g = (math.sqrt(5) - 1) / 2          # 1/phi
L = 0.5 * math.log2(5)              # log2 Theta(C5)
qstar = 2 * g / (1 + 2 * g)         # = r/(r+|mu|) for C5
log2 = math.log2


def h(q):
    return 0.0 if q <= 0 or q >= 1 else -q * log2(q) - (1 - q) * log2(1 - q)


def D(p, a):
    """Binary KL divergence in bits."""
    t = 0.0
    if p > 0:
        t += p * log2(p / a)
    if p < 1:
        t += (1 - p) * log2((1 - p) / (1 - a))
    return t


# ---------------------------------------------------------------- Part A
adj1 = lambda a, b: (a - b) % 5 in (1, 4)


def adj_n(x, y):
    return x != y and all(x[i] == y[i] or adj1(x[i], y[i]) for i in range(len(x)))


def prod(A, B):
    return [(a, b) for a in A for b in B]


V5 = [1, 2, 3, 4, 5]
FAMS = {
    "(i)": [prod([1], V5), prod([3], V5), prod([4], V5)],
    "(ii)": [prod([4], [1, 2]), prod([1, 2], [1, 2]), prod(V5, [4])],
    "(iii)": [prod([4, 5], [5]), prod([2], [1, 5]), prod([1, 2], [3]), prod([4], [2, 3])],
}
print("Part A: Hu-Shayevitz Example 6 families in C5^2")
valid = {}
for name, F in FAMS.items():
    allv = [v for S in F for v in S]
    bad = [(x, y) for i, j in itertools.combinations(range(len(F)), 2)
           for x in F[i] for y in F[j] if x == y or adj_n(x, y)]
    valid[name] = (len(allv) == len(set(allv))) and not bad
    print(f"  {name:6s} sizes {[len(S) for S in F]}  valid={valid[name]}  "
          f"violating pairs={len(bad)}  e.g. {bad[:2]}")

# ---------------------------------------------------------------- Part B
print("\nPart B: exact alpha_k(C5^2) by MILP versus Bound A and the sharp threshold bound")
n = 2
verts = list(itertools.product(range(5), repeat=n))
idx = {v: i for i, v in enumerate(verts)}
edges = [(idx[x], idx[y]) for x, y in itertools.combinations(verts, 2) if adj_n(x, y)]
NV = len(verts)


def alpha_k(k, J):
    """max number of disjoint, pairwise non-adjacent parts of size >= k (at most J parts)."""
    nx = NV * J
    nvar = nx + J
    X = lambda v, j: v * J + j
    Y = lambda j: nx + j
    rows, lo, hi = [], [], []

    def add(coefs, l, u):
        r = np.zeros(nvar)
        for c, val in coefs:
            r[c] += val
        rows.append(r); lo.append(l); hi.append(u)

    for v in range(NV):                                   # each vertex in at most one part
        add([(X(v, j), 1) for j in range(J)], -np.inf, 1)
    for j in range(J):                                    # part size >= k if used
        add([(X(v, j), 1) for v in range(NV)] + [(Y(j), -k)], 0, np.inf)
        add([(X(v, j), 1) for v in range(NV)] + [(Y(j), -NV)], -np.inf, 0)
    for j in range(J - 1):                                # symmetry breaking
        add([(Y(j), 1), (Y(j + 1), -1)], 0, np.inf)
    for (u, v) in edges:                                  # no edge between different parts
        for j in range(J):
            for jj in range(J):
                if j != jj:
                    add([(X(u, j), 1), (X(v, jj), 1)], -np.inf, 1)
    c = np.zeros(nvar); c[nx:] = -1
    res = milp(c, constraints=LinearConstraint(np.array(rows), lo, hi),
               integrality=np.ones(nvar), bounds=Bounds(0, 1))
    return int(round(-res.fun))


def sharp_bound(n, k):
    best = math.inf
    for j in range(1, n + 2):
        s = sum(math.comb(n, i) * (2 * g) ** i for i in range(min(j, n + 1)))
        tail = (k - 1) * g ** j if j <= n else 0.0
        best = min(best, s + tail)
    return 5 ** (n / 2) * best / k


print("  k= 1  alpha_1(C5^2)=5 (Shannon/Lovasz; skipped, the MILP needs ~70 s)  BoundA=5.000")
for k in range(2, 11):
    bA = 5 ** (n / 2) * (1 + (k - 1) * g) / k
    J = int(math.floor(bA + 1e-9)) + 1
    a = alpha_k(k, J)
    print(f"  k={k:2d}  alpha_k(C5^2)={a}  BoundA={bA:.3f}  sharp={sharp_bound(n, k):.3f}  "
          f"trivial 25/k={25 / k:.2f}  ok={a <= bA + 1e-9}")

# ---------------------------------------------------------------- Part C
print("\nPart C: asymptotic bounds on C_rho(C5)")


def gap(rho, steps=20000):
    best = 0.0
    for i in range(1, steps + 1):
        q = qstar * i / steps
        best = max(best, min(rho - h(q) - q * log2(2 * g), q * log2(1 / g)))
    return best


def gap_closed(rho):
    """Crossing form: solve h(q) + q = rho on (0, q*]; gap = q log2(phi)."""
    if rho <= 0:
        return 0.0
    if rho >= h(qstar) + qstar:
        return qstar * log2(1 / g)
    lo_, hi_ = 0.0, qstar
    for _ in range(200):
        mid = (lo_ + hi_) / 2
        if h(mid) + mid < rho:
            lo_ = mid
        else:
            hi_ = mid
    return lo_ * log2(1 / g)


def UB_new(rho):
    return min(math.log2(5) - rho, L - gap_closed(rho))


r, mu = 2, (1 + math.sqrt(5)) / 2
a0 = r / (r + mu)
rho_lo = 0.5 * log2((r + mu) / mu)
rho_hi = log2((r + mu) / mu) + a0 * log2(mu)


def UB_HS4(rho):
    if not (rho_lo < rho < rho_hi):
        return None
    lo_, hi_ = 0.0, a0           # rhs increasing in p
    f = lambda p: log2((r + mu) / mu) + p * log2(mu) - 0.5 * D(p, a0)
    for _ in range(200):
        mid = (lo_ + hi_) / 2
        if f(mid) < rho:
            lo_ = mid
        else:
            hi_ = mid
    return math.log2(5) - rho - 0.5 * D(lo_, a0)


BETA = np.linspace(0, 1, 2001)


def LB_thm2(sizes, t, rho):
    """Hu-Shayevitz Thm 2 lower bound (eq. (lower_bound_rho)) from an independent family of G^t (per channel use):
    inf_{beta in [0,1]} log2(sum_i m_i^beta) - beta t rho, divided by t."""
    M = sum(sizes)
    if t * rho > log2(M):
        return 0.0
    vals = np.log2(sum(float(m) ** BETA for m in sizes)) - BETA * t * rho
    return float(vals.min()) / t


def LB_ts(rho):
    return 0.5 * (math.log2(5) - rho)


print(f"  Thm 4 interval: ({rho_lo:.4f}, {rho_hi:.4f});  h(q*)+q* = {h(qstar) + qstar:.4f}")
print("  spot check gap (grid) vs gap (closed form):",
      [(x, round(gap(x), 6), round(gap_closed(x), 6)) for x in (0.01, 0.1, 0.5, 1.0)])
grid = np.linspace(0, math.log2(5), 2001)[1:-1]       # interior points only
worst, at = math.inf, None
for rho in grid:
    lbs = [LB_ts(rho)] + [LB_thm2([len(S) for S in FAMS[k]], 2, rho)
                          for k in FAMS if valid[k]]
    d = UB_new(rho) - max(lbs)
    if d < worst:
        worst, at = d, rho
print(f"  min over interior grid of UB_new - (best valid lower bound) = {worst:.6f} "
      f"at rho = {at:.4f}  (must be > 0)")
d_ts = min(UB_new(x) - LB_ts(x) for x in grid if x <= 0.05)
print(f"  min over 0 < rho <= 0.05 of UB_new - time sharing = {d_ts:.3e}  (must be > 0)")


def concave_envelope(xs, ys):
    """Upper concave envelope of points (xs, ys), xs increasing, evaluated at xs."""
    hull = []
    for p in zip(xs, ys):
        while len(hull) >= 2:
            (x1, y1), (x2, y2) = hull[-2], hull[-1]
            if (x2 - x1) * (p[1] - y1) - (y2 - y1) * (p[0] - x1) >= 0:
                hull.pop()
            else:
                break
        hull.append(p)
    hx, hy = zip(*hull)
    return np.interp(xs, hx, hy)


full = np.union1d(np.linspace(0, math.log2(5), 2001), [0.5, 0.25 * math.log2(5)])
valid_pts = [max([LB_ts(x)] + [LB_thm2([len(S) for S in FAMS[k]], 2, x)
                               for k in FAMS if valid[k]]) for x in full]
env = concave_envelope(full, valid_pts)          # concavity of C_rho: also a lower bound
d_env = min(UB_new(x) - e for x, e in zip(full[1:-1], env[1:-1]))
print(f"  min over interior grid of UB_new - concave envelope of valid lower bounds = "
      f"{d_env:.6f}  (must be > 0)")
print("  concave envelope of valid lower bounds (compare Hu-Shayevitz Fig. 1, 'Thm. 2'):",
      [(x, round(float(np.interp(x, full, env)), 4)) for x in (0.5, 0.75, 1.0, 1.25, 1.5, 2.0)])
lbI = [LB_thm2([5, 5, 5], 2, rho) for rho in grid]
print(f"  min over interior grid of UB_new - LB from family (i) as printed = "
      f"{min(UB_new(x) - y for x, y in zip(grid, lbI)):.6f}")
env_int = np.interp(grid, full, env)
above = [x for x, a, b in zip(grid, lbI, env_int) if a > b + 1e-12]
if above:
    print(f"  family (i) as printed would exceed the concave envelope of the valid lower "
          f"bounds for {min(above):.3f} <= rho <= {max(above):.3f}")
print("\n  rho     UB_new    HS Thm4   trivial   valid LB (concave env.)   LB(i) as printed")
for rho in (0.001, 0.01, 0.05, 0.1, 0.3, 0.5, 0.7, 0.9, 1.0, 1.161, 1.3, 1.5, 1.545, 1.8, 2.0):
    hs = UB_HS4(rho)
    print(f"  {rho:<7} {UB_new(rho):.5f}   {'   -   ' if hs is None else f'{hs:.5f}'}   "
          f"{min(L, math.log2(5) - rho):.5f}   {float(np.interp(rho, full, env)):.5f}"
          f"                   {LB_thm2([5, 5, 5], 2, rho):.5f}")
