"""
Binary symmetric source, Hamming distortion, two descriptions.
Companion code for attempts/multiple-descriptions-general/2026-12-01-claude-opus-5-5-wringing-outer-bound.md

Sections
  1. transport cost c(r, pi) = min over couplings of P(X!=Y1)+P(X!=Y2): closed form vs LP.
  2. min of c over product laws r = r1 x r2 at pi = 1/2 equals sqrt(2)-1 (grid check of the
     analytic proof in Claim 2).
  3. random sanity check of the per-slice inequality (Claim 3)
        c(r,pi) >= sqrt2 - 1 - sqrt(2 ln2) (sqrt(I(r)) + sqrt(1-h(pi))).
  4. Ozarow / Song-Shao-Chen remote-source sum-rate bound at D0 = 0, symmetric D:
        2R >= max_q [ 2 - 2 h(q*D) + h(q) ],
     and the threshold D_c above which it gives nothing beyond 2R >= 1.
  5. Table: ZB (binary-U0 cubic family of the 2026-11-26 attempt), Ozarow/SSC, trivial,
     and the new bound R >= 1/2 + (D*-D)^4 / (8 ln^2 2) of Claim 4.
  6. [heuristic] how much the method could give with exact (non-Pinsker) single-letter
     functions: Lagrangian dual evaluated on a grid (NOT rigorous).
  7. [heuristic] (2R_ZB - 1)/(D*-D)^2 -> 16.8173 as D -> D* (mpmath).
Run:  python md_bss_wringing_bound.py   (numpy, scipy; ~1-2 min)
"""
import numpy as np
from scipy.optimize import linprog, brentq, minimize_scalar

LN2 = np.log(2.0)
DSTAR = (np.sqrt(2.0) - 1.0) / 2.0


def h2(p):
    p = np.clip(p, 1e-300, 1.0)
    q = np.clip(1.0 - p, 1e-300, 1.0)
    return -(p * np.log2(p) + q * np.log2(q))


def star(a, b):
    return a * (1 - b) + (1 - a) * b


def c_closed(r, pi):
    """r = (r00, r01, r10, r11) law of (Y1,Y2); pi = P(X=1)."""
    r00, r01, r10, r11 = r
    return max(1 - r00 - r11, r00 - r11 - 1 + 2 * pi, 1 - r00 + r11 - 2 * pi)


def c_lp(r, pi):
    # variables p(x, y1y2), x in {0,1}, y in 00,01,10,11
    cost = []
    for x in (0, 1):
        for (y1, y2) in ((0, 0), (0, 1), (1, 0), (1, 1)):
            cost.append((x != y1) + (x != y2))
    A, b = [], []
    for j in range(4):  # Y marginal
        row = [0] * 8; row[j] = 1; row[4 + j] = 1; A.append(row); b.append(r[j])
    row = [1] * 4 + [0] * 4; A.append(row); b.append(1 - pi)
    res = linprog(cost, A_eq=A, b_eq=b, bounds=[(0, None)] * 8, method="highs")
    return res.fun


def mi_r(r):
    r = np.asarray(r, float)
    a1 = r[2] + r[3]; b1 = r[1] + r[3]
    q = np.array([(1 - a1) * (1 - b1), (1 - a1) * b1, a1 * (1 - b1), a1 * b1])
    m = r > 0
    return float(np.sum(r[m] * np.log2(r[m] / q[m])))


def section1(rng):
    worst = 0.0
    for _ in range(2000):
        r = rng.dirichlet(np.ones(4) * rng.choice([0.3, 1, 3]))
        pi = rng.uniform()
        worst = max(worst, abs(c_closed(r, pi) - c_lp(r, pi)))
    print(f"[1] closed-form transport cost vs LP, 2000 random cases: max |diff| = {worst:.2e}")


def section2():
    g = np.linspace(0, 1, 4001)
    A, B = np.meshgrid(g, g, indexing="ij")
    r00 = (1 - A) * (1 - B); r11 = A * B
    c = np.maximum.reduce([1 - r00 - r11, r00 - r11, 1 - r00 + r11 - 1])
    i = np.unravel_index(np.argmin(c), c.shape)
    print(f"[2] min over product laws of c(.,1/2) on 4001^2 grid = {c.min():.9f} at a={g[i[0]]:.4f}, b={g[i[1]]:.4f};"
          f" sqrt2-1 = {np.sqrt(2)-1:.9f}")


def section3(rng):
    worst = np.inf
    for _ in range(200000):
        r = rng.dirichlet(np.ones(4) * rng.choice([0.2, 1, 5]))
        if rng.uniform() < 0.5:  # near-product near the optimum
            a = 1 - 1 / np.sqrt(2) + rng.normal(0, 0.05); b = 1 - 1 / np.sqrt(2) + rng.normal(0, 0.05)
            a, b = np.clip([a, b], 0, 1); e = rng.normal(0, 0.01)
            r = np.array([(1 - a) * (1 - b) + e, (1 - a) * b - e, a * (1 - b) - e, a * b + e])
            if np.any(r < 0):
                continue
        pi = np.clip(0.5 + rng.normal(0, 0.1), 0, 1)
        lhs = c_closed(r, pi)
        rhs = np.sqrt(2) - 1 - np.sqrt(2 * LN2) * (np.sqrt(max(mi_r(r), 0)) + np.sqrt(max(1 - h2(pi), 0)))
        worst = min(worst, lhs - rhs)
    print(f"[3] per-slice inequality c - RHS over 2e5 random laws: min slack = {worst:.3e} (must be >= 0)")


def ozarow_sum(D):
    f = lambda q: -(2 - 2 * h2(star(q, D)) + h2(q))
    qs = np.linspace(0, 0.5, 20001)
    vals = -f(qs)
    j = np.argmax(vals)
    lo, hi = qs[max(j - 1, 0)], qs[min(j + 1, len(qs) - 1)]
    if hi > lo:
        res = minimize_scalar(f, bounds=(lo, hi), method="bounded", options={"xatol": 1e-13})
        return max(vals[j], -res.fun)
    return vals[j]


def zb_cubic(D):
    if D >= DSTAR:
        return 0.5
    g = lambda p: 2 * p**3 - 2 * (1 + 2 * D) * p**2 + 2 * D * (1 + D) * p + D
    p = brentq(g, 2 * D + 1e-14, 0.5 - 1e-14)
    H4 = -sum(x * np.log2(x) for x in (1 - p, D, D, p - 2 * D) if x > 0)
    return 0.5 * (2 - h2(p) + 2 * h2(p - D) - H4)


def new_bound(D):
    return 0.5 + max(DSTAR - D, 0) ** 4 / (8 * LN2**2)


def section45():
    # threshold D_c: largest D with max_q [1 + h(q) - 2 h(q*D)] > 0
    exc = lambda D: ozarow_sum(D) - 1.0
    Dc = brentq(lambda D: exc(D) - 1e-12, 0.10, 0.2)
    print(f"[4] Ozarow/SSC remote-source bound exceeds 2R>=1 only for D < D_c = {Dc:.6f};"
          f" local (q->1/2) prediction (2-sqrt2)/4 = {(2-np.sqrt(2))/4:.6f}")
    print("[5]   D      ZB-cubic R   trivial max(1/2,1-h)   Ozarow/SSC R   new bound R (Claim 4)")
    for D in (0.05, 0.10, 0.12, 0.14, 0.146, 0.15, 0.16, 0.17, 0.18, 0.19, 0.20, 0.205):
        print(f"      {D:.3f}  {zb_cubic(D):.6f}    {max(0.5, 1-h2(D)):.6f}             "
              f"{max(0.5, ozarow_sum(D)/2):.6f}       1/2 + {new_bound(D)-0.5:.3e}")
    return Dc


def section6():
    """[heuristic] exact single-letter version of the wringing bound via a grid Lagrangian.
    D1+D2 >= max_{lam,mu>=0} [ G(lam,mu) - 2 sqrt(lam*mu*sigma) ],
    G(lam,mu) = min_{r,pi} c(r,pi) + lam*I(r) + mu*(1-h(pi)).   (grid min => not certified)"""
    N = 120
    g = (np.arange(N) + 0.5) / N
    # parametrize r by marginals a,b and correlation e in its feasible range
    out = {}
    pis = np.linspace(0.3, 0.7, 81)
    a = np.linspace(0.0, 1.0, 161)
    A, B = np.meshgrid(a, a, indexing="ij")
    lams = [0.05, 0.1, 0.2, 0.3, 0.5, 0.8, 1.2, 2.0]
    mus = [0.05, 0.1, 0.2, 0.3, 0.5, 0.8, 1.2, 2.0]
    # precompute over (a,b,e)
    Gl = {}
    for lam in lams:
        best_pi = np.full(len(pis), np.inf)
        for t in np.linspace(-1, 1, 81):
            lo = np.maximum(-(1 - A) * (1 - B), -A * B)
            hi = np.minimum((1 - A) * B, A * (1 - B))
            E = np.where(t >= 0, t * hi, -t * lo)
            r00 = (1 - A) * (1 - B) + E; r11 = A * B + E
            r01 = (1 - A) * B - E; r10 = A * (1 - B) - E
            q = [(1 - A) * (1 - B), (1 - A) * B, A * (1 - B), A * B]
            I = np.zeros_like(A)
            for rr, qq in zip((r00, r01, r10, r11), q):
                m = rr > 1e-15
                I = I + np.where(m, rr * np.log2(np.where(m, rr, 1) / np.where(qq > 0, qq, 1)), 0)
            for k, pi in enumerate(pis):
                c = np.maximum.reduce([1 - r00 - r11, r00 - r11 - 1 + 2 * pi, 1 - r00 + r11 - 2 * pi])
                best_pi[k] = min(best_pi[k], float(np.min(c + lam * I)))
        Gl[lam] = best_pi
    d = 1 - h2(pis)
    def bound(sigma):
        best = -np.inf
        for lam in lams:
            for mu in mus:
                G = np.min(Gl[lam] + mu * d)
                best = max(best, G - 2 * np.sqrt(lam * mu * sigma))
        return best
    print("[6] heuristic (grid, not certified) exact-constant version of the method:")
    print("      sigma      Pinsker bound on D1+D2    grid-Lagrangian estimate")
    for s in (1e-8, 1e-6, 1e-5, 1e-4, 1e-3):
        pins = np.sqrt(2) - 1 - 2 * np.sqrt(2 * LN2) * s ** 0.25
        print(f"      {s:.0e}    {pins:.5f}                  {bound(s):.5f}")


def section7():
    """[heuristic] local behaviour of the ZB cubic family near D*: (2R-1)/(D*-D)^2."""
    import mpmath as mp
    mp.mp.dps = 40
    Ds = (mp.sqrt(2) - 1) / 2
    h = lambda p: -p * mp.log(p, 2) - (1 - p) * mp.log(1 - p, 2)
    print("[7] ZB cubic family near D*:  D*-D   (2R_ZB-1)/(D*-D)^2   ;  1/(2 ln2 D*^2) =",
          mp.nstr(1 / (2 * mp.log(2) * Ds**2), 10))
    for e in ("1e-2", "1e-3", "1e-4", "1e-5"):
        D = Ds - mp.mpf(e)
        g = lambda p: 2 * p**3 - 2 * (1 + 2 * D) * p**2 + 2 * D * (1 + D) * p + D
        p = mp.findroot(g, mp.mpf("0.49"))
        H4 = -sum(x * mp.log(x, 2) for x in (1 - p, D, D, p - 2 * D))
        R = (2 - h(p) + 2 * h(p - D) - H4) / 2
        print(f"      {e}   {mp.nstr((2 * R - 1) / mp.mpf(e)**2, 10)}")


if __name__ == "__main__":
    rng = np.random.default_rng(20261201)
    section1(rng)
    section2()
    section3(rng)
    section45()
    section6()
    section7()
