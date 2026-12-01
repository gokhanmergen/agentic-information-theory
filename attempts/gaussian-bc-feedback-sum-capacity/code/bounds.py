"""Symmetric two-user Gaussian BC with perfect feedback, h1 = h2 = 1, unit noises.
(For gain h replace P by h^2 P everywhere.)

  C_LF(P)  = log2 t,  t > 1 the unique root of (t+1)^2 (t-1) = 2 P t     (linear-feedback sum rate)
  U_ER(P)  = log2 s,  s = (sqrt(9+8P) - 1)/2, i.e. s^2 + s = 2P + 2      (symmetrised enhanced-receiver bound (Claim 1))
  CS(P)    = 1/2 log2(1 + 2P)                                             (cut-set / full cooperation)
  NOFB(P)  = 1/2 log2(1 + P)                                              (no-feedback sum capacity)

Part A (rigorous, python-flint arb ball arithmetic): certified enclosures of all four at
P in PS, and certified checks 0 < U_ER - C_LF < log2(e)/(4P) and U_ER < CS.
Part B (floating point, NOT rigorous): cross-checks
  (i)  C_LF from the closed form equals a brute-force max over (P1, rho) of the BSW region,
  (ii) the max of R1+R2 over the intersection of the two enhanced-receiver regions equals U_ER,
  (iii) low/high-SNR expansions.
Run: python bounds.py
"""
import numpy as np
from flint import arb, ctx

ctx.prec = 200
PS = ["0.01", "0.1", "0.3", "1", "3", "10", "100", "1000", "10000"]
LOG2E = 1 / arb(2).log()


def log2(x):
    return x.log() / arb(2).log()


def t_root(P):
    """Certified enclosure of the unique root t>1 of g(t) = t^2 + t - 1 - 1/t - 2P.
    g is strictly increasing on t>0 (g' = 2t + 1 + 1/t^2 > 0), g(1) = -2P < 0,
    g(1+P) >= (1+P)^2 + (1+P) - 2 - 2P = P^2 + P > 0.  Bisection with exact sign tests."""
    lo, hi = arb(1), 1 + P
    g = lambda x: x * x + x - 1 - 1 / x - 2 * P
    for _ in range(400):
        mid = (lo + hi) / 2
        mid = arb(mid.mid())  # exact midpoint
        v = g(mid)
        if v < 0:
            lo = mid
        elif v > 0:
            hi = mid
        else:
            break
    return lo.union(hi)


def part_a():
    print("Part A: certified (arb) values, bits; gain h enters only via h^2 P")
    print(f"{'P':>7} {'NOFB':>12} {'C_LF':>14} {'U_ER':>14} {'CS':>12} {'U_ER-C_LF':>12} {'CS-C_LF':>11} {'P*(U-C)':>9}")
    for ps in PS:
        P = arb(ps)
        t = t_root(P)
        s = ((9 + 8 * P).sqrt() - 1) / 2
        clf, uer = log2(t), log2(s)
        cs, nofb = log2(1 + 2 * P) / 2, log2(1 + P) / 2
        gap = uer - clf
        bound = LOG2E / (4 * P)
        assert gap > 0, ps
        assert gap < bound, ps           # Claim 3 checked numerically at this P (it is proved for all P)
        assert uer < cs, ps
        assert clf > nofb, ps
        rho = (t * t - 1) / P - 1        # BSW optimal correlation
        assert rho > 0 and rho < 1
        f = lambda x: x.str(10, radius=False)
        print(f"{ps:>7} {f(nofb):>12} {f(clf):>14} {f(uer):>14} {f(cs):>12} {gap.str(4, radius=False):>12} "
              f"{(cs-clf).str(4, radius=False):>11} {(P*gap).str(4, radius=False):>9}   rho*={rho.str(8, radius=False)}")
        # sanity: radius of the enclosures
        assert gap.rad() < 1e-40


def part_b():
    L2 = np.log2
    print("\nPart B (floating point, not rigorous)")
    for P in [0.01, 0.1, 1.0, 10.0, 100.0]:
        # (i) brute force over the BSW region
        best = 0.0
        rs = np.linspace(0, 1, 4001)
        for P1 in np.linspace(0, P, 401):
            P2 = P - P1
            v = np.minimum(0.5 * L2(1 + P1 * (1 - rs**2)) + 0.5 * L2(1 + P2 * (1 - rs**2)),
                           0.5 * L2(1 + P + 2 * np.sqrt(P1 * P2) * rs))
            best = max(best, v.max())
        from scipy.optimize import brentq
        t = brentq(lambda x: x * x + x - 1 - 1 / x - 2 * P, 1, 1 + P, xtol=1e-15)
        # (ii) intersection of the two enhanced-receiver regions
        a = np.linspace(0, 1, 2001)
        f = 0.5 * L2(1 + 2 * a * P)
        g = 0.5 * L2(1 + (1 - a) * P / (1 + a * P))
        inter = 0.0
        for i in range(len(a)):  # rx1-enhanced point alpha=a[i], rx2-enhanced point beta=a[j]
            inter = max(inter, (np.minimum(f[i], g) + np.minimum(g[i], f)).max())
        print(f"P={P:7}: C_LF closed={L2(t):.10f} brute={best:.10f} | U_ER={L2((np.sqrt(9+8*P)-1)/2):.10f} "
              f"grid max over intersection={inter:.10f}")
    # (iii) asymptotics
    print("\nlow SNR (nats):  C_LF ~ P/2 - P^2/8,  U_ER ~ 2P/3 - 10P^2/27")
    for P in [1e-2, 1e-3, 1e-4]:
        t = brentq(lambda x: x * x + x - 1 - 1 / x - 2 * P, 1, 1 + P, xtol=1e-18)
        s = (np.sqrt(9 + 8 * P) - 1) / 2
        print(f"  P={P:g}: (lnC_LF-(P/2-P^2/8))/P^3={(np.log(t)-(P/2-P*P/8))/P**3:.4f}"
              f"  (lnU-(2P/3-10P^2/27))/P^3={(np.log(s)-(2*P/3-10*P*P/27))/P**3:.4f}  U/C_LF={np.log(s)/np.log(t):.6f}")
    print("high SNR (bits): C_LF, U_ER = 1/2 log2(2P) - log2(e)/(2 sqrt(2P)) + O(1/P);  P*(U_ER-C_LF) -> log2(e)/4 =",
          np.log2(np.e) / 4)


if __name__ == "__main__":
    part_a()
    part_b()
