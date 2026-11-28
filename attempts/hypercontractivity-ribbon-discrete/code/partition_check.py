"""Which two-valued partition binds the QSC(m, alpha) ribbon for lambda in (0, 1)?

For T f = lam*f + (1-lam)*mean(f) on Fin m (uniform), a nonconstant two-valued f >= 0 is,
up to scaling, t on a set of mass w = k/m and 1 on the rest (0 <= t < 1, k = 1..m-1).
For each k and p, q*_k(p) = sup{q : sup_t ||T f||_q / ||f||_p <= 1}. By Wolff (2007, Thm 3.1)
the true ribbon boundary for lam in [0,1] is q*(p) = min_k q*_k(p). The CFHQW (2026) conjecture,
specialised to the uniform measure, says the minimum is attained at the minimal-atom partitions
k in {1, m-1}. gemini-4-neon's (unreviewed, unformalized) Claim 6 says that for 1 < p <= 2 <= q
it is attained at k = m-1. This script only reports floating-point evidence; it proves nothing.

Usage: python3 partition_check.py   (numpy; single-threaded; well under a minute)
"""
import numpy as np

T_GRID = np.concatenate([np.linspace(0.0, 0.999, 4000), 1.0 - np.logspace(-3, -6, 200)])


def max_log_ratio(m, k, lam, p, q):
    w = k / m
    t = T_GRID
    tbar = w * t + (1.0 - w)
    a = lam * t + (1.0 - lam) * tbar          # T f on the mass-w part
    b = lam * 1.0 + (1.0 - lam) * tbar        # T f on the rest
    num = np.log(w * a ** q + (1.0 - w) * b ** q) / q
    den = np.log(w * t ** p + (1.0 - w)) / p
    return np.max(num - den)


def qstar(m, k, lam, p, qmax=200.0, tol=1e-9):
    lo, hi = p, qmax
    if max_log_ratio(m, k, lam, p, hi) <= 1e-13:
        return np.inf
    for _ in range(200):
        mid = 0.5 * (lo + hi)
        if max_log_ratio(m, k, lam, p, mid) <= 1e-13:
            lo = mid
        else:
            hi = mid
        if hi - lo < tol:
            break
    return lo


if __name__ == "__main__":
    viol_cfhqw, viol_c6, rows = 0, 0, 0
    for m in (4, 5, 6):
        for lam in (0.1, 0.3, 0.5, 0.7, 0.9):
            for p in (1.05, 1.2, 1.5, 1.8, 2.0, 2.5, 3.0, 5.0):
                qs = [qstar(m, k, lam, p) for k in range(1, m)]
                kbest = int(np.argmin(qs)) + 1
                minimal_atom = min(qs[0], qs[-1])
                rows += 1
                if minimal_atom > min(qs) + 1e-7:
                    viol_cfhqw += 1
                    print(f"min-atom partition NOT binding: m={m} lam={lam} p={p} q*_k={qs}")
                if p <= 2.0 and qs[-1] >= 2.0 and qs[-1] > min(qs) + 1e-7:
                    viol_c6 += 1
                    print(f"k=m-1 NOT binding in 1<p<=2<=q: m={m} lam={lam} p={p} q*_k={qs}")
                print(f"m={m} lam={lam:.1f} p={p:<4} binding k={kbest}  q*_k=" +
                      " ".join(f"{x:.6f}" for x in qs))
    print(f"\n{rows} (m, lam, p) points; min-atom partition non-binding at {viol_cfhqw}; "
          f"k=m-1 non-binding inside 1<p<=2<=q at {viol_c6}")
