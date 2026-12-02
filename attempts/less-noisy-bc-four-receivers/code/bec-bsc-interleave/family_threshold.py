"""Numerical (NOT certified) companion to certify_chains.py for the family
Y1 = BEC(e1), Y2 = BEC(e2), Y3 = BSC(p3), Y4 = BSC(p4).

1. Full LP: Wang-Nair interleavability of the chain is (Claim 2 of the attempt file) the
   existence of three probability measures mu1, mu2, mu3 on d in [0,1] (BMS channels in the
   |D| domain) with
     mu1({1}) >= 1-e2, E1[d^2] <= 1-e1                    (BEC(e1) >= V1 >= BEC(e2))
     E2[d^2] <= 1-e2, phi2(w) >= c3/(1-c3 w)              (BEC(e2) >= V2 >= BSC(p3))
     c3/(1-c3 w) >= phi3(w) >= c4/(1-c4 w)                (BSC(p3) >= V3 >= BSC(p4))
     mu1 >=_icx mu2 >=_icx mu3                            (X -> V1 -> V2 -> V3)
   with phi(w) = E[d^2/(1-d^2 w)].  Discretised (d-grid, w-grid, tau-grid) and solved for
   e1_LP := 1 - min E1[d^2]  (the chain is interleavable iff e1 <= e1_LP, up to grid error).
2. Reduced problem (only V1, V3 and V1 >=_icx V3):  e1_red := 1 - J*,
   J* = min_{mu3} m + 2 int_0^1 (G3(tau) - m(1-tau))^+ dtau.
3. Closed form e1_cf (Theorem S) and the tangent dual certificate (exactness test).
4. Region scan: where the tangent dual is valid (=> e1_cf exact), and comparison of e1_cf with
   the Option-II bound 4 p3 (1 - p3/e2) and the case-(b) bound 2 p3.

usage: python3 family_threshold.py      (numpy + scipy; ~1-3 min)
"""
import numpy as np
from scipy.optimize import linprog


def params(e2, p3, p4):
    c3 = (1 - 2 * p3) ** 2; c4 = (1 - 2 * p4) ** 2
    ch = 1 - c4 * (1 - c3) / c3
    return c3, c4, ch, np.sqrt(ch), c4 / ch, 1 - e2


def e1_cf(e2, p3, p4):
    c3, c4, ch, dh, th, m = params(e2, p3, p4)
    if th * dh <= m:
        return e2, None
    t0 = (th * dh - m) / (th - m)
    return 1 - (m + (th - m) * t0 ** 2), t0


def tangent_dual(e2, p3, p4, ng=20001):
    c3, c4, ch, dh, th, m = params(e2, p3, p4)
    e1s, t0 = e1_cf(e2, p3, p4)
    if t0 is None:
        return True, None
    A = np.array([[-ch, ch / (1 - ch)], [-2 * dh, 2 * dh / (1 - ch) ** 2]])
    b = -np.array([2 * dh * t0 - t0 ** 2, 2 * t0])
    lam, kap = np.linalg.solve(A, b)
    d = np.linspace(0, 1, ng)[:-1]
    F = np.where(d < t0, d ** 2, 2 * d * t0 - t0 ** 2) - lam * d ** 2 + kap * d ** 2 / (1 - d ** 2)
    return bool(lam >= 0 and kap >= 0 and F.min() > -1e-9), (lam, kap, F.min())


def e1_full_lp(e1_unused, e2, p3, p4, nd=301, nw=150, wmax=0.999):
    d = np.linspace(0, 1, nd); c = d ** 2
    w = np.unique(np.concatenate([1 - np.geomspace(1 - wmax, 1, nw), [0.0]]))
    c3 = (1 - 2 * p3) ** 2; c4 = (1 - 2 * p4) ** 2
    n = nd; N = 3 * n; rows = []; rhs = []
    def add(r, b): rows.append(r); rhs.append(b)
    r = np.zeros(N); r[n - 1] = -1; add(r, -(1 - e2))
    r = np.zeros(N); r[n:2 * n] = c; add(r, 1 - e2)
    for wj in w:
        psi = c / (1 - c * wj)
        r = np.zeros(N); r[n:2 * n] = -psi; add(r, -c3 / (1 - c3 * wj))
        r = np.zeros(N); r[2 * n:] = psi; add(r, c3 / (1 - c3 * wj))
        r = np.zeros(N); r[2 * n:] = -psi; add(r, -c4 / (1 - c4 * wj))
    for tk in d[:-1]:
        h = np.maximum(d - tk, 0)
        r = np.zeros(N); r[:n] = -h; r[n:2 * n] = h; add(r, 0)
        r = np.zeros(N); r[n:2 * n] = -h; r[2 * n:] = h; add(r, 0)
    Aeq = np.zeros((3, N))
    for k in range(3): Aeq[k, k * n:(k + 1) * n] = 1
    obj = np.zeros(N); obj[:n] = c
    res = linprog(obj, A_ub=np.array(rows), b_ub=np.array(rhs), A_eq=Aeq, b_eq=np.ones(3),
                  bounds=(0, None), method="highs")
    return 1 - res.fun if res.status == 0 else np.nan


def e1_reduced_lp(e2, p3, p4, nd=801):
    d = np.linspace(0, 1, nd)[:-1]; c = d ** 2
    c3 = (1 - 2 * p3) ** 2; c4 = (1 - 2 * p4) ** 2; k3 = c3 / (1 - c3); m = 1 - e2
    tau = np.linspace(0, 1, nd); dt = tau[1] - tau[0]
    n = len(d); nt = len(tau)
    wts = np.full(nt, dt); wts[0] = wts[-1] = dt / 2
    obj = np.concatenate([np.zeros(n), 2 * wts])
    H = np.maximum(d[None, :] - tau[:, None], 0)
    A = np.hstack([H, -np.eye(nt)]); b = m * (1 - tau)
    A = np.vstack([A, np.concatenate([-c, np.zeros(nt)]), np.concatenate([c / (1 - c), np.zeros(nt)])])
    b = np.concatenate([b, [-c4, k3]])
    Aeq = np.concatenate([np.ones(n), np.zeros(nt)])[None, :]
    r = linprog(obj, A_ub=A, b_ub=b, A_eq=Aeq, b_eq=[1], bounds=(0, None), method="highs")
    return 1 - (m + r.fun)


if __name__ == "__main__":
    print("== threshold comparison: closed form / reduced LP / full LP ==")
    for ch in [(0.30, 0.10, 0.12), (0.34, 0.10, 0.105), (0.35, 0.10, 0.105), (0.36, 0.10, 0.12),
               (0.64, 0.20, 0.205), (0.84, 0.30, 0.305), (0.19, 0.05, 0.051)]:
        cf, _ = e1_cf(*ch); ok, info = tangent_dual(*ch)
        print("(e2,p3,p4)=%-20s e1_cf=%.5f  e1_red=%.5f  e1_LP=%.5f  tangent-dual-valid=%s  OptII=%.5f"
              % (ch, cf, e1_reduced_lp(*ch), e1_full_lp(None, *ch), ok, 4 * ch[1] * (1 - ch[1] / ch[0])),
              flush=True)
    print()
    print("== region scan: p3 in [0.005,0.495] (100 pts), p4 in (p3,1/2) (100 pts), e2 in (0,4p3(1-p3)] (30 pts) ==")
    tot = nontriv = tdv = 0; tfail_p3 = []; cf_lt_opt2 = 0; new_mass = 0
    for p3 in np.linspace(0.005, 0.495, 100):
        c3 = (1 - 2 * p3) ** 2
        for p4 in np.linspace(p3, 0.5, 101)[1:-1]:
            for e2 in np.linspace(0, 1 - c3, 31)[1:]:
                tot += 1
                cf, t0 = e1_cf(e2, p3, p4)
                if t0 is None:
                    continue
                nontriv += 1
                ok, _ = tangent_dual(e2, p3, p4, ng=4001)
                tdv += ok
                if not ok: tfail_p3.append(p3)
                opt2 = 4 * p3 * (1 - p3 / e2) if e2 > 2 * p3 else e2
                if cf < opt2 - 1e-12: cf_lt_opt2 += 1
    print("grid points %d ; non-trivial (theta*d_h > 1-e2) %d ; tangent dual valid %d (%.1f%%)"
          % (tot, nontriv, tdv, 100.0 * tdv / max(nontriv, 1)))
    print("smallest p3 with an invalid tangent dual: %s" % (min(tfail_p3) if tfail_p3 else None))
    print("points where e1_cf < Option-II bound: %d" % cf_lt_opt2)
