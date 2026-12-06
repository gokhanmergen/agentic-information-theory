"""Checks on 2026-12-03-codex-wave-gaussian-ic.md (symmetric channel g = j, tau1 = tau2 = 1, bits).
(A) Claim 2 vs Claim 3: min_lam max_{x,y in [0,1]} B^lam A^(1-lam) should equal sqrt(max{1/g, K^2}), K = (1+g)^2/(4g).
(B) Search for the Claim-3 witness with k = 1: independent scalar private laws V1, V2 (not necessarily equal) and
      Phi = (phi1 + phi2)/2 = [h(A1) + h(A2)]/2 - h(N1) - h(N2) + h(Z),
      A1 = V1 + aV2 + Z, A2 = V2 + bV1 + Z, N1 = aV2 + Z, N2 = bV1 + Z, a = b = sqrt(g).
    Target T(g) = (1/4) log2 max{1/g, K^2}; Claim 3 says Gaussian HK is beaten at high SNR iff Phi > T for some law.
    Benchmarks: symmetric Gaussian V gives (1/2) log2 K; V1 = 0, V2 ~ N(0, s -> inf) gives (1/4) log2(1/g).
    Laws: V_i = d_i * U_i + N(0, s_i), U_i uniform on M_i equispaced centred points (PAM + Gaussian dither).
    v2 bug (offset_check_v2_BUGGY_dedupe.log): np.unique on rounded means dropped multiplicities, giving spurious Phi > T.
    Entropies: Gaussian-mixture densities integrated (trapezoid) on the union of local grids around each component."""
import itertools, numpy as np
from scipy.optimize import minimize
LN2 = np.log(2); hZ = 0.5*np.log2(2*np.pi*np.e)
def part_A():
    for g in [0.01, 0.05, 0.1, 0.3, 0.5, 0.8]:
        K = (1+g)**2/(4*g); xs = np.linspace(0, 1, 401); X, Y = np.meshgrid(xs, xs)
        lA = np.log(X + Y*(1-X)/g + 1e-300); lB = np.log(Y + X*(1-Y)/g + 1e-300)
        vals = [np.max(lam*lB + (1-lam)*lA) for lam in np.linspace(0, 1, 2001)]
        print(f"(A) g={g}: min_lam max = {np.exp(min(vals)):.6f}  vs sqrt(max(1/g,K^2)) = {np.sqrt(max(1/g, K**2)):.6f}", flush=True)
def hmix(means, var):
    """entropy (bits) of the equal-weight mixture of N(m, var) over the list `means` (with multiplicity).
    Coincident means (within 1e-9 sd) are merged with their weights summed."""
    sd = np.sqrt(var); means = np.sort(np.asarray(means, float))
    groups, wts = [means[0]], [1]
    for m in means[1:]:
        if m - groups[-1] <= 1e-9*sd: wts[-1] += 1
        else: groups.append(m); wts.append(1)
    groups = np.array(groups); wts = np.array(wts, float)/len(means)
    grid = np.unique(np.concatenate([np.linspace(m - 12*sd, m + 12*sd, 1201) for m in groups]))
    dens = np.zeros_like(grid)
    for m, w in zip(groups, wts): dens += w*np.exp(-(grid - m)**2/(2*var))/np.sqrt(2*np.pi*var)
    f = np.where(dens > 1e-300, -dens*np.log(np.maximum(dens, 1e-300)), 0.0)
    return np.trapezoid(f, grid)/LN2
def Phi(g, M1, d1, s1, M2, d2, s2):
    a = np.sqrt(g); c1 = (np.arange(M1) - (M1-1)/2)*d1; c2 = (np.arange(M2) - (M2-1)/2)*d2
    hA1 = hmix((c1[:, None] + a*c2[None, :]).ravel(), 1 + s1 + g*s2)
    hA2 = hmix((c2[:, None] + a*c1[None, :]).ravel(), 1 + s2 + g*s1)
    hN1 = hmix(a*c2, 1 + g*s2); hN2 = hmix(a*c1, 1 + g*s1)
    return 0.5*(hA1 + hA2) - hN1 - hN2 + hZ
def part_B():
    rng = np.random.default_rng(1)
    for g in [0.05, 0.1, 0.15, 0.2, 0.3, 0.4, 0.6]:
        K = (1+g)**2/(4*g); T = 0.25*np.log2(max(1/g, K**2))
        best = (-np.inf, None)
        for M1, M2 in [(1, 1), (1, 2), (2, 2), (1, 3), (2, 3), (3, 3), (1, 4), (2, 4), (4, 4)]:
            for _ in range(5):
                z0 = rng.uniform([-1, -3, -1, -3], [4, 4, 4, 4])     # log d1, log s1, log d2, log s2
                f = lambda z: -Phi(g, M1, np.exp(min(z[0], 9)), np.exp(min(z[1], 9)), M2, np.exp(min(z[2], 9)), np.exp(min(z[3], 9)))
                r = minimize(f, z0, method='Nelder-Mead', options=dict(xatol=1e-4, fatol=1e-8, maxiter=600))
                if -r.fun > best[0]: best = (-r.fun, (M1, M2, *np.exp(np.minimum(r.x, 9))))
        M1, M2, d1, s1, d2, s2 = best[1]
        print(f"(B) g={g}: T = {T:.5f} [Gauss-sym {0.5*np.log2(K):.5f}, one-sided {0.25*np.log2(1/g):.5f}]; best Phi = {best[0]:.5f} "
              f"(M1={M1}, d1={d1:.3g}, s1={s1:.3g}; M2={M2}, d2={d2:.3g}, s2={s2:.3g}); T - best = {T - best[0]:+.2e}", flush=True)
if __name__ == "__main__":
    part_A(); part_B()
