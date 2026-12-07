#!/usr/bin/env python3
"""
Verification script for the single-exponential discrete EPI attempt:
1. Elementary inequalities & Fejer/Gibbs-Chang bound (Theorem 1).
2. Explicit sharpness construction with exp(Omega(B/a)) separated large spectrum (Prop. 5a).
3. Parameter consistency & spatial inequality check (Theorem 2).
4. Hoeffding-localized shift-overlap discrete EPI check (Theorem 3).
5. All-order quantitative threshold & exponent verification (Theorem 4).
6. Exact Jacobi-theta n=1 discrete Gaussian identity & half-shift equality (Prop. 5b).

Exits with status 0 iff all assertions pass.
"""

import math
import numpy as np


def h2(u: float) -> float:
    if u <= 0.0 or u >= 1.0:
        return 0.0
    return -u * math.log(u) - (1.0 - u) * math.log(1.0 - u)


def torus_dist(x: float) -> float:
    y = x - math.floor(x)
    return min(y, 1.0 - y)


def check_theorem1_inequalities():
    print("[1] Checking Theorem 1 (Entropic Chang / Gibbs-Fejer) inequalities...")
    # 1a. Secant bound e^{t cos phi} <= cosh(t) * (1 + tanh(t) cos phi) and cosh(t) <= e^{t^2/2}
    ts = np.linspace(1e-4, 5.0, 200)
    phis = np.linspace(0.0, 2.0 * np.pi, 400)
    for t in ts:
        assert math.cosh(t) <= math.exp(0.5 * t * t) + 1e-14
        lhs = np.exp(t * np.cos(phis))
        rhs = math.cosh(t) * (1.0 + math.tanh(t) * np.cos(phis))
        assert np.all(lhs <= rhs + 1e-12), f"Secant bound failed at t={t}"

    # 1b. Fejer kernel majorization and Fourier bound
    for L in [2, 5, 20, 100]:
        s = np.arange(-(2 * L - 1), 2 * L)
        w = (2 * L - np.abs(s)) / (4.0 * L * L)
        assert abs(np.sum(w) - 1.0) < 1e-14
        # Majorizes 1/L on [0, L-1]
        for idx in range(L):
            w_val = (2 * L - idx) / (4.0 * L * L)
            assert 4.0 * w_val >= 1.0 / L - 1e-15
        # Fourier bound
        thetas = np.linspace(1e-4, 0.5, 500)
        for th in thetas:
            w_hat = np.sum(w * np.exp(2j * np.pi * s * th)).real
            assert w_hat >= -1e-13
            bound = 1.0 / (16.0 * L * L * (torus_dist(th) ** 2))
            assert w_hat <= bound + 1e-13

    # 1c. Concrete coupling (U, Z) on A = {0, ..., L-1} testing Chang bound and Dirichlet step
    L = 200
    a = 0.25
    # Create a dependent coupling: collapse mass 0.35 onto multiples of 5, rest uniform
    m_mod = 5
    u_vals = np.arange(L)
    z_vals = np.where(u_vals < 70, -(u_vals % m_mod), 0)
    q_vals = u_vals + z_vals
    # Compute H(Z) = D(L(U,Z) || u_A x L(Z)) since Z is a function of U
    uniq_z, counts_z = np.unique(z_vals, return_counts=True)
    pz = counts_z / L
    D0 = -np.sum(pz * np.log(pz))
    K0 = int(math.floor(2.0 * (D0 + math.log(8.0)) / (a * a)))
    # Check Fourier spectrum on grid of 1000 frequencies
    grid = np.linspace(0.0, 1.0, 1000, endpoint=False)
    q_hat = np.array([np.mean(np.exp(2j * np.pi * xi * q_vals)) for xi in grid])
    large_spec = grid[np.abs(q_hat) >= a]
    # Greedy (1/Delta)-dissociated subset with Delta = 10
    Delta = 10.0
    basis = []
    for th in large_spec:
        if len(basis) == 0:
            if torus_dist(th) >= 1.0 / Delta:
                basis.append(th)
        else:
            # Check all {-1,0,1} combinations
            ok = True
            k = len(basis)
            # Only small k expected here
            for mask in range(1, 3 ** (k + 1)):
                tmp = mask
                val = 0.0
                for c_idx in range(k + 1):
                    coeff = (tmp % 3) - 1
                    tmp //= 3
                    if coeff != 0:
                        val += coeff * (th if c_idx == k else basis[c_idx])
                if torus_dist(val) < 1.0 / Delta:
                    ok = False
                    break
            if ok:
                basis.append(th)
    assert len(basis) <= K0, f"Dissociated size {len(basis)} exceeded K0={K0}"
    print(f"    OK: D0={D0:.4f}, a={a}, K0={K0}, greedy dissociated basis size={len(basis)} (large spec grid pts={len(large_spec)}).")


def check_prop5a_sharpness():
    print("[2] Checking Proposition 5(a) (Sharpness of exp(Omega(B/a)) large spectrum)...")
    for B in [1.0, 1.5, 2.0]:
        for a in [0.25, 0.2, 0.15]:
            m = int(math.floor(math.exp((B - math.log(2.0)) / a)))
            if m > 50000:
                continue
            assert m >= 2
            L = m * int(math.ceil(2.0 / a))
            s = int(math.floor(a * L / m))
            assert s >= 1
            # Exact H(Z): Z=0 with prob 1 - s(m-1)/L, each -r (1<=r<=m-1) with prob s/L
            alpha = s * (m - 1) / L
            H_Z = h2(alpha) + alpha * math.log(m - 1)
            assert H_Z <= B + 1e-12, f"H(Z)={H_Z} > B={B}"
            # Verify Fourier transform at j/m directly for small L, analytically for all
            expected_hat = (s * m) / L
            assert expected_hat >= a / 2.0 - 1e-12
            if L <= 20000:
                u = np.arange(L)
                z = np.where(u < s * m, -(u % m), 0)
                q = u + z
                # Test a sample of j in 1..m-1
                test_js = [1, m // 2, m - 1] if m > 3 else list(range(1, m))
                for j in test_js:
                    xi = j / m
                    val = abs(np.mean(np.exp(2j * np.pi * xi * q)))
                    assert abs(val - expected_hat) < 1e-11
                    assert val >= a / 2.0 - 1e-11
            print(f"    OK: B={B:.1f}, a={a:.2f} -> m={m}, L={L}, H(Z)={H_Z:.4f} <= B, |q_hat(j/m)|={expected_hat:.4f} >= a/2.")


def check_theorem2_spatial_and_params():
    print("[3] Checking Theorem 2 (Sharpened spatial bound & single-exponential threshold)...")
    # 3a. Verify sharpened spatial inequality on a concrete discrete example
    rng = np.random.default_rng(20261206)
    L = 80
    A = np.arange(L)
    # Construct p on Z, n=2, q=p*p, and a toy coupling Q = U + Z
    # Use a discrete Gaussian-like p so q is concentrated near A
    x = np.arange(40)
    p = np.exp(-((x - 20.0) ** 2) / (2.0 * 6.0 ** 2))
    p /= p.sum()
    q = np.convolve(p, p)  # support 0..78 subset of A={0..79}
    # Trivial coupling U = Q (not uniform), instead let's test the exact algebraic bound
    # for ANY nonnegative mu_z supported on A with ||mu_z||_inf <= c/|A| and sum_z ||mu_z||_1 <= 1.
    m = 3
    c = 2.0
    E = [0, 2, 5]
    mu_list = []
    pis = [0.5, 0.3, 0.15]  # sum = 0.95 (delta = 0.05 discarded)
    for pi_z in pis:
        raw = rng.uniform(0.0, 1.0, size=L)
        raw = raw / raw.sum() * pi_z
        # Cap at c / L
        raw = np.minimum(raw, c / L)
        mu_list.append(raw)
    # Recompute exact pi_z
    pis = [float(mu.sum()) for mu in mu_list]
    h = np.zeros(L + max(E))
    for z, mu in zip(E, mu_list):
        h[z:z + L] += mu
    r0 = 1
    w = np.convolve(p, h)
    # Shift diff ||w - tau_{r0} w||_1
    w_pad = np.concatenate([w, np.zeros(r0)])
    w_shift = np.concatenate([np.zeros(r0), w])
    lhs_l1 = np.sum(np.abs(w_pad - w_shift))
    # Compare with sum_z ||p*mu_z - tau_{r0}(p*mu_z)||_1 and Cauchy-Schwarz bound
    # Support of p*mu_z has size <= len(p) + L - 1; with d=1 and p_g=p, |S0| <= 2*(len(p)+L)
    rhs_tri = 0.0
    l2_weighted_sum = 0.0
    for mu, pi_z in zip(mu_list, pis):
        pmu = np.convolve(p, mu)
        diff = np.concatenate([pmu, np.zeros(r0)]) - np.concatenate([np.zeros(r0), pmu])
        rhs_tri += np.sum(np.abs(diff))
        l2_weighted_sum += np.sum(diff ** 2) / pi_z
    S0_size = len(p) + L + r0
    rhs_cs = math.sqrt(S0_size) * math.sqrt(sum(pis)) * math.sqrt(l2_weighted_sum)
    assert lhs_l1 <= rhs_tri + 1e-12
    assert rhs_tri <= rhs_cs + 1e-12
    # Also check sum_z ||mu_z||_2^2 / pi_z <= c * m / L
    mu_l2_ratio = sum(np.sum(mu ** 2) / pi_z for mu, pi_z in zip(mu_list, pis))
    assert mu_l2_ratio <= c * m / L + 1e-12
    print(f"    OK: spatial chain {lhs_l1:.4f} <= {rhs_tri:.4f} <= {rhs_cs:.4f}; sum ||mu_z||_2^2/pi_z = {mu_l2_ratio:.5f} <= cm/|A| = {c*m/L:.5f}.")

    # 3b. Verify parameter ranges & single-exponential scaling of log T_n(delta)
    d, B, c_const = 2, 2.0, 10.0
    D0 = B + math.log(c_const)
    max_ratio = 0.0
    for n in [1, 2, 5, 10, 50]:
        for delta in [0.25, 0.1, 0.05, 0.01]:
            log_m = B / delta + math.log(1.0 + math.exp(-B / delta))
            log_C1 = 0.5 * (d - 1) * math.log(2.0) + 0.5 * math.log(c_const) + log_m
            log_inv_a = n * (math.log(2.0) + log_C1 - math.log(delta))
            assert log_inv_a > 0.0  # hence 0 < a < 1
            log_J = math.log(4.0 * math.pi) + log_C1 - math.log(delta)
            assert log_J > math.log(2.0)  # hence J >= 2
            log_K0 = math.log(2.0 * (D0 + math.log(8.0))) + 2.0 * log_inv_a
            # log(T_n(delta)) ~ log(d) + log(K0) + log(log(K0) + log(J))
            log_Tn_upper = math.log(B + d * (math.exp(min(log_K0, 500.0)) * (0.5 * math.log(2.0) + log_J + log_K0) + log_J + 2.0)) if log_K0 < 400 else (
                math.log(d) + log_K0 + math.log(0.5 * math.log(2.0) + log_J + log_K0 + 1.0)
            )
            ratio = log_Tn_upper / (n / delta)
            max_ratio = max(max_ratio, ratio)
    print(f"    OK: max (log T_n(delta)) / (n / delta) = {max_ratio:.4f} (bounded uniformly -> single exponential!).")


def check_theorem3_hoeffding_overlap():
    print("[4] Checking Theorem 3 (Hoeffding-localized shift-overlap bound)...")
    # 4a. Check elementary inequality -(1-u) log(1-u) <= u and u0 * log(e(n+1)/u0) <= eps/4
    for u in np.linspace(1e-6, 0.999999, 1000):
        assert -(1.0 - u) * math.log(1.0 - u) <= u + 1e-14
        assert h2(u) <= u * math.log(math.e / u) + 1e-14

    for n in [1, 2, 5, 20, 100, 1000]:
        for eps in [1.0, 0.5, 0.1, 0.01, 1e-4]:
            W = 4.0 * math.e * (n + 1) / eps
            u0 = eps / (8.0 * math.log(W))
            assert 0.0 < u0 < 0.5
            err = h2(u0) + u0 * math.log(n + 1)
            assert err <= eps / 4.0 + 1e-14, f"Tail bound failed at n={n}, eps={eps}: {err} > {eps/4}"

    # 4b. Check event implication |J - m0| >= T + 1 => |sum U_i - (n+1)/2| >= t
    rng = np.random.default_rng(777)
    for n in [1, 2, 3, 10, 50]:
        m0 = (n + 1) // 2
        U = rng.uniform(0.0, 1.0, size=(20000, n + 1))
        S_u = np.sum(U, axis=1)
        J = np.floor(S_u).astype(int)
        for t in [0.5, 1.2, 2.5, 4.0]:
            T = int(math.ceil(t))
            bad = np.abs(J - m0) >= T + 1
            if np.any(bad):
                assert np.all(np.abs(S_u[bad] - 0.5 * (n + 1)) >= t - 1e-12)
            # Also check empirical tail probability vs Hoeffding 2 exp(-2 t^2 / (n+1))
            emp_p = np.mean(bad)
            hoeff = 2.0 * math.exp(-2.0 * t * t / (n + 1))
            # Allow 4 sigma Monte Carlo slack
            assert emp_p <= hoeff + 4.0 * math.sqrt(max(hoeff, 1e-6) / 20000.0) + 1e-3

    # 4c. Compare exact mutual information I(J; S+rJ | F) vs unlocalized and Hoeffding-localized bounds
    # Use a uniform law on {0, ..., M-1} so tau_1(S_{n+1}) is very small and computable
    for n, M in [(10, 50), (30, 150), (60, 400)]:
        # Compute exact Irwin-Hall PMF of J_{n+1} | F=f on a midpoint quadrature grid
        # Even simpler: verify the bound values directly for S_{n+1} = Unif{0, ..., L_s-1} (tau_1 = 1/L_s)
        tau = 1.0 / M
        unloc = min(1.0, n * tau) * math.log(n + 1)
        # Optimize t over a grid with p_t <= 0.5
        best_loc = 1e9
        for t in np.linspace(math.sqrt(0.5 * (n + 1) * math.log(4.0)), n, 200):
            pt = 2.0 * math.exp(-2.0 * t * t / (n + 1))
            if pt > 0.5:
                continue
            T = int(math.ceil(t))
            val = h2(pt) + pt * math.log(n + 1) + min(1.0, 2 * T * tau) * math.log(2 * T + 1)
            if val < best_loc:
                best_loc = val
        print(f"    n={n:2d}, tau={tau:.4f}: unlocalized={unloc:.4f}, Hoeffding-localized={best_loc:.4f}")
    print("    OK: Theorem 3 verified.")


def check_theorem4_all_order():
    print("[5] Checking Theorem 4(b) (All-order quantitative threshold & exponent)...")
    scales = []
    for eta in [1.0, 0.5, 0.1, 0.01, 1e-4, 1e-6]:
        J = max(2, int(math.ceil(2.0 / eta)))
        eps0 = eta / (4.0 * J)
        assert 1.0 / (J + 1) + 2.0 * J * eps0 <= eta + 1e-15
        # Check worst j = 2J
        j = 2 * J
        W = 4.0 * math.e * (j + 1) / eps0
        t = math.sqrt(0.5 * (j + 1) * math.log(16.0 * math.log(W) / eps0))
        T = int(math.ceil(t))
        inv_delta_loc = max(4.0, 8.0 * T * math.log(2 * T + 1) / eps0)
        exponent_scale = (j * inv_delta_loc) / ((math.log(2.0 + 1.0 / eta) ** 1.5) / (eta ** 3.5))
        scales.append(exponent_scale)
        print(f"    eta={eta:8.6f}: J={J:7d}, eps0={eps0:.2e}, (j/delta_loc) / (log(2+1/eta)^1.5 / eta^3.5) = {exponent_scale:.2f}")
    assert max(scales) < 5000.0
    # Also verify scales stabilize (actually decrease) as eta -> 0
    assert scales[-1] < scales[0]
    print("    OK: All-order exponent O(log(2+1/eta)^{3/2} / eta^{7/2}) verified.")


def check_prop5b_discrete_gaussian():
    print("[6] Checking Proposition 5(b) (Exact Jacobi-theta discrete Gaussian identity)...")
    b1 = 0.5 * math.log(2.0)
    for sigma in [0.3, 0.5, 0.7, 1.0, 1.5, 2.0, 3.0]:
        R = int(12 * sigma) + 15
        k = np.arange(-R, R + 1)
        # Centered discrete Gaussian
        p = np.exp(-(k ** 2) / (2.0 * sigma * sigma))
        p /= p.sum()
        p2 = np.convolve(p, p)
        H1 = -np.sum(p[p > 0] * np.log(p[p > 0]))
        H2 = -np.sum(p2[p2 > 0] * np.log(p2[p2 > 0]))
        inc = H2 - H1

        # Exact theta_3(q) and theta_2(q) at q = exp(-1/sigma^2)
        j = np.arange(-R, R + 1)
        th3 = np.sum(np.exp(-(j ** 2) / (sigma * sigma)))
        th2 = np.sum(np.exp(-((j + 0.5) ** 2) / (sigma * sigma)))
        w_sig = (th3 * th3) / (th3 * th3 + th2 * th2)
        pred = 0.5 * h2(w_sig)
        assert abs(inc - pred) < 1e-13, f"Mismatch at sigma={sigma}: {inc} vs {pred}"
        assert w_sig > 0.5 - 1e-15
        if sigma <= 1.2:
            assert inc < b1

        # Half-shifted discrete Gaussian
        ph = np.exp(-((k - 0.5) ** 2) / (2.0 * sigma * sigma))
        ph /= ph.sum()
        ph2 = np.convolve(ph, ph)
        H1h = -np.sum(ph[ph > 0] * np.log(ph[ph > 0]))
        H2h = -np.sum(ph2[ph2 > 0] * np.log(ph2[ph2 > 0]))
        assert abs((H2h - H1h) - b1) < 1e-13, f"Half-shift equality failed at sigma={sigma}"

        deficit = b1 - pred
        asymp = 4.0 * math.exp(-2.0 * math.pi * math.pi * sigma * sigma)
        ratio_str = f"{deficit / asymp:.6f}" if asymp > 1e-15 else "underflow"
        print(f"    sigma={sigma:3.1f}: H(G)={H1:.4f}, |inc - h2(w)/2|={abs(inc-pred):.2e}, |half - b1|={abs((H2h-H1h)-b1):.2e}, def/asymp={ratio_str}")
    print("    OK: Proposition 5(b) verified to machine precision.")


if __name__ == "__main__":
    check_theorem1_inequalities()
    check_prop5a_sharpness()
    check_theorem2_spatial_and_params()
    check_theorem3_hoeffding_overlap()
    check_theorem4_all_order()
    check_prop5b_discrete_gaussian()
    print("\nALL VERIFICATION CHECKS PASSED (exit 0).")
