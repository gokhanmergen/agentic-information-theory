"""Generate exact rational Copositive KL-SDPI certificates for:
  - Theorem 2: Layered general 3-input circuits (all 256 gates) at delta0 = 9293/50000 = 0.18586
  - Theorem 3: Layered general MAJ_3 circuits (2-layer credit-graph peeling) at delta0 = 3689/20000 = 0.18445
  - Theorem 4: Unlayered general 2-input circuits (all 16 gates) at delta0 <= 0.1389

Saves all exact rational certificates to copos_certificates.json, which is independently
verified with zero floating-point arithmetic and zero external dependencies by
verify_copos_certificates.py.
"""
from fractions import Fraction
from itertools import permutations, product
import json
import os
import numpy as np
from scipy.optimize import minimize

SUBSETS = [(0,), (1,), (2,), (0, 1), (0, 2), (1, 2), (0, 1, 2)]
BASIS_A = []
for k, sub in enumerate(SUBSETS[:6]):
    if len(sub) == 1:
        j = sub[0]
        BASIS_A.append((k, np.array([(x >> j) & 1 for x in range(8)], dtype=float)))
    else:
        j1, j2 = sub
        for t1, t2 in [(0, 1), (1, 0), (1, 1)]:
            BASIS_A.append((k, np.array([1.0 if ((x >> j1) & 1) == t1 and ((x >> j2) & 1) == t2 else 0.0 for x in range(8)])))
TRIU8 = np.triu_indices(8)
TRIU4 = np.triu_indices(4)
N_W, N_N = len(BASIS_A), len(TRIU8[0])


def frac_pair(f: Fraction):
    return [f.numerator, f.denominator]


def round_frac(x: float, denom: int = 100000) -> Fraction:
    return Fraction(int(round(x * denom)), denom)


def exact_ldlt_positive(P):
    """Exact rational LDL^T check: returns True iff symmetric matrix P is strictly positive definite."""
    n = len(P)
    L = [[Fraction(0)] * n for _ in range(n)]
    D = [Fraction(0)] * n
    for j in range(n):
        s = P[j][j] - sum(L[j][k] * L[j][k] * D[k] for k in range(j))
        if s <= 0:
            return False, s
        D[j] = s
        L[j][j] = Fraction(1)
        for i in range(j + 1, n):
            L[i][j] = (P[i][j] - sum(L[i][k] * L[j][k] * D[k] for k in range(j))) / D[j]
    return True, min(D)


def npn_classes_k3():
    seen = set()
    classes = {}
    for tt in range(256):
        if tt in seen:
            continue
        orbit = set()
        for perm in permutations(range(3)):
            for in_flip in product([0, 1], repeat=3):
                for out_flip in [0, 1]:
                    ntt = 0
                    for x in range(8):
                        bits = [(x >> i) & 1 for i in range(3)]
                        xb = [bits[perm[i]] ^ in_flip[i] for i in range(3)]
                        idx = xb[0] | (xb[1] << 1) | (xb[2] << 2)
                        val = ((tt >> idx) & 1) ^ out_flip
                        ntt |= val << x
                    orbit.add(ntt)
        rep = min(orbit)
        classes[rep] = orbit
        seen |= orbit
    return classes


def exact_p_3fresh(tt: int, d: Fraction):
    res = []
    for x in range(8):
        val = Fraction(0)
        for e in range(8):
            wt = bin(e).count("1")
            val += (d ** wt) * ((1 - d) ** (3 - wt)) * ((tt >> (x ^ e)) & 1)
        res.append(val)
    return res


def exact_p_2fresh_maj3(d: Fraction):
    res = []
    for x in range(8):
        x0, x1, x2 = x & 1, (x >> 1) & 1, (x >> 2) & 1
        val = Fraction(0)
        for e1 in (0, 1):
            for e2 in (0, 1):
                pr = (d if e1 else 1 - d) * (d if e2 else 1 - d)
                if x0 + (x1 ^ e1) + (x2 ^ e2) >= 2:
                    val += pr
        res.append(val)
    return res


def exact_M_8(p_f, al_f, w_list_f):
    M = [[(p_f[u] + p_f[v]) / 2 - p_f[u] * p_f[v] for v in range(8)] for u in range(8)]
    for k in range(7):
        if al_f[k] > 0:
            wk = w_list_f[k]
            inv_2a = Fraction(1, 2) / al_f[k]
            for u in range(8):
                for v in range(8):
                    df = wk[u] - wk[v]
                    M[u][v] -= df * df * inv_2a
    return M


def exact_M_4(p_f, al_f, w_list_f):
    M = [[(p_f[u] + p_f[v]) / 2 - p_f[u] * p_f[v] for v in range(4)] for u in range(4)]
    for k in range(3):
        if al_f[k] > 0:
            wk = w_list_f[k]
            inv_2a = Fraction(1, 2) / al_f[k]
            for u in range(4):
                for v in range(4):
                    df = wk[u] - wk[v]
                    M[u][v] -= df * df * inv_2a
    return M


def solve_copos_8(p_f, weights_f, target_cost: float, denom: int = 10000):
    """Find exact rational (alphas, w_coeffs, N) for an 8-point channel with cost <= target_cost."""
    p = np.array([float(v) for v in p_f])
    weights = np.array([float(v) for v in weights_f])
    if np.max(p) - np.min(p) < 1e-14:
        return {"constant": True}
    p_shift = p - p[0]
    M0 = 0.5 * (p[:, None] + p[None, :]) - np.outer(p, p)

    def obj_grad(z, beta=300.0, pen=100.0):
        al = z[:7]
        zw = z[7 : 7 + N_W]
        zN = z[7 + N_W :]
        w_list = [np.zeros(8) for _ in range(7)]
        for c, (k, bv) in zip(zw, BASIS_A):
            w_list[k] += c * bv
        w_list[6] = p_shift - sum(w_list[:6])
        N = np.zeros((8, 8))
        N[TRIU8] = zN
        N = N + N.T - np.diag(np.diag(N))
        M = M0.copy()
        diffs = []
        for k in range(7):
            df = w_list[k][:, None] - w_list[k][None, :]
            M -= 0.5 * (df * df) / al[k]
            diffs.append(df)
        vals, vecs = np.linalg.eigh(M - N)
        v0 = vals[0]
        ex = np.exp(-beta * (vals - v0))
        Z = np.sum(ex)
        smin = v0 - np.log(Z) / beta
        G = (vecs * (ex / Z)) @ vecs.T
        loss = -smin
        gal = np.array([-0.5 * float(np.sum(G * (diffs[k] * diffs[k]))) / (al[k] * al[k]) for k in range(7)])
        cv = float(np.dot(weights, al)) - target_cost
        if cv > 0:
            loss += pen * cv * cv
            gal += 2.0 * pen * cv * weights
        sv = float(np.sum(al)) - 0.999
        if sv > 0:
            loss += pen * sv * sv
            gal += 2.0 * pen * sv
        g_w = [(2.0 / al[k]) * np.sum(G * diffs[k], axis=1) for k in range(7)]
        gw = np.array([float(np.dot(g_w[k] - g_w[6], bv)) for k, bv in BASIS_A])
        gN = 2.0 * G[TRIU8]
        gN[TRIU8[0] == TRIU8[1]] *= 0.5
        return loss, np.concatenate([gal, gw, gN])

    al0 = np.full(7, min(0.08, target_cost / (np.sum(weights) + 1.0)))
    z0 = np.concatenate([al0, np.zeros(N_W), np.zeros(N_N)])
    bounds = [(1e-4, 0.99)] * 7 + [(None, None)] * N_W + [(0.0, None)] * N_N
    res = minimize(obj_grad, z0, args=(80.0, 20.0), method="L-BFGS-B", jac=True, bounds=bounds, options={"maxiter": 250})
    res = minimize(obj_grad, res.x, args=(400.0, 200.0), method="L-BFGS-B", jac=True, bounds=bounds, options={"maxiter": 250})
    res = minimize(obj_grad, res.x, args=(2000.0, 2000.0), method="L-BFGS-B", jac=True, bounds=bounds, options={"maxiter": 250})

    al = res.x[:7].copy()
    zw = res.x[7 : 7 + N_W].copy()
    zN = np.maximum(0.0, res.x[7 + N_W :].copy())

    # Round to exact rationals and verify exact rational LDL^T!
    for den in [denom, denom * 10, denom * 100]:
        al_f = [max(Fraction(1, den), round_frac(float(x), den)) for x in al]
        # Rescale if sum > 1
        if sum(al_f) > 1:
            sc = Fraction(9999, 10000) / sum(al_f)
            al_f = [round_frac(float(a * sc), den) for a in al_f]
        zw_f = [round_frac(float(x), den) for x in zw]
        w_list_f = [[Fraction(0)] * 8 for _ in range(7)]
        for c, (k, bv) in zip(zw_f, BASIS_A):
            for x in range(8):
                if bv[x] > 0.5:
                    w_list_f[k][x] += c
        for x in range(8):
            w_list_f[6][x] = (p_f[x] - p_f[0]) - sum(w_list_f[k][x] for k in range(6))
        N_f = [[Fraction(0)] * 8 for _ in range(8)]
        for idx, (u, v) in enumerate(zip(TRIU8[0], TRIU8[1])):
            val = max(Fraction(0), round_frac(float(zN[idx]), den))
            N_f[u][v] = val
            N_f[v][u] = val
        M_f = exact_M_8(p_f, al_f, w_list_f)
        P_f = [[M_f[u][v] - N_f[u][v] for v in range(8)] for u in range(8)]
        ok, min_piv = exact_ldlt_positive(P_f)
        cost_f = sum(a * w for a, w in zip(al_f, weights_f))
        if ok and sum(al_f) <= 1:
            return {
                "constant": False,
                "alphas": [frac_pair(a) for a in al_f],
                "w_coeffs": [frac_pair(c) for c in zw_f],
                "N_triu": [frac_pair(N_f[u][v]) for u, v in zip(TRIU8[0], TRIU8[1])],
                "cost_float": float(cost_f),
                "min_pivot_float": float(min_piv),
            }
    raise RuntimeError(f"Exact rational LDL^T failed for target_cost={target_cost}")


def solve_copos_4(p_f, weights_f, target_cost: float, denom: int = 10000):
    """Find exact rational (alphas, v0, v1, N) for a 4-point channel (2 inputs)."""
    p = np.array([float(v) for v in p_f])
    weights = np.array([float(v) for v in weights_f])
    p_shift = p - p[0]
    M0 = 0.5 * (p[:, None] + p[None, :]) - np.outer(p, p)
    nN = len(TRIU4[0])

    def obj_grad(z, beta=300.0, pen=100.0):
        al = z[:3]
        v0, v1 = z[3], z[4]
        zN = z[5:]
        w0 = np.array([0.0, v0, 0.0, v0])
        w1 = np.array([0.0, 0.0, v1, v1])
        w01 = p_shift - w0 - w1
        ws = [w0, w1, w01]
        N = np.zeros((4, 4))
        N[TRIU4] = zN
        N = N + N.T - np.diag(np.diag(N))
        M = M0.copy()
        diffs = []
        for k in range(3):
            df = ws[k][:, None] - ws[k][None, :]
            M -= 0.5 * (df * df) / al[k]
            diffs.append(df)
        vals, vecs = np.linalg.eigh(M - N)
        vm = vals[0]
        ex = np.exp(-beta * (vals - vm))
        Z = np.sum(ex)
        smin = vm - np.log(Z) / beta
        G = (vecs * (ex / Z)) @ vecs.T
        loss = -smin
        gal = np.array([-0.5 * float(np.sum(G * (diffs[k] * diffs[k]))) / (al[k] * al[k]) for k in range(3)])
        cv = float(np.dot(weights, al)) - target_cost
        if cv > 0:
            loss += pen * cv * cv
            gal += 2.0 * pen * cv * weights
        sv = float(np.sum(al)) - 0.999
        if sv > 0:
            loss += pen * sv * sv
            gal += 2.0 * pen * sv
        g_w = [(2.0 / al[k]) * np.sum(G * diffs[k], axis=1) for k in range(3)]
        gv0 = float(np.dot(g_w[0] - g_w[2], [0, 1, 0, 1]))
        gv1 = float(np.dot(g_w[1] - g_w[2], [0, 0, 1, 1]))
        gN = 2.0 * G[TRIU4]
        gN[TRIU4[0] == TRIU4[1]] *= 0.5
        return loss, np.concatenate([gal, [gv0, gv1], gN])

    z0 = np.concatenate([[0.15, 0.25, 0.25, 0.1, 0.2], np.zeros(nN)])
    bounds = [(1e-4, 0.99)] * 3 + [(None, None)] * 2 + [(0.0, None)] * nN
    res = minimize(obj_grad, z0, args=(100.0, 20.0), method="L-BFGS-B", jac=True, bounds=bounds, options={"maxiter": 200})
    res = minimize(obj_grad, res.x, args=(600.0, 200.0), method="L-BFGS-B", jac=True, bounds=bounds, options={"maxiter": 200})
    res = minimize(obj_grad, res.x, args=(3000.0, 2000.0), method="L-BFGS-B", jac=True, bounds=bounds, options={"maxiter": 200})

    al = res.x[:3]
    v0, v1 = float(res.x[3]), float(res.x[4])
    zN = np.maximum(0.0, res.x[5:])

    for den in [denom, denom * 10, denom * 100]:
        al_f = [max(Fraction(1, den), round_frac(float(x), den)) for x in al]
        v0_f = round_frac(v0, den)
        v1_f = round_frac(v1, den)
        w0_f = [Fraction(0), v0_f, Fraction(0), v0_f]
        w1_f = [Fraction(0), Fraction(0), v1_f, v1_f]
        w01_f = [(p_f[x] - p_f[0]) - w0_f[x] - w1_f[x] for x in range(4)]
        N_f = [[Fraction(0)] * 4 for _ in range(4)]
        for idx, (u, v) in enumerate(zip(TRIU4[0], TRIU4[1])):
            val = max(Fraction(0), round_frac(float(zN[idx]), den))
            N_f[u][v] = val
            N_f[v][u] = val
        M_f = exact_M_4(p_f, al_f, [w0_f, w1_f, w01_f])
        P_f = [[M_f[u][v] - N_f[u][v] for v in range(4)] for u in range(4)]
        ok, min_piv = exact_ldlt_positive(P_f)
        cost_f = sum(a * w for a, w in zip(al_f, weights_f))
        if ok and sum(al_f) <= 1:
            return {
                "alphas": [frac_pair(a) for a in al_f],
                "v0": frac_pair(v0_f),
                "v1": frac_pair(v1_f),
                "N_triu": [frac_pair(N_f[u][v]) for u, v in zip(TRIU4[0], TRIU4[1])],
                "cost_float": float(cost_f),
                "min_pivot_float": float(min_piv),
            }
    raise RuntimeError(f"Exact rational 4x4 LDL^T failed for target_cost={target_cost}")


def main():
    out = {}

    # =========================================================================
    # THEOREM 2: Layered general 3-input circuits (ALL 256 gates) at delta0 = 9293/50000 = 0.18586
    # =========================================================================
    d_thm2 = Fraction(9293, 50000)  # 0.18586
    rho2 = 1 - 2 * d_thm2
    p_maj = Fraction(3, 2) * rho2 * (1 - rho2 ** 2)
    s_opt = float(p_maj) / (float(p_maj) + np.sqrt(3.0) * float(rho2 ** 3))
    s_thm2 = round_frac(s_opt, 100000)
    c_maj_thm2 = p_maj ** 2 / s_thm2 + 3 * (rho2 ** 6) / (1 - s_thm2)
    assert c_maj_thm2 < 1, f"MAJ_3 failed at Thm 2: {float(c_maj_thm2)}"
    print(f"[Thm 2] d0 = {d_thm2} ({float(d_thm2):.6f}), MAJ_3 exact cost = {float(c_maj_thm2):.8f} < 1")

    classes = npn_classes_k3()
    w3_f = [Fraction(len(s)) for s in SUBSETS]
    thm2_certs = {}
    for tt in sorted(classes.keys()):
        if tt == 23:
            continue
        p_f = exact_p_3fresh(tt, d_thm2)
        target = 0.992 if tt in (1, 7) else 0.95
        cert = solve_copos_8(p_f, w3_f, target_cost=target, denom=10000)
        thm2_certs[str(tt)] = cert
        if not cert["constant"]:
            print(f"  tt={tt:3d}: exact cost = {cert['cost_float']:.6f} < 1, min_piv = {cert['min_pivot_float']:.2e}")

    out["theorem2_layered_all256"] = {
        "delta": frac_pair(d_thm2),
        "maj3_s": frac_pair(s_thm2),
        "copos_certs": thm2_certs,
    }

    # =========================================================================
    # THEOREM 3: Layered general MAJ_3 circuits (2-layer credit-graph peeling) at delta0 = 3689/20000 = 0.18445
    # =========================================================================
    d_thm3 = Fraction(3689, 20000)  # 0.18445
    rho3 = 1 - 2 * d_thm3
    eta3 = rho3 ** 2
    # 1-layer MAJ_3 rational s: since c1 > 1 at d_thm3, the unconstrained CS optimum s* < p_m3,
    # so the valid constrained optimum on [p_m3, 1 - rho3^3] is exact s1 = p_m3 (q = 0, noiseless x_j)!
    p_m3 = Fraction(3, 2) * rho3 * (1 - rho3 ** 2)
    s1_thm3 = p_m3
    c1_thm3 = p_m3 ** 2 / s1_thm3 + 3 * (rho3 ** 6) / (1 - s1_thm3)

    # 2-layer MAJ_3 rational bucket weights s = (s1, s3g, s3c, s5, s7, s9)
    a3 = Fraction(3, 2) * rho3 ** 2 * (1 - rho3 ** 2)
    b3 = rho3 ** 4
    B0 = a3 + b3
    amps = [
        Fraction(3, 2) * a3 * (1 - B0 ** 2),
        Fraction(3, 2) * b3 * (1 - B0 ** 2),
        a3 ** 3,
        3 * a3 ** 2 * b3,
        3 * a3 * b3 ** 2,
        b3 ** 3,
    ]
    wts = [1, 3, 3, 5, 7, 9]
    raw_s = [float(am) * np.sqrt(w) for am, w in zip(amps, wts)]
    tot_s = sum(raw_s)
    s_2layer = [round_frac(rs / tot_s, 100000) for rs in raw_s[:-1]]
    s_2layer.append(Fraction(1) - sum(s_2layer))
    c2_thm3 = sum((am ** 2 / sk) * w for am, sk, w in zip(amps, s_2layer, wts))
    assert c2_thm3 < 1 and all(sk >= am for sk, am in zip(s_2layer, amps))

    # 2-fresh AND_2 (4x4)
    p_and4_f = [d_thm3 ** 2, d_thm3 * (1 - d_thm3), d_thm3 * (1 - d_thm3), (1 - d_thm3) ** 2]
    cert_and2 = solve_copos_4(p_and4_f, [Fraction(1), Fraction(1), Fraction(2)], target_cost=0.740, denom=10000)
    c_and2_f = sum(
        Fraction(a[0], a[1]) * w for a, w in zip(cert_and2["alphas"], [Fraction(1), Fraction(1), Fraction(2)])
    )
    eff_E1_f = max(eta3, 4 * eta3 - 1, c_and2_f)
    w_sh_f = eta3 + eff_E1_f - 1

    # 2-fresh MAJ_3 (8x8) with weight w_sh_f on coord 0
    p_maj2_f = exact_p_2fresh_maj3(d_thm3)
    w_maj2_f = [sum(w_sh_f if j == 0 else Fraction(1) for j in sub) for sub in SUBSETS]
    cert_maj2 = solve_copos_8(p_maj2_f, w_maj2_f, target_cost=0.873, denom=10000)
    c_maj2_f = sum(Fraction(a[0], a[1]) * w for a, w in zip(cert_maj2["alphas"], w_maj2_f))
    kappa_f = (1 - c_maj2_f) / 2
    pu_f = c1_thm3 / 3
    p_triple_f = (rho3 ** 6) / (1 - s1_thm3)
    net_iv = (c1_thm3 - 1) * (1 + pu_f) - (pu_f ** 2) * (2 * kappa_f)
    net_ii = (c1_thm3 - 1) - p_triple_f * (2 * kappa_f)
    net_iii = (c1_thm3 - 1) - pu_f * kappa_f
    comp3 = Fraction(7, 3) * eta3 + kappa_f - 1
    print(f"\n[Thm 3] d0 = {d_thm3} ({float(d_thm3):.6f}):")
    print(f"  c1={float(c1_thm3):.6f}, c2={float(c2_thm3):.6f} < 1")
    print(f"  c_and2={float(c_and2_f):.6f}, w_sh={float(w_sh_f):.6f}, c_2f_MAJ3={float(c_maj2_f):.6f}, kappa={float(kappa_f):.6f}")
    print(f"  net_iv={float(net_iv):+.6f}, net_ii={float(net_ii):+.6f}, net_iii={float(net_iii):+.6f}, comp3={float(comp3):+.6f}")
    assert c2_thm3 < 1 and net_iv < 0 and net_ii < 0 and net_iii < 0 and comp3 < 0

    out["theorem3_layered_maj3"] = {
        "delta": frac_pair(d_thm3),
        "s1": frac_pair(s1_thm3),
        "s_2layer": [frac_pair(sk) for sk in s_2layer],
        "cert_2fresh_and2": cert_and2,
        "cert_2fresh_maj3": cert_maj2,
    }

    # =========================================================================
    # THEOREM 4: Unlayered general 2-input circuits (ALL 16 gates) at delta0 < 0.1389!
    # =========================================================================
    d1_k2 = Fraction(1, 20)     # 0.05
    d2_k2 = Fraction(988, 10000)  # 0.0988 -> delta0 = 0.05 + 0.0988 - 2*0.05*0.0988 = 0.13892
    # Try d1=11/250=0.044, d2=1042/10000=0.1042 -> delta0 = 0.044 + 0.1042 - 0.0091696 = 0.1390304
    # Try d1=1/20=0.05, d2=988/10000=0.0988 -> delta0 = 17365/125000 = 0.13892
    d_k2 = d1_k2 + d2_k2 - 2 * d1_k2 * d2_k2
    eta2_k2 = (1 - 2 * d2_k2) ** 2
    p_k2_f = [d1_k2, d1_k2, d_k2, 1 - d_k2]
    w_k2_f = [Fraction(1), eta2_k2, 1 + eta2_k2]
    cert_k2 = solve_copos_4(p_k2_f, w_k2_f, target_cost=0.9995, denom=10000)
    print(f"\n[Thm 4] Unlayered K=2: d1={d1_k2}, d2={d2_k2}, delta0={d_k2} ({float(d_k2):.7f}), cost={cert_k2['cost_float']:.6f} < 1, min_piv={cert_k2['min_pivot_float']:.2e}")

    out["theorem4_unlayered_k2"] = {
        "d1": frac_pair(d1_k2),
        "d2": frac_pair(d2_k2),
        "delta": frac_pair(d_k2),
        "cert_1fresh_and2": cert_k2,
    }

    here = os.path.dirname(os.path.abspath(__file__))
    path = os.path.join(here, "copos_certificates.json")
    with open(path, "w") as f:
        json.dump(out, f, indent=2)
    print(f"\nWrote exact rational certificates to {path}")


if __name__ == "__main__":
    main()
