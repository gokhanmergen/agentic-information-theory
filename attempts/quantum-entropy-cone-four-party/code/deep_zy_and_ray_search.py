#!/usr/bin/env python3
"""
High-precision scale-invariant and homotopy search for:
1. Zhang-Yeung violation: minimize ZY(S) / (sum_i S(i) + eps) using:
   - Random starts across dims up to (4,4,4,4,4)
   - Warm-starts from F_1, F_2, F_3, F_4 violating states!
   - Homotopy (1-t)*F_k + t*ZY as t goes 0 -> 1!
   - Homotopy (1-t)*Ing + t*ZY as t goes 0 -> 1!
2. Matus (2007) infinite family M_s (s=2,3,4,5) violation!
3. Maximum violations of F_1, F_2, F_3, F_4 (normalized by sum of single-party entropies,
   and unnormalized) across dimensions!
4. Minimum normalized conic distance to Ray I and Ray II!
   Also compute the exact Linden-Winter ratio:
     (I(C:AB) - I(C:D)) / (I(A:C|B) + I(B:C|A) + I(A:B|D))
   Wait: on Ray I and Ray II, numerator = +2, denominator = 0 (ratio = +infty)!
   Wait: if numerator > 0 and denominator is small, how big can the ratio get?
"""
import glob
import time
import numpy as np
from scipy.optimize import minimize
from optimize_quantum_states import (
    entropy_and_grad, make_ingleton_vec, make_zy_vec
)

def optimize_ratio(num_w, den_w, dims, n_restarts=20, use_complex=True, maxiter=500, seed=0, init_states=None, den_eps=1e-4):
    """
    Minimize (num_w . S) / (den_w . S + den_eps) over 5-party pure states.
    By quotient rule:
      grad(N / D) = (D * grad N - N * grad D) / D^2 = grad( (num_w - (N/D) den_w) . S ) / D!
    Exact analytical gradient!
    """
    rng = np.random.default_rng(seed)
    D_dim = int(np.prod(dims))
    best_val = 1e9
    best_psi = None
    best_S = None

    def obj_and_grad(x):
        z = (x[:D_dim] + 1j * x[D_dim:]) if use_complex else x
        norm = np.linalg.norm(z)
        if norm < 1e-12:
            return 1e6, np.zeros_like(x)
        psi = (z / norm).reshape(dims)
        # First get S_vec with dummy zero weights? Even faster: compute S_vec & grad in ONE pass?
        # Wait: we need N/D before combining weights! Computing S_vec first takes 1/2 time, or compute two passes?
        # Let's just compute S_vec quickly, then call entropy_and_grad with effective weights!
        _, S_vec, _ = entropy_and_grad(psi, dims, np.zeros(15))
        N = float(np.dot(num_w, S_vec))
        Den = float(np.dot(den_w, S_vec)) + den_eps
        ratio = N / Den
        eff_w = (num_w - ratio * den_w) / Den
        _, _, g_tang = entropy_and_grad(psi, dims, eff_w)
        gz = (g_tang / norm).ravel()
        gx = np.concatenate([gz.real, gz.imag]) if use_complex else gz
        return ratio, gx

    starts = []
    if init_states is not None:
        for st in init_states:
            st = st / np.linalg.norm(st)
            if use_complex:
                starts.append(np.concatenate([st.real.ravel(), st.imag.ravel()]))
            else:
                starts.append(st.real.ravel())
    while len(starts) < n_restarts:
        x0 = rng.normal(size=2 * D_dim if use_complex else D_dim)
        x0 /= np.linalg.norm(x0)
        starts.append(x0)

    for x0 in starts:
        res = minimize(obj_and_grad, x0, jac=True, method='L-BFGS-B',
                       options={'maxiter': maxiter, 'ftol': 1e-13, 'gtol': 1e-9})
        x = res.x
        z = (x[:D_dim] + 1j * x[D_dim:]) if use_complex else x
        psi = (z / np.linalg.norm(z)).reshape(dims)
        _, S_vec, _ = entropy_and_grad(psi, dims, np.zeros(15))
        val = float(np.dot(num_w, S_vec)) / (float(np.dot(den_w, S_vec)) + den_eps)
        if val < best_val:
            best_val = val
            best_psi = psi.copy()
            best_S = S_vec.copy()
    return best_val, best_psi, best_S

def main():
    data = np.load("attempts/quantum-entropy-cone-four-party/code/cone_facets.npz")
    A_sig4 = data["A_sig4"]
    A_ing = data["A_ing"]
    A_zy = data["A_zy"]
    new_facets = data["new_facets"]

    # Denominator = sum of all 5 single-party entropies S(A)+S(B)+S(C)+S(D)+S(E)
    den_singletons = np.zeros(15)
    den_singletons[0] = 1; den_singletons[1] = 1; den_singletons[2] = 1; den_singletons[3] = 1; den_singletons[14] = 1

    v_zy = make_zy_vec()
    v_ing = make_ingleton_vec()

    # Load any saved F_k violating states to inspect them first!
    saved = sorted(glob.glob("attempts/quantum-entropy-cone-four-party/code/viol_F*.npy"))
    print(f"Found {len(saved)} saved F_k-violating states:")
    for path in saved:
        psi = np.load(path)
        _, S, _ = entropy_and_grad(psi, psi.shape, np.zeros(15))
        min_sw = float(np.min(A_sig4 @ S))
        min_ing = float(np.min(A_ing @ S))
        min_zy = float(np.min(A_zy @ S))
        min_nf = float(np.min(new_facets @ S))
        print(f"  {path.split('/')[-1]:35s} shape={psi.shape} | min_SSA/WM={min_sw:+.2e} | min_Ing={min_ing:+.6f} | min_NewFacet={min_nf:+.6f} | min_ZY={min_zy:+.6f}")

    # Test 1: Scale-invariant ZY / sum(S_i) minimization across dimensions!
    print("\n=== SCALE-INVARIANT ZHANG-YEUNG SEARCH: min ZY(S) / (sum S_i + 1e-4) ===")
    dim_list = [
        (2,2,2,2,2),
        (3,3,2,2,2),
        (3,3,3,2,2),
        (3,3,3,3,2),
        (3,3,3,3,3),
        (4,4,2,2,2),
        (4,4,3,3,2),
        (4,4,3,3,3),
        (4,4,4,4,2),
        (4,4,4,4,4),
    ]
    for dims in dim_list:
        t0 = time.time()
        D = int(np.prod(dims))
        n_rep = 25 if D <= 120 else (12 if D <= 300 else (6 if D <= 600 else 3))
        val, psi, S = optimize_ratio(v_zy, den_singletons, dims, n_restarts=n_rep, use_complex=True, maxiter=400, seed=777 + D)
        dt = time.time() - t0
        raw_zy = float(np.dot(v_zy, S))
        min_zy_all = float(np.min(A_zy @ S))
        min_ing_all = float(np.min(A_ing @ S))
        print(f"  dims={str(dims):16s} | min ZY/sumS = {val:+.8f} | raw ZY = {raw_zy:+.8f} | min_S5_ZY = {min_zy_all:+.8f} | min_Ing = {min_ing_all:+.6f} | {dt:.1f}s")
        if raw_zy < -1e-6 or min_zy_all < -1e-6:
            print("  *** ALARM!! POTENTIAL ZHANG-YEUNG VIOLATION!! ***")
            np.save(f"attempts/quantum-entropy-cone-four-party/code/viol_ZY_dims_{'_'.join(map(str,dims))}.npy", psi)

    # Test 2: Homotopy from F_k / Ingleton directly into ZY (for EVERY permutation of ZY on the saved states!)
    print("\n=== HOMOTOPY SEARCH FROM F_k-VIOLATING STATES TO ZY ===")
    for path in saved:
        psi0 = np.load(path)
        dims = psi0.shape
        _, S0, _ = entropy_and_grad(psi0, dims, np.zeros(15))
        # Find which of the 60 S_5-ZY inequalities is smallest on psi0, and also try the one matching the violated Ingleton!
        zy_vals = A_zy @ S0
        top_zy_idx = np.argsort(zy_vals)[:4]
        ing_vals = A_ing @ S0
        best_ing_idx = int(np.argmin(ing_vals))
        f_ing = A_ing[best_ing_idx].astype(np.float64)
        for zi in top_zy_idx:
            f_zy = A_zy[zi].astype(np.float64)
            psi_cur = psi0.copy()
            for t in [0.2, 0.5, 0.8, 0.95, 1.0]:
                w = (1.0 - t) * f_ing + t * f_zy
                _, psi_cur, S_cur = optimize_ratio(w, den_singletons, dims, n_restarts=1, use_complex=True, maxiter=300, init_states=[psi_cur])
            raw_zy = float(np.dot(f_zy, S_cur))
            if raw_zy < 1e-4:
                print(f"  {path.split('/')[-1]} -> ZY[{zi}]: final raw_ZY={raw_zy:+.8f}, sumS={float(np.dot(den_singletons, S_cur)):.4f}, min_Ing={float(np.min(A_ing @ S_cur)):+.6f}")
            if raw_zy < -1e-6:
                print("  *** ALARM!! HOMOTOPY FOUND ZHANG-YEUNG VIOLATION!! ***")
                np.save(f"attempts/quantum-entropy-cone-four-party/code/viol_ZY_homotopy_{zi}.npy", psi_cur)

    # Test 3: Check Linden-Winter violation directly!!
    # LW hypotheses: I(A:C|B) + I(B:C|A) + I(A:B|D) == 0
    # LW conclusion: I(C:D) - I(C:AB) >= 0  (violated by -2 on Ray I and Ray II!)
    # Let's minimize (I(C:D) - I(C:AB)) / (I(A:C|B) + I(B:C|A) + I(A:B|D) + eps) !
    # Wait: I(C:D) - I(C:AB) = (C+D-CD) - (C+AB-ABC) = D - AB - CD + ABC
    # And I(A:C|B) + I(B:C|A) + I(A:B|D) = (AB+BC-B-ABC) + (AB+AC-A-ABC) + (AD+BD-D-ABD)
    lw_concl = np.zeros(15)
    lw_concl[3] = 1; lw_concl[4] = -1; lw_concl[9] = -1; lw_concl[10] = 1
    lw_hyp = np.zeros(15)
    lw_hyp[0] = -1; lw_hyp[1] = -1; lw_hyp[3] = -1
    lw_hyp[4] = 2; lw_hyp[5] = 1; lw_hyp[6] = 1; lw_hyp[7] = 1; lw_hyp[8] = 1
    lw_hyp[10] = -2; lw_hyp[11] = -1

    rayI = data["rayI"]
    rayII = data["rayII"]
    print(f"\nSanity LW: RayI hyp={lw_hyp @ rayI}, concl={lw_concl @ rayI}; RayII hyp={lw_hyp @ rayII}, concl={lw_concl @ rayII}")
    print("=== SEARCHING FOR LINDEN-WINTER VIOLATION RATIO: min (I(C:D)-I(C:AB)) / (hyp + 0.01) ===")
    for dims in [(2,2,2,2,2), (3,3,2,2,2), (3,3,3,3,2), (3,3,3,3,3), (4,4,2,2,2), (4,4,3,3,2), (4,4,4,4,2)]:
        D = int(np.prod(dims))
        n_rep = 20 if D <= 120 else (10 if D <= 300 else 5)
        val, psi, S = optimize_ratio(lw_concl, lw_hyp, dims, n_restarts=n_rep, use_complex=True, maxiter=400, seed=555+D, den_eps=0.05)
        c_val = float(lw_concl @ S)
        h_val = float(lw_hyp @ S)
        ratio_exact = c_val / h_val if h_val > 1e-12 else 0.0
        min_nf = float(np.min(new_facets @ S))
        print(f"  dims={str(dims):16s} | concl={c_val:+.6f} | hyp={h_val:.6f} | concl/hyp={ratio_exact:+.6f} | min_NewFacet={min_nf:+.6f}")

if __name__ == '__main__':
    main()
