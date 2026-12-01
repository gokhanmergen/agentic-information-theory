"""
Cutting-plane Ingleton & Zhang-Yeung separation tester for (n, k, d = n-1)
exact-repair regenerating codes.
"""

import subprocess
import sys
import os
from fractions import Fraction
import numpy as np
from scipy.sparse import coo_matrix
from solve_restricted import RestrictedShannonLP

SCANNER = "attempts/regenerating-codes-exact-repair/code/scan_nonshannon"


def test_separation(prefix: str, m_targets: int, w_alpha: float, w_beta: float, mode: str = "ing", max_rounds: int = 15, restarts: int = 2000):
    lp = RestrictedShannonLP(prefix)
    base_res = lp.minimize_linear(w_alpha, w_beta)
    base_obj = float(base_res.fun)
    base_a, base_b = float(base_res.x[lp.node_id]), float(base_res.x[lp.edge_id])
    print(f"\n[{os.path.basename(prefix)}] dir=({w_alpha}, {w_beta}) mode={mode}:")
    print(f"  Shannon base: obj={base_obj:.10f} ({Fraction(base_obj).limit_denominator(10000)}), (a,b)=({Fraction(base_a).limit_denominator(10000)}, {Fraction(base_b).limit_denominator(10000)})", flush=True)

    extra_rows = []  # list of (cols, vals)
    extra_meta = []  # list of (A, B, C, D)
    seen_keys = set()
    cur_res = base_res
    h_bin = prefix + f"_{mode}_h.bin"
    out_txt = prefix + f"_{mode}_viols.txt"

    for rnd in range(1, max_rounds + 1):
        cur_res.x.astype(np.float64).tofile(h_bin)
        proc = subprocess.run(
            [SCANNER, prefix, str(m_targets), h_bin, mode, out_txt, str(restarts)],
            capture_output=True, text=True, check=True
        )
        msg = proc.stdout.strip()
        new_count = 0
        with open(out_txt) as f:
            for line in f:
                parts = line.strip().split()
                if not parts:
                    continue
                val = float(parts[0])
                A, B, C, D = int(parts[1]), int(parts[2]), int(parts[3]), int(parts[4])
                nterms = int(parts[5])
                cols, vals = [], []
                for i in range(nterms):
                    cols.append(int(parts[6 + 2*i]))
                    vals.append(float(parts[7 + 2*i]))
                key = tuple(zip(cols, vals))
                if key not in seen_keys:
                    seen_keys.add(key)
                    extra_rows.append((cols, vals))
                    extra_meta.append((A, B, C, D))
                    new_count += 1
        if new_count == 0:
            print(f"  round {rnd}: {msg} -> CONVERGED (0 new cuts)!", flush=True)
            break
        # Build sparse matrix for extra_rows
        rr, cc, vv = [], [], []
        for r_idx, (cs, vs) in enumerate(extra_rows):
            for col, val in zip(cs, vs):
                rr.append(r_idx)
                cc.append(col)
                vv.append(val)
        extra_A = coo_matrix((vv, (rr, cc)), shape=(len(extra_rows), lp.n_orb)).tocsc()
        cur_res = lp.minimize_linear(w_alpha, w_beta, extra_A=extra_A)
        cur_obj = float(cur_res.fun)
        cur_a, cur_b = float(cur_res.x[lp.node_id]), float(cur_res.x[lp.edge_id])
        print(f"  round {rnd}: {msg}, +{new_count} cuts (total {len(extra_rows)}) -> obj={cur_obj:.10f} (delta={cur_obj - base_obj:+.3e}), (a,b)=({Fraction(cur_a).limit_denominator(10000)}, {Fraction(cur_b).limit_denominator(10000)})", flush=True)

    delta = float(cur_res.fun) - base_obj
    if delta > 1e-6:
        print(f"  *** STRICT {mode.upper()} SEPARATION FOUND! delta = +{delta:.10f} ***", flush=True)
    else:
        print(f"  No separation (delta = {delta:.2e}).", flush=True)
    return base_obj, float(cur_res.fun), cur_res


if __name__ == "__main__":
    # Test (5,3,4) at direction orthogonal to C1=(7/20, 3/20), e.g., (w_a, w_b) = (1, 1) or (11, 21)
    # Wait: at (5,3,4), F0 is 2a+2b>=1 (slope -1), F1 is 7a+17b>=5 (slope -7/17).
    # Midpoint normal between (2,2) and (7,17) is e.g. (5, 8) or (1, 2):
    # At C0=(1/3,1/6): 1/3 + 2/6 = 2/3 = 0.6667
    # At C1=(7/20,3/20): 7/20 + 6/20 = 13/20 = 0.6500 (STRICT UNIQUE MIN!)
    # At C2=(4/9,1/9): 4/9 + 2/9 = 6/9 = 0.6667
    tests = [
        ("attempts/regenerating-codes-exact-repair/code/cache/5_3_T2", 2, 1.0, 2.0),
        ("attempts/regenerating-codes-exact-repair/code/cache/5_3_T3", 3, 1.0, 2.0),
        ("attempts/regenerating-codes-exact-repair/code/cache/6_3_T2", 2, 1.0, 3.0),
        ("attempts/regenerating-codes-exact-repair/code/cache/6_4_T2", 2, 1.0, 2.0),
        ("attempts/regenerating-codes-exact-repair/code/cache/6_4_T2", 2, 1.0, 3.0),
        ("attempts/regenerating-codes-exact-repair/code/cache/5_4_T2", 2, 1.0, 1.0),
    ]
    for prefix, m, wa, wb in tests:
        test_separation(prefix, m, wa, wb, mode="ing", max_rounds=12, restarts=1500)
        test_separation(prefix, m, wa, wb, mode="zy", max_rounds=8, restarts=1500)
