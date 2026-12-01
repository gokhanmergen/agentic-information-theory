"""Post-process sweep.py output: transition table, pattern checks, majorization check,
cross-run agreement.

Usage:
    python3 analyze.py data/transitions_<tagA>.json data/sweep_<tagA>.csv \
                       [--other data/transitions_<tagB>.json] [--table data/transition_table.csv]
"""
from __future__ import annotations

import argparse
import csv
import json
import math

import numpy as np


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("transitions")
    ap.add_argument("sweep")
    ap.add_argument("--other")
    ap.add_argument("--table")
    a = ap.parse_args()
    trs = json.load(open(a.transitions))
    bad = [t for t in trs if t["type"] not in ("birth", "split")]
    trs = [t for t in trs if t["type"] in ("birth", "split")]
    print(f"{len(trs)} transitions; anomalous records: {len(bad)}")
    for t in bad:
        print("  ANOMALY", t["type"], t["A"])
    other = None
    if a.other:
        other = [t for t in json.load(open(a.other)) if t["type"] in ("birth", "split")]

    # pattern checks
    ok = True
    for j, t in enumerate(trs):
        K = t["K_from"]
        exp = "birth" if K % 2 == 0 else "split"
        if t["type"] != exp or t["K_to"] != K + 1 or (j and K != trs[j - 1]["K_to"]):
            ok = False
            print("  PATTERN BREAK at", t["A"], t["type"], K)
        if not t["direction_increasing"]:
            ok = False
            print("  WRONG DIRECTION at", t["A"])
        if t.get("old_branch_event_after", -1) <= 0:
            ok = False
            print("  OLD BRANCH STILL KKT-FEASIBLE after", t["A"])
    print("strong-conjecture pattern (K->K+1, even->odd by birth at 0, odd->even by split of 0,"
          " increasing direction, old branch infeasible):", ok)

    rows = []
    for j, t in enumerate(trs):
        eps_dA = t["bifurcation_eps_dA"]
        if t["type"] == "birth":
            coef = eps_dA[1][1] / eps_dA[1][0]          # dA/dw0 at w0 -> 0
            coefname = "dA/dw0"
        else:
            coef = eps_dA[0][1] / eps_dA[0][0] ** 2     # (A - A*)/x1^2 at x1 -> 0
            coefname = "(A-A*)/x1^2"
        row = {"K_from": t["K_from"], "K_to": t["K_to"], "type": t["type"],
               "A_star": f"{t['A']:.13f}", "C_nats_at_A_star": f"{t['C_nats']:.15f}",
               "gap_to_prev": f"{t['A'] - trs[j-1]['A']:.6f}" if j else "",
               "bifurcation_coef": f"{coef:.6e}", "coef_name": coefname,
               "i2_at_0_birth": f"{t['i2_at_0']:.6e}" if "i2_at_0" in t else "",
               "i4_at_0_split": f"{t['i4_at_0']:.6e}" if "i4_at_0" in t else "",
               "w0_at_split": f"{t['w0_splitting']:.10f}" if "w0_splitting" in t else ""}
        if other is not None:
            match = [o for o in other if o["K_from"] == t["K_from"]]
            row["abs_diff_other_run"] = f"{abs(match[0]['A'] - t['A']):.2e}" if match else "n/a"
        rows.append(row)
    for r in rows:
        print("  ", r["K_from"], "->", r["K_to"], r["type"], r["A_star"], r.get("abs_diff_other_run", ""),
              r["bifurcation_coef"], r["i2_at_0_birth"] or r["i4_at_0_split"])
    if a.table:
        with open(a.table, "w", newline="") as f:
            w = csv.DictWriter(f, fieldnames=list(rows[0].keys()))
            w.writeheader(); w.writerows(rows)

    # sweep checks
    A, K, margin, xm, masses, C = [], [], [], [], [], []
    with open(a.sweep) as f:
        r = csv.reader(f); next(r)
        for row in r:
            A.append(float(row[0])); K.append(int(row[1])); C.append(float(row[2]))
            margin.append(float(row[4])); xm.append(float(row[5]))
            masses.append(np.array([float(v) for v in row[9].split()]))
    A = np.array(A); K = np.array(K); C = np.array(C)
    print(f"sweep: {len(A)} amplitudes in [{A.min():.3f}, {A.max():.3f}]; K from {K.min()} to {K.max()}")
    print("K nondecreasing along sweep:", bool(np.all(np.diff(K) >= 0)))
    print("C increasing along sweep:", bool(np.all(np.diff(C) > 0)))
    nl = [m for m, x, k in zip(margin, xm, K) if not math.isinf(m) and x > 1e-9]
    print("largest nonlocal KKT value max_{x not atom, x != 0}(i(x)-C):",
          max(nl) if nl else "none (no non-atom local maxima of i away from 0)")
    # majorization: S_r(A) = sum of r largest masses must be nonincreasing in A
    worst = -np.inf; where = None
    for j in range(1, len(A)):
        p0, p1 = masses[j - 1], masses[j]
        n = max(len(p0), len(p1))
        s0 = np.cumsum(np.pad(p0, (0, n - len(p0))))
        s1 = np.cumsum(np.pad(p1, (0, n - len(p1))))
        d = np.max(s1 - s0)
        if d > worst:
            worst, where = d, (A[j - 1], A[j], int(np.argmax(s1 - s0)) + 1)
    print(f"majorization p(A_j) < p(A_(j-1)) on consecutive sweep points: max_r [S_r(A_j)-S_r(A_(j-1))]"
          f" = {worst:.3e} at {where}")


if __name__ == "__main__":
    main()
