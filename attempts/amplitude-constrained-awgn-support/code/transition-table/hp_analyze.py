"""Analyse the high-precision sweep (hp_sweep.py output) and write the transition table.

Usage:
    python3 hp_analyze.py data/hp_transitions.json data/hp_sweep.csv \
        --double data/double_transitions_h0.04.json data/double_transitions_h0.025.json \
        --table data/transition_table.csv
Only the standard library and numpy are needed.
"""
from __future__ import annotations

import argparse
import csv
import json
import math
from decimal import Decimal, getcontext

import numpy as np

getcontext().prec = 50

PUBLISHED = {  # Barletta-Dytso 2026 reproducibility repo (VALIDATION.md); Sharma-Shamai 2010 via [BD26]
    (2, 3): ("1.665925641340", "Barletta-Dytso 2026 (repo awgn-support-transitions)"),
    (3, 4): ("2.907464109453", "Barletta-Dytso 2026 (repo); Sharma-Shamai 2010 reported 2.786"),
}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("transitions")
    ap.add_argument("sweep")
    ap.add_argument("--double", nargs="*", default=[])
    ap.add_argument("--table")
    a = ap.parse_args()
    allt = json.load(open(a.transitions))
    anomalies = [t for t in allt if t["type"].startswith("ANOMALY")]
    trs = [t for t in allt if t["type"] in ("birth", "split")]
    dbl = [{t["K_from"]: t for t in json.load(open(f)) if t["type"] in ("birth", "split")} for f in a.double]

    print(f"high-precision transitions: {len(trs)}   anomalies: {len(anomalies)}")
    pattern_ok = True
    for j, t in enumerate(trs):
        K = t["K_from"]
        if t["type"] != ("birth" if K % 2 == 0 else "split") or t["K_to"] != K + 1 \
                or (j and K != trs[j - 1]["K_to"]) or not t["direction_increasing"] \
                or not t["old_branch_E_up_after"] > 0:
            pattern_ok = False
            print("  pattern break:", t["type"], K, t["A_star"])
    print("strong-form pattern holds at every transition:", pattern_ok)

    rows = []
    for j, t in enumerate(trs):
        A = Decimal(t["A_star"])
        r = {"K_from": t["K_from"], "K_to": t["K_to"], "type": t["type"],
             "A_star": f"{A:.25f}",
             "quad_check_|A(h=1/16)-A(h=1/32)|": f"{abs(t['A_star_h2x_minus_h']):.1e}",
             "gap_from_prev": f"{A - Decimal(trs[j-1]['A_star']):.6f}" if j else "",
             "C_nats_at_A_star": t["C_nats"][:22],
             "i2_at_0": f"{t['i2_at_0']:.4e}" if t["type"] == "birth" else "0 (defining eq.)",
             "i4_at_0": f"{t['i4_at_0']:.4e}",
             "w0_at_split": f"{t['w0_at_split']:.8f}" if t["type"] == "split" else "",
             "bifurcation_coef": (f"dA/dw0={t['dA_dw0']:.6f}" if t["type"] == "birth"
                                  else f"(A-A*)/x1^2={t['dA_dx1sq']:.6f}")}
        for i, d in enumerate(dbl):
            if t["K_from"] in d:
                r[f"|double_run{i+1}-hp|"] = f"{abs(Decimal(repr(d[t['K_from']]['A'])) - A):.1e}"
            else:
                r[f"|double_run{i+1}-hp|"] = ""
        pub = PUBLISHED.get((t["K_from"], t["K_to"]))
        r["published"] = f"{pub[0]} [{pub[1]}]" if pub else ""
        if pub:
            r["published"] += f" |diff|={abs(Decimal(pub[0]) - A):.1e}"
        rows.append(r)
        print(f"  {r['K_from']:2d}->{r['K_to']:2d} {r['type']:5s} A*={r['A_star'][:24]} "
              f"qchk={r['quad_check_|A(h=1/16)-A(h=1/32)|']} gap={r['gap_from_prev']:>8s} "
              f"i2={r['i2_at_0']:>16s} i4={r['i4_at_0']} {r['bifurcation_coef']} "
              + " ".join(f"{k}={v}" for k, v in r.items() if k.startswith("|double")))
    if a.table:
        with open(a.table, "w", newline="") as f:
            w = csv.DictWriter(f, fieldnames=list(rows[0].keys()))
            w.writeheader(); w.writerows(rows)

    # ---------------- sweep checks
    A, K, Eup, Edn, mm, nl, masses, C = [], [], [], [], [], [], [], []
    with open(a.sweep) as f:
        rd = csv.reader(f); next(rd)
        for row in rd:
            A.append(float(row[0])); K.append(int(row[1])); C.append(Decimal(row[2]))
            Eup.append(float(row[3])); Edn.append(float(row[4])); mm.append(float(row[5]))
            nl.append((float(row[6]), row[7]))
            masses.append(np.array([float(v) for v in row[8].split()]))
    A = np.array(A); K = np.array(K); Eup = np.array(Eup); Edn = np.array(Edn)
    print(f"sweep: {len(A)} amplitudes in [{A.min():.3f}, {A.max():.3f}], K from {K.min()} to {K.max()}")
    print("  K nondecreasing:", bool(np.all(np.diff(K) >= 0)),
          "| C strictly increasing:", all(C[i + 1] > C[i] for i in range(len(C) - 1)))
    print("  E_up < 0 at every sweep point:", bool(np.all(Eup < 0)), " E_dn > 0 at every sweep point:",
          bool(np.all(Edn > 0)), " min nonzero-atom mass:", f"{min(mm):.3e}")
    nonlocal_vals = [v for v, x in nl if not math.isinf(v) and x != "nan" and float(x) > 1e-9]
    print("  nonlocal KKT max (non-atom local maxima of i, x>0):",
          f"{max(nonlocal_vals):.3e}" if nonlocal_vals else "none exist")
    # shape of the event functions along each branch: a hidden pair of crossings between grid
    # points would show up as an interior local maximum of E_up close to 0 (or an interior local
    # minimum of E_dn close to 0).  Report all interior extrema, relative to the branch scale.
    for k in np.unique(K):
        idx = np.where(K == k)[0]
        if len(idx) < 3:
            continue
        e, g = Eup[idx], Edn[idx]
        maxima = [(A[idx[i]], e[i]) for i in range(1, len(e) - 1) if e[i] >= e[i - 1] and e[i] >= e[i + 1]]
        minima = [(A[idx[i]], g[i]) for i in range(1, len(g) - 1) if g[i] <= g[i - 1] and g[i] <= g[i + 1]]
        if maxima or minima:
            print(f"    K={k} branch A in [{A[idx[0]]:.3f},{A[idx[-1]]:.3f}]: min E_up={e.min():.3e}; "
                  f"interior local max of E_up: {[(round(x, 3), f'{v:.3e}') for x, v in maxima]}; "
                  f"interior local min of E_dn: {[(round(x, 3), f'{v:.3e}') for x, v in minima]}")
    # majorization (Barletta-Dytso eq. (164)): S_r(A) nonincreasing in A for every r
    worst = -np.inf; where = None
    for j in range(1, len(A)):
        p0, p1 = masses[j - 1], masses[j]
        n = max(len(p0), len(p1))
        s0 = np.cumsum(np.pad(p0, (0, n - len(p0))))[:-1]
        s1 = np.cumsum(np.pad(p1, (0, n - len(p1))))[:-1]
        dd = s1 - s0
        if dd.size and dd.max() > worst:
            worst, where = dd.max(), (A[j - 1], A[j], int(np.argmax(dd)) + 1)
    print(f"  majorization check (consecutive sweep points, r < n): max_r [S_r(A_j) - S_r(A_j-1)] = "
          f"{worst:.3e} at A in {where}")
    # growth of K: fit transitions A_k vs K
    At = np.array([float(t["A_star"]) for t in trs]); Kt = np.array([t["K_to"] for t in trs])
    for name, f in [("A", At), ("A*sqrt(ln A)", At * np.sqrt(np.log(At))), ("A^(4/3)", At ** (4 / 3))]:
        sel = At > 5
        c = np.polyfit(f[sel], Kt[sel], 1)
        res = Kt[sel] - np.polyval(c, f[sel])
        print(f"  fit K ~ {c[0]:.4f}*{name} + {c[1]:.3f} on A>5: max|res| = {np.max(np.abs(res)):.3f}")
    try:
        from scipy.optimize import curve_fit
        sel = At > 5
        (pa, pb, pc), _ = curve_fit(lambda A, a, b, c: a * A ** b + c, At[sel], Kt[sel], p0=(0.4, 1.33, 2))
        res = Kt[sel] - (pa * At[sel] ** pb + pc)
        print(f"  free fit K ~ {pa:.4f}*A^{pb:.4f} + {pc:.3f} on A>5: max|res| = {np.max(np.abs(res)):.3f}")
        for lo in (10, 15):
            sel = At > lo
            (pa, pb, pc), _ = curve_fit(lambda A, a, b, c: a * A ** b + c, At[sel], Kt[sel], p0=(0.4, 1.33, 2))
            print(f"  free fit on A>{lo}: exponent b = {pb:.4f}")
    except Exception as ex:  # scipy optional
        print("  (free power fit skipped:", ex, ")")
    gaps = np.diff(At)
    print("  gaps between consecutive transitions:", " ".join(f"{g:.4f}" for g in gaps))
    bi = [t for t in trs if t["type"] == "birth"]
    sp = [t for t in trs if t["type"] == "split"]
    print("  i''(0) at births  :", " ".join(f"{t['i2_at_0']:.2e}" for t in bi))
    print("  i''''(0) at splits:", " ".join(f"{t['i4_at_0']:.2e}" for t in sp))


if __name__ == "__main__":
    main()
