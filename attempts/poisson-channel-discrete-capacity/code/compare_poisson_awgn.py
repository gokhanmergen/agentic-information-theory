"""Compare exact Poisson optimizers (kkt_newton_continuation.py) with exact
amplitude-constrained AWGN optimizers (gaussian_comparison.py) at equal
square-root width S = 2(sqrt(A + lam0) - sqrt(lam0)).

Reads data/kkt_poisson_lam0_0.jsonl, data/kkt_poisson_lam0_1.jsonl,
data/kkt_awgn_width.jsonl (produced by
  python3 kkt_newton_continuation.py 0 4000 0.03 data/kkt_poisson_lam0_0.jsonl
  python3 kkt_newton_continuation.py 1 2000 0.03 data/kkt_poisson_lam0_1.jsonl
  python3 gaussian_comparison.py 45 data/kkt_awgn_width.jsonl
which stop at A = 424.3, 411.5 and S = 32.19 respectively; see attempt file).
Prints: support births, max dual gaps, N_P vs N_G at matched width, and the
edge spacing / rescaled weight profiles.
"""
import json
import os

import numpy as np

D = os.path.join(os.path.dirname(os.path.abspath(__file__)), "data")
load = lambda f: [json.loads(l) for l in open(os.path.join(D, f))]
G = load("kkt_awgn_width.jsonl")
first = {}
for g in G:
    first.setdefault(g["N"], g["S"])
print("AWGN births (N: first recorded S):", {n: round(s, 2) for n, s in sorted(first.items())})
print("AWGN max dual gap (bits):", max(g["gap_bits"] for g in G))
for fn, l0 in [("kkt_poisson_lam0_0.jsonl", 0), ("kkt_poisson_lam0_1.jsonl", 1)]:
    R = load(fn)
    first = {}
    for r in R:
        first.setdefault(r["N"], r["A"])
    print(f"\n{fn}: {len(R)} records, max dual gap {max(r['gap_bits'] for r in R):.2e} bits, "
          f"min weight {min(r['min_w'] for r in R):.2e}, all N == N_kkt: {all(r['N'] == r['N_kkt'] for r in R)}")
    print(" births (N: first recorded A):", {n: round(a, 2) for n, a in sorted(first.items())})
    diffs = []
    for r in R:
        Sw = 2 * (np.sqrt(r["A"] + l0) - np.sqrt(l0))
        if not (G[0]["S"] <= Sw <= G[-1]["S"]):
            continue
        lo = [g for g in G if g["S"] <= Sw][-1]["N"]; hi = [g for g in G if g["S"] >= Sw][0]["N"]
        diffs.append(min(abs(r["N"] - lo), abs(r["N"] - hi)))
    print(f" |N_P(A) - N_G(S)| (nearest bracketing AWGN record), over {len(diffs)} records:",
          {v: diffs.count(v) for v in sorted(set(diffs))})
    r = R[-1]; rr = 2 * np.sqrt(np.array(r["x"]) + l0); C = r["C_bits"] * np.log(2)
    print(f" last A={r['A']:.2f} N={r['N']}  spacing:", np.round(np.diff(rr), 3).tolist())
    print("  e^C w:", np.round(np.exp(C) * np.array(r["w"]), 3).tolist())
g = G[-1]; C = g["C_bits"] * np.log(2)
print(f"\nAWGN S={g['S']:.2f} N={g['N']} spacing:", np.round(np.diff(g["r"]), 3).tolist())
print("  e^C w:", np.round(np.exp(C) * np.array(g["w"]), 3).tolist())
