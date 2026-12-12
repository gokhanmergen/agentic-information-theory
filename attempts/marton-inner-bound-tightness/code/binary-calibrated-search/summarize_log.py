#!/usr/bin/env python3
"""Summarise a (possibly interrupted) binary_search.py log from its per-trial lines.
Each trial is reproducible from (seed, idx): see binary_search.run_trial / repetition_test.setup.

usage: python -I summarize_log.py out/binary_seed2026.log
"""
import re
import sys
from collections import Counter

PAT = re.compile(r"\[\s*(\d+)\] (\S+)\s+(\S+)\s+tied=(\d) \|Y\|=(\d) \|Z\|=(\d)\s+B2-2B1=(\S+)\s+"
                 r"best correlated \(I\(X1;X2\)>0\.05\) (\S+)")
rows = []
for line in open(sys.argv[1]):
    m = PAT.search(line)
    if m:
        i, fam, mode, tied, ky, kz, d, dc = m.groups()
        rows.append((int(i), fam, mode, int(tied), int(ky), int(kz), float(d), float(dc)))
idx = sorted(r[0] for r in rows)
d = [r[6] for r in rows]
dc = [r[7] for r in rows if r[7] > -float('inf')]
print(f"completed trials: {len(rows)} (indices 0..{max(idx)}; missing: {sorted(set(range(max(idx) + 1)) - set(idx))})")
print(f"families: {dict(Counter(r[1] for r in rows))}")
print(f"sum-rate points: {sum(r[2] == 'sum' for r in rows)}; weighted: {sum(r[2] == 'weighted' for r in rows)}; "
      f"tied: {sum(r[3] for r in rows)}")
print(f"max(|Y|,|Z|) >= 3: {sum(max(r[4], r[5]) >= 3 for r in rows)}; both >= 3: "
      f"{sum(min(r[4], r[5]) >= 3 for r in rows)}; any 4-output receiver: {sum(max(r[4], r[5]) == 4 for r in rows)}")
print(f"max(B2 found - 2 B1) = {max(d):+.3e} nats; #(> 1e-9) = {sum(x > 1e-9 for x in d)}; "
      f"#reached 2B1 (> -1e-9) = {sum(x > -1e-9 for x in d)}; min = {min(d):+.3e}")
dc.sort()
print(f"correlated-input local maxima (I(X1;X2) > 0.05): {len(dc)} trials; best {dc[-1]:+.3e}; "
      f"median {dc[len(dc) // 2]:+.3e}")
