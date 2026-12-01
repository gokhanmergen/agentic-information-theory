# FEI constant search: code and how to rerun

This code accompanies `../../2026-11-30-claude-opus-5-5-fei-constant-search.md`. It needs
Python 3 with numpy and a C compiler. Run everything from this directory.

Convention: in every hex truth table, bit `x` is set iff `f(x) = -1` (TRUE). Read the hex
string as one big-endian integer.

| file | purpose | command / parameters used |
|---|---|---|
| `certify.py` | Rigorous check of headline values: exact integer Walsh–Hadamard transform, `Fraction` total influence, 60-digit `decimal` entropy enclosure. Covers Maj3, the AG(2,3) reconstruction of the n=18 record, and every `tables/*.hex`. | `python3 certify.py` |
| `exhaust.c` | Exhaustive n ≤ 5 (Gray code over all 2^(2^n - 1) functions with f(0)=+1): max H/I, max balanced H/(I-1), second-best values. | `gcc -O3 -o exhaust exhaust.c -lm; ./exhaust 5` |
| `leaffront.c` | Same enumeration, but records the best H for each (mean, influence). Used to build leaf menus for biased towers. | `./leaffront 5` |
| `sa.c` | Simulated annealing over balanced truth tables, objective H/(I-1), balance-preserving swaps. Optional hex init file. | `./sa n iters T0 T1 seed [init.hex]`. Runs in `results/sa_n6-12.txt`: 6 seeds x T0 ∈ {0.3, 0.05}, T1 = 5e-4, 2e7 iterations for n ≤ 8 and 4e7/2^(n-8) for n > 8. n=9 long runs: 6e7 iterations. |
| `fei.py`, `blocks.py` | Basic WHT stats; the "core + hosted blocks" model. | |
| `blocksa.py` | Incremental SA in the core+blocks class (multi-cell, non-monotone, 2-variable hosts). | `python3 record.py rec.pkl; python3 blocksa.py rec.pkl 400000 3e-3 1e-6 1 out.pkl "1,1,1,2,2,2"` |
| `greedyhost2.py` | Greedy edge hosting with the zero-influence prefilter (Claim 4). | imported |
| `record.py` | Rebuilds the n=18 record: AG(2,3) 2-vs-2 core plus 9 hosted edges. | `python3 record.py` |
| `neighscan.py`, `neighscan2.py` | Exhaustive extended-neighbourhood scans of the record (Claim 6). | `python3 neighscan.py; python3 neighscan2.py` |
| `coreswap.py` | Random core swaps, each followed by greedy re-hosting (Claim 7). | `python3 coreswap.py 1 900` (seed 1, 900 s) |
| `designsa.py`, `designsa2.py` | Design-family search: promoted/demoted line families, then greedy hosting (dead end 2). | `python3 designsa2.py 9 4000 0.05 SEED 6` |
| `biased.py`, `biasa.c` | Biased fixed-point towers with an exact dyadic fixed point (Claim 8a). | `./biasa m K L iters 1.0 5e-4 seed leaf_pK_2^L.txt`, for p = K/2^L in {1/4, 3/8, 7/16, 5/16, 13/32, 11/32, 15/32, 1/8, 3/16}, m = 5..8, 3 seeds. Leaf files (`leaves/leaf_pK_D.txt`, lines "H0 I0") are the Pareto fronts from `leaffront`; run from `leaves/` paths. |
| `lexscan.py` | Biased towers at arbitrary real fixed points, lexicographic leaves, exhaustive over gates with m ≤ 4 (Claim 8b). | `python3 lexscan.py 4` (about 6 minutes) |
| `tables/n10_sa9_plus_hosted_edge.hex` | The 10-variable balanced function: C ≥ 6.4593722816378557. | |
| `results/` | Raw logs of the runs quoted in the attempt file. | |

`neighscan*.py`, `record.py` and `certify.py` do not use any downloaded data. The
spectrum comparison with Numaro's published truth table (Claim 5) was a one-off check
against `fei_c71_n18_artifact.json` from doi:10.5281/zenodo.21497769. That file is not
stored here.
