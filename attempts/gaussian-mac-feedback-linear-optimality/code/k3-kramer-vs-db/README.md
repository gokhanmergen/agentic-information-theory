# Code for `2026-11-30-claude-opus-5-5-k3-kramer-vs-db.md`

Three-user Gaussian MAC with feedback, equal powers, noise N = 1 (P is the SNR), rates in
bits per real channel use.

## Environment

* `python3` with numpy and scipy (system install; tested with numpy 2.4.4, scipy 1.17.1).
* The high-precision and interval scripts (`hp_*.py`, `iv_verify.py`) also need `mpmath`
  (tested 1.4.1). Use a venv outside the repo, e.g.

      python3 -m venv /tmp/venv-k3 && /tmp/venv-k3/bin/pip install mpmath numpy scipy

## Files

| file | what it does |
|---|---|
| `common.py` | cut-set functions `f_S(Q)`, DB slacks, closed-form Kramer/AWKJ-Thm-2 point, sum-capacity formula, Ozarow region |
| `kramer_opt.py` | K = 2 sanity check: Kramer's code alone vs Ozarow's region (it only reaches the symmetric point) |
| `split_opt.py` | Kramer + rate splitting (feedback part decoded first). Reproduces Ozarow's K = 2 region; falls short for K = 3 |
| `lqg_opt.py`, `wl_opt.py` | general stationary LQG codes and "widely-linear" Kramer (arbitrary real 2x2 `A_j`): no gain over Kramer + split (dead end) |
| `multimode_opt.py` | **multi-mode Kramer codes** (several unstable modes per user) + rate splitting: the inner bound used in the attempt |
| `cs_cert.py` | cut-set bound in a weight direction, with a dual (KKT/tangent-plane) floating-point certificate `UB_cert` |
| `db_bound.py` | Gaussian dependence-balance region with time sharing (`DBG`, an outer bound on the *linear-feedback* region), by column generation |
| `run_grid2.py` | grid driver: inner (multi-mode, random starts) vs cut-set value + certificate, writes `data/grid2.jsonl` (2 processes, about 20 min) |
| `mm_refine.py` | structured multistart (templates A-D) for the multi-mode codes; random starts fail at high SNR. Appends to `data/refine.jsonl` |
| `run_dbg.py` | DBG for selected directions, appends to `data/dbg_selected.jsonl` |
| `make_table.py` | builds the table of section 7 of the attempt file |
| `hp_family.py`, `hp_kkt.py` | 50-digit analysis of the 4-mode code `(beta, -beta | i gamma | -i gamma)` and its KKT cone |
| `hp_split.py`, `hp_table.py` | split variant (user 1 adds a codeword) and the table `data/hp_table.txt` |
| `iv_verify.py` | **interval-arithmetic proof** of the KKT certificate (Poincare-Miranda root enclosure + interval null vectors), output `data/iv_verify.txt` |
| `simulate_code.py` | time-domain check of the 4-mode code: covariance recursion and Monte-Carlo decoding errors |

## Reproduce

    cd attempts/gaussian-mac-feedback-linear-optimality/code/k3-kramer-vs-db
    python3 kramer_opt.py                          # K=2: Kramer alone vs Ozarow
    python3 split_opt.py                           # K=2: Kramer+split == Ozarow
    python3 multimode_opt.py 1.0 1,0.5,0.5 2,2,2 20   # inner 0.8562158
    python3 cs_cert.py 1.0 1,0.5,0.5               # cut-set UB_cert 0.8562159
    python3 db_bound.py 1.0 1,1,1 db               # DBG symmetric = 1.2713686 = C_sum(3, 1)
    python3 simulate_code.py
    VENV/bin/python hp_kkt.py 1                    # KKT cone [0.3952, 0.9759] at P = 1
    VENV/bin/python hp_table.py                    # data/hp_table.txt
    VENV/bin/python iv_verify.py 0.3 0.5 1 2 3 5 10   # data/iv_verify.txt (about 2 min)
    python3 run_grid2.py                           # data/grid2.jsonl
    python3 -c "import json;[print(d['P'],','.join(map(str,d['w']))) for d in map(json.loads,open('data/grid2.jsonl'))]" \
        | xargs -P 2 -L 1 sh -c 'python3 mm_refine.py $0 $1 12'      # data/refine.jsonl
    python3 run_dbg.py 0.3 1,1.5,1.5 0.3 1,0.75,0.5 0.3 1,0.5,0.5 0.3 1,0.25,0.25   # data/dbg_selected.jsonl
    python3 make_table.py

In `data/grid2.jsonl` the field `CS_LB` is the primal cut-set value (a feasible covariance) and
`CS_UB_cert` the certified upper bound; the certificate is loose in three P = 10 rows (see the
attempt file). `data/dbg_lowP.jsonl` holds six P = 0.3 rows from an earlier run of `run_grid2.py` with the
DBG computation switched on (`RUN_DBG = True`, grid since reduced because DBG is slow).
