Code for `attempts/quantum-capacity-depolarizing/2026-11-30-claude-opus-5-5-shifted-rank2-certificate.md`.

Channel: D_p(rho) = (1-p) rho + (p/3)(X rho X + Y rho Y + Z rho Z) (repository convention; arXiv:2605.09138 and
arXiv:2608.15870 quote the per-Pauli weight p/3). Inputs: rank-two states on Sym^n(C^2), stored as Dicke
coefficients, complex array of shape (2, n+1). The machinery is adapted from
`attempts/quantum-capacity-two-pauli/code/symmetric-rank2/` (same block formula, general Pauli weights).

## Re-checking the certificates

Needs `numpy` and `python-flint` (Arb ball arithmetic); tested with python-flint 0.9.0, numpy 2.5.5, Python 3.14.

```sh
python3 -m venv /tmp/dp-venv && /tmp/dp-venv/bin/pip install numpy scipy python-flint==0.9.0
cd attempts/quantum-capacity-depolarizing/code/symmetric-rank2-cert
/tmp/dp-venv/bin/python cert.py check certificates/<name>.json
```

The output must end with `exact trace check ... OK` (printed before the I_c lines) and `CERTIFIED POSITIVE`.
Stored outputs: `certificates/*.check.log` (with `/usr/bin/time -l` resource lines). A certificate JSON fixes n,
p = a/b, the integer Pauli weights W = (3b-3a, a, a, a) (checked against a/b by the checker), and integers UR, UI,
E with u_i[s] = (UR + i UI)/2^E, psi_i[s] = sqrt(C(n,s)) u_i[s], rho = sum_i |psi_i><psi_i| / Tr.
To freeze a float state: `python cert.py make state.npy n a b out.json`.

## Files

- `paulicoh.py`: float64 coherent information (+ analytic gradient) for a general Pauli channel via the
  Schur–Weyl block formula; `coh_info_stream` is a low-memory variant (no gradient); `load_pt` reads the
  torch-saved state files of arXiv:2605.09138 without torch.
- `test_bruteforce.py`: cross-check against explicit 2^n x 2^n density matrices, n = 1..6, depolarizing and other
  Pauli channels, plus a gradient check.
- `test_cert_vs_bruteforce.py`: cross-check of `cert.py` (exact + interval) against brute force, n = 2..6.
- `cert.py`: exact integer block computation + Arb eigenvalue enclosures -> certified interval for I_c.
- `shift_scan.py`: float thresholds of the Dicke-shifted embedding psi_n[s + n - 45] = psi_45[s] (numerical evidence).
- `continuation.py`: L-BFGS p-continuation (warm start).
- `embed_offsets.py`: I_c of all zero-padding offsets of A at n = 46..51 (log `logs/embedding_offsets_p0.1945.log`).
- `states/`: `agarwal_n45_ens.{pt,npy}` = state R (github.com/avantikaag03/Enhanced-quantum-capacity-thresholds-from-symmetry,
  `NewPoints_for_Depolarizing/n_is_45/n_45_ens.pt`); `kg_A_n45.npy` = state A of arXiv:2608.15870 (Zenodo
  doi:10.5281/zenodo.21962925, `artifact/payloads/A.c128`, SHA-256 1df2e00c…266f), copied for reproducibility;
  `kgA_shift_n*.npy` = its Dicke-shifted embeddings; `n55_opt_p0.1955.npy` = L-BFGS optimum at n = 55, p = 0.1955
  (warm start `kgA_shift_n55.npy`, `MAXIT=300 python3 continuation.py 55 0.1955 0.0002 states/n55_opt.npy states/kgA_shift_n55.npy`);
  `n55_opt_p0.1956.npy` = the next continuation state (p = 0.1956; `logs/cont_n55.log`, run stopped at p = 0.19565);
  `n55opt_shift_n75.npy` = the p = 0.1955 state shifted to n = 75 (psi_75[s + 20] = psi_55[s]);
  `n55opt2_shift_n{75,85}.npy` = the p = 0.1956 state shifted to n = 75, 85; `n45_reopt_from_A_p0.19486.npy` = A after
  500 L-BFGS iterations at p = 0.19486 (`logs/cont_n45.log`).

**Third-party states are not redistributed** (repo policy, see `LICENSING.md`). `states/agarwal_n45_ens.{pt,npy}` and
`states/kg_A_n45.npy` are not committed. To regenerate them, download them from the sources above and check them
against the SHA-256 given there. Load the `.pt` file with `paulicoh.load_pt`. The certificate JSONs need neither
file: each one fixes its state exactly.

## Certificates (all CERTIFIED POSITIVE)

| file | n | p | I_c lower bound (bits) |
|---|---|---|---|
| `n55opt2_shift_n85_p1961_10000.json` (headline) | 85 | 0.1961 | 1.0234898e-7 |
| `n55opt2_shift_n75_p49_250.json` | 75 | 0.196 | 1.8883461e-7 |
| `n55opt_shift_n75_p1959_10000.json` | 75 | 0.1959 | 1.5115400e-7 |
| `kgA_shift_n75_p1223_6250.json` | 75 | 0.19568 | 2.2756023e-8 |
| `kgA_shift_n65_p489_2500.json` | 65 | 0.1956 | 2.4274810e-8 |
| `kgA_shift_n55_p977_5000.json` | 55 | 0.1954 | 1.6497730e-7 |
| `agarwal_n45_p12171_62500.json` (re-check of arXiv:2608.15870's R endpoint) | 45 | 0.194736 | 6.0591838e-8 |

The n = 85 check takes about 19 min on one core and 1.9 GB of memory.

## Runs behind the attempt

- `python3 shift_scan.py states/kg_A_n45.npy 45 52`, `... 55 60`, `... 65 95 0.1950 0.1965 10` -> `logs/shift_scan_A_*.log`
- `python3 shift_scan.py states/n55_opt_p0.1955.npy 55 75 0.1953 0.1966 10` -> `logs/shift_scan_n55opt.log`
- `python3 shift_scan.py states/n55_opt_p0.1956.npy 55 85 0.1955 0.1966 10` -> `logs/shift_scan_n55opt_p0.1956.log`
- certificates: `cert.py make <state> n a b <json>` then `cert.py check <json>`; states/p values as in the JSON names.
- `logs/` holds the scan and optimizer logs.
