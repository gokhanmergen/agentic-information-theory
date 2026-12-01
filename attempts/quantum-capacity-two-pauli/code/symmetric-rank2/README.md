Code for `attempts/quantum-capacity-two-pauli/2026-11-30-claude-opus-5-5-symmetric-rank2.md`.

Channel: N_p(rho) = (1-p) rho + (p/2)(X rho X + Z rho Z). arXiv:2605.09138 uses q = p/2.
Inputs: rank-two states on Sym^n(C^2), stored as Dicke coefficients, complex array of shape (2, n+1).

## Re-checking the certificates

Main result. `cert.py check` needs `numpy` and `python-flint`, which provides Arb ball arithmetic. Tested with python-flint 0.9.0, numpy 2.5.5, Python 3.14.

```sh
python3 -m venv /tmp/tp-venv && /tmp/tp-venv/bin/pip install numpy python-flint==0.9.0
cd attempts/quantum-capacity-two-pauli/code/symmetric-rank2
/tmp/tp-venv/bin/python cert.py check certificates/n36_p2389_10000.json     # headline, ~45 s, 1 core, 0.26 GB
/tmp/tp-venv/bin/python cert.py check certificates/n33_p23803_100000.json   # ~35 s, 1 core, 0.25 GB
/tmp/tp-venv/bin/python cert.py check certificates/n30_p23707_100000.json   # ~25 s
```

The last lines of the output must read `exact trace check ... OK` and `CERTIFIED POSITIVE`. The stored outputs are in `certificates/*.check.log`.

A certificate JSON fixes n and p = a/b. It also fixes integers `UR`, `UI` and `E` with u_i[s] = (UR+i·UI)/2^E and psi_i[s] = sqrt(C(n,s))·u_i[s]. Then rho = Σ_i |psi_i><psi_i| / Tr. To freeze a float state into a certificate, run `python cert.py make state.npy n a b out.json`.

## Files

- `symcoh.py`: float64 coherent information and its analytic gradient, using the Schur–Weyl block formula (Claim 2 of the attempt).
- `test_bruteforce.py`: cross-check of `symcoh.py` against explicit 2^n × 2^n density matrices for n ≤ 6, plus a gradient check. Run with `OMP_NUM_THREADS=2 python3 test_bruteforce.py` (numpy and scipy only).
- `test_cert_vs_bruteforce.py`: cross-check of `cert.py` against brute force for n = 2..6. Needs python-flint.
- `optimize.py`: L-BFGS maximization of I_c at a fixed p. Usage: `python3 optimize.py n p restarts seed [init.npy]`.
- `continuation.py`: warm-started p-continuation. The runs behind the attempt (each `OMP_NUM_THREADS=1`) were:
  - `python3 optimize.py 30 0.2362 4 0 states/n30_agarwal2605.npy`, where `states/n30_agarwal2605.npy` (copied for reproducibility) is the n=30 state from github.com/avantikaag03/Enhanced-quantum-capacity-thresholds-from-symmetry (`Two_Pauli_States/n_is_30/*.pt`, the raw complex128 (2,31) tensor). This produced `states/n30_p0.2362.npy`.
  - `python3 continuation.py 30 0.2362 0.0002 states/n30_p0.2362.npy` → `states/n30_best_run1.npy`
  - `python3 continuation.py 33 0.2355 0.0003 states/n30_p0.2362.npy states/n30_agarwal2605.npy` → `states/n33_best_run1.npy`
  - `python3 continuation.py 36 0.2365 0.0003 states/n30_best_run1.npy` → `states/n36_best.npy`
- `scan.py`: float evaluation of a fixed state on a grid of p values. This is numerical evidence only. Example: `python3 scan.py states/n33_best_run1.npy 0.2 0.238 20`.
- `states/`: optimized states, about 1 KB each.
- `certificates/`: certificate JSONs and their check logs.
- `logs/`: optimizer and scan logs.
