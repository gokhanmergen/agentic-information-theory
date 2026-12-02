Code for `attempts/quantum-capacity-two-pauli/2026-12-01-claude-opus-5-5-curvature.md` and
`attempts/quantum-capacity-depolarizing/2026-12-01-claude-opus-5-5-curvature.md`.

Python: numpy, scipy, mpmath, python-flint 0.9.0 (Arb). The Schur–Weyl evaluator `paulicoh.py` and the exact/interval
routines `exact_blocks`, `eta_bounds` are imported from
`attempts/quantum-capacity-depolarizing/code/symmetric-rank2-cert/` (unchanged).

## Re-checking the certificates (rigorous part)

```sh
cd attempts/quantum-capacity-two-pauli/code/claude-curvature
python cert_pauli.py check certificates/fin60_pad85_p123_500.json           # headline, n = 85, p = 0.246 (~23 min, 1.8 GB)
python cert_pauli.py check certificates/n36rec_rot_pad66_p304_1250.json     # n = 66, p = 0.2432 (~10 min, 0.8 GB)
python cert_pauli.py check certificates/n36rec_rot_pad45_p2409_10000.json   # n = 45, p = 0.2409 (~1.5-2 min, 0.2 GB)
# same n = 45 point, original (X,Z) frame, through the INDEPENDENT checker of the 2026-11-30 attempt:
cd ../symmetric-rank2 && python cert.py check ../claude-curvature/certificates/xcheck_origframe_n45_p2409_10000.json
```
Each must end with `exact trace check ... OK` and `CERTIFIED POSITIVE`. Stored outputs: `certificates/*.check.log`.
`python test_cert_pauli.py` cross-checks `cert_pauli.py` against dense 2^n x 2^n brute force (n = 2..5).

The certified states live in the Clifford-rotated frame N'_p = (1-p) id + (p/2)(X.X + Y.Y), Pauli weights
(1-p, p/2, p/2, 0) = the catalog channel N_p = (1-p) id + (p/2)(X.X + Z.Z) conjugated by C = exp(-i pi/4 X) per qubit.
`rotate.py` maps Sym^n states between the frames (exp(-i pi/2 J_x)).

## Files

- `pcurv.py`: re-derives p_curv (mpmath, 40 digits), checks the closed-form kappa_P against a direct second derivative,
  and scans all Bloch axes at n = 1.
- `bosonic.py`: single-mode Amp_g o Loss_tau channels on Fock-truncated codes, I_c with analytic gradient, and the
  infinite-energy Gaussian coherent information; `two_pauli_Ypole(p)`, `depol_limit(p)` give (tau, g) of the bosonic limits.
- `test_limit.py`: gradient check and finite-n -> bosonic-limit convergence check (n = 10..80).
- `opt_limit.py`, `cont_limit.py`: code optimization / p-continuation in the bosonic limit.
- `rotate.py`: frame change; `n36rec_rotated.npy` = the certified n = 36 state of the 2026-11-30 attempt
  (`../symmetric-rank2/states/n36_best_run1.npy`, SHA-256 44e6952b…dfcc) in the rotated frame.
- `pad_scan.py`: float thresholds of a zero-padded rotated-frame state vs n (log `logs/pad_scan_n36rec.log`).
- `fin_cont.py`: finite-n L-BFGS p-continuation in the rotated frame (`states/fin_n60_p0.24350.npy` = its n = 60 optimum; `states/fin60_pad85.npy` = that optimum zero-padded to n = 85, the headline certificate state).
- `cert_pauli.py`: exact + Arb certificate for the rotated two-Pauli channel; `test_cert_pauli.py`.
- `test3_curvature.py`, `scan_rep_curv.py`, `curv_of_code.py`, `curv_limit_fock.py`: Kill-Switch Test 3
  (DeltaJ_n = -4 d^2 I_c/dr^2 along the mixing line), see the depolarizing attempt file.
- `states/`, `certificates/`, `logs/`.
