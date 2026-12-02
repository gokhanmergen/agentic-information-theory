Code for `attempts/quantum-capacity-depolarizing/2026-12-01-claude-opus-5-5-curvature.md`.

All scripts live in `attempts/quantum-capacity-two-pauli/code/claude-curvature/` (shared with the two-Pauli attempt; see
its README). This folder holds only the depolarizing-specific inputs, logs and optimized limit codes:

- `mod3_init_M100.npy`: our own mod-3 starting code (codeword 0 on Fock levels = 1 mod 3, codeword 1 on levels = 0 mod 3,
  Gaussian envelope centred at 45, width 14). Not derived from any third-party state.
- `logs/cont_limit_depol_M*.log`: p-continuation of rank-two codes in the thermal-attenuator limit,
  `python ../../../quantum-capacity-two-pauli/code/claude-curvature/cont_limit.py depol 90 0.190 0.002 mod3_init_M100.npy states/limdep_M90`
  (run from this folder).
- `states/limdep_M90_p*.npy`: the positive codes found along that continuation (Fock amplitudes, rows = codewords).
