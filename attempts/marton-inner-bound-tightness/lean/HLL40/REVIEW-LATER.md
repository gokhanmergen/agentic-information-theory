# REVIEW LATER: HLL40 certificate chunks (partial, unverified state)

Saved 2026-11-28 when the session paused. **HLL40 is NOT proved.** None of this is wired into
`build40.sh` or CI.

- `Cert/`, `CertCommon.lean`, `Assembly.lean`: generated chunk files for the Frank–Wolfe
  certificate (547,108 nodes) and the assembly theorem combining `checkCert_root` over the chunks.
  It is unknown which chunks were kernel-checked before the pause, and `Assembly.lean` may not compile.
- `../../code/bnb-kernel/gen_chunks.py`, `run_chunks.py` and `results/chunks/`: the generator, the
  resumable runner and partial run logs.
- On main and compiling: `checkBox_sound`, `checkCert_root` and `tableOK` (570b6d1). Plan:
  `../../2026-11-28-claude-opus-5-5-hll40-kernel-plan.md`. To resume: re-run `run_chunks.py`
  through the throttle (2 Lean slots), commit the passing chunk logs, then compile `Assembly.lean`.
  The estimate is ~6–7 CPU-hours.
