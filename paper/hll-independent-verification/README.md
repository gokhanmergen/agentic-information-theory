# An Independent Certificate for the One-Letter Bound in the Huang–Liu–Liu Counterexample to Marton's Inner Bound

**Plain-language summary:** Huang, Liu and Liu recently claimed, in a preprint not yet peer reviewed, that Marton's inner bound does not always achieve the capacity of a broadcast channel. Marton's bound is the best known general coding scheme for sending information from one transmitter to two receivers. Their counterexample depends on a delicate computer-assisted bound on a non-concave optimization problem, and the claimed gain is only a few millionths of a nat. This note redoes that computation independently, with rigorous exact and interval arithmetic and code that shares nothing with the original. It confirms their bound and sharpens it by more than five orders of magnitude. It also states the final lifted channel with all its parameters and certifies the finite evaluations the rest of the argument needs. The step from these evaluations to the claimed gains uses inequalities from the preprint; the note re-proves them in full, but those proofs are written arguments, not machine-checked ones. The construction and the claim belong to Huang, Liu and Liu; the note contributes the independent check and the sharper constants. Nothing is proved in Lean: the theorem and propositions are certified computations or a specialization of a published theorem.

## Supplementary verification code

The code lives outside this directory, in `attempts/marton-inner-bound-tightness/code/`:

| paper result | script | what it does |
|---|---|---|
| Proposition 1 (orbit count 27) | `independent-cert/model.py` (`model.out`) | exhaustive enumeration of the 81 maps into 27 orbits (the proposition itself specializes AGN 2019 Thm 3) |
| Theorem 1, Table II | `independent-cert/bnb_rigorous.py` (+ `model.py`) | branch-and-bound over the 27 map orbits and 2 branches; exact integers for linear forms, Arb balls for logs |
| Corollary 1 | `bnb_rigorous.py` (prints the enclosure of `T − G(19)`), `independent-cert/fixed_input_gap_arb.py` | Theorem 1 + Proposition 1 + Arb evaluations of `f_T12(p*)`, `f_T5(p*)` |
| Proposition 2 (a)–(c) | `independent-cert/fixed_input_gap_arb.py`; `lifting/lifted_instance_arb.py` for `M_{T⊗2}(P*)` and `f_T5(p*) ≤ (25)` | exact marginals, `V_lo`, `V_lo − 2 f_T12(p*) ≥ 3.8275e-6`, `V_lo − 2 f_T5(p*) ≥ 2.8275e-6` |
| Proposition 3 (a)–(c) | `lifting/lifted_instance_arb.py` | lifted channel (30)–(43): `ε`, `Φ_T12(p*)+ε ≤ 0.30084136610026846970`, `Ω_2 ≥ 0.60168624229708739202`, HLL-ingredient variants |
| Remarks 3–5 (gaps, capacity transfer) | none (prose proofs in Appendix B) | proved here; not formally verified |
| Remark 2 (controls, not proof) | `independent-cert/test_soundness.py`, negative control via `--target` | randomized check of the box bound; failing run below `G*` |
| Section VII | `independent-cert/check_hll_certs.py` | reads the archived HLL certificate files (needs a clone of the authors' repository) |

The trusted code of the certificate is `bnb_rigorous.py` (365 lines) and `model.py` (134 lines),
about 500 lines in two files.

The exact constants (HLL (14)–(17), (19), Appendix A) are in `independent-cert/model.py` and
`hll_check.py`. They were compared entry by entry with arXiv:2608.19869v1 on 2026-12-03.

### Reproduction (Python 3.14.3, python-flint 0.9.0, mpmath for the control test only)

```bash
python3 -m venv /tmp/flintenv && /tmp/flintenv/bin/pip install python-flint==0.9.0 mpmath
cd attempts/marton-inner-bound-tightness/code/independent-cert
/tmp/flintenv/bin/python -I bnb_rigorous.py --all --procs 6 --target=-10647134094417738503/10000000000000000000
#   -> ALL CERTIFIED jobs 29 nodes 3110939
/tmp/flintenv/bin/python -I bnb_rigorous.py --all --procs 6          # default target T5
#   -> ALL CERTIFIED jobs 29 nodes 2531505
/tmp/flintenv/bin/python -I fixed_input_gap_arb.py                    # < 1 s; output = fixed_input_gap_arb.out
/tmp/flintenv/bin/python -I test_soundness.py 400                     # 400 boxes x 20 points, 0 failures
cd ../lifting
/tmp/flintenv/bin/python -I lifted_instance_arb.py                    # < 1 s; 27 PASS, ALL CHECKS PASSED
```

Node counts are deterministic and are the reproducible quantity. Wall times depend on the machine
and the number of processes. On one ten-core laptop: the committed logs `bnb_1e-12.out` and
`bnb_T5.out` (an earlier run with fewer processes) show 319 s and 406 s; reruns with `--procs 6`
took 184 s and 100 s (2026-12-03, note preparation) and 168 s and 114 s (2026-12-03, coordinator).

All runs give the same total node counts (3,110,939 and 2,531,505). The per-job counts of the
note-preparation reruns equal those stored in `results_1e-12.json` and `results_T5.json`;
`lifted_instance_arb.py` reads the certified targets from those two files.

## Building the PDF

```bash
cd paper/hll-independent-verification
tectonic -X compile main.tex
```
