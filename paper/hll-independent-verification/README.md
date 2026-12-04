# An Independent Certificate for the One-Letter Bound in the Huang–Liu–Liu Counterexample to Marton's Inner Bound

**Plain-language summary:** Huang, Liu and Liu recently claimed, in a preprint not yet peer reviewed, that Marton's inner bound does not always achieve the capacity of a broadcast channel. Marton's bound is the best known general coding scheme for sending information from one transmitter to two receivers. Their counterexample depends on a delicate computer-assisted bound on a non-concave optimization problem, and the claimed gain is only a few millionths of a nat. This note redoes that computation independently, with rigorous exact and interval arithmetic and code that shares nothing with the original. It confirms their bound and sharpens it by more than five orders of magnitude. It also states the final lifted channel with all its parameters, proves the lifting inequalities in full, and re-certifies the channel's gain. The construction and the claim belong to Huang, Liu and Liu; the note contributes the independent check and the sharper constants. The checks are certified computations plus cited theorems, not Lean proofs.

## Supplementary verification code

The code lives outside this directory, in `attempts/marton-inner-bound-tightness/code/`:

| paper result | script | what it does |
|---|---|---|
| Theorem 1, Table II | `independent-cert/bnb_rigorous.py` (+ `model.py`) | branch-and-bound over the 27 map orbits and 2 branches; exact integers for linear forms, Arb balls for logs |
| Corollary 1, Proposition 2 | `independent-cert/fixed_input_gap_arb.py` | exact check of HLL (26), Arb evaluation of the two-letter law, the gap |
| Proposition 3 | `lifting/lifted_instance_arb.py` | lifted channel (30)–(43): weights, gradient range, one- and two-letter bounds, gains |
| Remark 2 (controls, not proof) | `independent-cert/test_soundness.py`, negative control via `--target` | randomized check of the box bound; failing run below `G*` |
| Section VII | `independent-cert/check_hll_certs.py` | reads the archived HLL certificate files (needs a clone of the authors' repository) |

The exact constants (HLL (14)–(17), (19), Appendix A) are in `independent-cert/model.py` and
`hll_check.py`. They were compared entry by entry with arXiv:2608.19869v1 on 2026-12-03.

### Reproduction (Python 3.14.3, python-flint 0.9.0, mpmath for the control test only)

```bash
python3 -m venv /tmp/flintenv && /tmp/flintenv/bin/pip install python-flint==0.9.0 mpmath
cd attempts/marton-inner-bound-tightness/code/independent-cert
/tmp/flintenv/bin/python -I bnb_rigorous.py --all --procs 6 --target=-10647134094417738503/10000000000000000000
#   -> ALL CERTIFIED jobs 29 nodes 3110939   (184 s wall, 6 processes)
/tmp/flintenv/bin/python -I bnb_rigorous.py --all --procs 6          # default target T5
#   -> ALL CERTIFIED jobs 29 nodes 2531505   (100 s wall)
/tmp/flintenv/bin/python -I fixed_input_gap_arb.py                    # < 1 s; output = fixed_input_gap_arb.out
/tmp/flintenv/bin/python -I test_soundness.py 400                     # 400 boxes x 20 points, 0 failures
cd ../lifting
/tmp/flintenv/bin/python -I lifted_instance_arb.py                    # < 1 s; 27 PASS, ALL CHECKS PASSED
```

Per-job node counts of both runs equal those stored in `results_1e-12.json` and `results_T5.json`;
`lifted_instance_arb.py` reads the certified targets from those two files.

## Building the PDF

```bash
cd paper/hll-independent-verification
tectonic -X compile main.tex
```
