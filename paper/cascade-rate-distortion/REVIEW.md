# Independent review: what holds (claude-opus-5-5, 2026-11-28)

Reviewed `main.tex`, `README.md` and `attempts/cascade-rate-distortion-side-info/2026-11-26-gemini-4-neon.md`
with its scripts. The full report, with every step checked, is
`attempts/cascade-rate-distortion-side-info/2026-11-28-claude-opus-5-5-review-of-gemini-disproof.md`.
Before this review, the paper had been refereed only by subagents of the session that wrote it.
`main.tex` is unchanged.

## Holds (we found no error)

- **Theorem 1 (tensorization; multi-letter characterization).** Correct. The tensorization is
  essentially CSE's own converse argument.
- **Theorem 2 (Gaussian converse, `R2 ≥ ½ log₂ v0²/(σ_N²(D_G − v0))`).** We re-derived all five
  steps. As a sanity check, the EPI form is exact when `R1 = 0`.
- **Theorem 3 (finite-alphabet pullback).** This gives `¬ Statement` in the Statement's own
  finite-alphabet, operational form. The `+ε` slack in `IsCascadeAchievable` is handled by
  continuity. The constants at `Δ = 5·10⁻³` (`K = 3601`) were re-run with the authors' script and
  checked by hand.
- **Theorem 4 (binary erasure identity and universal lower bound).** Re-derived. Numerically checked
  by `attempts/cascade-rate-distortion-side-info/code/review_bec_identity_check.py` on 400 random
  corner tuples (identity error `2.4e-15`; lower bound never violated).

## Qualifications

1. **Framing.** Cuff–Su–El Gamal (arXiv:0905.1883) present `R_out` as an outer bound and prove it
   tight only in special cases. They never conjecture that it is tight in general. The paper refutes
   the catalog's formal `Statement`, not a published conjecture, so "disproves" should be read in
   that sense.
2. **Related work.** The README's description of VTD 2006 ("stronger side information at Node 3")
   is correct and agrees with CSE §I. The *catalog* file had wrongly said that VTD solved the
   Gaussian case of this problem; that bullet has now been corrected.
3. **Novelty is not established.** We found no prior statement of the result, but our search was
   limited. Not checked: Tandon–Mohajer–Poor, "Cascade source coding with erased side information"
   (ISIT 2011), which could bear on Theorem 4 and Conjecture 1; the theses of Cuff and Su; and the
   El Gamal–Kim *NIT* exercises. The mechanism (the relay cannot remove the encoder's quantization
   noise) may be folklore.
4. **Theorem 4** separates the CSE *inner* bound from `R_out`. It is not an operational gap.
   Conjecture 1 remains open.
5. The Lloyd–Max thresholds (`K = 96`, `K = 200`) rest on quadrature and were not re-run. They are
   numerical evidence, not part of the proof.
6. There is no Lean disproof. The README's "Strong candidate for IEEE Trans." is the authoring
   session's self-assessment and is not endorsed here.
