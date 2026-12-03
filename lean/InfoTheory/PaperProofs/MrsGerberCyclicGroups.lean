import InfoTheory.PaperProofs.MrsGerberCyclicGroupsSupport.Z6
import InfoTheory.PaperProofs.MrsGerberCyclicGroupsSupport.EqualityCase
import InfoTheory.PaperProofs.MrsGerberCyclicGroupsSupport.QuadFourier
import InfoTheory.PaperProofs.MrsGerberCyclicGroupsSupport.Theorem2

/-!
# Lean proofs for "Disproof of the Generalized Mrs. Gerber's Lemma Conjecture for Composite
Cyclic and Finite Abelian Groups"

Kernel-checked proofs of the stated results of `paper/mrs-gerber-cyclic-groups-disproof/main.tex`.
`G` is any finite abelian group (`AddCommGroup G`, `Fintype G`); `ℤ/qℤ` is `Fin q`.
`fGe G u v` is the paper's `f_G` (eq. (1), `≥` constraints) and `fEq G u v` is `f̃_G`
(eq. (2), equality constraints; Jog–Anantharam's own function). For `q > 0`,
`minCyclicSumEntropy_eq_fGe` identifies the catalog function `minCyclicSumEntropy q` with
`fGe (Fin q)`.

| paper | Lean |
|---|---|
| eq. (3) (max bound) | `entropy_le_sumDist_left`, `entropy_le_sumDist_right` |
| existence of a subgroup of order `d ∣ |G|` | `exists_addSubgroup_card_eq` |
| Prop. 1 (items 1–2), all finite abelian `G` | `proposition1` |
| Prop. 1, secant bound (eq. (secant-ub)) | `proposition1_secant` |
| Remark 1 (`ℤ/6ℤ`; general subgroup form) | `remark1_Z6` (`remark1_left`, `remark1_right`) |
| Lemma 1 | `lemma1_mult` |
| Lemma 2(1), Lemma 2(2) | `lemma2_part1`, `lemma2_part2` |
| Lemmas 3, 4, 5 | `lemma3_L1`, `lemma4_L2`, `lemma5_L3` |
| eqs. (ln2-bounds), (ln32-bound), (log23-bound) | `printed_ln2_bounds`, `printed_ln32_bound`, `printed_log23_bound` |
| numerics in the proof of Thm 1; certified margin | `printed_theorem1_numerics`, `printed_margin` |
| Thm 1, eqs. (thm1-u1), (thm1-u2), (thm1-mid) | `theorem1_u1`, `theorem1_u2`, `theorem1_mid` |
| Thm 1, `9/(8 ln 2) < 1/(log₂ 3 - 1)` | `theorem1_coeff` |
| Thm 1, eq. (thm1-viol) for `f₆` and `f̃₆` | `theorem1_violation_fGe`, `theorem1_violation_fEq` |
| Thm 1, non-convexity of `f₆` and `f̃₆` on `[0, log₂ 6]` | `theorem1_not_convex` |
| JA Conjecture 1 (arXiv:1207.6355) is false | `jogAnantharamConjecture1_false` |
| Lemma 6 (equality case) | `lemma6_equality_case` |
| Lemma 7 (quadratic Fourier expansion), incl. Parseval | `lemma7_quad_fourier` (`parseval`, `taylorErr_abs_le`) |
| Thm 2, proof: eqs. (cond-gap), (quot-lb), (mass-loss) | `cond_gap`, `quot_lb`, `binaryEntropy_le_quot`, `four_mul_le_negPLogP` |
| Thm 2, proof: character pairing, eq. (conv-quad) | `conv_fourier_le`, `core_bound` |
| Thm 2, eq. (gen-limsup) (compactness + Lemma 6) | `lower_bound_eventually` |
| Thm 2, eq. (gen-liminf) (constructions `p_γ`) | `construction`, `fEq_upper` |
| Thm 2 (both limits equal `c(d)`) | `theorem2` |
| Cor 1; ratio condition `⇔ c(d₂) < 1/log₂(d₂/d₁)` | `corollary1`, `ratio_cond_iff` |
| Cor 1, multiples of 6, 10, 12, 15, 21, 35 | `corollary1_examples` |
-/

-- Fail the build if any headline result depends on a non-standard axiom.
run_cmd do
  for result in [
      ``InfoTheory.PaperProofs.MrsGerberCyclicGroups.entropy_le_sumDist_left,
      ``InfoTheory.PaperProofs.MrsGerberCyclicGroups.entropy_le_sumDist_right,
      ``InfoTheory.PaperProofs.MrsGerberCyclicGroups.exists_addSubgroup_card_eq,
      ``InfoTheory.PaperProofs.MrsGerberCyclicGroups.proposition1,
      ``InfoTheory.PaperProofs.MrsGerberCyclicGroups.proposition1_secant,
      ``InfoTheory.PaperProofs.MrsGerberCyclicGroups.remark1_left,
      ``InfoTheory.PaperProofs.MrsGerberCyclicGroups.remark1_right,
      ``InfoTheory.PaperProofs.MrsGerberCyclicGroups.remark1_Z6,
      ``InfoTheory.PaperProofs.MrsGerberCyclicGroups.lemma1_mult,
      ``InfoTheory.PaperProofs.MrsGerberCyclicGroups.lemma2_part1,
      ``InfoTheory.PaperProofs.MrsGerberCyclicGroups.lemma2_part2,
      ``InfoTheory.PaperProofs.MrsGerberCyclicGroups.lemma3_L1,
      ``InfoTheory.PaperProofs.MrsGerberCyclicGroups.lemma4_L2,
      ``InfoTheory.PaperProofs.MrsGerberCyclicGroups.lemma5_L3,
      ``InfoTheory.PaperProofs.MrsGerberCyclicGroups.printed_ln2_bounds,
      ``InfoTheory.PaperProofs.MrsGerberCyclicGroups.printed_ln32_bound,
      ``InfoTheory.PaperProofs.MrsGerberCyclicGroups.printed_log23_bound,
      ``InfoTheory.PaperProofs.MrsGerberCyclicGroups.printed_theorem1_numerics,
      ``InfoTheory.PaperProofs.MrsGerberCyclicGroups.printed_margin,
      ``InfoTheory.PaperProofs.MrsGerberCyclicGroups.minCyclicSumEntropy_eq_fGe,
      ``InfoTheory.PaperProofs.MrsGerberCyclicGroups.theorem1_u1,
      ``InfoTheory.PaperProofs.MrsGerberCyclicGroups.theorem1_u2,
      ``InfoTheory.PaperProofs.MrsGerberCyclicGroups.theorem1_mid,
      ``InfoTheory.PaperProofs.MrsGerberCyclicGroups.theorem1_coeff,
      ``InfoTheory.PaperProofs.MrsGerberCyclicGroups.theorem1_violation_fGe,
      ``InfoTheory.PaperProofs.MrsGerberCyclicGroups.theorem1_violation_fEq,
      ``InfoTheory.PaperProofs.MrsGerberCyclicGroups.theorem1_not_convex,
      ``InfoTheory.PaperProofs.MrsGerberCyclicGroups.jogAnantharamF_Z6_not_convex,
      ``InfoTheory.PaperProofs.MrsGerberCyclicGroups.jogAnantharamConjecture1_false,
      ``InfoTheory.PaperProofs.MrsGerberCyclicGroups.lemma6_equality_case,
      ``InfoTheory.PaperProofs.MrsGerberCyclicGroups.parseval,
      ``InfoTheory.PaperProofs.MrsGerberCyclicGroups.taylorErr_abs_le,
      ``InfoTheory.PaperProofs.MrsGerberCyclicGroups.lemma7_quad_fourier,
      ``InfoTheory.PaperProofs.MrsGerberCyclicGroups.cond_gap,
      ``InfoTheory.PaperProofs.MrsGerberCyclicGroups.quot_lb,
      ``InfoTheory.PaperProofs.MrsGerberCyclicGroups.conv_fourier_le,
      ``InfoTheory.PaperProofs.MrsGerberCyclicGroups.core_bound,
      ``InfoTheory.PaperProofs.MrsGerberCyclicGroups.lower_bound_eventually,
      ``InfoTheory.PaperProofs.MrsGerberCyclicGroups.construction,
      ``InfoTheory.PaperProofs.MrsGerberCyclicGroups.fEq_upper,
      ``InfoTheory.PaperProofs.MrsGerberCyclicGroups.theorem2,
      ``InfoTheory.PaperProofs.MrsGerberCyclicGroups.ratio_cond_iff,
      ``InfoTheory.PaperProofs.MrsGerberCyclicGroups.corollary1,
      ``InfoTheory.PaperProofs.MrsGerberCyclicGroups.corollary1_examples] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
