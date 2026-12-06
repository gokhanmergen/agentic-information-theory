import InfoTheory.Known.Channels
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Finite information radius for a channel with reachable outputs

The maximizing input law has full output support. The one-sided derivative
toward each point input bounds the mean log likelihood of every row.
-/

open scoped BigOperators

namespace InfoTheory.Solutions.DnaStorageUnorderedChannel

variable {X Y : Type*} [Fintype X] [Fintype Y]

private def outputMass (W : DMC X Y) (p : X → ℝ) (y : Y) : ℝ :=
  ∑ x, p x * W.trans x y

private noncomputable def rowEntropy (W : DMC X Y) (x : X) : ℝ :=
  ∑ y, Real.negMulLog (W.trans x y)

private noncomputable def entropyObjective (W : DMC X Y) (p : X → ℝ) : ℝ :=
  (∑ y, Real.negMulLog (outputMass W p y)) - ∑ x, p x * rowEntropy W x

private theorem entropyObjective_eq (W : DMC X Y) (P : ProbDist X) :
    entropyObjective W P.pmf = W.mutualInfo P * Real.log 2 := by
  rw [Known.mutualInfo_eq_entropy_output_sub, Known.shannonEntropy_eq_sum_negMulLog]
  unfold entropyObjective rowEntropy
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hrow (x : X) :
      (∑ y, negPLogP (W.trans x y)) = (∑ y, Real.negMulLog (W.trans x y)) / Real.log 2 := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun y _ => Known.negPLogP_eq_negMulLog (W.nonneg x y)
  simp_rw [hrow, ← mul_div_assoc, ← Finset.sum_div]
  change _ - _ = (_ / Real.log 2 - _ / Real.log 2) * Real.log 2
  field_simp
  rfl

private theorem continuous_entropyObjective (W : DMC X Y) : Continuous (entropyObjective W) := by
  unfold entropyObjective outputMass
  apply Continuous.sub
  · exact continuous_finsetSum Finset.univ fun y _ => Real.continuous_negMulLog.comp
      (continuous_finsetSum Finset.univ fun x _ => (continuous_apply x).mul continuous_const)
  · exact continuous_finsetSum Finset.univ fun x _ => (continuous_apply x).mul continuous_const

open Classical in
private noncomputable def inputTilt (p : X → ℝ) (x : X) (t : ℝ) (a : X) : ℝ :=
  (1 - t) * p a + t * (if a = x then 1 else 0)

private theorem inputTilt_mem_simplex {p : X → ℝ} (hp : p ∈ stdSimplex ℝ X)
    (x : X) {t : ℝ} (ht : t ∈ Set.Icc 0 1) : inputTilt p x t ∈ stdSimplex ℝ X := by
  classical
  refine ⟨fun a => ?_, ?_⟩
  · unfold inputTilt
    apply add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (hp.1 a))
    exact mul_nonneg ht.1 (by split_ifs <;> norm_num)
  · simp only [inputTilt, Finset.sum_add_distrib, ← Finset.mul_sum, hp.2]
    simp

private theorem sum_inputTilt (p : X → ℝ) (x : X) (t : ℝ) (g : X → ℝ) :
    (∑ a, inputTilt p x t a * g a) = (1 - t) * (∑ a, p a * g a) + t * g x := by
  classical
  simp only [inputTilt, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  simp [ite_mul]

private theorem objective_inputTilt (W : DMC X Y) (p : X → ℝ) (x : X) (t : ℝ) :
    entropyObjective W (inputTilt p x t) =
      (∑ y, Real.negMulLog ((1 - t) * outputMass W p y + t * W.trans x y)) -
        ((1 - t) * (∑ a, p a * rowEntropy W a) + t * rowEntropy W x) := by
  unfold entropyObjective outputMass
  simp only [sum_inputTilt]

private theorem maximizing_output_pos (W : DMC X Y) {p : X → ℝ} (hp : p ∈ stdSimplex ℝ X)
    (hmax : IsMaxOn (entropyObjective W) (stdSimplex ℝ X) p)
    (hreach : ∀ y, ∃ x, 0 < W.trans x y) (y : Y) : 0 < outputMass W p y := by
  classical
  have hnon (z) : 0 ≤ outputMass W p z :=
    Finset.sum_nonneg fun x _ => mul_nonneg (hp.1 x) (W.nonneg _ _)
  by_contra h
  have hzero := le_antisymm (le_of_not_gt h) (hnon y)
  obtain ⟨x, hw⟩ := hreach y
  let t := Real.exp (- (|entropyObjective W p| / W.trans x y + 1))
  have ht : 0 < t := Real.exp_pos _
  have ht' : t ≤ 1 := Real.exp_le_one_iff.mpr (by
    have hq := div_nonneg (abs_nonneg (entropyObjective W p)) hw.le
    linarith)
  let R (z : Y) := Real.negMulLog ((1 - t) * outputMass W p z + t * W.trans x z) -
    ((1 - t) * Real.negMulLog (outputMass W p z) + t * Real.negMulLog (W.trans x z))
  have hR (z) : 0 ≤ R z := by
    apply sub_nonneg.mpr
    exact Real.concaveOn_negMulLog.2 (hnon z) (W.nonneg x z)
      (sub_nonneg.mpr ht') ht.le (by ring)
  have hRy : R y = -(t * W.trans x y) * Real.log t := by
    simp only [R, hzero, mul_zero, zero_add, Real.negMulLog_zero, Real.negMulLog_mul]
    rw [Real.negMulLog]
    ring
  have hsum : (∑ z, R z) = entropyObjective W (inputTilt p x t) -
      (1 - t) * entropyObjective W p := by
    rw [objective_inputTilt]
    simp only [R, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      entropyObjective, rowEntropy]
    ring
  have hle := Finset.single_le_sum (fun z _ => hR z) (Finset.mem_univ y)
  have hmax' : entropyObjective W (inputTilt p x t) ≤ entropyObjective W p :=
    hmax (inputTilt_mem_simplex hp x ⟨ht.le, ht'⟩)
  rw [hRy, hsum] at hle
  have hlog : Real.log t = - (|entropyObjective W p| / W.trans x y + 1) := Real.log_exp _
  rw [hlog] at hle
  have hcalc : -(t * W.trans x y) * - (|entropyObjective W p| / W.trans x y + 1) =
      t * (|entropyObjective W p| + W.trans x y) := by field_simp
  rw [hcalc] at hle
  have hab := le_abs_self (entropyObjective W p)
  have hh := mul_lt_mul_of_pos_left (show entropyObjective W p <
    |entropyObjective W p| + W.trans x y by linarith) ht
  linarith

private theorem outputMass_sum (W : DMC X Y) (P : ProbDist X) :
    (∑ y, outputMass W P.pmf y) = 1 := (W.joint P).snd.sum_one

private theorem rowLikelihood_eq (W : DMC X Y) (P : ProbDist X) (x : X)
    (hpos : ∀ y, 0 < outputMass W P.pmf y) :
    (∑ y, W.trans x y * Real.log (W.trans x y / outputMass W P.pmf y)) =
      (∑ y, (W.trans x y - outputMass W P.pmf y) * (- Real.log (outputMass W P.pmf y) - 1)) -
        (rowEntropy W x - ∑ a, P.pmf a * rowEntropy W a) + entropyObjective W P.pmf := by
  have h (y : Y) :
      W.trans x y * Real.log (W.trans x y / outputMass W P.pmf y) =
        (W.trans x y - outputMass W P.pmf y) * (- Real.log (outputMass W P.pmf y) - 1) -
          Real.negMulLog (W.trans x y) + Real.negMulLog (outputMass W P.pmf y) +
          (W.trans x y - outputMass W P.pmf y) := by
    by_cases hz : W.trans x y = 0
    · rw [hz]
      simp only [zero_mul, Real.negMulLog]
      ring
    · rw [Real.log_div hz (hpos y).ne']
      simp only [Real.negMulLog]
      ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, W.sum_one, outputMass_sum,
    sub_self, add_zero, rowEntropy, entropyObjective]
  ring

set_option maxHeartbeats 800000 in
/-- A common positive reference output whose expected log likelihood on
each row is at most channel capacity, in natural-log units. -/
theorem finite_information_radius [Nonempty X] (W : DMC X Y)
    (hreach : ∀ y, ∃ x, 0 < W.trans x y) :
    ∃ Q : ProbDist Y, (∀ y, 0 < Q.pmf y) ∧
      ∀ x, (∑ y, W.trans x y * Real.log (W.trans x y / Q.pmf y)) ≤ W.capacity * Real.log 2 := by
  classical
  obtain ⟨p, hp, hmax⟩ := (isCompact_stdSimplex ℝ X).exists_isMaxOn
    ⟨ProbDist.uniform.pmf, ProbDist.uniform.nonneg, ProbDist.uniform.sum_one⟩
    (continuous_entropyObjective W).continuousOn
  let P : ProbDist X := ⟨p, hp.1, hp.2⟩
  let Q := (W.joint P).snd
  have hpos : ∀ y, 0 < outputMass W P.pmf y := maximizing_output_pos W hp hmax hreach
  refine ⟨Q, hpos, fun x => ?_⟩
  let F (t : ℝ) := entropyObjective W (inputTilt p x t)
  let slope := (∑ y, (W.trans x y - outputMass W p y) * (- Real.log (outputMass W p y) - 1)) -
    (rowEntropy W x - ∑ a, p a * rowEntropy W a)
  have hlin (c a : ℝ) :
      HasDerivAt (fun t : ℝ => (1 - t) * c + t * a) (a - c) 0 := by
    convert (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id 0)).mul_const c).add
      ((hasDerivAt_id (0 : ℝ)).mul_const a) using 1
    · funext t
      simp only [Pi.add_apply, Pi.sub_apply, id_eq]
    · ring
  have hd : HasDerivAt F slope 0 := by
    simp only [F, objective_inputTilt]
    apply HasDerivAt.sub _ (hlin _ _)
    apply HasDerivAt.fun_sum
    intro y _
    let g (t : ℝ) := (1 - t) * outputMass W p y + t * W.trans x y
    have hg : g 0 = outputMass W p y := by simp [g]
    have hne : g 0 ≠ 0 := fun he => (hpos y).ne' (hg.symm.trans he)
    have hg' : HasDerivAt g (W.trans x y - outputMass W p y) 0 := hlin _ _
    have hh := (Real.hasDerivAt_negMulLog hne).comp 0 hg'
    rw [hg, mul_comm] at hh
    exact hh
  have hF0 : F 0 = entropyObjective W p := by
    change entropyObjective W (inputTilt p x 0) = entropyObjective W p
    congr 1
    funext a
    simp [inputTilt]
  have hF : IsMaxOn F (Set.Icc (0 : ℝ) 1) 0 := by
    intro t ht
    rw [hF0]
    exact hmax (inputTilt_mem_simplex hp x ht)
  have hcone : (1 : ℝ) ∈ posTangentConeAt (Set.Icc (0 : ℝ) 1) 0 := by
    apply mem_posTangentConeAt_of_segment_subset
    simp only [zero_add]
    rw [segment_eq_Icc (by norm_num)]
  have hsl := hF.isLocalMaxOn.hasFDerivWithinAt_nonpos hd.hasFDerivAt.hasFDerivWithinAt hcone
  have hsl' : slope ≤ 0 := by simpa using hsl
  change (∑ y, W.trans x y * Real.log (W.trans x y / outputMass W P.pmf y)) ≤ _
  rw [rowLikelihood_eq W P x hpos]
  change slope + entropyObjective W P.pmf ≤ _
  rw [entropyObjective_eq]
  exact (add_le_of_nonpos_left hsl').trans (mul_le_mul_of_nonneg_right
    (Known.mutualInfo_le_capacity W P) (Real.log_pos (by norm_num)).le)

run_cmd do
  let decl := ``finite_information_radius
  let extra := (← Lean.collectAxioms decl).filter
    fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.DnaStorageUnorderedChannel
