import InfoTheory.Solutions.PolarCodeScalingExponentSupport.CentralHashTests
import InfoTheory.Solutions.PolarCodeScalingExponentSupport.LabeledPrefix
import InfoTheory.Solutions.PolarCodeScalingExponentSupport.SurprisalTail

/-! Uniform bounds on the mass discarded before the random kernel tests. -/

open scoped BigOperators

namespace InfoTheory.Solutions.PolarCodeScalingExponent

theorem leftDiscard_eq_sum {L X : Type*} [Fintype L] [Fintype X]
    (Q : ProbDist L) (P : L → ProbDist X) (c : ℝ) :
    leftDiscard Q P c =
      ∑ l, Q.pmf l * ∑ z, if c < (P l).pmf z then (P l).pmf z else 0 := by
  classical
  unfold leftDiscard
  refine Finset.sum_congr rfl fun l _ => congrArg (fun r => Q.pmf l * r) ?_
  rw [← (P l).sum_one, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun z _ => by
    by_cases h : (P l).pmf z ≤ c
    · simp [retained, h, not_lt_of_ge h]
    · simp [retained, h, lt_of_not_ge h]

theorem rightDiscard_eq_sum {L X : Type*} [Fintype L] [Fintype X]
    (Q : ProbDist L) (P : L → ProbDist X) (B : ℝ) :
    rightDiscard Q P B =
      ∑ l, Q.pmf l * ∑ z, if (P l).pmf z < 1 / B then (P l).pmf z else 0 := by
  unfold rightDiscard heavyList
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]

namespace ReliabilityLabels

variable {L : Type} [Fintype L]

/-- Mean surprisal per physical noise bit in natural-log units. -/
noncomputable def surprisalMean (R : ReliabilityLabels L) : ℝ :=
  Real.log 2 * R.channel.entropy

private theorem noise_surprisal_mean (R : ReliabilityLabels L) :
    (∑ l, R.law.pmf l * ∑ b, (R.noise l).pmf b * -Real.log ((R.noise l).pmf b)) =
      R.surprisalMean := by
  have he (l : L) : (∑ b, (R.noise l).pmf b * -Real.log ((R.noise l).pmf b)) =
      Real.log 2 * binaryEntropy (R.crossover l) := by
    let a := R.crossover l
    rw [zmodTwo_sum, noise_zero, noise_one, binaryEntropy,
      Known.negPLogP_eq_negMulLog (R.crossover_nonneg l),
      Known.negPLogP_eq_negMulLog (by linarith [R.crossover_le_half l])]
    unfold Real.negMulLog
    field_simp [show Real.log 2 ≠ 0 from (Real.log_pos (by norm_num)).ne']
    ring
  simp_rw [he, mul_left_comm (R.law.pmf _), ← Finset.mul_sum, surprisalMean, entropy_channel]

private noncomputable def centeredNoiseSurprisal (R : ReliabilityLabels L) {ℓ : ℕ}
    (ls : Fin ℓ → L) (z : Fin ℓ → ZMod 2) : ℝ :=
  ∑ i, (-Real.log ((R.noise (ls i)).pmf (z i)) - R.surprisalMean)

private theorem centeredNoiseSurprisal_eq (R : ReliabilityLabels L) {ℓ : ℕ}
    (ls : Fin ℓ → L) (z : Fin ℓ → ZMod 2) (hp : 0 < (R.physicalNoise ls).pmf z) :
    R.centeredNoiseSurprisal ls z = -Real.log ((R.physicalNoise ls).pmf z) - (ℓ : ℝ) * R.surprisalMean := by
  unfold centeredNoiseSurprisal
  rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  congr 2
  change (∑ i, Real.log ((R.noise (ls i)).pmf (z i))) =
    Real.log (∏ i, (R.noise (ls i)).pmf (z i))
  symm
  exact Real.log_prod fun i hi h => hp.ne' (Finset.prod_eq_zero hi h)

/-- One atypical-probability bound controls both the mass above the
low-prefix cap and the mass below the high-prefix list threshold. -/
theorem labelNoise_discards_le {ℓ : ℕ} (hℓ : 0 < ℓ) (R : ReliabilityLabels L)
    {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ (ℓ : ℝ) * (68 * Real.exp (1 / 2))) :
    let Q := R.labelWordLaw ℓ
    let P := R.physicalNoise (ℓ := ℓ)
    let m := (ℓ : ℝ) * R.surprisalMean
    let A := 2 * Real.exp (-(w ^ 2) / (4 * ℓ * (68 * Real.exp (1 / 2))))
    leftDiscard Q P (Real.exp (-m + w)) ≤ A ∧
      rightDiscard Q P (Real.exp (m + w)) ≤ A := by
  classical
  let Q := R.labelWordLaw ℓ
  let P := R.physicalNoise (ℓ := ℓ)
  let μ := R.surprisalMean
  let m := (ℓ : ℝ) * μ
  let C : ℝ := 68 * Real.exp (1 / 2)
  have hμ₀ : 0 ≤ μ := mul_nonneg (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le R.channel.entropy_mem_Icc.1
  have hlog := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
  have hμ₁ : μ ≤ 1 := by
    exact (mul_le_mul_of_nonneg_left R.channel.entropy_mem_Icc.2
      (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))).trans (by norm_num at hlog ⊢; exact hlog.le)
  let e : ((Fin ℓ → L) × (Fin ℓ → ZMod 2)) ≃ (Fin ℓ → L × ZMod 2) :=
    { toFun := fun v i => (v.1 i, v.2 i)
      invFun := fun z => (fun i => (z i).1, fun i => (z i).2)
      left_inv := fun v => Prod.ext rfl rfl
      right_inv := fun z => funext fun i => Prod.eta (z i) }
  have ht :
      (∑ ls, Q.pmf ls * ∑ z, if w ≤ |R.centeredNoiseSurprisal ls z| then
        (P ls).pmf z else 0) ≤ 2 * Real.exp (-(w ^ 2) / (4 * ℓ * C)) := by
    have h := binary_surprisal_iid_tail_quadratic_card_two (ZMod.card 2) R.law R.noise
      hℓ hμ₀ hμ₁ R.noise_surprisal_mean hw hw'
    dsimp only at h
    rw [← e.sum_comp, Fintype.sum_prod_type] at h
    refine le_trans (le_of_eq ?_) h
    refine Finset.sum_congr rfl fun ls _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    change (∏ i, R.law.pmf (ls i)) *
        (if w ≤ |R.centeredNoiseSurprisal ls z| then ∏ i, (R.noise (ls i)).pmf (z i) else 0) =
      (if w ≤ |R.centeredNoiseSurprisal ls z| then
        ∏ i, R.law.pmf (ls i) * (R.noise (ls i)).pmf (z i) else 0)
    rw [Finset.prod_mul_distrib]
    split_ifs <;> simp
  dsimp only
  constructor
  · rw [leftDiscard_eq_sum]
    refine (Finset.sum_le_sum fun ls _ => mul_le_mul_of_nonneg_left ?_ (Q.nonneg ls)).trans ht
    refine Finset.sum_le_sum fun z _ => ?_
    by_cases hz : Real.exp (-m + w) < (P ls).pmf z
    · have hp : 0 < (P ls).pmf z := (Real.exp_pos _).trans hz
      have hh : -m + w < Real.log ((P ls).pmf z) := (Real.lt_log_iff_exp_lt hp).mpr hz
      have hs := R.centeredNoiseSurprisal_eq ls z hp
      have ht' : w ≤ |R.centeredNoiseSurprisal ls z| := by
        have := neg_abs_le (R.centeredNoiseSurprisal ls z)
        change R.centeredNoiseSurprisal ls z = -Real.log ((P ls).pmf z) - m at hs
        linarith
      rw [ite_eq_left hz, ite_eq_left ht']
    · rw [ite_eq_right hz]
      split_ifs
      · exact (P ls).nonneg z
      · rfl
  · rw [rightDiscard_eq_sum]
    refine (Finset.sum_le_sum fun ls _ => mul_le_mul_of_nonneg_left ?_ (Q.nonneg ls)).trans ht
    refine Finset.sum_le_sum fun z _ => ?_
    rcases ((P ls).nonneg z).eq_or_lt with hp | hp
    · rw [← hp]
      simp
    by_cases hz : (P ls).pmf z < 1 / Real.exp (m + w)
    · have hh := hz
      rw [one_div, ← Real.exp_neg] at hh
      have hlog' : Real.log ((P ls).pmf z) < -(m + w) := (Real.log_lt_iff_lt_exp hp).mpr hh
      have hs := R.centeredNoiseSurprisal_eq ls z hp
      have ht' : w ≤ |R.centeredNoiseSurprisal ls z| := by
        have := le_abs_self (R.centeredNoiseSurprisal ls z)
        change R.centeredNoiseSurprisal ls z = -Real.log ((P ls).pmf z) - m at hs
        linarith
      rw [ite_eq_left hz, ite_eq_left ht']
    · rw [ite_eq_right hz]
      split_ifs
      · exact (P ls).nonneg z
      · rfl

end ReliabilityLabels

run_cmd do
  let decl := ``ReliabilityLabels.labelNoise_discards_le
  let extra := (← Lean.collectAxioms decl).filter
    fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.PolarCodeScalingExponent
