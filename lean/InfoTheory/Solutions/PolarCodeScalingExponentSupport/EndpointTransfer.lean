import InfoTheory.Solutions.PolarCodeScalingExponentSupport.KernelDistances
import InfoTheory.Solutions.PolarCodeScalingExponentSupport.PrefixBounds

/-! Relative child-entropy estimates near the noiseless and completely noisy endpoints. -/

open scoped BigOperators Matrix

namespace InfoTheory.Solutions.PolarCodeScalingExponent
open ReliabilityLabels

private theorem log_two_le_one : Real.log 2 ≤ 1 := by
  have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
  norm_num at h
  exact h.le

/-- The squared bias tail is linear in the parent deficit in the high-entropy regime. -/
theorem ReliabilityLabels.child_deficit_le_of_high_entropy {L : Type} [Fintype L]
    (R : ReliabilityLabels L) {ℓ k D : ℕ} (hℓ : 1 ≤ ℓ) (hD : 1 ≤ D)
    (G K : Fin ℓ → Fin ℓ → ZMod 2) (hK : Function.LeftInverse (kernelWord K) (kernelWord G))
    (a : Fin ℓ) (hk : k ≤ ℓ) (ha : a.val < k)
    (hH : (ℓ : ℝ) ^ 4 * (1 - R.channel.entropy) ≤ 1 / 8)
    (hinj : Function.Injective ((prefixMatrix K hk) *ᵥ ·))
    (hDist : ∀ z : Fin k → ZMod 2, z ≠ 0 → D ≤ binaryWeight (prefixMatrix K hk *ᵥ z)) :
    1 - (R.channel.child G a).entropy ≤
      (4 * (ℓ : ℝ) / Real.log 2) * ((ℓ : ℝ)⁻¹) ^ (D - 1) * (1 - R.channel.entropy) := by
  let n : ℝ := ℓ
  let x := n * R.averageSquaredBias
  let I := 1 - R.channel.entropy
  have hn : 1 ≤ n := by change (1 : ℝ) ≤ (ℓ : ℝ); exact_mod_cast hℓ
  have hn₀ : 0 < n := by linarith
  have hI : 0 ≤ I := sub_nonneg.mpr R.channel.entropy_mem_Icc.2
  have hx₀ : 0 ≤ x := mul_nonneg hn₀.le R.averageSquaredBias_nonneg
  have hx : x ≤ 2 * n * I := by
    have hb := R.averageSquaredBias_le_entropy_deficit
    change R.averageSquaredBias ≤ 2 * Real.log 2 * I at hb
    have hh := mul_le_mul_of_nonneg_right log_two_le_one (show 0 ≤ 2 * I by positivity)
    have hb' : R.averageSquaredBias ≤ 2 * I := hb.trans (by nlinarith only [hh])
    change n * R.averageSquaredBias ≤ 2 * n * I
    exact (mul_le_mul_of_nonneg_left hb' hn₀.le).trans_eq (by ring)
  have hn₂ : n ^ 2 ≤ n ^ 4 := by
    have h₁ : 1 ≤ n ^ 2 := one_le_pow₀ hn
    nlinarith only [mul_le_mul_of_nonneg_left h₁ (sq_nonneg n)]
  have hnx : x * n ≤ 1 / 2 := by
    have ht := mul_le_mul_of_nonneg_right hx hn₀.le
    have hu := mul_le_mul_of_nonneg_right hn₂ hI
    change n ^ 4 * I ≤ 1 / 8 at hH
    nlinarith only [ht, hu, hH]
  have hsmall := (le_mul_of_one_le_right hx₀ hn).trans hnx
  have hxinv : x ≤ n⁻¹ := by
    rw [← one_div]
    exact (le_div_iff₀ hn₀).mpr (hnx.trans (by norm_num))
  refine (R.child_deficit_le_prefix G K hK a hk ha).trans
    ((R.labelPrefix_deficit_le_of_column_distance K hk hinj hsmall hDist).trans ?_)
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  change 2 * x ^ D / Real.log 2 ≤ (4 * n / Real.log 2) * n⁻¹ ^ (D - 1) * I
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  apply (div_le_div_iff_of_pos_right hl).mpr
  conv_lhs => rw [show D = 1 + (D - 1) by omega, pow_add, pow_one]
  have hh := mul_le_mul hx (pow_le_pow_left₀ hx₀ hxinv (D - 1))
    (pow_nonneg hx₀ _) (show 0 ≤ 2 * n * I by positivity)
  nlinarith only [hh]

/-- At either endpoint every child minimum is bounded by the
total entropy or deficit, which is exactly the kernel size times the parent minimum. -/
theorem FiniteBMS.child_min_le_mul {ℓ : ℕ} (G K : Fin ℓ → Fin ℓ → ZMod 2)
    (hK : Function.LeftInverse (kernelWord K) (kernelWord G)) (W : FiniteBMS) (i : Fin ℓ) :
    min (W.child G i).entropy (1 - (W.child G i).entropy) ≤
      (ℓ : ℝ) * min W.entropy (1 - W.entropy) := by
  rw [mul_min_of_nonneg _ _ (Nat.cast_nonneg _)]
  apply le_min
  · refine (min_le_left _ _).trans ?_
    rw [← W.child_entropy_sum G K hK]
    exact Finset.single_le_sum (f := fun j => (W.child G j).entropy)
      (fun j _ => (W.child G j).entropy_mem_Icc.1) (Finset.mem_univ i)
  · refine (min_le_right _ _).trans ?_
    have h : (∑ j : Fin ℓ, (1 - (W.child G j).entropy)) = (ℓ : ℝ) * (1 - W.entropy) := by
      rw [Finset.sum_sub_distrib, W.child_entropy_sum G K hK]
      simp [mul_sub]
    rw [← h]
    exact Finset.single_le_sum (f := fun j => 1 - (W.child G j).entropy)
      (fun j _ => sub_nonneg.mpr (W.child G j).entropy_mem_Icc.2) (Finset.mem_univ i)

run_cmd do
  for decl in [``ReliabilityLabels.child_deficit_le_of_high_entropy, ``FiniteBMS.child_min_le_mul] do
    let extra := (← Lean.collectAxioms decl).filter
      fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.PolarCodeScalingExponent
