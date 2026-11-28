import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Filter Set
open scoped Topology

namespace DeletionQuarterTransfer

noncomputable def blockError (n : ℕ) : ℝ :=
  (Real.log ((n : ℝ) + 1) / Real.log 2 + 1) / (n : ℝ)

theorem blockError_tendsto : Tendsto blockError atTop (𝓝 0) := by
  have hNat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hShift : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 hNat
  have hReal := Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 (by norm_num)
  have hLog : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 0) := by
    have hEq (n : ℕ) : (1 : ℝ) * ((n : ℝ) + 1) + -1 = (n : ℝ) := by ring
    simpa only [Function.comp_def, pow_one, hEq] using hReal.comp hShift
  have hInv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hNat
  have h : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) / (n : ℝ) / Real.log 2 +
      (n : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa only [zero_div, zero_add] using (hLog.div_const (Real.log 2)).add hInv
  convert h using 1
  funext n
  simp only [blockError, add_div, one_div, div_div]
  rw [mul_comm (Real.log 2) (n : ℝ)]

/-- A finite-block converse with a vanishing error bounds the infimum of normalized block rates. -/
theorem infimum_le_of_finite_converse (rate : ℕ → ℝ) (bound : ℝ)
    (hNonneg : ∀ n > 0, 0 ≤ rate n)
    (hFinite : ∀ n > 0, rate n ≤ bound + blockError n) :
    sInf {r : ℝ | ∃ n : ℕ, 0 < n ∧ r = rate n} ≤ bound := by
  let S : Set ℝ := {r | ∃ n : ℕ, 0 < n ∧ r = rate n}
  have hBelow : BddBelow S := ⟨0, by
    rintro _ ⟨n, hn, rfl⟩
    exact hNonneg n hn⟩
  have hLim : Tendsto (fun n : ℕ => bound + blockError n) atTop (𝓝 bound) := by
    simpa only [add_zero] using tendsto_const_nhds.add blockError_tendsto
  refine ge_of_tendsto hLim ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn' : 0 < n := Nat.succ_le_iff.mp hn
  exact (csInf_le hBelow ⟨n, hn', rfl⟩).trans (hFinite n hn')

/-- Soysal's finite-block bound at one interior deletion probability implies the quarter benchmark.
The matched finite-block information inequality is the explicit input to this transfer. -/
theorem quarter_of_finite_converse (capacity : ℝ → ℝ) (rate : ℕ → ℝ)
    (hCapacity : capacity (13 / 20) = sInf {r : ℝ | ∃ n : ℕ, 0 < n ∧ r = rate n})
    (hRateNonneg : ∀ n > 0, 0 ≤ rate n)
    (hCapacityNonneg : ∀ d : ℝ, 0 < d → d < 1 → 0 ≤ capacity d)
    (hFinite : ∀ n > 0, rate n ≤ (1 - (13 / 20 : ℝ)) / 4 + blockError n) :
    sInf {r : ℝ | ∃ d : ℝ, 0 < d ∧ d < 1 ∧ r = capacity d / (1 - d)} ≤ 1 / 4 := by
  have hRatio : BddBelow {r : ℝ | ∃ d : ℝ, 0 < d ∧ d < 1 ∧ r = capacity d / (1 - d)} :=
    ⟨0, by
      rintro _ ⟨d, hd0, hd1, rfl⟩
      exact div_nonneg (hCapacityNonneg d hd0 hd1) (sub_nonneg.mpr hd1.le)⟩
  have hPoint : capacity (13 / 20) ≤ (1 - (13 / 20 : ℝ)) / 4 := by
    rw [hCapacity]
    exact infimum_le_of_finite_converse rate _ hRateNonneg hFinite
  refine (csInf_le hRatio ⟨13 / 20, by norm_num, by norm_num, rfl⟩).trans ?_
  apply (div_le_iff₀ (by norm_num : 0 < 1 - (13 / 20 : ℝ))).mpr
  linarith

/-- The conclusion follows directly from an information converse for every input law.
`info` measures finite-block mutual information in bits. -/
theorem quarter_of_pointwise_information_converse (capacity : ℝ → ℝ)
    (InputLaw : ℕ → Type) (info : (n : ℕ) → InputLaw n → ℝ)
    (hNonempty : ∀ n, Nonempty (InputLaw n))
    (hRateNonneg : ∀ n > 0, 0 ≤ sSup (range (info n)))
    (hCapacity : capacity (13 / 20) =
      sInf {r : ℝ | ∃ n : ℕ, 0 < n ∧ r = sSup (range (info n)) / (n : ℝ)})
    (hCapacityNonneg : ∀ d : ℝ, 0 < d → d < 1 → 0 ≤ capacity d)
    (hFinite : ∀ n > 0, ∀ P : InputLaw n,
      info n P / (n : ℝ) ≤ (1 - (13 / 20 : ℝ)) / 4 + blockError n) :
    sInf {r : ℝ | ∃ d : ℝ, 0 < d ∧ d < 1 ∧ r = capacity d / (1 - d)} ≤ 1 / 4 := by
  apply quarter_of_finite_converse capacity (fun n => sSup (range (info n)) / (n : ℝ)) hCapacity
    (fun n hn => div_nonneg (hRateNonneg n hn) (Nat.cast_nonneg n)) hCapacityNonneg
  intro n hn
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  apply (div_le_iff₀ hnR).mpr
  apply csSup_le
  · obtain ⟨P⟩ := hNonempty n
    exact ⟨info n P, P, rfl⟩
  · rintro _ ⟨P, rfl⟩
    exact (div_le_iff₀ hnR).mp (hFinite n hn P)

end DeletionQuarterTransfer

#print axioms DeletionQuarterTransfer.quarter_of_finite_converse

#print axioms DeletionQuarterTransfer.quarter_of_pointwise_information_converse
