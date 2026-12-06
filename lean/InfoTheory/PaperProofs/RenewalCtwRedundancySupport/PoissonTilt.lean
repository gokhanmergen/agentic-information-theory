import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pointwise count domination for the minimax coding construction. -/

namespace InfoTheory.PaperProofs.RenewalCtwRedundancy

open scoped BigOperators Nat

noncomputable def poissonMass (mean : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-mean) * (mean ^ k / (k ! : ℝ))

noncomputable def geometricMass (tilt : ℝ) (k : ℕ) : ℝ :=
  (1 - tilt⁻¹) * tilt⁻¹ ^ k

/-- The cost of a common tilt in a bin with a total mean and a cardinality budget. -/
noncomputable def tiltCost (mean size tilt : ℝ) : ℝ :=
  (tilt - 1) * mean + size * Real.log (1 / (1 - tilt⁻¹))

theorem poissonMass_le_exp_tilt {mean tilt : ℝ} (hm : 0 ≤ mean) (ht : 1 < tilt) (k : ℕ) :
    poissonMass mean k ≤ Real.exp ((tilt - 1) * mean) * tilt⁻¹ ^ k := by
  have ht' : 0 < tilt := zero_lt_one.trans ht
  have hscale : tilt⁻¹ ^ k * ((tilt * mean) ^ k / (k ! : ℝ)) = mean ^ k / (k ! : ℝ) := by
    rw [mul_pow, ← mul_div_assoc, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ ht'.ne', one_pow,
      one_mul]
  calc
    poissonMass mean k = Real.exp (-mean) *
        (tilt⁻¹ ^ k * ((tilt * mean) ^ k / (k ! : ℝ))) := by rw [hscale]; rfl
    _ ≤ Real.exp (-mean) * (tilt⁻¹ ^ k * Real.exp (tilt * mean)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left
          (Real.pow_div_factorial_le_exp _ (mul_nonneg ht'.le hm) k) (by positivity))
        (Real.exp_pos _).le
    _ = _ := by
      rw [show (tilt - 1) * mean = -mean + tilt * mean by ring, Real.exp_add]
      ring

/-- Simultaneous domination of a bin of independent Poisson counts by geometric counts. -/
theorem poisson_bin_domination {ι : Type*} (bin : Finset ι) (μ : ι → ℝ) (count : ι → ℕ)
    {mean size tilt : ℝ} (hμ : ∀ i ∈ bin, 0 ≤ μ i) (hmean : ∑ i ∈ bin, μ i ≤ mean)
    (hsize : (bin.card : ℝ) ≤ size) (ht : 1 < tilt) :
    (∏ i ∈ bin, poissonMass (μ i) (count i)) ≤
      Real.exp (tiltCost mean size tilt) * ∏ i ∈ bin, geometricMass tilt (count i) := by
  have ht0 : 0 < tilt := zero_lt_one.trans ht
  have hbase : 0 < 1 - tilt⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ ht)
  have hlog : 0 ≤ Real.log (1 / (1 - tilt⁻¹)) := by
    apply Real.log_nonneg
    rw [one_le_div hbase]
    have : 0 ≤ tilt⁻¹ := by positivity
    linarith
  have he (u : ℝ) (k : ℕ) :
      Real.exp ((tilt - 1) * u) * tilt⁻¹ ^ k =
        Real.exp ((tilt - 1) * u + Real.log (1 / (1 - tilt⁻¹))) * geometricMass tilt k := by
    rw [Real.exp_add, Real.exp_log (by positivity), geometricMass]
    field_simp
  have hc :
      (∑ i ∈ bin, ((tilt - 1) * μ i + Real.log (1 / (1 - tilt⁻¹)))) ≤
        tiltCost mean size tilt := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, tiltCost]
    exact add_le_add (mul_le_mul_of_nonneg_left hmean (by linarith))
      (mul_le_mul_of_nonneg_right hsize hlog)
  calc
    _ ≤ ∏ i ∈ bin, (Real.exp ((tilt - 1) * μ i) * tilt⁻¹ ^ count i) :=
      Finset.prod_le_prod₀ (fun i hi => by
        have := hμ i hi
        unfold poissonMass
        positivity) (fun i hi => poissonMass_le_exp_tilt (hμ i hi) ht _)
    _ = Real.exp (∑ i ∈ bin, ((tilt - 1) * μ i + Real.log (1 / (1 - tilt⁻¹)))) *
          ∏ i ∈ bin, geometricMass tilt (count i) := by
      simp_rw [he, Finset.prod_mul_distrib, Real.exp_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hc)
      (Finset.prod_nonneg fun i _ => mul_nonneg hbase.le (by positivity))

private theorem tiltCost_add_one (mean size : ℝ) {r : ℝ} (hr : 0 < r) :
    tiltCost mean size (1 + r) = r * mean + size * Real.log (1 + 1 / r) := by
  have h1 : 0 < 1 + r := by positivity
  have h2 : 0 < 1 - (1 + r)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith))
  have harg : 1 / (1 - (1 + r)⁻¹) = 1 + 1 / r := by
    field_simp [hr.ne']
    ring
  rw [tiltCost, harg]
  ring

theorem dense_bin_tilt_cost {mean size : ℝ} (hm : 0 < mean) (hs : 0 < size) :
    tiltCost mean size (1 + size / mean) =
      size * (1 + Real.log (1 + mean / size)) := by
  rw [tiltCost_add_one mean size (div_pos hs hm), one_div_div]
  field_simp

theorem sparse_bin_tilt_cost {mean size : ℝ} (hm : 0 < mean) (hs : 0 < size) :
    tiltCost mean size (1 + Real.sqrt (size / mean)) ≤ 2 * Real.sqrt (mean * size) := by
  have hr := Real.sqrt_pos.2 (div_pos hs hm)
  rw [tiltCost_add_one mean size hr]
  have hl : Real.log (1 + 1 / Real.sqrt (size / mean)) ≤ 1 / Real.sqrt (size / mean) := by
    have h := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / Real.sqrt (size / mean) by positivity)
    linarith
  have hmul : Real.sqrt (size / mean) * mean = Real.sqrt (mean * size) := by
    calc
      _ = Real.sqrt (size / mean) * Real.sqrt (mean ^ 2) := by rw [Real.sqrt_sq hm.le]
      _ = Real.sqrt ((size / mean) * mean ^ 2) :=
        (Real.sqrt_mul (div_nonneg hs.le hm.le) _).symm
      _ = _ := by
        congr 1
        field_simp
  have hdiv : size * (1 / Real.sqrt (size / mean)) = Real.sqrt (mean * size) := by
    rw [← hmul]
    rw [mul_one_div]
    apply (div_eq_iff hr.ne').2
    rw [mul_right_comm, ← sq, Real.sq_sqrt (div_nonneg hs.le hm.le), div_mul_cancel₀ _ hm.ne']
  calc
    _ ≤ Real.sqrt (size / mean) * mean + size * (1 / Real.sqrt (size / mean)) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hl hs.le) _
    _ = _ := by rw [hmul, hdiv]; ring

end InfoTheory.PaperProofs.RenewalCtwRedundancy
