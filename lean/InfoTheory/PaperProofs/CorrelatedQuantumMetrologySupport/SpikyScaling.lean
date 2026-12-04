import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.SpikyProjection
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

/-! Scalar limits and rates of the exact spiky-kernel formulas. -/

open Filter Asymptotics
open scoped Topology Asymptotics

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

noncomputable section

private theorem sqrt_sub_spiky_pos {n : ℕ} (h : 0 < n) : 0 ≤ (2:ℝ)*n-1 := by
  have hh : (1:ℝ) ≤ n := by exact_mod_cast h
  linarith

private theorem tendsto_spiky_inv_nat : Tendsto (fun n : ℕ => ((n:ℝ)⁻¹)) atTop (𝓝 0) :=
  (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp tendsto_natCast_atTop_atTop

/-- The projection in Proposition 2(a) tends to `2/3`, strictly above
zero, along the sequence of physical covariance dimensions. -/
theorem spikyNormalizedProjection_tendsto :
    Tendsto (fun n : ℕ => (n:ℝ)*(1+Real.sqrt (2*n-1))^2/(((n:ℝ)+1)*(3*n-1))) atTop (𝓝 (2/3:ℝ)) := by
  let I (n : ℕ) := (n:ℝ)⁻¹
  let f (n : ℕ) := (Real.sqrt (I n)+Real.sqrt (2-I n))^2/((1+I n)*(3-I n))
  have hI : Tendsto I atTop (𝓝 0) := tendsto_spiky_inv_nat
  have hRoot₁ : Tendsto (fun n => Real.sqrt (I n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hI
  have hRoot₂ : Tendsto (fun n => Real.sqrt (2-I n)) atTop (𝓝 (Real.sqrt 2)) := by
    simpa only [Function.comp_def,sub_zero] using
      (Real.continuous_sqrt.tendsto (2-0)).comp (tendsto_const_nhds.sub hI)
  have hDen : Tendsto (fun n => (1+I n)*(3-I n)) atTop (𝓝 3) := by
    simpa only [add_zero,sub_zero,one_mul] using (hI.const_add 1).mul (tendsto_const_nhds.sub hI)
  have hF : Tendsto f atTop (𝓝 (2/3:ℝ)) := by
    simpa only [f,Pi.div_def,zero_add,Real.sq_sqrt (by norm_num : 0 ≤ (2:ℝ))] using
      ((hRoot₁.add hRoot₂).pow 2).div hDen (by norm_num : (3:ℝ) ≠ 0)
  apply hF.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn₀ : 0 < (n:ℝ) := by positivity
  have hs₁ : Real.sqrt (I n) = 1/Real.sqrt (n:ℝ) := by
    simp only [I, ← one_div]
    rw [Real.sqrt_div (by norm_num : 0 ≤ (1:ℝ)),Real.sqrt_one]
  have hs₂ : Real.sqrt (2-I n) = Real.sqrt (2*n-1)/Real.sqrt (n:ℝ) := by
    rw [← Real.sqrt_div (sqrt_sub_spiky_pos (n := n) (by omega))]
    congr 1
    dsimp only [I]
    field_simp
  change (Real.sqrt (I n)+Real.sqrt (2-I n))^2/((1+I n)*(3-I n)) = _
  rw [hs₁,hs₂,← add_div,div_pow,Real.sq_sqrt hn₀.le]
  dsimp only [I]
  have h3 : (3*(n:ℝ)-1) ≠ 0 := by
    have hh : (1:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  field_simp
  <;> ring

/-- The Heisenberg coefficient has the stated order-`sqrt N` residual
from `8N`, where the manuscript's dimension is `n+1`. -/
theorem spikyHeisenberg_coefficient_asymptotic :
    (fun n : ℕ => 4*(1+Real.sqrt (2*n-1))^2 - 8*((n:ℝ)+1))
      =O[atTop] (fun n : ℕ => Real.sqrt ((n:ℝ)+1)) := by
  refine IsBigO.of_bound (8+8*Real.sqrt 2) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnr : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hS : 1 ≤ Real.sqrt ((n:ℝ)+1) := by
    exact Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (by linarith))
  have hR : Real.sqrt (2*n-1) ≤ Real.sqrt 2*Real.sqrt ((n:ℝ)+1) := by
    rw [← Real.sqrt_mul (by norm_num : 0 ≤ (2:ℝ))]
    exact Real.sqrt_le_sqrt (by linarith)
  have he : 4*(1+Real.sqrt (2*n-1))^2-8*((n:ℝ)+1) = 8*Real.sqrt (2*n-1)-8 := by
    linear_combination 4*Real.sq_sqrt (sqrt_sub_spiky_pos (n := n) (by omega))
  simp only [he,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg ((n:ℝ)+1))]
  calc
    _ ≤ |8*Real.sqrt (2*n-1)| + |(8:ℝ)| := abs_sub _ _
    _ = 8*Real.sqrt (2*n-1)+8 := by rw [abs_of_nonneg (by positivity)]; norm_num
    _ ≤ _ := by nlinarith

/-- The exact Heisenberg coefficient divided by the squared probe
count tends to zero. -/
theorem spikyHeisenberg_normalized_tendsto_zero :
    Tendsto (fun n : ℕ => 4*(1+Real.sqrt (2*n-1))^2/((n:ℝ)+1)^2) atTop (𝓝 0) := by
  have hI : Tendsto (fun n : ℕ => (16:ℝ)/(n+1)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one] using
      (tendsto_const_div_atTop_nhds_zero_nat (16:ℝ)).comp (tendsto_add_atTop_nat 1)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hI
  · exact Eventually.of_forall (fun n => by positivity)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hnr : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hsq := Real.sq_sqrt (sqrt_sub_spiky_pos (by omega : 0<n))
    have h : 4*(1+Real.sqrt (2*n-1))^2 ≤ 16*((n:ℝ)+1) := by
      nlinarith [sq_nonneg (1-Real.sqrt (2*n-1))]
    have hp : (0:ℝ) < n+1 := by positivity
    apply (div_le_iff₀ (sq_pos_of_pos hp)).2
    convert h using 1
    field_simp

/-- The exact box amplitude is of order the square root of the number
of probes, with constants independent of dimension. -/
theorem spikyAmplitude_isTheta_sqrt :
    (fun n : ℕ => 1+Real.sqrt (2*n-1)) =Θ[atTop] (fun n : ℕ => Real.sqrt ((n:ℝ)+1)) := by
  constructor
  · refine IsBigO.of_bound (1+Real.sqrt 2) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnr : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hS : 1 ≤ Real.sqrt ((n:ℝ)+1) := by
      exact Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (by linarith))
    have hR : Real.sqrt (2*n-1) ≤ Real.sqrt 2*Real.sqrt ((n:ℝ)+1) := by
      rw [← Real.sqrt_mul (by norm_num : 0 ≤ (2:ℝ))]
      exact Real.sqrt_le_sqrt (by linarith)
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ 1+Real.sqrt (2*n-1)),
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    nlinarith
  · refine IsBigO.of_bound 2 ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnr : (1:ℝ) ≤ n := by exact_mod_cast hn
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.norm_of_nonneg (by positivity : 0 ≤ 1+Real.sqrt (2*n-1))]
    have hh : Real.sqrt ((n:ℝ)+1) ≤ 2*Real.sqrt (2*n-1) := by
      calc
        _ ≤ Real.sqrt (4*(2*n-1)) := Real.sqrt_le_sqrt (by linarith)
        _ = _ := by rw [Real.sqrt_mul (by norm_num : 0 ≤ (4:ℝ)),show Real.sqrt 4=2 by rw [show (4:ℝ) = (2:ℝ)^2 by norm_num,Real.sqrt_sq (by norm_num : 0 ≤ (2:ℝ))]]
    linarith

/-- The operational large-time coefficient is of order the number of
probes and of smaller order than its square. -/
theorem spikyHeisenberg_coefficient_rates :
    ((fun n : ℕ => 4*(1+Real.sqrt (2*n-1))^2) =Θ[atTop] (fun n : ℕ => (n:ℝ)+1)) ∧
    ((fun n : ℕ => 4*(1+Real.sqrt (2*n-1))^2) =o[atTop] (fun n : ℕ => ((n:ℝ)+1)^2)) := by
  refine ⟨?_,?_⟩
  · constructor
    · refine IsBigO.of_bound 16 ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hnr : (1:ℝ) ≤ n := by exact_mod_cast hn
      have hsq := Real.sq_sqrt (sqrt_sub_spiky_pos (by omega : 0<n))
      rw [Real.norm_of_nonneg (by positivity : 0 ≤ 4*(1+Real.sqrt (2*n-1))^2),
        Real.norm_of_nonneg (by positivity : 0 ≤ (n:ℝ)+1)]
      nlinarith [sq_nonneg (1-Real.sqrt (2*n-1))]
    · refine IsBigO.of_bound 1 ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hnr : (1:ℝ) ≤ n := by exact_mod_cast hn
      have hsq := Real.sq_sqrt (sqrt_sub_spiky_pos (by omega : 0<n))
      rw [Real.norm_of_nonneg (by positivity : 0 ≤ 4*(1+Real.sqrt (2*n-1))^2),
        Real.norm_of_nonneg (by positivity : 0 ≤ (n:ℝ)+1),one_mul]
      nlinarith [Real.sqrt_nonneg (2*(n:ℝ)-1)]
  · apply (isLittleO_iff_tendsto (g := fun n : ℕ => ((n:ℝ)+1)^2)
      (fun n h => False.elim ((by positivity : (0:ℝ) < ((n:ℝ)+1)^2).ne' h))).2
    exact spikyHeisenberg_normalized_tendsto_zero

end
end InfoTheory.PaperProofs.CorrelatedQuantumMetrology
