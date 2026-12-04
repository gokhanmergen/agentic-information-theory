import InfoTheory.Solutions.GaussianMultipleDescriptions3Support.RateDistortion
import InfoTheory.Known.GaussianChannel
import Mathlib.Analysis.Convex.Mul

/-! Gaussian conditional means, their squared-error projection identity, and moment bounds. -/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace InfoTheory.GaussianMD3Converse

lemma integrable_blockCoord {n : ℕ} (j : Fin n) :
    Integrable (fun x : Fin n → ℝ => x j) (blockLaw n) := by
  simpa [blockLaw, awgnNoise] using
    (integrable_eval (μ := fun _ : Fin n => gaussianReal 0 1)
      (i := j) (Known.GaussianChannel.integrable_id_gaussianReal' 0 1))

noncomputable def blockDot {n : ℕ} (a x : Fin n → ℝ) : ℝ := ∑ j, a j * x j

lemma integrable_blockDot {n : ℕ} (a : Fin n → ℝ) :
    Integrable (blockDot a) (blockLaw n) :=
  integrable_finsetSum Finset.univ (fun j _ => (integrable_blockCoord j).const_mul (a j))

lemma integrable_exp_blockDot {n : ℕ} (a : Fin n → ℝ) :
    Integrable (Real.exp ∘ blockDot a) (blockLaw n) := by
  by_contra h
  have hz := integral_undef h
  change (∫ x, Real.exp (∑ j, a j * x j) ∂awgnNoise n 1) = 0 at hz
  rw [gaussian_linear_moment] at hz
  exact (Real.exp_pos _).ne' hz

lemma integrable_exp_blockEnergy {n : ℕ} (u : ℝ) (hu : u < 1) :
    Integrable (fun x : Fin n → ℝ => Real.exp (u * blockEnergy x / 2)) (blockLaw n) := by
  by_contra h
  have hz := integral_undef h
  change (∫ x, Real.exp (u * (∑ j, x j ^ 2) / 2) ∂awgnNoise n 1) = 0 at hz
  rw [gaussian_block_square_moment u hu] at hz
  exact (show 0 < (Real.sqrt (1 - u))⁻¹ ^ n by positivity).ne' hz

variable {n : ℕ} {A : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

noncomputable def blockCellMean (f : (Fin n → ℝ) → A) (a : A) (j : Fin n) : ℝ :=
   ⨍ x in f ⁻¹' {a}, x j ∂blockLaw n

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
lemma blockDot_cellMean (f : (Fin n → ℝ) → A) (a : A) (v : Fin n → ℝ) :
    blockDot v (blockCellMean f a) = ⨍ x in f ⁻¹' {a}, blockDot v x ∂blockLaw n := by
  unfold blockDot
  rw [setAverage_fun_finsetSum (fun j _ => ((integrable_blockCoord j).const_mul (v j)).integrableOn)]
  simp_rw [blockCellMean, average_const_mul]

lemma average_exp_blockDot {f : (Fin n → ℝ) → A} (hf : Measurable f) (v : Fin n → ℝ) :
    ∑ a : A, cellMass (blockLaw n) (f := f) a * Real.exp (blockDot v (blockCellMean f a)) ≤
      Real.exp (blockEnergy v / 2) := by
  simp_rw [blockDot_cellMean]
  have h := sum_cellMass_convex_setAverage_le (blockLaw n) hf convexOn_exp
    Real.continuous_exp (integrable_blockDot v) (integrable_exp_blockDot v)
  change _ ≤ ∫ x, Real.exp (∑ j, v j * x j) ∂awgnNoise n 1 at h
  rw [gaussian_linear_moment] at h
  exact h

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
lemma cellMeanEnergy_le {f : (Fin n → ℝ) → A} (a : A) :
    blockEnergy (blockCellMean f a) ≤ ⨍ x in f ⁻¹' {a}, blockEnergy x ∂blockLaw n := by
  by_cases h0 : blockLaw n (f ⁻¹' {a}) = 0
  · simp [blockCellMean, blockEnergy, Measure.restrict_eq_zero.mpr h0]
  have hcv : ConvexOn ℝ Set.univ fun x : ℝ => x ^ 2 := Even.convexOn_pow (by decide)
  unfold blockEnergy
  rw [setAverage_fun_finsetSum
    (fun j _ => (Bridge.integrable_sq_coord_awgnNoise 1 j).integrableOn)]
  exact Finset.sum_le_sum fun j _ => hcv.map_set_average_le
    (by fun_prop) isClosed_univ h0 (measure_ne_top _ _)
    (ae_of_all _ (fun _ => Set.mem_univ _)) (integrable_blockCoord j).integrableOn
    (Bridge.integrable_sq_coord_awgnNoise 1 j).integrableOn

set_option maxHeartbeats 1000000 in
lemma average_exp_cellMeanEnergy {f : (Fin n → ℝ) → A} (hf : Measurable f)
    (u : ℝ) (h0 : 0 ≤ u) (h1 : u < 1) :
    ∑ a : A, cellMass (blockLaw n) (f := f) a * Real.exp (u * blockEnergy (blockCellMean f a) / 2) ≤
      (Real.sqrt (1 - u))⁻¹ ^ n := by
  have hg : Integrable (fun x : Fin n → ℝ => (u / 2) * blockEnergy x) (blockLaw n) :=
    integrable_blockEnergy.const_mul (u / 2)
  have hE (x : ℝ) : u / 2 * x = u * x / 2 := by ring
  have he : Integrable (Real.exp ∘ (fun x : Fin n → ℝ => (u / 2) * blockEnergy x)) (blockLaw n) := by
    change Integrable (fun x : Fin n → ℝ => Real.exp ((u / 2) * blockEnergy x)) (blockLaw n)
    simpa only [hE] using integrable_exp_blockEnergy (n := n) u h1
  have h := sum_cellMass_convex_setAverage_le (blockLaw n) hf
    convexOn_exp Real.continuous_exp hg he
  change (∑ a : A, cellMass (blockLaw n) (f := f) a *
    Real.exp (⨍ x in f ⁻¹' {a}, (u / 2) * blockEnergy x ∂blockLaw n)) ≤
    ∫ x, Real.exp ((u / 2) * blockEnergy x) ∂blockLaw n at h
  simp only [average_const_mul _ (u / 2) (@blockEnergy n)] at h
  simp only [hE] at h
  exact le_trans (Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (cellMeanEnergy_le a) h0) (by norm_num)))
      ENNReal.toReal_nonneg)) (h.trans_eq (gaussian_block_square_moment u h1))

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
lemma integral_sq_fixedOn_cell {f : (Fin n → ℝ) → A} (a : A) (j : Fin n) (d : ℝ) :
    (∫ x in f ⁻¹' {a}, (x j - d) ^ 2 ∂blockLaw n) =
      (∫ x in f ⁻¹' {a}, x j ^ 2 ∂blockLaw n) +
        cellMass (blockLaw n) (f := f) a *
          ((d - blockCellMean f a j) ^ 2 - blockCellMean f a j ^ 2) := by
  let C := f ⁻¹' {a}
  let p := cellMass (blockLaw n) (f := f) a
  have hpoly (x : Fin n → ℝ) : (x j - d) ^ 2 = x j ^ 2 - (2 * d) * x j + d ^ 2 := by ring
  have hi := (integrable_blockCoord j).integrableOn (s := C)
  have hi' := (Bridge.integrable_sq_coord_awgnNoise 1 j).integrableOn (s := C)
  change (∫ x in C, (x j - d) ^ 2 ∂blockLaw n) =
    (∫ x in C, x j ^ 2 ∂blockLaw n) + p *
      ((d - blockCellMean f a j) ^ 2 - blockCellMean f a j ^ 2)
  simp only [hpoly]
  have hsub : IntegrableOn (fun x : Fin n → ℝ => x j ^ 2 - (2 * d) * x j) C (blockLaw n) :=
    hi'.sub (hi.const_mul (2 * d))
  rw [integral_add hsub (integrable_const (d ^ 2)),
    integral_sub hi' (hi.const_mul (2 * d)), integral_const_mul, setIntegral_const,
    ← cellMass_mul_setAverage (blockLaw n) a (fun x => x j)]
  change _ + _ + p * d ^ 2 = _
  unfold blockCellMean
  ring

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
lemma integral_blockDot_cell_fixed {f : (Fin n → ℝ) → A} (a : A) (v : Fin n → ℝ) :
    (∫ x in f ⁻¹' {a}, blockDot v x ∂blockLaw n) =
      cellMass (blockLaw n) (f := f) a * blockDot v (blockCellMean f a) := by
  rw [blockDot_cellMean, cellMass_mul_setAverage]

lemma integral_cellMean_dot_input {f : (Fin n → ℝ) → A} (hf : Measurable f) :
    (∫ x, blockDot (blockCellMean f (f x)) x ∂blockLaw n) =
      ∫ x, blockEnergy (blockCellMean f (f x)) ∂blockLaw n := by
  rw [integral_cellSelected (blockLaw n) hf (g := fun a => blockDot (blockCellMean f a))
      (fun a => integrable_blockDot (blockCellMean f a)),
    integral_cellSelected (blockLaw n) hf (g := fun a _ => blockEnergy (blockCellMean f a))
      (fun a => integrable_const _)]
  apply Finset.sum_congr rfl
  intro a _
  rw [integral_blockDot_cell_fixed, setIntegral_const]
  congr 1
  simp only [blockDot, blockEnergy, pow_two]

lemma cellMean_energy_lower {f : (Fin n → ℝ) → A} (hf : Measurable f)
    (dec : A → Fin n → ℝ) :
    (n : ℝ) - (∫ x, blockEnergy (fun j => x j - dec (f x) j) ∂blockLaw n) ≤
      ∫ x, blockEnergy (blockCellMean f (f x)) ∂blockLaw n := by
  let μ := blockLaw n
  have hs :
      ∀ a : A, (∫ x in f ⁻¹' {a}, blockEnergy x ∂μ) ≤
        (∫ x in f ⁻¹' {a}, blockEnergy (fun j => x j - dec a j) ∂μ) +
        ∫ _ in f ⁻¹' {a}, blockEnergy (blockCellMean f a) ∂μ := by
    intro a
    unfold blockEnergy
    have hd : ∀ j, Integrable (fun x : Fin n → ℝ => (x j - dec a j) ^ 2) μ := by
      intro j
      have h := ((memLp_id_gaussianReal (μ := 0) (v := 1) 2).sub
        (memLp_const (dec a j))).integrable_sq
      simpa [μ, blockLaw, awgnNoise] using
        (integrable_comp_eval (μ := fun _ : Fin n => gaussianReal 0 1) (i := j) h)
    rw [integral_finsetSum _ (fun j _ => (Bridge.integrable_sq_coord_awgnNoise 1 j).integrableOn),
      integral_finsetSum _ (fun j _ => (hd j).integrableOn), setIntegral_const]
    simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [integral_sq_fixedOn_cell a j]
    have hnon : 0 ≤ cellMass μ (f := f) a * (dec a j - blockCellMean f a j) ^ 2 :=
      mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
    change _ ≤ _ + cellMass μ (f := f) a * _
    linarith
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset A)) (fun a _ => hs a)
  rw [Finset.sum_add_distrib, ← integral_eq_sum_cellIntegrals μ hf integrable_blockEnergy,
    ← integral_cellSelected μ hf (g := fun a x => blockEnergy (fun j => x j - dec a j))
      (fun a => integrable_blockEnergy_sub (dec a)),
    ← integral_cellSelected μ hf (g := fun a _ => blockEnergy (blockCellMean f a))
      (fun a => integrable_const _), integral_blockEnergy] at hsum
  linarith

end InfoTheory.GaussianMD3Converse
