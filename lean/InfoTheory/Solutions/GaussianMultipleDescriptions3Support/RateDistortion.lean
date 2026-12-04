import InfoTheory.Solutions.GaussianMultipleDescriptions3Support.GaussianMoments
import InfoTheory.Solutions.GaussianMultipleDescriptions3Support.FiniteCells
import InfoTheory.Bridge.GaussianConverse
import InfoTheory.Known.Entropy

/-! Finite-alphabet Gaussian rate-distortion converse from a Gaussian exponential test. -/

open MeasureTheory Filter ProbabilityTheory
open scoped BigOperators ENNReal
namespace InfoTheory.GaussianMD3Converse

noncomputable abbrev blockLaw (n : ℕ) := awgnNoise n 1

noncomputable def blockEnergy {n : ℕ} (x : Fin n → ℝ) : ℝ := ∑ j, x j ^ 2

lemma integrable_blockEnergy {n : ℕ} : Integrable (@blockEnergy n) (blockLaw n) := by
  exact integrable_finsetSum _ (fun j _ => Bridge.integrable_sq_coord_awgnNoise 1 j)

lemma integral_blockEnergy {n : ℕ} :
    ∫ x, blockEnergy x ∂blockLaw n = (n : ℝ) := by
  unfold blockEnergy
  rw [integral_finsetSum _ (fun j _ => Bridge.integrable_sq_coord_awgnNoise 1 j)]
  simp_rw [Bridge.integral_sq_coord_awgnNoise (by norm_num : (0 : ℝ) ≤ 1)]
  simp

lemma integrable_blockEnergy_sub {n : ℕ} (a : Fin n → ℝ) :
    Integrable (fun x => blockEnergy (fun j => x j - a j)) (blockLaw n) := by
  apply integrable_finsetSum
  intro j _
  have h :=
    ((memLp_id_gaussianReal (μ := 0) (v := 1) 2).sub (memLp_const (a j))).integrable_sq
  simpa [blockLaw, awgnNoise] using
    (integrable_comp_eval (μ := fun _ : Fin n => gaussianReal 0 1) (i := j) h)

noncomputable def decodedEnergy {n : ℕ} {A : Type*} (f : (Fin n → ℝ) → A)
    (d : A → Fin n → ℝ) : ℝ :=
  ∫ x, blockEnergy (fun j => x j - d (f x) j) ∂blockLaw n

noncomputable def distortionTest {n : ℕ} (a x : Fin n → ℝ) : ℝ :=
  (blockEnergy x - 16 * blockEnergy (fun j => x j - a j)) / 2

lemma integrable_distortionTest {n : ℕ} (a : Fin n → ℝ) :
    Integrable (distortionTest a) (blockLaw n) :=
  (integrable_blockEnergy.sub ((integrable_blockEnergy_sub a).const_mul 16)).div_const 2

lemma integral_exp_distortionTest {n : ℕ} (a : Fin n → ℝ) :
    ∫ x, Real.exp (distortionTest a x) ∂blockLaw n = (1 / 4) ^ n := by
  simpa [distortionTest, blockEnergy, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div]
    using gaussian_distortion_moment a

lemma integrable_exp_distortionTest {n : ℕ} (a : Fin n → ℝ) :
    Integrable (Real.exp ∘ distortionTest a) (blockLaw n) := by
  by_contra h
  have hzero := integral_undef h
  change (∫ x, Real.exp (distortionTest a x) ∂blockLaw n) = 0 at hzero
  rw [integral_exp_distortionTest] at hzero
  exact (by positivity : 0 < ((1 : ℝ) / 4) ^ n).ne' hzero

set_option maxHeartbeats 1200000 in
lemma cell_rd {n : ℕ} {A : Type*} {f : (Fin n → ℝ) → A}
    (a : A) (z : Fin n → ℝ) :
    (∫ x in f ⁻¹' {a}, distortionTest z x ∂blockLaw n) ≤
      cellMass (blockLaw n) (f := f) a *
        (-(n : ℝ) * Real.log 4 - Real.log (cellMass (blockLaw n) (f := f) a)) := by
  let μ := blockLaw n
  let C := f ⁻¹' {a}
  let p := cellMass μ (f := f) a
  change (∫ x in C, distortionTest z x ∂μ) ≤ p * (-(n : ℝ) * Real.log 4 - Real.log p)
  by_cases hp0 : μ C = 0
  · rw [Measure.restrict_eq_zero.mpr hp0, integral_zero_measure]
    have hpz : p = 0 := by change (μ C).toReal = 0; simp [hp0]
    simp [hpz]
  have hp : 0 < p := ENNReal.toReal_pos hp0 (measure_ne_top _ _)
  have hj := set_average_convex_le μ (f := f) convexOn_exp Real.continuous_exp a
    (integrable_distortionTest z) (integrable_exp_distortionTest z)
  have hm : (∫ x in C, Real.exp (distortionTest z x) ∂μ) ≤ (1 / 4) ^ n := by
    rw [← integral_exp_distortionTest z]
    exact setIntegral_le_integral (s := C) (integrable_exp_distortionTest z)
      (ae_of_all _ (fun _ => (Real.exp_pos _).le))
  have hq : Real.exp (⨍ x in C, distortionTest z x ∂μ) ≤ (1 / 4) ^ n / p :=
    (le_div_iff₀ hp).2 (by simpa [mul_comm] using hj.trans hm)
  have hl := Real.log_le_log (Real.exp_pos _) hq
  rw [Real.log_exp, Real.log_div (by positivity) hp.ne', Real.log_pow,
    Real.log_div one_ne_zero (by norm_num), Real.log_one] at hl
  rw [← cellMass_mul_setAverage μ a]
  exact mul_le_mul_of_nonneg_left (by linarith) hp.le


lemma finite_rd {n : ℕ} {A : Type*} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {f : (Fin n → ℝ) → A} (hf : Measurable f)
    (dec : A → Fin n → ℝ) :
    (n : ℝ) * Real.log 4 + ((n : ℝ) -
      16 * (∫ x, blockEnergy (fun j => x j - dec (f x) j) ∂blockLaw n)) / 2 ≤
      shannonEntropy (sourceLaw (blockLaw n) hf) * Real.log 2 := by
  let μ := blockLaw n
  let P := sourceLaw μ hf
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset A))
    (fun a _ => cell_rd (f := f) a (dec a))
  change (∑ a : A, ∫ x in f ⁻¹' {a}, distortionTest (dec a) x ∂μ) ≤
    ∑ a : A, P.pmf a * (-(n : ℝ) * Real.log 4 - Real.log (P.pmf a)) at hs
  rw [← integral_cellSelected μ hf (g := fun a => distortionTest (dec a))
    (fun a => integrable_distortionTest (dec a))] at hs
  have hI : (∫ x, distortionTest (dec (f x)) x ∂μ) =
      ((n : ℝ) - 16 * (∫ x, blockEnergy (fun j => x j - dec (f x) j) ∂μ)) / 2 := by
    have hE : Integrable (fun x => blockEnergy (fun j => x j - dec (f x) j)) μ :=
      integrable_cellSelected μ hf (g := fun a x => blockEnergy (fun j => x j - dec a j))
        (fun a => integrable_blockEnergy_sub (dec a))
    unfold distortionTest
    rw [integral_div, integral_sub integrable_blockEnergy (hE.const_mul 16),
      integral_const_mul, integral_blockEnergy]
  rw [hI] at hs
  have hsum_eq :
      (∑ a : A, P.pmf a * (-(n : ℝ) * Real.log 4 - Real.log (P.pmf a))) =
        -(n : ℝ) * Real.log 4 + shannonEntropy P * Real.log 2 := by
    rw [Known.shannonEntropy_eq_sum_negMulLog, div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne']
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, P.sum_one, one_mul]
    simp only [Real.negMulLog, ← Finset.sum_neg_distrib, neg_mul, sub_eq_add_neg]
  rw [hsum_eq] at hs
  linarith

end InfoTheory.GaussianMD3Converse
