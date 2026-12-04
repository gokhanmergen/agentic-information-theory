import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.InformationTransport
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Weighted stability under small relative entropy

The relative-entropy bound on the square-root likelihood ratio combines
with an upper bound on one moment of the changed measure. This controls
test functions that grow quadratically in the normalized residual.
-/

open MeasureTheory InformationTheory Filter ProbabilityTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.RdpFisherWassersteinLaw

noncomputable section

private theorem sqrt_likelihood_error_sq_le_klFun {r : ℝ} (hr : 0 ≤ r) :
    (Real.sqrt r - 1) ^ 2 ≤ klFun r := by
  by_cases he : r = 0
  · simp [he, klFun]
  have hs := Real.sqrt_nonneg r
  have heq : klFun r - (Real.sqrt r - 1) ^ 2 =
      2 * Real.sqrt r * klFun (Real.sqrt r) := by
    have hsq := Real.sq_sqrt hr
    have hlog := Real.log_sqrt hr
    unfold klFun
    rw [hlog]
    nlinarith [congrArg (fun x => x * Real.log r) hsq]
  exact sub_nonneg.mp (heq ▸ mul_nonneg (by positivity) (klFun_nonneg hs))

/-- Relative entropy controls every test dominated by a nonnegative `L²`
weight when the change of measure decreases the first moment of that
weight. The estimate is uniform over all such tests. -/
theorem abs_integral_sub_le_weighted_kl {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hkl : klDiv μ ν ≠ ∞) (w f : α → ℝ) (hf : Measurable f)
    (hw0 : ∀ x, 0 ≤ w x) (hwμ : Integrable w μ) (hwν : MemLp w 2 ν)
    (havg : (∫ x, w x ∂μ) ≤ ∫ x, w x ∂ν)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ x, |f x| ≤ C * w x) :
    |(∫ x, f x ∂μ) - ∫ x, f x ∂ν| ≤
      4 * C * (Real.sqrt (∫ x, w x ^ 2 ∂ν) * Real.sqrt (klDiv μ ν).toReal) := by
  obtain ⟨hac, hllr⟩ := klDiv_ne_top_iff.mp hkl
  let r (x : α) := (μ.rnDeriv ν x).toReal
  let e (x : α) := Real.sqrt (r x) - 1
  have hr : Measurable r := (μ.measurable_rnDeriv ν).ennreal_toReal
  have hr0 (x : α) : 0 ≤ r x := ENNReal.toReal_nonneg
  have he : Measurable e := (Real.continuous_sqrt.measurable.comp hr).sub_const 1
  have hki : Integrable (fun x => klFun (r x)) ν := (integrable_klFun_rnDeriv_iff hac).2 hllr
  have hesq (x : α) : e x ^ 2 ≤ klFun (r x) := sqrt_likelihood_error_sq_le_klFun (hr0 x)
  have hei : Integrable (fun x => e x ^ 2) ν := by
    refine hki.mono' (he.pow_const 2).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (e x))] using hesq x
  have he₂ := (memLp_two_iff_integrable_sq he.aestronglyMeasurable).2 hei
  have hesqint : (∫ x, e x ^ 2 ∂ν) ≤ (klDiv μ ν).toReal := by
    rw [toReal_klDiv_eq_integral_klFun hac]
    exact integral_mono hei hki hesq
  have hwν₁ : Integrable w ν := memLp_one_iff_integrable.mp (hwν.mono_exponent (by norm_num))
  have hwr : Integrable (fun x => r x * w x) ν := (integrable_toReal_rnDeriv_mul_iff hac).2 hwμ
  have hwe : Integrable (fun x => w x * e x) ν := hwν.integrable_mul he₂
  have hwae : Integrable (fun x => w x * |e x|) ν := by
    apply hwe.norm.congr
    exact ae_of_all _ fun x => by simp [Real.norm_eq_abs, abs_of_nonneg (hw0 x)]
  have hwe2 (x : α) : w x * e x ^ 2 = r x * w x - w x - 2 * (w x * e x) := by
    dsimp only [e]
    nlinarith [congrArg (fun t => w x * t) (Real.sq_sqrt (hr0 x))]
  have hwe2i : Integrable (fun x => w x * e x ^ 2) ν := by
    exact ((hwr.sub hwν₁).sub (hwe.const_mul 2)).congr (ae_of_all _ fun x => (hwe2 x).symm)
  have hww : (∫ x, w x * e x ^ 2 ∂ν) ≤ 2 * ∫ x, w x * |e x| ∂ν := by
    simp_rw [hwe2]
    change (∫ x, ((fun y => r y * w y) - w) x - 2 * (w x * e x) ∂ν) ≤ _
    rw [integral_sub (hwr.sub hwν₁) (hwe.const_mul 2)]
    simp only [Pi.sub_apply]
    rw [integral_sub hwr hwν₁, integral_const_mul]
    have hrw : (∫ x, r x * w x ∂ν) = ∫ x, w x ∂μ := integral_toReal_rnDeriv_mul hac
    rw [hrw]
    have hlow : -(∫ x, w x * |e x| ∂ν) ≤ ∫ x, w x * e x ∂ν := by
      rw [← integral_neg]
      refine integral_mono hwae.neg hwe fun x => ?_
      dsimp only [Pi.neg_apply]
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left (neg_abs_le _) (hw0 x)
    linarith
  have hcauchy : (∫ x, w x * |e x| ∂ν) ≤
      Real.sqrt (∫ x, w x ^ 2 ∂ν) * Real.sqrt (∫ x, e x ^ 2 ∂ν) := by
    have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := ν)
      Real.HolderConjugate.two_two (ae_of_all _ hw0) (ae_of_all _ fun x => abs_nonneg (e x))
      (by simpa using hwν) (by simpa [← Real.norm_eq_abs] using he₂.norm)
    simpa [Real.sqrt_eq_rpow, Real.rpow_two, sq_abs] using h
  have hCfinal := hcauchy.trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt hesqint) (Real.sqrt_nonneg _))
  have hfiμ : Integrable f μ := (hwμ.const_mul C).mono' hf.aestronglyMeasurable
    (ae_of_all _ fun x => hbound x)
  have hfiν : Integrable f ν := (hwν₁.const_mul C).mono' hf.aestronglyMeasurable
    (ae_of_all _ fun x => hbound x)
  have hfr := (integrable_toReal_rnDeriv_mul_iff hac).2 hfiμ
  have heq : (∫ x, f x ∂μ) - ∫ x, f x ∂ν = ∫ x, r x * f x - f x ∂ν := by
    rw [integral_sub hfr hfiν]
    have := integral_toReal_rnDeriv_mul (f := f) hac
    rw [show (∫ x, r x * f x ∂ν) = _ from this]
  rw [heq, ← Real.norm_eq_abs]
  have hte : Integrable (fun x => C * (w x * e x ^ 2) + (2 * C) * (w x * |e x|)) ν :=
    (hwe2i.const_mul C).add (hwae.const_mul (2 * C))
  refine (norm_integral_le_of_norm_le hte (ae_of_all _ fun x => ?_)).trans ?_
  · have hrw : r x - 1 = e x ^ 2 + 2 * e x := by
      dsimp only [e]
      nlinarith [Real.sq_sqrt (hr0 x)]
    rw [Real.norm_eq_abs, show r x * f x - f x = f x * (r x - 1) by ring, abs_mul, hrw]
    calc
      _ ≤ (C * w x) * |e x ^ 2 + 2 * e x| :=
        mul_le_mul_of_nonneg_right (hbound x) (abs_nonneg _)
      _ ≤ (C * w x) * (e x ^ 2 + 2 * |e x|) := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC (hw0 x))
        have h := abs_add_le (e x ^ 2) (2 * e x)
        rw [abs_of_nonneg (sq_nonneg (e x)), abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h
        exact h
      _ = _ := by ring
  · rw [integral_add (hwe2i.const_mul C) (hwae.const_mul (2 * C)),
      integral_const_mul, integral_const_mul]
    nlinarith [mul_le_mul_of_nonneg_left hww hC, mul_le_mul_of_nonneg_left hCfinal hC]

set_option maxHeartbeats 500000 in
private theorem lintegral_volume_coordinate_prod {d : ℕ} (g : Fin d → ℝ → ℝ≥0∞)
    (hm : ∀ i, Measurable (g i)) :
    (∫⁻ x : Fin d → ℝ, ∏ i : Fin d, g i (x i)) = ∏ i : Fin d, ∫⁻ y : ℝ, g i y := by
  induction d with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, lintegral_const, one_mul]
    exact Measure.pi_empty_univ (fun _ : Fin 0 => (volume : Measure ℝ))
  | succ d ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0
    have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0
    let G (z : Fin d → ℝ) := ∏ i : Fin d, g i.succ (z i)
    let F (p : ℝ × (Fin d → ℝ)) := g 0 p.1 * G p.2
    have hG : Measurable G := Finset.measurable_prod _ fun i _ => (hm i.succ).comp (measurable_pi_apply i)
    have hF : Measurable F := ((hm 0).comp measurable_fst).mul (hG.comp measurable_snd)
    calc
      _ = ∫⁻ x, F (e x) := by
        apply lintegral_congr
        intro x
        rw [Fin.prod_univ_succ]
        rfl
      _ = ∫⁻ p, F p ∂((volume : Measure ℝ).prod volume) := hmp.lintegral_comp hF
      _ = (∫⁻ y : ℝ, g 0 y) * ∫⁻ z, G z := lintegral_prod_mul (hm 0).aemeasurable hG.aemeasurable
      _ = _ := by
        rw [show (∫⁻ z, G z) = ∏ i : Fin d, ∫⁻ y : ℝ, g i.succ y from
          ih (fun i => g i.succ) (fun i => hm i.succ), Fin.prod_univ_succ]

/-- The Gaussian reference density used in the information–transport
identity gives precisely the product of independent unit normal laws. -/
theorem standardGaussianCoordinates_eq_pi (d : ℕ) :
    standardGaussianCoordinates d = Measure.pi (fun _ : Fin d => gaussianReal 0 1) := by
  classical
  symm
  refine Measure.pi_eq fun s hs => ?_
  unfold standardGaussianCoordinates
  have hS : MeasurableSet (Set.univ.pi s) := (measurableSet_pi Set.countable_univ).mpr (Or.inl fun i _ => hs i)
  rw [withDensity_apply _ hS, ← lintegral_indicator hS]
  have he (x : Fin d → ℝ) : (Set.univ.pi s).indicator
      (fun z => ENNReal.ofReal ((standardGaussianDensity d).pdf z)) x =
        ∏ i : Fin d, (s i).indicator (gaussianPDF 0 1) (x i) := by
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]
      change ENNReal.ofReal (∏ i : Fin d, InfoTheory.gaussianPdf1D 1 (x i)) = _
      rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => InfoTheory.Bridge.gaussianPdf1D_nonneg zero_le_one _)]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Set.indicator_of_mem (Set.mem_univ_pi.mp hx i), gaussianPDF,
        InfoTheory.Bridge.gaussianPdf1D_eq_gaussianPDFReal (v := 1) zero_le_one]
      rfl
    · rw [Set.indicator_of_notMem hx]
      have hnot : ¬ ∀ i : Fin d, x i ∈ s i := fun h => hx (Set.mem_univ_pi.mpr h)
      push Not at hnot
      obtain ⟨i, hi⟩ := hnot
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
  simp_rw [he]
  rw [lintegral_volume_coordinate_prod _ (fun i => (measurable_gaussianPDF 0 1).indicator (hs i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ (hs i), lintegral_indicator (hs i)]

private theorem gaussianCoordinates_memLp_eval {d : ℕ} (i : Fin d) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (fun z : Fin d → ℝ => z i) p (standardGaussianCoordinates d) := by
  rw [standardGaussianCoordinates_eq_pi]
  exact (memLp_id_gaussianReal' p hp).comp_measurePreserving
    (measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) i)

/-- The unit reference covariance in the same coordinates as the residual. -/
theorem standardGaussianCoordinates_covariance {d : ℕ} (i j : Fin d) :
    (∫ z, z i * z j ∂(standardGaussianCoordinates d)) = if i = j then 1 else 0 := by
  classical
  rw [standardGaussianCoordinates_eq_pi]
  by_cases hij : i = j
  · subst j
    simp only [ite_true]
    have he : (fun z : Fin d → ℝ => z i * z i) = (fun z => z i ^ 2) := funext fun z => (pow_two _).symm
    rw [he]
    rw [integral_comp_eval (i := i) (μ := fun _ : Fin d => gaussianReal 0 1)
      (f := fun z : ℝ => z ^ 2) (by fun_prop)]
    have hv := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hv
    simpa using hv
  · rw [ite_eq_right_iff.mpr fun h => (hij h).elim]
    have hi : iIndepFun (fun i (z : Fin d → ℝ) => z i)
        (Measure.pi fun _ : Fin d => gaussianReal 0 1) :=
      iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
    rw [(hi.indepFun hij).integral_fun_mul_eq_mul_integral
      (measurable_pi_apply i).aestronglyMeasurable (measurable_pi_apply j).aestronglyMeasurable,
      integral_eval, integral_id_gaussianReal, zero_mul]

/-- Squared Euclidean length has mean `d` under the standard Gaussian. -/
theorem standardGaussianCoordinates_second_moment (d : ℕ) :
    (∫ z, squaredError z 0 ∂(standardGaussianCoordinates d)) = d := by
  simp only [squaredError, Pi.zero_apply, sub_zero]
  rw [integral_finsetSum _ (fun i _ => (gaussianCoordinates_memLp_eval i 2 (by norm_num)).integrable_sq)]
  simp [pow_two, standardGaussianCoordinates_covariance]

/-- Squared Euclidean length is square integrable under the Gaussian. -/
theorem standardGaussianCoordinates_squaredError_memLp (d : ℕ) :
    MemLp (fun z => squaredError z 0) 2 (standardGaussianCoordinates d) := by
  simp only [squaredError, Pi.zero_apply, sub_zero]
  apply memLp_finsetSum
  intro i hi
  have he : Measurable (fun z : Fin d → ℝ => z i) := measurable_pi_apply i
  have hi4 := gaussianCoordinates_memLp_eval i 4 (by norm_num)
  have hpow : Integrable (fun z : Fin d → ℝ => (z i) ^ 4) (standardGaussianCoordinates d) := by
    have h := (integrable_norm_rpow_iff he.aestronglyMeasurable (p := 4) (by norm_num)
      (by norm_num)).2 hi4
    apply h.congr
    exact ae_of_all _ fun z => by
      change ‖z i‖ ^ (ENNReal.toReal (4 : ℝ≥0∞)) = z i ^ 4
      rw [Real.norm_eq_abs]
      rw [show ENNReal.toReal (4 : ℝ≥0∞) = ((4 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
      calc
        |z i| ^ 4 = (|z i| ^ 2) ^ 2 := by ring
        _ = (z i) ^ 4 := by rw [sq_abs]; ring
  apply (memLp_two_iff_integrable_sq (he.pow_const 2).aestronglyMeasurable).mpr
  apply hpow.congr
  exact ae_of_all _ fun z => by
    change z i ^ 4 = (z i ^ 2) ^ 2
    ring

private theorem measurable_squaredResidual {d : ℕ} :
    Measurable (fun z : Fin d → ℝ => squaredError z 0) := by
  simp only [squaredError, Pi.zero_apply, sub_zero]
  exact Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).pow_const 2

/-- The excess mutual information above the Shannon lower bound, in nats. -/
def reconstructionInformationGap {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : Measure Ω) (X Y : Ω → Fin d → ℝ) (D : ℝ) : ℝ :=
  (klDiv (μ.map (fun z => (Y z, X z))) ((μ.map Y).prod (μ.map X))).toReal -
    (entropyRelativeTo (μ.map X) volume -
      (d : ℝ) / 2 * Real.log (2 * Real.pi * Real.exp 1 * D / (d : ℝ)))

/-- The posterior residual rescaled to the paper's unit-Gaussian reference. -/
def normalizedPosteriorResidual {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : Measure Ω) (X Y : Ω → Fin d → ℝ) (D : ℝ) (z : Ω) : Fin d → ℝ :=
  Real.sqrt ((d : ℝ) / D) • (X z - reconstructionPosteriorMean μ X Y z)

private theorem squaredResidual_nonneg {d : ℕ} (z : Fin d → ℝ) : 0 ≤ squaredError z 0 :=
  Finset.sum_nonneg fun i _ => sq_nonneg (z i - (0 : Fin d → ℝ) i)

/-- For a distortion-feasible coupling, any test growing at most
quadratically in the normalized posterior residual may be averaged using
an independent standard Gaussian at an error controlled by the square
root of the actual information gap. -/
theorem normalizedPosteriorResidual_test_bound {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (hd : 0 < d) (μ : Measure Ω) [IsProbabilityMeasure μ] (X Y : Ω → Fin d → ℝ)
    (hX : Measurable X) (hY : Measurable Y) (hx : ∀ i, MemLp (fun z => X z i) 2 μ)
    (hac : μ.map X ≪ volume) (hp : Integrable (llr (μ.map X) volume) (μ.map X))
    {D : ℝ} (hD : 0 < D) (hdist : Integrable (fun z => squaredError (X z) (Y z)) μ)
    (hbudget : (∫ z, squaredError (X z) (Y z) ∂μ) ≤ D)
    (hinfo : klDiv (μ.map (fun z => (Y z, X z))) ((μ.map Y).prod (μ.map X)) ≠ ∞)
    (f : (Fin d → ℝ) × (Fin d → ℝ) → ℝ) (hf : Measurable f)
    {C : ℝ} (hC : 0 ≤ C) (hfC : ∀ p, |f p| ≤ C * squaredError p.2 0) :
    let Z := normalizedPosteriorResidual μ X Y D
    |(∫ z, f (Y z, Z z) ∂μ) - ∫ p, f p ∂((μ.map Y).prod (standardGaussianCoordinates d))| ≤
      4 * C * (Real.sqrt (∫ z, squaredError z 0 ^ 2 ∂(standardGaussianCoordinates d)) *
        Real.sqrt (reconstructionInformationGap μ X Y D)) := by
  let M := reconstructionPosteriorMean μ X Y
  let Z := normalizedPosteriorResidual μ X Y D
  let γ := standardGaussianCoordinates d
  let A := μ.map (fun z => (Y z, Z z))
  let ν := μ.map Y
  let B := ν.prod γ
  let w (p : (Fin d → ℝ) × (Fin d → ℝ)) := squaredError p.2 0
  have hy := reconstruction_memLp_of_finite_distortion μ X Y hX hY hx hdist
  obtain ⟨m, hm, hM⟩ := reconstructionPosteriorMean_factors μ X Y
  have hMm : Measurable M := by
    change Measurable (reconstructionPosteriorMean μ X Y)
    rw [hM]
    exact hm.comp hY
  have hZ : Measurable Z := by
    change Measurable (fun z => Real.sqrt ((d : ℝ) / D) • (X z - M z))
    fun_prop
  have hYZ := hY.prodMk hZ
  have : IsProbabilityMeasure A := (Measure.isProbabilityMeasure_map_iff hYZ.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure γ := by
    change IsProbabilityMeasure (standardGaussianCoordinates d)
    rw [standardGaussianCoordinates_eq_pi]
    infer_instance
  have hw : Measurable w := measurable_squaredResidual.comp measurable_snd
  have hZint : Integrable (fun z => squaredError (Z z) 0) μ := by
    unfold squaredError
    apply integrable_finsetSum
    intro i hi
    simpa only [Z, normalizedPosteriorResidual, Pi.zero_apply, sub_zero, Pi.smul_apply,
      smul_eq_mul, Pi.sub_apply, reconstructionPosteriorMean] using
      (((hx i).sub ((hx i).condExp (by norm_num))).const_smul
        (Real.sqrt ((d : ℝ) / D))).integrable_sq
  have hwA : Integrable w A := (integrable_map_measure hw.aestronglyMeasurable hYZ.aemeasurable).2 hZint
  have hps : MeasurePreserving Prod.snd B γ := measurePreserving_snd
  have hwB : MemLp w 2 B := (standardGaussianCoordinates_squaredError_memLp d).comp_measurePreserving hps
  have hwγ (k : ℕ) : (∫ p, w p ^ k ∂B) = ∫ z, squaredError z 0 ^ k ∂γ := by
    have hmeas := (measurable_squaredResidual (d := d)).pow_const k
    conv_rhs => rw [← hps.map_eq]
    exact (integral_map hps.aemeasurable hmeas.aestronglyMeasurable).symm
  have hwBint : (∫ p, w p ∂B) = d := by
    simpa only [pow_one] using (hwγ 1).trans (by simpa only [pow_one] using standardGaussianCoordinates_second_moment d)
  have hwAint : (∫ p, w p ∂A) = ∫ z, squaredError (Z z) 0 ∂μ :=
    integral_map hYZ.aemeasurable hw.aestronglyMeasurable
  have hE := scaled_reconstruction_residual_moment μ X Y hY hx hy hD
  simp only [Fintype.card_fin] at hE
  change (∫ z, squaredError (Z z) 0 ∂μ) / 2 = _ at hE
  have hBias : 0 ≤ (∫ z, squaredError (M z) (Y z) ∂μ) :=
    integral_nonneg fun z => Finset.sum_nonneg fun i _ => sq_nonneg (M z i - Y z i)
  have hA_B : (∫ p, w p ∂A) ≤ ∫ p, w p ∂B := by
    rw [hwAint, hwBint]
    have hweight : (d : ℝ) / (2 * D) * ((∫ z, squaredError (X z) (Y z) ∂μ) -
        ∫ z, squaredError (M z) (Y z) ∂μ) ≤ (d : ℝ) / (2 * D) * D :=
      mul_le_mul_of_nonneg_left ((sub_le_self _ hBias).trans hbudget) (by positivity)
    have he : (d : ℝ) / (2 * D) * D = (d : ℝ) / 2 := by field_simp
    rw [he] at hweight
    linarith
  obtain ⟨hK, hId, _⟩ := information_transport_identity hd μ X Y hX hY hx hac hp hD hdist hbudget hinfo
  change klDiv A B ≠ ∞ at hK
  change reconstructionInformationGap μ X Y D = _ + (klDiv A B).toReal at hId
  have hslack : 0 ≤ (d : ℝ) / 2 * (1 - (∫ z, squaredError (X z) (Y z) ∂μ) / D) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr ((div_le_one hD).mpr hbudget))
  have hKgap : (klDiv A B).toReal ≤ reconstructionInformationGap μ X Y D := by
    rw [hId]
    exact le_add_of_nonneg_left (add_nonneg (mul_nonneg (by positivity) hBias) hslack)
  have h := abs_integral_sub_le_weighted_kl A B hK w f hf
    (fun p => squaredResidual_nonneg p.2) hwA hwB hA_B hC hfC
  have hfA : (∫ p, f p ∂A) = ∫ z, f (Y z, Z z) ∂μ :=
    integral_map hYZ.aemeasurable hf.aestronglyMeasurable
  rw [hfA, hwγ 2] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hKgap) (Real.sqrt_nonneg _)) (by positivity))

end
end InfoTheory.PaperProofs.RdpFisherWassersteinLaw
