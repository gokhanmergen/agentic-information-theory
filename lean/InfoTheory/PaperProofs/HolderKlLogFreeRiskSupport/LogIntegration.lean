import InfoTheory.PaperProofs.HolderKlLogFreeRiskSupport.Redundancy
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

open MeasureTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.HolderKlLogFreeRisk

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- A measurable function between two positive constants has integrable log. -/
theorem integrable_log_of_bounds [IsFiniteMeasure μ] {g : X → ℝ} (hg : Measurable g)
    {l u : ℝ} (hl : 0 < l) (h : ∀ x, l ≤ g x ∧ g x ≤ u) :
    Integrable (fun x => Real.log (g x)) μ := by
  refine Integrable.of_bound hg.log.aestronglyMeasurable (max |Real.log l| |Real.log u|)
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_le]
  have h₁ := Real.log_le_log hl (h x).1
  have h₂ := Real.log_le_log (hl.trans_le (h x).1) (h x).2
  exact ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans h₁),
    h₂.trans ((le_abs_self _).trans (le_max_right _ _))⟩

theorem densityMeasure_integral {f : X → ℝ} (hf : IsDensity μ f) (g : X → ℝ) :
    (∫ x, g x ∂densityMeasure μ f) = ∫ x, f x * g x ∂μ := by
  unfold densityMeasure
  rw [integral_withDensity_eq_integral_toReal_smul hf.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hf.nonneg _), smul_eq_mul]

theorem densityMeasure_integrable_iff {f g : X → ℝ} (hf : IsDensity μ f) :
    Integrable g (densityMeasure μ f) ↔ Integrable (fun x => f x * g x) μ := by
  unfold densityMeasure
  rw [integrable_withDensity_iff_integrable_smul' hf.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hf.nonneg _), smul_eq_mul]

theorem integrable_density_log [IsFiniteMeasure μ] {f : X → ℝ} (hf : IsDensity μ f)
    {B : ℝ} (hB : ∀ x, f x ≤ B) : Integrable (fun x => Real.log (f x)) (densityMeasure μ f) := by
  apply (densityMeasure_integrable_iff hf).2
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := B)).bddAbove_image
    Real.continuous_mul_log.norm.continuousOn
  exact Integrable.of_bound (Real.continuous_mul_log.measurable.comp hf.measurable).aestronglyMeasurable
    C (ae_of_all _ fun x => hC ⟨f x, ⟨hf.nonneg x, hB x⟩, rfl⟩)

theorem densityMeasure_ae_pos {f : X → ℝ} (hf : IsDensity μ f) :
    ∀ᵐ x ∂densityMeasure μ f, 0 < f x := by
  rw [ae_iff]
  change (densityMeasure μ f) {x | ¬ 0 < f x} = 0
  have hS : MeasurableSet {x | ¬ 0 < f x} :=
    (measurableSet_lt (measurable_const (a := (0 : ℝ))) hf.measurable).compl
  rw [densityMeasure, withDensity_apply _ hS]
  apply setLIntegral_eq_zero hS
  intro x hx
  exact ENNReal.ofReal_eq_zero.mpr (le_of_not_gt hx)

/-- For a positive predictor the exact extended loss is its expected log-score
gap, since the two density masses cancel. -/
theorem forwardKL_eq_gap {f q : X → ℝ} (hf : IsDensity μ f) (hq : IsDensity μ q)
    (hPos : ∀ x, 0 < q x)
    (hF : Integrable (fun x => Real.log (f x)) (densityMeasure μ f))
    (hQ : Integrable (fun x => Real.log (q x)) (densityMeasure μ f)) :
    forwardKL μ f q = ENNReal.ofReal
      ((∫ x, Real.log (f x) ∂densityMeasure μ f) - ∫ x, Real.log (q x) ∂densityMeasure μ f) := by
  let H := fun x => Real.log (f x) - Real.log (q x)
  have hI : Integrable H (densityMeasure μ f) := hF.sub hQ
  rw [forwardKL_eq_integral hf hq hPos ((densityMeasure_integrable_iff hf).1 hI),
    ← densityMeasure_integral hf H]
  unfold H
  rw [integral_sub hF hQ]

theorem log_gap_nonneg {f q : X → ℝ} (hf : IsDensity μ f) (hq : IsDensity μ q)
    (hPos : ∀ x, 0 < q x)
    (hF : Integrable (fun x => Real.log (f x)) (densityMeasure μ f))
    (hQ : Integrable (fun x => Real.log (q x)) (densityMeasure μ f)) :
    0 ≤ (∫ x, Real.log (f x) ∂densityMeasure μ f) - ∫ x, Real.log (q x) ∂densityMeasure μ f := by
  let H := fun x => Real.log (f x) - Real.log (q x)
  have hI : Integrable (fun x => f x * H x) μ := (densityMeasure_integrable_iff hf).1 (hF.sub hQ)
  rw [← integral_sub hF hQ, densityMeasure_integral hf H]
  have hn : 0 ≤ ∫ x, (f x * H x + q x - f x) ∂μ :=
    integral_nonneg fun x => klIntegrand_nonneg_term (hf.nonneg x) (hPos x)
  have hsub : (∫ x, (f x * H x + q x - f x) ∂μ) =
      (∫ x, f x * H x + q x ∂μ) - ∫ x, f x ∂μ := by
    exact integral_sub (hI.add hq.integrable) hf.integrable
  rwa [hsub, integral_add hI hq.integrable, hf.integral, hq.integral, add_sub_cancel_right] at hn

theorem integral_preserving_map {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {φ : X → Y} (hφ : MeasurePreserving φ μ ν) {g : Y → ℝ}
    (hg : AEStronglyMeasurable g ν) :
    (∫ x, g (φ x) ∂μ) = ∫ y, g y ∂ν := by
  have hgm : AEStronglyMeasurable g (μ.map φ) := hφ.map_eq.symm ▸ hg
  rw [← integral_map hφ.measurable.aemeasurable hgm, hφ.map_eq]

theorem iid_log_likelihood {f : X → ℝ} (hf : IsDensity μ f)
    (hI : Integrable (fun x => Real.log (f x)) (densityMeasure μ f)) (n : ℕ) :
    (∀ᵐ w ∂iid (densityMeasure μ f) n, 0 < likelihood f n w) ∧
      Integrable (fun w => Real.log (likelihood f n w)) (iid (densityMeasure μ f) n) ∧
      (∫ w, Real.log (likelihood f n w) ∂iid (densityMeasure μ f) n) =
        (n : ℝ) * ∫ x, Real.log (f x) ∂densityMeasure μ f := by
  let P := densityMeasure μ f
  letI : IsProbabilityMeasure P := densityMeasure_isProbability hf
  induction n with
  | zero =>
    simp [likelihood]
  | succ n ih =>
    obtain ⟨hPos,hIn,hInt⟩ := ih
    have h₁ : MeasurePreserving Prod.fst ((iid P n).prod P) (iid P n) :=
      measurePreserving_fst
    have h₂ : MeasurePreserving Prod.snd ((iid P n).prod P) P :=
      measurePreserving_snd
    have hPos' : ∀ᵐ w ∂(iid P n).prod P, 0 < likelihood f n w.1 ∧ 0 < f w.2 :=
      (h₁.quasiMeasurePreserving.ae hPos).and (h₂.quasiMeasurePreserving.ae (densityMeasure_ae_pos hf))
    have he : (fun w : Word X (n+1) => Real.log (likelihood f (n+1) w)) =ᵐ[(iid P n).prod P]
        fun w => Real.log (likelihood f n w.1) + Real.log (f w.2) := by
      filter_upwards [hPos'] with w hw
      exact Real.log_mul hw.1.ne' hw.2.ne'
    have hi₁ : Integrable (fun w : Word X n × X => Real.log (likelihood f n w.1)) ((iid P n).prod P) :=
      (h₁.map_eq.symm ▸ hIn).comp_measurable h₁.measurable
    have hi₂Map : Integrable (fun x => Real.log (f x)) (((iid P n).prod P).map Prod.snd) := by
      rw [h₂.map_eq]
      exact hI
    have hi₂ : Integrable (fun w : Word X n × X => Real.log (f w.2)) ((iid P n).prod P) :=
      hi₂Map.comp_measurable h₂.measurable
    refine ⟨hPos'.mono (fun _ hw => mul_pos hw.1 hw.2), (hi₁.add hi₂).congr he.symm, ?_⟩
    change (∫ w, Real.log (likelihood f (n+1) w) ∂(iid P n).prod P) = _
    rw [integral_congr_ae he, integral_add hi₁ hi₂,
      integral_preserving_map h₁ hIn.1, integral_preserving_map h₂ hI.1, hInt]
    push_cast
    ring

end InfoTheory.PaperProofs.HolderKlLogFreeRisk
