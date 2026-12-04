import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.ForwardGaussianBayes
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Entropy and mutual information of the actual Gaussian test channel

Jensen's inequality bounds the log of the convolution density by a
quadratic with no lower-tail assumption on the source. This justifies all
differential entropy and likelihood-ratio integrals.
-/

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.RdpFisherWassersteinLaw

noncomputable section

variable {d : ℕ}

private abbrev Coordinates (d : ℕ) := Fin d → ℝ

/-- The Gaussian kernel log density with the exact normalization in nats. -/
theorem log_heatKernel {t : ℝ} (ht : 0 < t) (z : Coordinates d) :
    Real.log (heatKernel t z) =
      -((d : ℝ) / 2) * Real.log (2 * Real.pi * t) - squaredError z 0 / (2 * t) := by
  unfold heatKernel
  rw [Real.log_prod (fun i _ => (Bridge.gaussianPdf1D_pos ht (z i)).ne')]
  simp only [Bridge.log_gaussianPdf1D ht, squaredError, Pi.zero_apply, sub_zero]
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
    ← Finset.sum_div]
  ring

private theorem sum_square_integrable {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {X Y : E → Coordinates d} (hx : ∀ i, MemLp (fun z => X z i) 2 μ)
    (hy : ∀ i, MemLp (fun z => Y z i) 2 μ) :
    Integrable (fun z => squaredError (X z) (Y z)) μ := by
  unfold squaredError
  exact integrable_finsetSum _ fun i _ => ((hx i).sub (hy i)).integrable_sq

private theorem heatKernel_const_pos {t : ℝ} (ht : 0 < t) :
    0 < (1 / Real.sqrt (2 * Real.pi * t)) ^ d := by positivity

private theorem heatKernel_exp_eq_scaled {t : ℝ} (ht : 0 < t) (z : Coordinates d) :
    Real.exp (-(squaredError z 0) / (2 * t)) =
      heatKernel t z / (1 / Real.sqrt (2 * Real.pi * t)) ^ d := by
  rw [heatKernel_eq_exp]
  exact (eq_div_iff (heatKernel_const_pos (d := d) ht).ne').mpr (mul_comm _ _)

theorem log_forwardGaussianDensity_bounds (ξ : Measure (Coordinates d)) [IsProbabilityMeasure ξ]
    (hξ : ∀ i, MemLp (fun x : Coordinates d => x i) 2 ξ) {t : ℝ} (ht : 0 < t)
    (y : Coordinates d) :
    let c := Real.log ((1 / Real.sqrt (2 * Real.pi * t)) ^ d)
    c - ((∫ x, squaredError y x ∂ξ) / (2 * t)) ≤ Real.log (forwardGaussianDensity ξ t y) ∧
      Real.log (forwardGaussianDensity ξ t y) ≤ c := by
  let C := (1 / Real.sqrt (2 * Real.pi * t)) ^ d
  have hC : 0 < C := heatKernel_const_pos ht
  have hk := integrable_heatKernel_sub ξ ht y
  have hq : Integrable (fun x => squaredError y x) ξ :=
    sum_square_integrable (fun _ => memLp_const _) hξ
  have he (x : Coordinates d) : squaredError (y - x) 0 = squaredError y x := by simp [squaredError]
  let v (x : Coordinates d) := -(squaredError y x) / (2 * t)
  have hv : Integrable v ξ := hq.neg.div_const _
  have heK (x : Coordinates d) : Real.exp (v x) = heatKernel t (y - x) / C := by
    rw [← heatKernel_exp_eq_scaled ht, he]
  have hvE : Integrable (fun x => Real.exp (v x)) ξ := (hk.div_const C).congr
    (ae_of_all _ fun x => (heK x).symm)
  have hJ := convexOn_exp.map_integral_le Real.continuousOn_exp isClosed_univ
    (ae_of_all _ fun _ => Set.mem_univ _) hv hvE
  change Real.exp (∫ x, v x ∂ξ) ≤ ∫ x, Real.exp (v x) ∂ξ at hJ
  simp_rw [heK] at hJ
  rw [show (∫ x, heatKernel t (y-x) / C ∂ξ) = forwardGaussianDensity ξ t y / C from
    integral_div C (fun x => heatKernel t (y-x))] at hJ
  have hlow := (le_div_iff₀ hC).mp hJ
  have hupper : forwardGaussianDensity ξ t y ≤ C := by
    rw [forwardGaussianDensity]
    calc
      _ ≤ ∫ _ : Coordinates d, C ∂ξ :=
        integral_mono hk (integrable_const C) (fun x => heatKernel_le_scale ht _)
      _ = C := by simp
  have hloglow := Real.log_le_log (mul_pos (Real.exp_pos _) hC) hlow
  rw [Real.log_mul (Real.exp_ne_zero _) hC.ne', Real.log_exp] at hloglow
  change Real.log C - ((∫ x, squaredError y x ∂ξ) / (2 * t)) ≤
      Real.log (forwardGaussianDensity ξ t y) ∧ Real.log (forwardGaussianDensity ξ t y) ≤ Real.log C
  constructor
  · dsimp only [v] at hloglow
    rw [integral_div, integral_neg, neg_div] at hloglow
    linarith
  · exact Real.log_le_log (forwardGaussianDensity_pos ξ ht y) hupper

/-- Coordinate square integrability of the smoothed source. -/
theorem forwardGaussianLaw_memLp (ξ : Measure (Coordinates d)) [IsProbabilityMeasure ξ]
    (hξ : ∀ i, MemLp (fun x : Coordinates d => x i) 2 ξ) (t : ℝ) (i : Fin d) :
    MemLp (fun y : Coordinates d => y i) 2 (forwardGaussianLaw ξ t) := by
  unfold forwardGaussianLaw
  apply (memLp_map_measure_iff (measurable_pi_apply i).aestronglyMeasurable
    measurable_snd.aemeasurable).mpr
  exact (forwardGaussianJoint_memLp ξ hξ t i).2

theorem integrable_log_forwardGaussianDensity (ξ : Measure (Coordinates d)) [IsProbabilityMeasure ξ]
    (hξ : ∀ i, MemLp (fun x : Coordinates d => x i) 2 ξ) {t : ℝ} (ht : 0 < t) :
    Integrable (fun y => Real.log (forwardGaussianDensity ξ t y)) (forwardGaussianLaw ξ t) := by
  let c := Real.log ((1 / Real.sqrt (2 * Real.pi * t)) ^ d)
  let B := ∫ x : Coordinates d, squaredError x 0 ∂ξ
  have hB : 0 ≤ B := integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hq := sum_square_integrable (forwardGaussianLaw_memLp ξ hξ t)
    (fun _ => memLp_const 0)
  have hI : Integrable (fun y : Coordinates d => |c| + squaredError y 0 / t + B / t)
      (forwardGaussianLaw ξ t) :=
    ((integrable_const _).add (hq.div_const _)).add (integrable_const _)
  refine hI.mono' (Real.measurable_log.comp (forwardGaussianDensity_measurable ξ t)).aestronglyMeasurable
    (ae_of_all _ fun y => ?_)
  have hξI : Integrable (fun x : Coordinates d => squaredError x 0) ξ :=
    sum_square_integrable hξ (fun _ => memLp_const 0)
  have hq' : Integrable (fun x : Coordinates d => squaredError y x) ξ :=
    sum_square_integrable (fun _ => memLp_const _) hξ
  have hh : (∫ x, squaredError y x ∂ξ) ≤ 2 * squaredError y 0 + 2 * B := by
    have hK (x : Coordinates d) : squaredError y x ≤ 2 * squaredError y 0 + 2 * squaredError x 0 := by
      unfold squaredError
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => by simp only [Pi.zero_apply, sub_zero]; nlinarith [sq_nonneg (y i + x i)]
    have hl := integral_mono hq' ((integrable_const (2 * squaredError y 0)).add (hξI.const_mul 2)) hK
    change _ ≤ ∫ x, 2 * squaredError y 0 + 2 * squaredError x 0 ∂ξ at hl
    rw [integral_add (integrable_const _) (hξI.const_mul 2),
      show (∫ x, 2 * squaredError x 0 ∂ξ) = 2 * B from integral_const_mul 2 _] at hl
    simpa [B] using hl
  have hscaled : (∫ x, squaredError y x ∂ξ) / (2 * t) ≤ squaredError y 0 / t + B / t := by
    calc
      _ ≤ (2 * squaredError y 0 + 2 * B) / (2 * t) := div_le_div_of_nonneg_right hh (by positivity)
      _ = _ := by ring
  have hLog := log_forwardGaussianDensity_bounds ξ hξ ht y
  rw [Real.norm_eq_abs]
  apply abs_le.mpr
  constructor
  · linarith [hLog.1, hscaled, neg_abs_le c]
  · have hy : 0 ≤ squaredError y 0 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith [hLog.2, le_abs_self c, div_nonneg hy ht.le, div_nonneg hB ht.le]

/-- Entropy of the actual Gaussian-smoothed law. -/
def forwardGaussianEntropy (ξ : Measure (Coordinates d)) (t : ℝ) : ℝ :=
  entropyRelativeTo (forwardGaussianLaw ξ t) volume

/-- Mutual information of the actual independent Gaussian test channel. -/
def forwardGaussianInformation (ξ : Measure (Coordinates d)) (t : ℝ) : ℝ≥0∞ :=
  klDiv (forwardGaussianJoint ξ t) (ξ.prod (forwardGaussianLaw ξ t))

private theorem forwardGaussianLaw_llr (ξ : Measure (Coordinates d)) [IsProbabilityMeasure ξ]
    {t : ℝ} (ht : 0 < t) :
    llr (forwardGaussianLaw ξ t) volume =ᵐ[forwardGaussianLaw ξ t]
      fun y => Real.log (forwardGaussianDensity ξ t y) := by
  have hm : Measurable (fun y => ENNReal.ofReal (forwardGaussianDensity ξ t y)) :=
    ENNReal.measurable_ofReal.comp (forwardGaussianDensity_measurable ξ t)
  have h := withDensity_absolutelyContinuous (volume : Measure (Coordinates d))
    (fun y => ENNReal.ofReal (forwardGaussianDensity ξ t y)) (llr_withDensity volume hm)
  rw [forwardGaussianLaw_eq_density ξ ht]
  filter_upwards [h] with y hy
  simpa only [ENNReal.toReal_ofReal (forwardGaussianDensity_pos ξ ht y).le] using hy

private theorem forwardGaussianJoint_logKernel_integrable
    (ξ : Measure (Coordinates d)) [IsProbabilityMeasure ξ]
    (hξ : ∀ i, MemLp (fun x : Coordinates d => x i) 2 ξ) {t : ℝ} (ht : 0 < t) :
    Integrable (fun p => Real.log (heatKernel t (p.2 - p.1))) (forwardGaussianJoint ξ t) := by
  have hq := sum_square_integrable
    (fun i => (forwardGaussianJoint_memLp ξ hξ t i).1)
    (fun i => (forwardGaussianJoint_memLp ξ hξ t i).2)
  have he (p : Coordinates d × Coordinates d) :
      squaredError (p.2 - p.1) 0 = squaredError p.1 p.2 := by
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.sub_apply, Pi.zero_apply, sub_zero]
    ring
  simp_rw [log_heatKernel ht, he]
  exact (integrable_const (-((d : ℝ) / 2) * Real.log (2 * Real.pi * t))).sub
    (hq.div_const (2 * t))

private theorem forwardGaussianJoint_condEntropy (ξ : Measure (Coordinates d)) [IsProbabilityMeasure ξ]
    (hξ : ∀ i, MemLp (fun x : Coordinates d => x i) 2 ξ) {t : ℝ} (ht : 0 < t) :
    entropyRelativeTo (forwardGaussianJoint ξ t) (ξ.prod volume) =
      ((d : ℝ) / 2) * Real.log (2 * Real.pi * Real.exp 1 * t) := by
  let μ := forwardGaussianJoint ξ t
  let ρ := ξ.prod (volume : Measure (Coordinates d))
  have hK : Measurable (fun p : Coordinates d × Coordinates d =>
      ENNReal.ofReal (heatKernel t (p.2 - p.1))) :=
    ENNReal.measurable_ofReal.comp ((heatKernel_continuous t).measurable.comp
      (measurable_snd.sub measurable_fst))
  have hc : μ = ρ.withDensity (fun p => ENNReal.ofReal (heatKernel t (p.2 - p.1))) :=
    forwardGaussianJoint_eq_density ξ ht
  have hllr : llr μ ρ =ᵐ[μ] fun p => Real.log (heatKernel t (p.2 - p.1)) := by
    rw [hc]
    filter_upwards [withDensity_absolutelyContinuous ρ _ (llr_withDensity ρ hK)] with p hp
    simpa only [ENNReal.toReal_ofReal (heatKernel_pos ht (p.2 - p.1)).le] using hp
  have he (p : Coordinates d × Coordinates d) :
      squaredError (p.2 - p.1) 0 = squaredError p.1 p.2 := by
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.sub_apply, Pi.zero_apply, sub_zero]
    ring
  have hq := sum_square_integrable
    (fun i => (forwardGaussianJoint_memLp ξ hξ t i).1)
    (fun i => (forwardGaussianJoint_memLp ξ hξ t i).2)
  unfold entropyRelativeTo
  rw [integral_congr_ae hllr]
  simp_rw [log_heatKernel ht, he]
  rw [integral_sub (integrable_const _) (hq.div_const _), integral_div,
    forwardGaussianJoint_raw_distortion ξ ht, integral_const,
    show (forwardGaussianJoint ξ t).real Set.univ = 1 by simp, one_smul,
    show 2 * Real.pi * Real.exp 1 * t = (2 * Real.pi * t) * Real.exp 1 by ring,
    Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_exp]
  field_simp
  ring

/-- The forward channel information is finite and equals the observation
entropy minus the exact entropy of the independent Gaussian noise. -/
theorem forwardGaussianInformation_eq (ξ : Measure (Coordinates d)) [IsProbabilityMeasure ξ]
    (hξ : ∀ i, MemLp (fun x : Coordinates d => x i) 2 ξ) {t : ℝ} (ht : 0 < t) :
    forwardGaussianInformation ξ t ≠ ⊤ ∧
      (forwardGaussianInformation ξ t).toReal = forwardGaussianEntropy ξ t -
        ((d : ℝ) / 2) * Real.log (2 * Real.pi * Real.exp 1 * t) := by
  let μ := forwardGaussianJoint ξ t
  let ν := forwardGaussianLaw ξ t
  let ρ := ξ.prod (volume : Measure (Coordinates d))
  let η := ξ.prod ν
  have hK : Measurable (fun p : Coordinates d × Coordinates d => ENNReal.ofReal (heatKernel t (p.2 - p.1))) :=
    ENNReal.measurable_ofReal.comp ((heatKernel_continuous t).measurable.comp
      (measurable_snd.sub measurable_fst))
  have hP : Measurable (fun y => ENNReal.ofReal (forwardGaussianDensity ξ t y)) :=
    ENNReal.measurable_ofReal.comp (forwardGaussianDensity_measurable ξ t)
  have hP' : Measurable (fun p : Coordinates d × Coordinates d =>
      ENNReal.ofReal (forwardGaussianDensity ξ t p.2)) := hP.comp measurable_snd
  have hη : η = ρ.withDensity (fun p => ENNReal.ofReal (forwardGaussianDensity ξ t p.2)) := by
    unfold η ν ρ
    rw [forwardGaussianLaw_eq_density ξ ht]
    exact prod_withDensity_right hP
  have hμ : μ = ρ.withDensity (fun p => ENNReal.ofReal (heatKernel t (p.2 - p.1))) :=
    forwardGaussianJoint_eq_density ξ ht
  have hμρ : μ ≪ ρ := hμ.symm ▸ withDensity_absolutelyContinuous _ _
  have hηρ : η ≪ ρ := hη.symm ▸ withDensity_absolutelyContinuous _ _
  have hρη : ρ ≪ η := by
    intro A hA
    rw [hη, withDensity_apply_eq_zero hP'] at hA
    have hpos (p : Coordinates d × Coordinates d) :
        ENNReal.ofReal (forwardGaussianDensity ξ t p.2) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (forwardGaussianDensity_pos ξ ht p.2)).ne'
    have he : {p : Coordinates d × Coordinates d |
        ENNReal.ofReal (forwardGaussianDensity ξ t p.2) ≠ 0} = Set.univ :=
      Set.eq_univ_of_forall hpos
    rwa [he, Set.univ_inter] at hA
  have hμη := hμρ.trans hρη
  have hlogK : llr μ ρ =ᵐ[μ] fun p => Real.log (heatKernel t (p.2 - p.1)) := by
    rw [hμ]
    filter_upwards [withDensity_absolutelyContinuous ρ _ (llr_withDensity ρ hK)] with p hp
    simpa only [ENNReal.toReal_ofReal (heatKernel_pos ht (p.2 - p.1)).le] using hp
  have hlogP : llr η ρ =ᵐ[μ] fun p => Real.log (forwardGaussianDensity ξ t p.2) := by
    apply hμρ
    rw [hη]
    filter_upwards [llr_withDensity ρ hP'] with p hp
    simpa only [ENNReal.toReal_ofReal (forwardGaussianDensity_pos ξ ht p.2).le] using hp
  have hdiff : llr μ η =ᵐ[μ] fun p =>
      Real.log (heatKernel t (p.2 - p.1)) - Real.log (forwardGaussianDensity ξ t p.2) := by
    filter_upwards [llr_chain μ η ρ hμη hηρ, hlogK, hlogP] with p hp hk hd
    change llr μ ρ p = llr μ η p + llr η ρ p at hp
    linarith
  have hi₁ := forwardGaussianJoint_logKernel_integrable ξ hξ ht
  have hi₂ := integrable_log_forwardGaussianDensity ξ hξ ht
  have hi₂' : Integrable (fun p => Real.log (forwardGaussianDensity ξ t p.2)) μ :=
    hi₂.comp_measurable measurable_snd
  have hi : Integrable (llr μ η) μ := (hi₁.sub hi₂').congr hdiff.symm
  refine ⟨klDiv_ne_top_iff.mpr ⟨hμη, hi⟩, ?_⟩
  have hνρ : ν ≪ volume := by
    dsimp only [ν]
    rw [forwardGaussianLaw_eq_density ξ ht]
    exact withDensity_absolutelyContinuous _ _
  obtain ⟨_, _, he⟩ := mutualInformation_eq_sub_conditional_entropy μ ξ ν rfl
    hνρ (hi₂.congr (forwardGaussianLaw_llr ξ ht).symm) (klDiv_ne_top_iff.mpr ⟨hμη, hi⟩)
  simpa only [forwardGaussianInformation, forwardGaussianEntropy, μ, ν, forwardGaussianJoint_condEntropy ξ hξ ht] using he

end
end InfoTheory.PaperProofs.RdpFisherWassersteinLaw
