import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.PosteriorRemainder
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Compact-test posterior drift

The normalized test increment converges to the score pairing under the
source law. The distortion bound transfers the posterior Laplacian to
the source Laplacian, and the information gap controls the Gaussian
comparison and scaled Taylor remainder.
-/

open MeasureTheory InformationTheory Filter
open scoped BigOperators ENNReal NNReal ContDiff Topology

namespace InfoTheory.PaperProofs.RdpFisherWassersteinLaw

noncomputable section

universe u

variable {d : ℕ}

/-- The coordinate gradient of a scalar test. -/
def posteriorTestGradient (φ : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) (i : Fin d) : ℝ :=
  fderiv ℝ φ x (Pi.single i 1)

theorem posteriorTestGradient_contDiff (φ : (Fin d → ℝ) → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (i : Fin d) :
    ContDiff ℝ ∞ (fun x => posteriorTestGradient φ x i) :=
  (hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem posteriorTestGradient_hasCompactSupport (φ : (Fin d → ℝ) → ℝ)
    (hc : HasCompactSupport φ) (i : Fin d) :
    HasCompactSupport (fun x => posteriorTestGradient φ x i) :=
  hc.fderiv_apply ℝ _

private theorem posteriorTestLaplacian_contDiff (φ : (Fin d → ℝ) → ℝ)
    (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (posteriorTestLaplacian φ) := by
  have hB : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ φ)) :=
    (hφ.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)
  unfold posteriorTestLaplacian
  exact ContDiff.sum fun i _ => (hB.clm_apply contDiff_const).clm_apply contDiff_const

private theorem posteriorTestLaplacian_hasCompactSupport (φ : (Fin d → ℝ) → ℝ)
    (hc : HasCompactSupport φ) : HasCompactSupport (posteriorTestLaplacian φ) := by
  refine hc.mono' ?_
  intro x hx
  by_contra hnx
  have h : x ∉ tsupport (fderiv ℝ φ) :=
    fun hh => hnx (tsupport_fderiv_subset ℝ hh)
  have hzero : fderiv ℝ (fderiv ℝ φ) x = 0 := fderiv_of_notMem_tsupport ℝ h
  exact hx (by simp [posteriorTestLaplacian, hzero])

/-- Compact-test integration by parts with the actual weak score. -/
theorem integral_posteriorTestLaplacian_eq_neg_score (ξ : Measure (Fin d → ℝ))
    [IsProbabilityMeasure ξ] (s : (Fin d → ℝ) → Fin d → ℝ)
    (hweak : HasWeakScore ξ s) (φ : (Fin d → ℝ) → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) :
    (∫ x, posteriorTestLaplacian φ x ∂ξ) =
      -(∑ i : Fin d, ∫ x, s x i * posteriorTestGradient φ x i ∂ξ) := by
  let e (i : Fin d) : Fin d → ℝ := Pi.single i 1
  let f (i : Fin d) (x : Fin d → ℝ) :=
    (fderiv ℝ (fderiv ℝ φ) x) (e i) (e i)
  have hdd : Continuous (fderiv ℝ (fderiv ℝ φ)) :=
    (hφ.fderiv_right (m := 1) (by simp)).continuous_fderiv (by simp)
  have hfd : ∀ i, Continuous (f i) := fun i =>
    (hdd.clm_apply continuous_const).clm_apply continuous_const
  have hfi : ∀ i, Integrable (f i) ξ := by
    intro i
    apply (hfd i).integrable_of_hasCompactSupport
    exact ((hc.fderiv ℝ).fderiv_apply ℝ (e i)).comp_left
      (g := fun L : (Fin d → ℝ) →L[ℝ] ℝ => L (e i)) (by simp)
  have hgrad (i : Fin d) : ∀ x, fderiv ℝ (fun z => posteriorTestGradient φ z i) x (e i) = f i x := by
    intro x
    unfold posteriorTestGradient f
    rw [fderiv_clm_apply
      ((hφ.fderiv_right (m := 1) (by simp)).differentiable (by norm_num) x)
      (differentiableAt_const (e i))]
    simp
  unfold posteriorTestLaplacian
  change (∫ x, ∑ i : Fin d, f i x ∂ξ) = _
  rw [integral_finsetSum _ (fun i _ => hfi i), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hh := hweak i (fun x => posteriorTestGradient φ x i)
    (posteriorTestGradient_contDiff φ hφ i) (posteriorTestGradient_hasCompactSupport φ hc i)
  change _ = -(∫ x, fderiv ℝ (fun z => posteriorTestGradient φ z i) x (e i) ∂ξ) at hh
  simp_rw [hgrad] at hh
  linarith only [hh]

/-- The Lipschitz test difference in a probability coupling is at most the
Lipschitz constant times its root quadratic transport cost. -/
theorem abs_integral_lipschitz_sub_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X Y : Ω → Fin d → ℝ)
    (hX : Measurable X) (hY : Measurable Y) (g : (Fin d → ℝ) → ℝ)
    {L : ℝ≥0} (hL : LipschitzWith L g) (hc : HasCompactSupport g)
    (hcost : Integrable (fun z => squaredError (X z) (Y z)) μ) :
    |(∫ z, g (X z) ∂μ) - ∫ z, g (Y z) ∂μ| ≤
      (L : ℝ) * Real.sqrt (∫ z, squaredError (X z) (Y z) ∂μ) := by
  let q (z : Ω) := squaredError (X z) (Y z)
  let r (z : Ω) := Real.sqrt (q z)
  have hq0 (z : Ω) : 0 ≤ q z := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hqm : Measurable q := by
    unfold q squaredError
    exact Finset.measurable_sum _ fun i _ =>
      (((measurable_pi_apply i).comp hX).sub
        ((measurable_pi_apply i).comp hY)).pow_const 2
  have hrm : Measurable r := Real.continuous_sqrt.measurable.comp hqm
  have hr0 (z : Ω) : 0 ≤ r z := Real.sqrt_nonneg _
  have hrsq (z : Ω) : r z ^ 2 = q z := Real.sq_sqrt (hq0 z)
  have hr₂ : MemLp r 2 μ := (memLp_two_iff_integrable_sq hrm.aestronglyMeasurable).2
    (hcost.congr (ae_of_all _ fun z => (hrsq z).symm))
  have hri : Integrable r μ := memLp_one_iff_integrable.mp (hr₂.mono_exponent (by norm_num))
  have hCS : (∫ z, r z ∂μ) ≤ Real.sqrt (∫ z, q z ∂μ) := by
    have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ)
      (f := r) (g := fun _ => 1) Real.HolderConjugate.two_two
      (ae_of_all _ hr0) (ae_of_all _ fun _ => by norm_num)
      (by simpa using hr₂) (by simpa using memLp_const (μ := μ) (p := 2) (1 : ℝ))
    simpa [Real.sqrt_eq_rpow, Real.rpow_two, hrsq] using h
  have hgi {U : Ω → Fin d → ℝ} (hU : Measurable U) : Integrable (fun z => g (U z)) μ := by
    obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hL.continuous
    exact (integrable_const C).mono' (hL.continuous.measurable.comp hU).aestronglyMeasurable
      (ae_of_all _ fun z => hC (U z))
  rw [← integral_sub (hgi hX) (hgi hY), ← Real.norm_eq_abs]
  have hbd : ‖∫ z, g (X z) - g (Y z) ∂μ‖ ≤ ∫ z, (L : ℝ) * r z ∂μ := by
    refine norm_integral_le_of_norm_le (hri.const_mul (L : ℝ)) (ae_of_all _ fun z => ?_)
    change ‖g (X z) - g (Y z)‖ ≤ (L : ℝ) * r z
    rw [← dist_eq_norm]
    have hrz : dist (X z) (Y z) ≤ r z := by
      rw [dist_eq_norm]
      exact coordinate_norm_le_sqrt_squaredError (X z - Y z)
    exact (hL.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left hrz L.coe_nonneg)
  rw [integral_const_mul] at hbd
  exact hbd.trans (mul_le_mul_of_nonneg_left hCS L.coe_nonneg)

/-- The posterior Laplacian is within a test-dependent multiple of
`sqrt D` of the Laplacian of the same test at the source. -/
theorem posterior_laplacian_transfer (φ : (Fin d → ℝ) → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type u} [MeasurableSpace Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ] (X Y : Ω → Fin d → ℝ)
      (hX : Measurable X) (hY : Measurable Y) (hx : ∀ i, MemLp (fun z => X z i) 2 μ)
      {D : ℝ}, Integrable (fun z => squaredError (X z) (Y z)) μ →
      (∫ z, squaredError (X z) (Y z) ∂μ) ≤ D →
      let M := reconstructionPosteriorMean μ X Y
      |(∫ z, posteriorTestLaplacian φ (M z) ∂μ) -
        ∫ z, posteriorTestLaplacian φ (X z) ∂μ| ≤ C * Real.sqrt D := by
  have hlc := posteriorTestLaplacian_hasCompactSupport φ hc
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hlc
    (posteriorTestLaplacian_contDiff φ hφ) (by simp)
  refine ⟨L, L.coe_nonneg, ?_⟩
  intro Ω _ μ _ X Y hX hY hx D hdist hD
  let M := reconstructionPosteriorMean μ X Y
  obtain ⟨m, hm, hM⟩ := reconstructionPosteriorMean_factors μ X Y
  have hMm : Measurable M := by
    change Measurable (reconstructionPosteriorMean μ X Y)
    rw [hM]
    exact hm.comp hY
  have hcost : Integrable (fun z => squaredError (M z) (X z)) μ := by
    unfold squaredError
    exact integrable_finsetSum _ fun i _ => (((hx i).condExp (by norm_num)).sub (hx i)).integrable_sq
  have hcostD : (∫ z, squaredError (M z) (X z) ∂μ) ≤ D := by
    have hy := reconstruction_memLp_of_finite_distortion μ X Y hX hY hx hdist
    have hdecomp : (∫ z, squaredError (X z) (Y z) ∂μ) =
        (∫ z, squaredError (X z) (M z) ∂μ) + ∫ z, squaredError (M z) (Y z) ∂μ :=
      reconstruction_distortion_decomposition μ X Y hY hx hy
    have hadd : 0 ≤ ∫ z, squaredError (M z) (Y z) ∂μ :=
      integral_nonneg fun z => Finset.sum_nonneg fun i _ => sq_nonneg _
    have he : ∀ z, squaredError (M z) (X z) = squaredError (X z) (M z) := by
      intro z
      unfold squaredError
      exact Finset.sum_congr rfl fun i _ => by ring
    simp_rw [he]
    linarith only [hdecomp, hadd, hD]
  exact (abs_integral_lipschitz_sub_le μ M X hMm hX _ hL hlc hcost).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hcostD) L.coe_nonneg)

private theorem combine_compact_test_errors (d H C₂ C₃ L W G D : ℝ) :
    (4 * H * (Real.sqrt W * Real.sqrt G)) / (2 * d) + L * Real.sqrt D / (2 * d) +
      (4 * (C₂ / d) * (Real.sqrt W * Real.sqrt G) +
        (C₃ / d) * Real.sqrt (D / d) * (1 + W)) =
      4 * (H / (2 * d) + C₂ / d) * Real.sqrt W * Real.sqrt G +
        (C₃ / d) * (1 + W) * Real.sqrt (D / d) + L / (2 * d) * Real.sqrt D := by
  ring

set_option maxHeartbeats 650000 in
/-- A quantitative form of the normalized compact-test increment in
Lemma 5(1). All constants are independent of the coupling and distortion. -/
theorem posterior_compact_test_estimate (hd : 0 < d)
    (φ : (Fin d → ℝ) → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (ξ : Measure (Fin d → ℝ)) [IsProbabilityMeasure ξ]
    (s : (Fin d → ℝ) → Fin d → ℝ) (hweak : HasWeakScore ξ s) :
    ∃ A B C : ℝ, ∀ {Ω : Type u} [MeasurableSpace Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ] (X Y : Ω → Fin d → ℝ)
      (hX : Measurable X) (hY : Measurable Y) (hx : ∀ i, MemLp (fun z => X z i) 2 μ)
      (hsource : μ.map X = ξ) (hac : ξ ≪ volume) (hp : Integrable (llr ξ volume) ξ)
      {D : ℝ} (hD : 0 < D) (hdist : Integrable (fun z => squaredError (X z) (Y z)) μ)
      (hbudget : (∫ z, squaredError (X z) (Y z) ∂μ) ≤ D)
      (hinfo : klDiv (μ.map (fun z => (Y z, X z))) ((μ.map Y).prod ξ) ≠ ⊤),
      let M := reconstructionPosteriorMean μ X Y
      |((∫ z, φ (M z) ∂μ) - ∫ z, φ (X z) ∂μ) / D -
        (∑ i : Fin d, ∫ x, s x i * posteriorTestGradient φ x i ∂ξ) / (2 * (d : ℝ))| ≤
        A * Real.sqrt (reconstructionInformationGap μ X Y D) +
          B * Real.sqrt (D / (d : ℝ)) + C * Real.sqrt D := by
  let W := ∫ z, squaredError z 0 ^ 2 ∂(standardGaussianCoordinates d)
  obtain ⟨C₂, C₃, hC₂, hC₃, hR⟩ := posteriorTaylorRemainder_bounds φ hφ hc
  obtain ⟨H₀, hH₀⟩ := (hc.iteratedFDeriv 2).exists_bound_of_continuous
    (hφ.continuous_iteratedFDeriv (by simp))
  let H := max H₀ 0
  have hH : 0 ≤ H := le_max_right _ _
  obtain ⟨L, _, hL⟩ := posterior_laplacian_transfer φ hφ hc
  refine ⟨4 * (H / (2 * (d : ℝ)) + C₂ / (d : ℝ)) * Real.sqrt W,
    (C₃ / (d : ℝ)) * (1 + W), L / (2 * (d : ℝ)), ?_⟩
  intro Ω _ μ _ X Y hX hY hx hsource hac hp D hD hdist hbudget hinfo
  let M := reconstructionPosteriorMean μ X Y
  let Z := normalizedPosteriorResidual μ X Y D
  let G := reconstructionInformationGap μ X Y D
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have ha : μ.map X ≪ volume := by simpa only [hsource] using hac
  have hi : Integrable (llr (μ.map X) volume) (μ.map X) := by simpa only [hsource] using hp
  have hfin : klDiv (μ.map (fun z => (Y z, X z))) ((μ.map Y).prod (μ.map X)) ≠ ⊤ := by
    rw [hsource]
    exact hinfo
  let U := ∫ z, directionalHessian φ (M z) (Z z) ∂μ
  let V := ∫ z, posteriorTestLaplacian φ (M z) ∂μ
  let F := ∫ z, posteriorTestLaplacian φ (X z) ∂μ
  let T := (∫ z, posteriorTaylorRemainder φ (M z) (X z - M z) ∂μ) / D
  let S := ∑ i : Fin d, ∫ x, s x i * posteriorTestGradient φ x i ∂ξ
  have hessian : |U - V| ≤ 4 * H * (Real.sqrt W * Real.sqrt G) :=
    posterior_hessian_gaussian_comparison hd μ X Y hX hY hx ha hi hD hdist hbudget hfin
      φ hφ hH fun x => (hH₀ x).trans (le_max_left _ _)
  have remainder : |T| ≤ 4 * (C₂ / (d : ℝ)) * (Real.sqrt W * Real.sqrt G) +
      (C₃ / (d : ℝ)) * Real.sqrt (D / (d : ℝ)) * (1 + W) :=
    posterior_taylor_remainder_bound hd μ X Y hX hY hx ha hi hD hdist hbudget hfin
      φ hφ hC₂ hC₃ hR
  have laplace : |V - F| ≤ L * Real.sqrt D := hL μ X Y hX hY hx hdist hbudget
  have htf : ((∫ z, φ (X z) ∂μ) - ∫ z, φ (M z) ∂μ) / D = U / (2 * (d : ℝ)) + T :=
    posterior_integrated_taylor_expansion hd μ X Y hX hY hx hD φ hφ hc
  have hscore : F = -S := calc
    _ = ∫ x, posteriorTestLaplacian φ x ∂ξ := by
      rw [← hsource, integral_map hX.aemeasurable
        (posteriorTestLaplacian_contDiff φ hφ).continuous.aestronglyMeasurable]
    _ = _ := integral_posteriorTestLaplacian_eq_neg_score ξ s hweak φ hφ hc
  let a := 2 * (d : ℝ)
  have ha0 : 0 < a := by dsimp [a]; positivity
  have hscaledH : |(U - V) / a| ≤ (4 * H * (Real.sqrt W * Real.sqrt G)) / a := by
    rw [abs_div, abs_of_pos ha0]
    exact div_le_div_of_nonneg_right hessian ha0.le
  have hscaledL : |(V - F) / a| ≤ (L * Real.sqrt D) / a := by
    rw [abs_div, abs_of_pos ha0]
    exact div_le_div_of_nonneg_right laplace ha0.le
  change |((∫ z, φ (M z) ∂μ) - ∫ z, φ (X z) ∂μ) / D - S / a| ≤ _
  rw [show ((∫ z, φ (M z) ∂μ) - ∫ z, φ (X z) ∂μ) / D - S / a =
      -(((U - V) / a + (V - F) / a) + T) by
    have htf' : ((∫ z, φ (X z) ∂μ) - ∫ z, φ (M z) ∂μ) / D = U / a + T := htf
    calc
      _ = -(((∫ z, φ (X z) ∂μ) - ∫ z, φ (M z) ∂μ) / D) - S / a := by ring
      _ = _ := by rw [htf', hscore]; ring, abs_neg]
  have hupper :
      |((U - V) / a + (V - F) / a) + T| ≤
        (4 * H * (Real.sqrt W * Real.sqrt G)) / a + L * Real.sqrt D / a +
          (4 * (C₂ / (d : ℝ)) * (Real.sqrt W * Real.sqrt G) +
            (C₃ / (d : ℝ)) * Real.sqrt (D / (d : ℝ)) * (1 + W)) :=
    (abs_add_le ((U - V) / a + (V - F) / a) T).trans
      (add_le_add ((abs_add_le ((U - V) / a) ((V - F) / a)).trans
        (add_le_add hscaledH hscaledL)) remainder)
  exact hupper.trans_eq (combine_compact_test_errors d H C₂ C₃ L W G D)

/-- Compact-test convergence for arbitrary families of near-SLB couplings
with the same source marginal. The measurable space can be fixed to the
source/reconstruction product while its joint law varies with distortion. -/
theorem posterior_compact_test_limit {Ω : Type u} [MeasurableSpace Ω] (hd : 0 < d)
    (ξ : Measure (Fin d → ℝ)) [IsProbabilityMeasure ξ] (s : (Fin d → ℝ) → Fin d → ℝ)
    (hweak : HasWeakScore ξ s) (hac : ξ ≪ volume) (hp : Integrable (llr ξ volume) ξ)
    (μ : ℝ → Measure Ω) [hprob : ∀ D, IsProbabilityMeasure (μ D)]
    (X Y : ℝ → Ω → Fin d → ℝ)
    (hX : ∀ D, Measurable (X D)) (hY : ∀ D, Measurable (Y D))
    (hx : ∀ D i, MemLp (fun z => X D z i) 2 (μ D))
    (hsource : ∀ D, (μ D).map (X D) = ξ)
    (hbudget : ∀ᶠ D in 𝓝[>] (0 : ℝ),
      Integrable (fun z => squaredError (X D z) (Y D z)) (μ D) ∧
      (∫ z, squaredError (X D z) (Y D z) ∂(μ D)) ≤ D ∧
      klDiv ((μ D).map (fun z => (Y D z, X D z))) (((μ D).map (Y D)).prod ξ) ≠ ⊤)
    (hgap : Tendsto (fun D => reconstructionInformationGap (μ D) (X D) (Y D) D)
      (𝓝[>] (0 : ℝ)) (𝓝 0))
    (φ : (Fin d → ℝ) → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    Tendsto (fun D =>
      let M := reconstructionPosteriorMean (μ D) (X D) (Y D)
      ((∫ z, φ (M z) ∂(μ D)) - ∫ z, φ (X D z) ∂(μ D)) / D)
      (𝓝[>] (0 : ℝ))
      (𝓝 ((∑ i : Fin d, ∫ x, s x i * posteriorTestGradient φ x i ∂ξ) / (2 * (d : ℝ)))) := by
  simp only [Metric.tendsto_nhds, dist_eq_norm, Real.norm_eq_abs]
  obtain ⟨A, B, C, h⟩ := posterior_compact_test_estimate hd φ hφ hc ξ s hweak
  have hD0 : Tendsto (fun D : ℝ => D) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hDpos : ∀ᶠ D : ℝ in 𝓝[>] 0, 0 < D := self_mem_nhdsWithin
  have hr : Tendsto (fun D => A * Real.sqrt (reconstructionInformationGap (μ D) (X D) (Y D) D) +
      B * Real.sqrt (D / (d : ℝ)) + C * Real.sqrt D) (𝓝[>] 0) (𝓝 0) := by
    have h₁ := (Real.continuous_sqrt.continuousAt.tendsto.comp hgap).const_mul A
    have h₂ := (Real.continuous_sqrt.continuousAt.tendsto.comp (hD0.div_const (d : ℝ))).const_mul B
    have h₃ := (Real.continuous_sqrt.continuousAt.tendsto.comp hD0).const_mul C
    simpa using (h₁.add h₂).add h₃
  intro ε hε
  filter_upwards [hDpos, hbudget, (tendsto_order.1 hr).2 ε hε] with D hD hbd he
  letI := hprob D
  exact (h (μ D) (X D) (Y D) (hX D) (hY D) (hx D) (hsource D) hac hp
    hD hbd.1 hbd.2.1 hbd.2.2).trans_lt he

end
end InfoTheory.PaperProofs.RdpFisherWassersteinLaw
