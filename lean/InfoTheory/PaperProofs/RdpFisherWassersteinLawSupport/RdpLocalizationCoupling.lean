import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.RdpLocalizationTestPairing
import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.ForwardGaussianWitness

/-!
# Comparing localized marginal laws by a common source
-/

open Filter MeasureTheory
open scoped InnerProductSpace Topology ENNReal

namespace InfoTheory.PaperProofs.RdpFisherWassersteinLaw

noncomputable section

variable {d : ℕ}

private abbrev Coordinates (d : ℕ) := Fin d → ℝ

/-- The common-source coupling bounds the squared Wasserstein cost by
the integrated squared displacement of its two maps. -/
theorem squared_cost_le_common_source
    (ξ : Measure (Coordinates d)) [IsProbabilityMeasure ξ]
    {U V : Coordinates d → Coordinates d} (hU : AEMeasurable U ξ) (hV : AEMeasurable V ξ)
    (hu : ∀ i, MemLp (fun x => U x i) 2 ξ) (hv : ∀ i, MemLp (fun x => V x i) 2 ξ) :
    squaredWassersteinCost (ξ.map U) (ξ.map V) ≤
      ENNReal.ofReal (∫ x, squaredError (U x) (V x) ∂ξ) := by
  let F (x : Coordinates d) := (U x,V x)
  let π := ξ.map F
  have hF : AEMeasurable F ξ := hU.prodMk hV
  haveI : IsProbabilityMeasure π := (Measure.isProbabilityMeasure_map_iff hF).mpr inferInstance
  have he : Integrable (fun x => squaredError (U x) (V x)) ξ :=
    integrable_finsetSum _ fun i _ => ((hu i).sub (hv i)).integrable_sq
  have hh : Measurable (fun z : Coordinates d × Coordinates d => squaredError z.1 z.2) := by
    unfold squaredError
    exact Finset.measurable_sum _ fun i _ =>
      (((measurable_pi_apply i).comp measurable_fst).sub
        ((measurable_pi_apply i).comp measurable_snd)).pow_const 2
  have hπ : Integrable (fun z : Coordinates d × Coordinates d => squaredError z.1 z.2) π :=
    (integrable_map_measure hh.aestronglyMeasurable hF).mpr he
  have h := squaredWassersteinCost_le_joint_distortion π hπ
  rw [show π.map Prod.fst = ξ.map U from Measure.fst_map_prodMk₀ hU hV,
    show π.map Prod.snd = ξ.map V from Measure.snd_map_prodMk₀ hU hV,
    show (∫ z, squaredError z.1 z.2 ∂π) = _ from integral_map hF hh.aestronglyMeasurable] at h
  exact h

theorem transportDisplacementLp_sub_norm_sq
    (ξ : Measure (Coordinates d)) (D : ℝ) (U V : Coordinates d → Coordinates d)
    (hx : ∀ i, MemLp (fun x : Coordinates d => x i) 2 ξ)
    (hu : ∀ i, MemLp (fun x => U x i) 2 ξ) (hv : ∀ i, MemLp (fun x => V x i) 2 ξ) :
    ‖transportDisplacementLp ξ D U hx hu - transportDisplacementLp ξ D V hx hv‖^2 =
      (∫ x, squaredError (U x) (V x) ∂ξ) / D^2 := by
  unfold transportDisplacementLp
  rw [coordinateDisplacementLp_sub_norm_sq]
  have he (x : Coordinates d) :
      squaredError (D⁻¹ • (U x-x)) (D⁻¹ • (V x-x)) =
        (D^2)⁻¹ * squaredError (U x) (V x) := by
    simp only [squaredError, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [← inv_pow]; ring
  simp_rw [he]
  rw [integral_const_mul, div_eq_mul_inv, mul_comm]

/-- Two families sharing a strong limit of normalized common-source
displacements are at vanishing relative Wasserstein distance. -/
theorem wasserstein_localization_of_common_displacement
    (ξ : Measure (Coordinates d)) [IsProbabilityMeasure ξ]
    (hx : ∀ i, MemLp (fun x : Coordinates d => x i) 2 ξ)
    (U V : ℝ → Coordinates d → Coordinates d)
    (hU : ∀ D, AEMeasurable (U D) ξ) (hV : ∀ D, AEMeasurable (V D) ξ)
    (hu : ∀ D i, MemLp (fun x => U D x i) 2 ξ) (hv : ∀ D i, MemLp (fun x => V D x i) 2 ξ)
    (w : Lp (EuclideanSpace ℝ (Fin d)) 2 ξ)
    (hUlim : Tendsto (fun D => transportDisplacementLp ξ D (U D) hx (hu D)) (𝓝[>] 0) (𝓝 w))
    (hVlim : Tendsto (fun D => transportDisplacementLp ξ D (V D) hx (hv D)) (𝓝[>] 0) (𝓝 w)) :
    Tendsto (fun D => (rootWassersteinCost (ξ.map (U D)) (ξ.map (V D))).toReal / D)
      (𝓝[>] 0) (𝓝 0) := by
  have hpos : ∀ᶠ D : ℝ in 𝓝[>] 0, 0 < D := self_mem_nhdsWithin
  have hdif := (hUlim.sub hVlim).norm
  rw [sub_self, norm_zero] at hdif
  refine squeeze_zero' (hpos.mono fun D hD => div_nonneg ENNReal.toReal_nonneg hD.le) ?_ hdif
  filter_upwards [hpos] with D hD
  have h := squared_cost_le_common_source ξ (hU D) (hV D) (hu D) (hv D)
  have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  have hnon : 0 ≤ ∫ x, squaredError (U D x) (V D x) ∂ξ :=
    integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [ENNReal.toReal_ofReal hnon] at hle
  rw [← sq_le_sq₀ (div_nonneg ENNReal.toReal_nonneg hD.le) (norm_nonneg _), div_pow,
    rootWassersteinCost_toReal, Real.sq_sqrt ENNReal.toReal_nonneg, transportDisplacementLp_sub_norm_sq]
  exact div_le_div_of_nonneg_right hle (sq_nonneg _)

end
end InfoTheory.PaperProofs.RdpFisherWassersteinLaw
