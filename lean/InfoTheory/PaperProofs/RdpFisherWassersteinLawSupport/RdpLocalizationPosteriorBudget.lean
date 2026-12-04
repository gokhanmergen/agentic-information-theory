import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.RdpLocalizationScore

/-!
# Transporting the posterior with the reproduction optimal map
-/

open Filter MeasureTheory InformationTheory
open scoped ContDiff Topology ENNReal

namespace InfoTheory.PaperProofs.RdpFisherWassersteinLaw

noncomputable section

variable {d : ℕ}

private abbrev Coordinates (d : ℕ) := Fin d → ℝ
private abbrev Joint (d : ℕ) := Coordinates d × Coordinates d

/-- The information identity controls the actual mean-square bias, so
the posterior can be lifted to the same source as the reproduction
optimal map without an optimal gluing assumption. -/
theorem posterior_bias_normalized_le_information_gap (hd : 0 < d)
    (ξ : Measure (Coordinates d)) [IsProbabilityMeasure ξ] (A : ForwardSobolevSource ξ)
    (π : Measure (Joint d)) [IsProbabilityMeasure π] (hf : π.map Prod.fst = ξ)
    {D : ℝ} (hD : 0 < D) (he : Integrable (fun z => squaredError z.1 z.2) π)
    (hDbr : (∫ z, squaredError z.1 z.2 ∂π) ≤ D)
    (hInfo : klDiv (π.map (fun z => (z.2,z.1))) ((π.map Prod.snd).prod ξ) ≠ ⊤) :
    (∫ z, squaredError (reconstructionPosteriorMean π Prod.fst Prod.snd z) z.2 ∂π) / D^2 ≤
      (2 / (d : ℝ)) * (reconstructionInformationGap π Prod.fst Prod.snd D / D) := by
  have hx (i : Fin d) : MemLp (fun z : Joint d => z.1 i) 2 π :=
    (A.second_moment i).comp_measurePreserving ⟨measurable_fst,hf⟩
  have hac : π.map Prod.fst ≪ volume := hf ▸ A.ac
  have hEnt : Integrable (llr (π.map Prod.fst) volume) (π.map Prod.fst) := hf ▸ A.finite_entropy
  have hI : klDiv (π.map (fun z => (z.2,z.1))) ((π.map Prod.snd).prod (π.map Prod.fst)) ≠ ⊤ :=
    hf ▸ hInfo
  have hId := (information_transport_identity hd π Prod.fst Prod.snd measurable_fst measurable_snd
    hx hac hEnt hD he hDbr hI).2.1
  let M := reconstructionPosteriorMean π Prod.fst Prod.snd
  let k := (klDiv (π.map (fun z => (z.2, Real.sqrt ((d : ℝ)/D) • (z.1 - M z))))
    ((π.map Prod.snd).prod (standardGaussianCoordinates d))).toReal
  have hdd : 0 < (d : ℝ) := by exact_mod_cast hd
  have h0 : 0 ≤ (d : ℝ) / 2 * (1 - (∫ z, squaredError z.1 z.2 ∂π) / D) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr ((div_le_iff₀ hD).mpr (by simpa using hDbr)))
  have hk : 0 ≤ k := ENNReal.toReal_nonneg
  change reconstructionInformationGap π Prod.fst Prod.snd D =
    (d : ℝ) / (2*D) * (∫ z, squaredError (M z) z.2 ∂π) +
      (d : ℝ) / 2 * (1 - (∫ z, squaredError z.1 z.2 ∂π) / D) + k at hId
  have hle : (d : ℝ)/(2*D) * (∫ z, squaredError (M z) z.2 ∂π) ≤
    reconstructionInformationGap π Prod.fst Prod.snd D := by linarith only [hId,h0,hk]
  have hmul := mul_le_mul_of_nonneg_left hle (show 0 ≤ (2/(d : ℝ))/D by positivity)
  calc
    _ = ((2/(d : ℝ))/D) * ((d : ℝ)/(2*D) * (∫ z, squaredError (M z) z.2 ∂π)) := by
      field_simp <;> rfl
    _ ≤ _ := hmul.trans_eq (by ring)

/-- A measurable posterior pulled back through a reproduction map has
the actual posterior law, and its displacement from reproduction
has the actual conditional bias energy. -/
theorem posterior_pullback_law_and_bias
    (ξ : Measure (Coordinates d)) (π : Measure (Joint d))
    {U m : Coordinates d → Coordinates d} (hU : Measurable U) (hm : Measurable m)
    (hUmap : ξ.map U = π.map Prod.snd)
    (hM : reconstructionPosteriorMean π Prod.fst Prod.snd = m ∘ Prod.snd) :
    ξ.map (m ∘ U) = π.map (reconstructionPosteriorMean π Prod.fst Prod.snd) ∧
    (∫ x, squaredError (m (U x)) (U x) ∂ξ) =
      ∫ z, squaredError (reconstructionPosteriorMean π Prod.fst Prod.snd z) z.2 ∂π := by
  constructor
  · rw [← Measure.map_map hm hU,hUmap, Measure.map_map hm measurable_snd,hM]
  · have hE : Measurable (fun y => squaredError (m y) y) := by
      unfold squaredError
      exact Finset.measurable_sum _ fun i _ =>
        ((((measurable_pi_apply i).comp hm).sub (measurable_pi_apply i)).pow_const 2)
    have h₁ := integral_map (hU.aemeasurable (μ := ξ)) hE.aestronglyMeasurable
    have h₂ := integral_map (measurable_snd.aemeasurable (μ := π)) hE.aestronglyMeasurable
    rw [hUmap] at h₁
    rw [hM]
    change (∫ x, squaredError (m (U x)) (U x) ∂ξ) =
      ∫ z, squaredError (m z.2) z.2 ∂π
    rw [← h₂]
    exact h₁.symm

end
end InfoTheory.PaperProofs.RdpFisherWassersteinLaw
