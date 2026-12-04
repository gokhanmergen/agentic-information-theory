import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.CompactTransport

/-!
# Passage from compact tests to posterior transport drift

The test pairing and its L² gradient norm give lower bounds for the
transport liminf. Approximation in the weighted score norm gives the
Fisher coefficient with its original normalization.
-/

open MeasureTheory InformationTheory Filter
open scoped BigOperators ENNReal ContDiff Topology

namespace InfoTheory.PaperProofs.RdpFisherWassersteinLaw

noncomputable section

variable {d : ℕ}

private theorem squared_transport_cost_finite_of_coupling {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X Y : Ω → Fin d → ℝ)
    (hX : Measurable X) (hY : Measurable Y)
    (hcost : Integrable (fun z => squaredError (X z) (Y z)) μ) :
    squaredWassersteinCost (μ.map X) (μ.map Y) ≠ ⊤ := by
  let F (z : Ω) := (X z, Y z)
  have hF : Measurable F := hX.prodMk hY
  let π := μ.map F
  have hp : IsProbabilityMeasure π :=
    (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).mpr inferInstance
  have hf : π.map Prod.fst = μ.map X := Measure.map_map measurable_fst hF
  have hs : π.map Prod.snd = μ.map Y := Measure.map_map measurable_snd hF
  let c (j : {j : Measure ((Fin d → ℝ) × (Fin d → ℝ)) //
      IsProbabilityMeasure j ∧ j.map Prod.fst = μ.map X ∧ j.map Prod.snd = μ.map Y}) :=
    ∫⁻ p, ENNReal.ofReal (squaredError p.1 p.2) ∂j.val
  have hn : ∀ x y : Fin d → ℝ, 0 ≤ squaredError x y :=
    fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hm : Measurable (fun p : (Fin d → ℝ) × (Fin d → ℝ) =>
      ENNReal.ofReal (squaredError p.1 p.2)) := by
    apply ENNReal.measurable_ofReal.comp
    unfold squaredError
    exact Finset.measurable_sum _ fun i _ =>
      (((measurable_pi_apply i).comp measurable_fst).sub
        ((measurable_pi_apply i).comp measurable_snd)).pow_const 2
  have hh : c ⟨π, hp, hf, hs⟩ < ⊤ := by
    dsimp only [c, π]
    rw [lintegral_map hm hF]
    exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun z => hn (X z) (Y z))).mp hcost.2
  exact ((iInf_le c ⟨π, hp, hf, hs⟩).trans_lt hh).ne

/-- The squared norm of the actual distributional score in the source law. -/
def posteriorFisherEnergy (ξ : Measure (Fin d → ℝ)) (s : (Fin d → ℝ) → Fin d → ℝ) : ℝ :=
  ∫ x, squaredError (s x) 0 ∂ξ

private theorem compact_test_score_pairing_gt (hd : 0 < d)
    (ξ : Measure (Fin d → ℝ)) [IsProbabilityMeasure ξ] (s : (Fin d → ℝ) → Fin d → ℝ)
    (hs : ∀ i, MemLp (fun x => s x i) 2 ξ)
    (hApprox : ∀ ε > 0, ∃ φ : (Fin d → ℝ) → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      (∫ x, squaredError (posteriorTestGradient φ x) (s x) ∂ξ) < ε)
    {a : ℝ} (ha : 0 ≤ a) (haJ : a < Real.sqrt (posteriorFisherEnergy ξ s) / (2 * (d : ℝ))) :
    ∃ φ : (Fin d → ℝ) → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      Real.sqrt (posteriorTestGradientEnergy ξ φ) * a <
        (∑ i : Fin d, ∫ x, s x i * posteriorTestGradient φ x i ∂ξ) / (2 * (d : ℝ)) := by
  let J := posteriorFisherEnergy ξ s
  let c := 2 * (d : ℝ)
  have hJ0 : 0 ≤ J := integral_nonneg fun x => Finset.sum_nonneg fun i _ => sq_nonneg _
  have hc : 0 < c := by
    have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
    dsimp [c]
    positivity
  have hca : c * a < Real.sqrt J := by
    simpa only [mul_comm] using (lt_div_iff₀ hc).mp haJ
  have hca2 : (c * a) ^ 2 < J := by
    have hh := pow_lt_pow_left₀ hca (mul_nonneg hc.le ha) (by decide : (2 : ℕ) ≠ 0)
    rwa [Real.sq_sqrt hJ0] at hh
  obtain ⟨φ, hφ, hφc, herror⟩ := hApprox (J - (c * a) ^ 2) (sub_pos.mpr hca2)
  let w x := posteriorTestGradient φ x
  let E := posteriorTestGradientEnergy ξ φ
  let T := ∑ i : Fin d, ∫ x, s x i * w x i ∂ξ
  let R := ∫ x, squaredError (w x) (s x) ∂ξ
  have hw (i : Fin d) : MemLp (fun x => w x i) 2 ξ := by
    have hcont := (posteriorTestGradient_contDiff φ hφ i).continuous
    obtain ⟨B, hB⟩ := (posteriorTestGradient_hasCompactSupport φ hφc i).exists_bound_of_continuous hcont
    exact MemLp.of_bound hcont.aestronglyMeasurable B (ae_of_all _ hB)
  have hJ : J = ∑ i : Fin d, ∫ x, s x i ^ 2 ∂ξ := by
    change (∫ x, ∑ i : Fin d, (s x i - 0) ^ 2 ∂ξ) = _
    simp only [sub_zero]
    exact integral_finsetSum _ fun i _ => (hs i).integrable_sq
  have hE : E = ∑ i : Fin d, ∫ x, w x i ^ 2 ∂ξ := by
    change (∫ x, ∑ i : Fin d, (w x i - 0) ^ 2 ∂ξ) = _
    simp only [sub_zero]
    exact integral_finsetSum _ fun i _ => (hw i).integrable_sq
  have hpol : R = J + E - 2 * T := by
    change (∫ x, ∑ i : Fin d, (w x i - s x i) ^ 2 ∂ξ) = _
    have hii (i : Fin d) : Integrable (fun x => (w x i - s x i)^2) ξ :=
      ((hw i).sub (hs i)).integrable_sq
    rw [integral_finsetSum _ (fun i _ => hii i), hJ, hE]
    dsimp only [T]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hI : Integrable (fun x => s x i * w x i) ξ := (hs i).integrable_mul (hw i)
    have hsum : Integrable (fun x => s x i ^ 2 + w x i ^ 2) ξ :=
      (hs i).integrable_sq.add (hw i).integrable_sq
    have ht (x : Fin d → ℝ) : (w x i - s x i) ^ 2 =
        s x i ^ 2 + w x i ^ 2 - 2 * (s x i * w x i) := by ring
    simp_rw [ht]
    rw [integral_sub hsum (hI.const_mul 2),
      integral_add (hs i).integrable_sq (hw i).integrable_sq, integral_const_mul]
  have hE0 : 0 ≤ E := integral_nonneg fun x => Finset.sum_nonneg fun i _ => sq_nonneg _
  have hq : 0 ≤ E - 2 * (c * a) * Real.sqrt E + (c * a) ^ 2 := by
    nlinarith [sq_nonneg (Real.sqrt E - c * a), Real.sq_sqrt hE0]
  have herror' : R < J - (c * a) ^ 2 := herror
  have ht : c * (Real.sqrt E * a) < T := by nlinarith only [hpol, hq, herror']
  exact ⟨φ, hφ, hφc, (lt_div_iff₀ hc).mpr (by simpa only [mul_comm] using ht)⟩

universe u

/-- The exact Fisher lower coefficient for the normalized root posterior
transport drift once the compact-score approximation is supplied. The
eventual lower bounds are the right-sided liminf formulation. -/
theorem posterior_transport_drift_of_compact_score {Ω : Type u} [MeasurableSpace Ω]
    (hd : 0 < d) (ξ : Measure (Fin d → ℝ)) [IsProbabilityMeasure ξ]
    (s : (Fin d → ℝ) → Fin d → ℝ) (hweak : HasWeakScore ξ s)
    (hs : ∀ i, MemLp (fun x => s x i) 2 ξ)
    (hApprox : ∀ ε > 0, ∃ φ : (Fin d → ℝ) → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      (∫ x, squaredError (posteriorTestGradient φ x) (s x) ∂ξ) < ε)
    (hac : ξ ≪ volume) (hp : Integrable (llr ξ volume) ξ)
    (μ : ℝ → Measure Ω) [hprob : ∀ D, IsProbabilityMeasure (μ D)]
    (X Y : ℝ → Ω → Fin d → ℝ) (hX : ∀ D, Measurable (X D)) (hY : ∀ D, Measurable (Y D))
    (hx : ∀ D i, MemLp (fun z => X D z i) 2 (μ D)) (hsource : ∀ D, (μ D).map (X D) = ξ)
    (hbudget : ∀ᶠ D in 𝓝[>] (0 : ℝ),
      Integrable (fun z => squaredError (X D z) (Y D z)) (μ D) ∧
      (∫ z, squaredError (X D z) (Y D z) ∂(μ D)) ≤ D ∧
      klDiv ((μ D).map (fun z => (Y D z, X D z))) (((μ D).map (Y D)).prod ξ) ≠ ⊤)
    (hgap : Tendsto (fun D => reconstructionInformationGap (μ D) (X D) (Y D) D)
      (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    ∀ a < Real.sqrt (posteriorFisherEnergy ξ s) / (2 * (d : ℝ)),
      ∀ᶠ D in 𝓝[>] (0 : ℝ),
        let M := reconstructionPosteriorMean (μ D) (X D) (Y D)
        a ≤ (rootWassersteinCost ξ ((μ D).map M)).toReal / D := by
  intro a ha
  have hpos : ∀ᶠ D : ℝ in 𝓝[>] 0, 0 < D := self_mem_nhdsWithin
  by_cases ha0 : 0 ≤ a
  · obtain ⟨φ, hφ, hc, htest⟩ := compact_test_score_pairing_gt hd ξ s hs hApprox ha0 ha
    let M (D : ℝ) := reconstructionPosteriorMean (μ D) (X D) (Y D)
    let ν (D : ℝ) := (μ D).map (M D)
    have hM (D : ℝ) : Measurable (M D) := by
      obtain ⟨m, hm, he⟩ := reconstructionPosteriorMean_factors (μ D) (X D) (Y D)
      change Measurable (reconstructionPosteriorMean (μ D) (X D) (Y D))
      rw [he]
      exact hm.comp (hY D)
    haveI (D : ℝ) : IsProbabilityMeasure (ν D) :=
      (Measure.isProbabilityMeasure_map_iff (hM D).aemeasurable).mpr (hprob D)
    have hfin : ∀ᶠ D in 𝓝[>] (0 : ℝ), squaredWassersteinCost ξ (ν D) ≠ ⊤ := by
      refine Eventually.of_forall fun D => ?_
      letI := hprob D
      have hI : Integrable (fun z => squaredError (X D z) (M D z)) (μ D) := by
        unfold squaredError
        exact integrable_finsetSum _ fun i _ => (((hx D i).sub ((hx D i).condExp (by norm_num)))).integrable_sq
      have hh := squared_transport_cost_finite_of_coupling (μ D) (X D) (M D) (hX D) (hM D) hI
      rw [hsource D] at hh
      exact hh
    have hlim := posterior_compact_test_limit hd ξ s hweak hac hp μ X Y hX hY hx hsource
      hbudget hgap φ hφ hc
    have ht : Tendsto (fun D => ((∫ y, φ y ∂(ν D)) - ∫ x, φ x ∂ξ) / D)
        (𝓝[>] (0 : ℝ))
        (𝓝 ((∑ i : Fin d, ∫ x, s x i * posteriorTestGradient φ x i ∂ξ) / (2 * (d : ℝ)))) := by
      refine hlim.congr' (Eventually.of_forall fun D => ?_)
      have hφm := hφ.continuous.measurable
      have hI : (∫ x, φ x ∂ξ) = ∫ z, φ (X D z) ∂(μ D) := by
        rw [← hsource D, integral_map (hX D).aemeasurable hφm.aestronglyMeasurable]
      simp only [ν, hI, integral_map (hM D).aemeasurable hφm.aestronglyMeasurable]
      rfl
    exact eventually_rootWassersteinCost_div_ge_of_test ξ ν hfin φ hφ hc ha0 htest ht
  · filter_upwards [hpos] with D hD
    exact (le_of_lt (lt_of_not_ge ha0)).trans (div_nonneg ENNReal.toReal_nonneg hD.le)

end
end InfoTheory.PaperProofs.RdpFisherWassersteinLaw
