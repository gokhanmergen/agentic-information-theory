import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.SobolevPosteriorDrift

/-!
# From feasible families to the rate infimum

Approximate minimizers selected with error at most `D²` preserve the
Fisher lower coefficient. Feasibility and vanishing excess above the
Shannon lower bound are required only at the budgets under consideration.
-/

open MeasureTheory InformationTheory Filter
open scoped ENNReal ContDiff Topology

namespace InfoTheory.PaperProofs.RdpFisherWassersteinLaw

noncomputable section

variable {d : ℕ}

private abbrev Space (d : ℕ) := Fin d → ℝ

/-- Joint laws of the source and reconstruction obeying both budgets, with
finite mutual information. An infinite-information law cannot reduce an
infimum when at least one finite-information law is feasible. -/
def feasiblePerceptualJointLaws (ξ : Measure (Space d)) (D P : ℝ) :
    Set (Measure (Space d × Space d)) :=
  {π | IsProbabilityMeasure π ∧ π.map Prod.fst = ξ ∧
    Integrable (fun z => squaredError z.1 z.2) π ∧
    (∫ z, squaredError z.1 z.2 ∂π) ≤ D ∧
    klDiv (π.map (fun z => (z.2, z.1))) ((π.map Prod.snd).prod ξ) ≠ ⊤ ∧
    squaredWassersteinCost ξ (π.map Prod.snd) ≤ ENNReal.ofReal P}

/-- The infimum of excess mutual information over the Shannon lower bound
at a distortion and squared perception budget. -/
def perceptualRateGap (ξ : Measure (Space d)) (D P : ℝ) : ℝ :=
  sInf ((fun π => reconstructionInformationGap π Prod.fst Prod.snd D) ''
    feasiblePerceptualJointLaws ξ D P)

private theorem reconstruct_memLp_fst (ξ : Measure (Space d)) (π : Measure (Space d × Space d))
    (hm : π.map Prod.fst = ξ) (hξ₂ : ∀ i, MemLp (fun x : Space d => x i) 2 ξ)
    (i : Fin d) : MemLp (fun z : Space d × Space d => z.1 i) 2 π := by
  have hm₂ : MemLp (fun x : Space d => x i) 2 (π.map Prod.fst) := hm.symm ▸ hξ₂ i
  exact hm₂.comp_of_map measurable_fst.aemeasurable

private theorem feasible_gap_nonneg (hd : 0 < d) (ξ : Measure (Space d))
    (hξ₂ : ∀ i, MemLp (fun x : Space d => x i) 2 ξ)
    (hac : ξ ≪ volume) (hp : Integrable (llr ξ volume) ξ)
    {D P : ℝ} (hD : 0 < D) {π : Measure (Space d × Space d)}
    (hπ : π ∈ feasiblePerceptualJointLaws ξ D P) :
    0 ≤ reconstructionInformationGap π Prod.fst Prod.snd D := by
  obtain ⟨hprob, hm, hi, hbudget, hfin, _⟩ := hπ
  letI := hprob
  have hfin' : klDiv (π.map (fun z => (z.2, z.1)))
      ((π.map Prod.snd).prod (π.map Prod.fst)) ≠ ⊤ := by rw [hm]; exact hfin
  obtain ⟨_, _, h⟩ := information_transport_identity hd π Prod.fst Prod.snd
    measurable_fst measurable_snd (reconstruct_memLp_fst ξ π hm hξ₂)
    (hm.symm ▸ hac) (hm.symm ▸ hp) hD hi hbudget hfin'
  dsimp only at h
  exact (add_nonneg (mul_nonneg (by positivity) ENNReal.toReal_nonneg)
    ENNReal.toReal_nonneg).trans h

/-- The pointwise lower coefficient for the actual constrained rate infimum.
The feasibility and vanishing gap premises follow once a finite-information
upper construction achieves a vanishing (unnormalized) excess rate. -/
theorem perceptual_rate_gap_pointwise_converse
    [Nonempty (Fin d)] (hd : 0 < d) (hF : FriedrichsApproximationL2 (Fin d))
    (u : Space d → ℝ) (g : Space d → Space d) (hu : MemLp u 2 volume)
    (hg : ∀ i, MemLp (fun x => g x i) 2 volume) (hgrad : HasWeakGradient u g)
    (hloc : ∀ K : Set (Space d), IsCompact K → ∃ B : ℝ, 0 ≤ B ∧
      ∀ᵐ x ∂volume, x ∈ K → u x ^ 2 ≤ B)
    (ξ : Measure (Space d)) [IsProbabilityMeasure ξ]
    (hξ : ξ = volume.withDensity (fun x => ENNReal.ofReal (u x ^ 2)))
    (hξ₂ : ∀ i, MemLp (fun x : Space d => x i) 2 ξ)
    (hp : Integrable (llr ξ volume) ξ) {α : ℝ} (hα : 0 ≤ α) :
    let J := posteriorFisherEnergy ξ (fun x i => 2 * g x i / u x)
    let P (D : ℝ) := α ^ 2 * (D ^ 2 * J / (4 * (d : ℝ) ^ 2))
    (∀ᶠ D in 𝓝[>] (0 : ℝ), (feasiblePerceptualJointLaws ξ D (P D)).Nonempty) →
    Tendsto (fun D => perceptualRateGap ξ D (P D)) (𝓝[>] (0 : ℝ)) (𝓝 0) →
    ∀ ε > 0, ∀ᶠ D in 𝓝[>] (0 : ℝ),
      J / (8 * (d : ℝ)) * max (1 - α) 0 ^ 2 - ε ≤ perceptualRateGap ξ D (P D) / D := by
  classical
  let J := posteriorFisherEnergy ξ (fun x i => 2 * g x i / u x)
  let P (D : ℝ) := α ^ 2 * (D ^ 2 * J / (4 * (d : ℝ) ^ 2))
  let A (D : ℝ) := feasiblePerceptualJointLaws ξ D (P D)
  let I (D : ℝ) := perceptualRateGap ξ D (P D)
  change (∀ᶠ D in 𝓝[>] (0 : ℝ), (A D).Nonempty) →
    Tendsto I (𝓝[>] (0 : ℝ)) (𝓝 0) → _
  intro hA hI
  have hac : ξ ≪ volume := by rw [hξ]; exact withDensity_absolutelyContinuous _ _
  have hlow (D : ℝ) (hD : 0 < D) {π : Measure (Space d × Space d)} (hπ : π ∈ A D) :
      0 ≤ reconstructionInformationGap π Prod.fst Prod.snd D :=
    feasible_gap_nonneg hd ξ hξ₂ hac hp hD hπ
  have hnear (D : ℝ) (hD : 0 < D ∧ (A D).Nonempty) :
      ∃ π ∈ A D, reconstructionInformationGap π Prod.fst Prod.snd D < I D + D ^ 2 := by
    have hlt : I D < I D + D ^ 2 := lt_add_of_pos_right _ (sq_pos_of_pos hD.1)
    obtain ⟨_, ⟨π, hπ, rfl⟩, hπI⟩ :=
      exists_lt_of_csInf_lt (hD.2.image (fun π => reconstructionInformationGap π Prod.fst Prod.snd D)) hlt
    exact ⟨π, hπ, hπI⟩
  let μ (D : ℝ) : Measure (Space d × Space d) :=
    if h : 0 < D ∧ (A D).Nonempty then (hnear D h).choose else ξ.prod ξ
  have hμA (D : ℝ) (hD : 0 < D ∧ (A D).Nonempty) :
      μ D ∈ A D ∧ reconstructionInformationGap (μ D) Prod.fst Prod.snd D < I D + D ^ 2 := by
    rw [show μ D = (hnear D hD).choose from dite_eq_left hD]
    exact (hnear D hD).choose_spec
  have hprob (D : ℝ) : IsProbabilityMeasure (μ D) := by
    by_cases h : 0 < D ∧ (A D).Nonempty
    · exact (hμA D h).1.1
    · rw [show μ D = ξ.prod ξ from dite_eq_right h]
      infer_instance
  have hsource (D : ℝ) : (μ D).map Prod.fst = ξ := by
    by_cases h : 0 < D ∧ (A D).Nonempty
    · exact (hμA D h).1.2.1
    · rw [show μ D = ξ.prod ξ from dite_eq_right h, Measure.map_fst_prod, measure_univ, one_smul]
  have hD : ∀ᶠ D : ℝ in 𝓝[>] 0, 0 < D := self_mem_nhdsWithin
  have hm : ∀ᶠ D in 𝓝[>] (0 : ℝ),
      μ D ∈ A D ∧ reconstructionInformationGap (μ D) Prod.fst Prod.snd D < I D + D ^ 2 :=
    (hD.and hA).mono fun D h => hμA D h
  have hgap : Tendsto (fun D => reconstructionInformationGap (μ D) Prod.fst Prod.snd D)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hId : Tendsto (fun D : ℝ => D) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have ht : Tendsto (fun D => I D + D ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] using hI.add (hId.pow 2)
    exact squeeze_zero' ((hD.and hm).mono fun D h => hlow D h.1 h.2.1)
      (hm.mono fun _ h => h.2.le) ht
  letI := hprob
  have hpoint := feasible_family_pointwise_converse hd hF u g hu hg hgrad hloc ξ hξ hp μ
    (fun _ => Prod.fst) (fun _ => Prod.snd) (fun _ => measurable_fst) (fun _ => measurable_snd)
    (fun D => reconstruct_memLp_fst ξ (μ D) (hsource D) hξ₂) hsource
    (hm.mono fun _ h => ⟨h.1.2.2.1, h.1.2.2.2.1, h.1.2.2.2.2.1⟩)
    hgap hα (hm.mono fun _ h => h.1.2.2.2.2.2)
  intro ε hε
  have hsmall : ∀ᶠ D in 𝓝[>] (0 : ℝ), D < ε / 2 :=
    (tendsto_order.1 (show Tendsto (fun D : ℝ => D) (𝓝[>] 0) (𝓝 0) from
      nhdsWithin_le_nhds)).2 _ (by positivity)
  filter_upwards [hpoint (ε / 2) (by positivity), hD, hm, hsmall] with D hc hD hm hsmall
  have hu' := (div_lt_div_iff_of_pos_right hD).2 hm.2
  rw [add_div, pow_two, mul_div_cancel_right₀ D hD.ne'] at hu'
  change J / (8 * (d : ℝ)) * max (1 - α) 0 ^ 2 - ε ≤ I D / D
  linarith only [hc, hu', hsmall]

end
end InfoTheory.PaperProofs.RdpFisherWassersteinLaw
