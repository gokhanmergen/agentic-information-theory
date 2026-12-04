import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.ForwardGaussianBudgetLimit

/-!
# Pointwise convergence at the actual constrained infimum

The forward Gaussian witness supplies eventual feasibility and an upper
coefficient. The previously proved near-infimal converse supplies the
lower coefficient using the same squared Wasserstein budget.
-/

open MeasureTheory Filter
open scoped ENNReal Topology

namespace InfoTheory.PaperProofs.RdpFisherWassersteinLaw

noncomputable section

variable {d : ℕ}

private abbrev Coordinates (d : ℕ) := Fin d → ℝ

/-- The difference between the constrained and unconstrained information rates. -/
def perceptualOverhead (ξ : Measure (Coordinates d)) (D P : ℝ) : ℝ :=
  perceptualRateGap ξ D P - unconstrainedRateGap ξ D

private theorem feasible_perception_mono (ξ : Measure (Coordinates d)) (D : ℝ) {a b : ℝ}
    (hab : a ≤ b) : feasiblePerceptualJointLaws ξ D a ⊆ feasiblePerceptualJointLaws ξ D b := by
  rintro π ⟨hpr, hf, hi, hD, hfin, hper⟩
  exact ⟨hpr, hf, hi, hD, hfin, hper.trans (ENNReal.ofReal_le_ofReal hab)⟩

theorem perceptualOverhead_shape (hd : 0 < d) (ξ : Measure (Coordinates d))
    [IsProbabilityMeasure ξ] (A : ForwardSobolevSource ξ) {D : ℝ} (hD : 0 < D)
    (hne : (feasiblePerceptualJointLaws ξ D 0).Nonempty) :
    (∀ P ≥ 0, 0 ≤ perceptualOverhead ξ D P) ∧ AntitoneOn (perceptualOverhead ξ D) (Set.Ici 0) := by
  let g (π : Measure (Coordinates d × Coordinates d)) := reconstructionInformationGap π Prod.fst Prod.snd D
  let E (P : ℝ) := g '' feasiblePerceptualJointLaws ξ D P
  have hnb (P : ℝ) (hP : 0 ≤ P) : (E P).Nonempty :=
    (hne.mono (feasible_perception_mono ξ D hP)).image g
  have hb (P : ℝ) : BddBelow (E P) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨π, hπ, rfl⟩
    exact feasible_gap_nonneg hd ξ A.second_moment A.ac A.finite_entropy hD hπ
  constructor
  · intro P hP
    apply sub_nonneg.mpr
    change sInf (E D) ≤ sInf (E P)
    refine csInf_le_csInf (hb D) (hnb P hP) (Set.image_mono ?_)
    intro π hπ
    rw [feasiblePerceptualJointLaws_at_distortion_budget]
    exact ⟨hπ.1, hπ.2.1, hπ.2.2.1, hπ.2.2.2.1, hπ.2.2.2.2.1⟩
  · intro a ha b _ hab
    apply sub_le_sub_right
    change sInf (E b) ≤ sInf (E a)
    exact csInf_le_csInf (hb b) (hnb a ha) (Set.image_mono (feasible_perception_mono ξ D hab))

/-- The exact pointwise law after the Gaussian return map's bias has
been evaluated. The transport estimate is used only to calibrate the
upper construction. -/
theorem forwardGaussian_overhead_pointwise_from_bias
    (hD : RioulPositiveTimeDeBruijn d) (hE : RioulGaussianEntropyEndpoint d) (hd : 0 < d)
    [Nonempty (Fin d)] (hF : FriedrichsApproximationL2 (Fin d))
    (ξ : Measure (Coordinates d)) [IsProbabilityMeasure ξ] (A : ForwardSobolevSource ξ)
    (hloc : ∀ K : Set (Coordinates d), IsCompact K → ∃ B : ℝ, 0 ≤ B ∧
      ∀ᵐ x ∂volume, x ∈ K → A.u x ^ 2 ≤ B)
    (T : ℝ → Coordinates d → Coordinates d) (hT : ∀ t > 0, Measurable (T t))
    (hmap : ∀ t > 0, (forwardGaussianLaw ξ t).map (T t) = ξ)
    (hQ : Tendsto (fun t => forwardGaussianTransportBias ξ t (T t) / t^2) (𝓝[>] (0 : ℝ))
      (𝓝 (posteriorFisherEnergy ξ A.score / 4)))
    {α : ℝ} (hα : 0 ≤ α) :
    let J := posteriorFisherEnergy ξ A.score
    let P (D : ℝ) := α^2 * (D^2 * J / (4*(d : ℝ)^2))
    Tendsto (fun D => perceptualOverhead ξ D (P D) / D) (𝓝[>] (0 : ℝ))
      (𝓝 (J / (8*(d : ℝ)) * max (1-α) 0 ^2)) := by
  let J := posteriorFisherEnergy ξ A.score
  let P (D : ℝ) := α^2 * (D^2 * J / (4*(d : ℝ)^2))
  let C := J / (8*(d : ℝ))
  let K := C * max (1-α) 0 ^2
  let f (D : ℝ) := perceptualRateGap ξ D (P D)
  have hpos : ∀ᶠ D : ℝ in 𝓝[>] 0, 0 < D := self_mem_nhdsWithin
  have hα₀ : ((0 : ℝ) = 0 ∧ α = 0) ∨ 0 < α := by
    rcases hα.eq_or_lt with h | h
    · exact Or.inl ⟨rfl, h.symm⟩
    · exact Or.inr h
  have hbase := forwardGaussianRDP_fixed_interpolation hD hE hd hF ξ A T hT hmap hQ
    (a := 0) le_rfl hα₀ (ε := 1) zero_lt_one
  have hfeas : ∀ᶠ D in 𝓝[>] (0 : ℝ), (feasiblePerceptualJointLaws ξ D (P D)).Nonempty :=
    hbase.mono fun D h => h.1
  have hvanish : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hId : Tendsto (fun D : ℝ => D) (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
    have hlim := hId.const_mul (C+1)
    simp only [mul_zero] at hlim
    refine squeeze_zero' (hbase.mono fun D h => h.2.1) ?_ hlim
    filter_upwards [hpos, hbase] with D hDp h
    apply le_of_lt
    apply (div_lt_iff₀ hDp).mp
    simpa [C] using h.2.2
  have hlo := perceptual_rate_gap_pointwise_converse hd hF A.u A.g A.root_memLp
    A.gradient_memLp A.weak_gradient hloc ξ A.density_eq A.second_moment A.finite_entropy hα hfeas hvanish
  have hU (b : ℝ) (hb : K < b) : ∀ᶠ D in 𝓝[>] (0 : ℝ), f D / D < b := by
    let ε := (b-K)/2
    have hε : 0 < ε := by dsimp [ε]; linarith
    let a (z : ℝ) := max 0 (min 1 α - z)
    have hEq : 1 - min 1 α = max (1-α) 0 := by
      rcases le_total 1 α with h | h
      · rw [min_eq_left h, sub_self, max_eq_right (sub_nonpos.mpr h)]
      · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]
    have hEq0 : a 0 = min 1 α := by simp [a, max_eq_right (le_min zero_le_one hα)]
    have hlim : Tendsto (fun z : ℝ => C * (1-a z)^2 + ε) (𝓝[>] 0) (𝓝 (K+ε)) := by
      have hh : Continuous (fun z : ℝ => C * (1-a z)^2 + ε) := by dsimp [a]; fun_prop
      have ht : Tendsto (fun z : ℝ => C * (1-a z)^2 + ε) (𝓝 0) (𝓝 (C * (1-a 0)^2 + ε)) :=
        hh.continuousAt
      rw [hEq0, hEq] at ht
      exact ht.mono_left nhdsWithin_le_nhds
    have hl : K + ε < b := by dsimp [ε]; linarith
    obtain ⟨δ, hδ, hb'⟩ := ((hpos.and ((tendsto_order.1 hlim).2 b hl)).exists)
    have ha₀ : 0 ≤ a δ := le_max_left _ _
    have ha' : (a δ = 0 ∧ α = 0) ∨ a δ < α := by
      by_cases h : α = 0
      · left
        refine ⟨?_,h⟩
        dsimp [a]
        rw [h, min_eq_right zero_le_one, zero_sub, max_eq_left (neg_nonpos.mpr hδ.le)]
      · right
        exact max_lt (lt_of_le_of_ne hα (Ne.symm h))
          ((sub_lt_self _ hδ).trans_le (min_le_right _ _))
    have hU' := forwardGaussianRDP_fixed_interpolation hD hE hd hF ξ A T hT hmap hQ
      ha₀ ha' hε
    exact hU'.mono fun D hh => hh.2.2.trans (show C * (1-a δ)^2 + ε < b from hb')
  have hlim : Tendsto (fun D => f D / D) (𝓝[>] (0 : ℝ)) (𝓝 K) := by
    refine tendsto_order.2 ⟨?_, hU⟩
    intro b hb
    have he : 0 < (K-b)/2 := by linarith
    exact (hlo ((K-b)/2) he).mono fun D h => by
      change K - (K-b)/2 ≤ f D / D at h
      linarith
  have hslb := (forwardGaussian_slb_paper hd hF hD hE ξ A).2.1
  have hh := hlim.sub hslb
  simp only [sub_zero] at hh
  refine hh.congr fun D => ?_
  change f D / D - unconstrainedRateGap ξ D / D = (f D - unconstrainedRateGap ξ D) / D
  rw [sub_div]

end
end InfoTheory.PaperProofs.RdpFisherWassersteinLaw
