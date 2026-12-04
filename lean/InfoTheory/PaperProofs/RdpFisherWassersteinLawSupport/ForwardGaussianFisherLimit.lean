import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.ForwardGaussianSourceScore
import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.ForwardGaussianSemigroup
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Fisher control at the initial time

The smoothed score is the conditional projection of the source score.
Bounded continuous tests and the common Gaussian realization show that
the projection loses asymptotically zero energy.
-/

open MeasureTheory InformationTheory Filter
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace InfoTheory.PaperProofs.RdpFisherWassersteinLaw

noncomputable section

variable {d : ℕ}

private abbrev Coordinates (d : ℕ) := Fin d → ℝ

/-- The source Fisher energy is the sum of the noisy Fisher energy and the
mean squared conditional score loss. -/
theorem forwardGaussianFisher_energy (ξ : Measure (Coordinates d)) [IsProbabilityMeasure ξ]
    (s : Coordinates d → Coordinates d) (hweak : HasWeakScore ξ s)
    (hs : ∀ i, MemLp (fun x => s x i) 2 ξ) {t : ℝ} (ht : 0 < t)
    (hm : Measurable s) :
    (∫ x, squaredError (s x) 0 ∂ξ) = forwardGaussianFisher ξ t +
      ∫ p, squaredError (s p.1) (forwardGaussianScore ξ t p.2) ∂forwardGaussianJoint ξ t := by
  let μ := forwardGaussianJoint ξ t
  have hP := forwardGaussianScore_projection ξ s hweak hs ht
    (f := fun _ => 0) measurable_const (fun _ => memLp_const 0)
  dsimp only at hP
  have hleft : (∫ p : Coordinates d × Coordinates d, squaredError (s p.1) 0 ∂μ) =
      ∫ x, squaredError (s x) 0 ∂ξ := by
    rw [← forwardGaussianJoint_fst ξ t]
    rw [integral_map measurable_fst.aemeasurable]
    apply Measurable.aestronglyMeasurable
    unfold squaredError
    exact Finset.measurable_sum _ fun i _ => (((measurable_pi_apply i).comp hm).sub_const _).pow_const 2
  have hright :
      (∫ p : Coordinates d × Coordinates d, squaredError (forwardGaussianScore ξ t p.2) 0 ∂μ) =
        forwardGaussianFisher ξ t := by
    unfold forwardGaussianFisher forwardGaussianLaw
    rw [integral_map measurable_snd.aemeasurable]
    apply Measurable.aestronglyMeasurable
    unfold squaredError
    apply Finset.measurable_sum
    intro i _
    have h := (forwardGaussianScore_eq_bayes_weakScore ξ s hweak hs ht)
    simp_rw [h]
    exact ((forwardGaussianBayes_measurable ξ t ((measurable_pi_apply i).comp hm)).sub_const _).pow_const 2
  rw [← hleft, ← hright, add_comm]
  exact hP

/-- The smoothed Fisher information cannot exceed the source Fisher information. -/
theorem forwardGaussianFisher_le (ξ : Measure (Coordinates d)) [IsProbabilityMeasure ξ]
    (s : Coordinates d → Coordinates d) (hweak : HasWeakScore ξ s)
    (hs : ∀ i, MemLp (fun x => s x i) 2 ξ) {t : ℝ} (ht : 0 < t)
    (hm : Measurable s) :
    forwardGaussianFisher ξ t ≤ ∫ x, squaredError (s x) 0 ∂ξ := by
  rw [forwardGaussianFisher_energy ξ s hweak hs ht hm]
  exact le_add_of_nonneg_right (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

private theorem bounded_test_increment_tendsto (ξ : Measure (Coordinates d)) [IsProbabilityMeasure ξ]
    (f : Coordinates d →ᵇ ℝ) :
    Tendsto (fun t : ℝ =>
      ∫ p : Coordinates d × Coordinates d, (f p.1 - f p.2)^2 ∂forwardGaussianJoint ξ t)
      (𝓝[>] 0) (𝓝 0) := by
  let γ := standardGaussianCoordinates d
  haveI : IsProbabilityMeasure γ := by
    rw [show γ = standardGaussianCoordinates d from rfl, standardGaussianCoordinates_eq_pi]
    infer_instance
  let ν := ξ.prod γ
  let G (t : ℝ) (p : Coordinates d × Coordinates d) := (f p.1 - f (p.1 + Real.sqrt t • p.2)) ^ 2
  have hm : ∀ᶠ t : ℝ in 𝓝[>] 0, AEStronglyMeasurable (G t) ν := by
    apply Eventually.of_forall
    intro t
    have hz : Continuous (fun p : Coordinates d × Coordinates d => p.1 + Real.sqrt t • p.2) := by
      fun_prop
    exact (((f.continuous.comp continuous_fst).sub (f.continuous.comp hz)).pow 2).aestronglyMeasurable
  have hB (t : ℝ) (p : Coordinates d × Coordinates d) : ‖G t p‖ ≤ (2 * ‖f‖)^2 := by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hb := norm_sub_le (f p.1) (f (p.1 + Real.sqrt t • p.2))
    have htwo := add_le_add (f.norm_coe_le_norm p.1) (f.norm_coe_le_norm (p.1 + Real.sqrt t • p.2))
    have he : ‖f‖ + ‖f‖ = 2 * ‖f‖ := by ring
    have h := pow_le_pow_left₀ (norm_nonneg _) (hb.trans (htwo.trans_eq he)) 2
    simpa only [G, Real.norm_eq_abs, sq_abs] using h
  have hlim : ∀ᵐ p ∂ν, Tendsto (fun t : ℝ => G t p) (𝓝[>] 0) (𝓝 0) := by
    refine ae_of_all _ fun p => ?_
    have hp : Continuous (fun t : ℝ => G t p) := by
      dsimp [G]
      fun_prop
    simpa [G] using hp.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  have hi := tendsto_integral_filter_of_dominated_convergence
    (μ := ν) (F := G) (f := fun _ => 0) (bound := fun _ => (2 * ‖f‖)^2) hm
    (Eventually.of_forall fun t => ae_of_all _ (hB t)) (integrable_const _) hlim
  simp only [integral_zero] at hi
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  refine hi.congr' (hp.mono fun t ht => ?_)
  change (∫ p, G t p ∂ν) = ∫ p : Coordinates d × Coordinates d, (f p.1 - f p.2)^2 ∂forwardGaussianJoint ξ t
  have hm' : AEStronglyMeasurable (fun p : Coordinates d × Coordinates d => (f p.1 - f p.2)^2)
      (forwardGaussianJoint ξ t) :=
    (((f.continuous.comp continuous_fst).sub (f.continuous.comp continuous_snd)).pow 2).aestronglyMeasurable
  rw [forwardGaussianJoint_eq_map_standard ξ ht] at hm' ⊢
  rw [integral_map (by fun_prop) hm']

/-- The source Fisher energy is recovered as the positive Gaussian variance
tends to zero. This argument uses square-integrability of the weak score
and does not require local boundedness of the source density. -/
theorem forwardGaussianFisher_tendsto (ξ : Measure (Coordinates d)) [IsProbabilityMeasure ξ]
    (s : Coordinates d → Coordinates d) (hweak : HasWeakScore ξ s)
    (hs : ∀ i, MemLp (fun x => s x i) 2 ξ) (hm : Measurable s) :
    Tendsto (forwardGaussianFisher ξ) (𝓝[>] (0 : ℝ)) (𝓝 (∫ x, squaredError (s x) 0 ∂ξ)) := by
  let J := ∫ x, squaredError (s x) 0 ∂ξ
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  apply tendsto_order.2
  constructor
  · intro b hb
    let η := (J - b) / (8 * ((d : ℝ) + 1))
    have hη : 0 < η := div_pos (sub_pos.mpr hb) (by positivity)
    have hApprox (i : Fin d) :
        ∃ f : Coordinates d →ᵇ ℝ, (∫ x, (s x i - f x)^2 ∂ξ) ≤ η := by
      have hs' : MemLp (fun x => s x i) (ENNReal.ofReal 2) ξ := by simpa using hs i
      obtain ⟨f, hf, _⟩ := hs'.exists_boundedContinuous_integral_rpow_sub_le (by norm_num) hη
      exact ⟨f, by simpa only [Real.rpow_two, Real.norm_eq_abs, sq_abs] using hf⟩
    choose f hf using hApprox
    let F (x : Coordinates d) (i : Fin d) := f i x
    have hFm : Measurable F := measurable_pi_iff.mpr fun i => (f i).continuous.measurable
    have hFμ (μ : Measure (Coordinates d)) [IsFiniteMeasure μ] (i : Fin d) :
        MemLp (fun x => F x i) 2 μ :=
      MemLp.of_bound (f i).continuous.aestronglyMeasurable ‖f i‖
        (ae_of_all _ (f i).norm_coe_le_norm)
    have hconv : Tendsto (fun t : ℝ => ∑ i : Fin d,
        ∫ p : Coordinates d × Coordinates d, (f i p.1 - f i p.2)^2 ∂forwardGaussianJoint ξ t)
        (𝓝[>] 0) (𝓝 0) := by
      simpa only [Finset.sum_const_zero] using (tendsto_finsetSum (Finset.univ : Finset (Fin d))
        (fun i _ => bounded_test_increment_tendsto ξ (f i)))
    have hsmall := (tendsto_order.1 hconv).2 ((J-b)/4) (by positivity)
    filter_upwards [hp, hsmall] with t ht hsmall
    let μ := forwardGaussianJoint ξ t
    have hμ : MeasurePreserving Prod.fst μ ξ := ⟨measurable_fst, forwardGaussianJoint_fst ξ t⟩
    have hν : MeasurePreserving Prod.snd μ (forwardGaussianLaw ξ t) := ⟨measurable_snd, rfl⟩
    have hsμ (i : Fin d) : MemLp (fun p : Coordinates d × Coordinates d => s p.1 i) 2 μ :=
      (hs i).comp_measurePreserving hμ
    have hf₁ (i : Fin d) : MemLp (fun p : Coordinates d × Coordinates d => f i p.1) 2 μ :=
      (hFμ ξ i).comp_measurePreserving hμ
    have hf₂ (i : Fin d) : MemLp (fun p : Coordinates d × Coordinates d => f i p.2) 2 μ :=
      (hFμ (forwardGaussianLaw ξ t) i).comp_measurePreserving hν
    have hcost (i : Fin d) :
        (∫ p : Coordinates d × Coordinates d, (s p.1 i - f i p.2)^2 ∂μ) ≤
          2 * η + 2 * ∫ p : Coordinates d × Coordinates d, (f i p.1 - f i p.2)^2 ∂μ := by
      have h₁ : Integrable (fun p : Coordinates d × Coordinates d => (s p.1 i - f i p.1)^2) μ :=
        ((hsμ i).sub (hf₁ i)).integrable_sq
      have h₂ : Integrable (fun p : Coordinates d × Coordinates d => (f i p.1 - f i p.2)^2) μ :=
        ((hf₁ i).sub (hf₂ i)).integrable_sq
      have hi : Integrable (fun p : Coordinates d × Coordinates d => (s p.1 i - f i p.2)^2) μ :=
        ((hsμ i).sub (hf₂ i)).integrable_sq
      have hb' (p : Coordinates d × Coordinates d) :
        (s p.1 i - f i p.2)^2 ≤ 2 * (s p.1 i - f i p.1)^2 + 2 * (f i p.1 - f i p.2)^2 := by
        nlinarith [sq_nonneg ((s p.1 i - f i p.1) - (f i p.1 - f i p.2))]
      have hj := integral_mono hi ((h₁.const_mul 2).add (h₂.const_mul 2)) hb'
      change _ ≤ ∫ p, 2 * (s p.1 i - f i p.1)^2 + 2 * (f i p.1 - f i p.2)^2 ∂μ at hj
      rw [integral_add (h₁.const_mul 2) (h₂.const_mul 2),
        integral_const_mul 2 (fun p : Coordinates d × Coordinates d => (s p.1 i - f i p.1)^2),
        integral_const_mul 2 (fun p : Coordinates d × Coordinates d => (f i p.1 - f i p.2)^2)] at hj
      have hx : (∫ p : Coordinates d × Coordinates d, (s p.1 i - f i p.1)^2 ∂μ) =
          ∫ x, (s x i - f i x)^2 ∂ξ := by
        rw [← hμ.map_eq, integral_map measurable_fst.aemeasurable]
        exact ((((measurable_pi_apply i).comp hm).sub (f i).continuous.measurable).pow_const 2).aestronglyMeasurable
      rw [hx] at hj
      linarith only [hj, hf i]
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hcost i
    simp only [Finset.sum_add_distrib, Finset.sum_const, Fintype.card_fin, Finset.card_univ,
      nsmul_eq_mul, ← Finset.mul_sum] at hsum
    have htst : (∫ p, squaredError (s p.1) (F p.2) ∂μ) < J-b := by
      unfold squaredError
      have hi (i : Fin d) : Integrable (fun p => (s p.1 i - F p.2 i)^2) μ :=
        ((hsμ i).sub (hf₂ i)).integrable_sq
      rw [integral_finsetSum _ fun i _ => hi i]
      have ha : (d : ℝ) * (2 * η) ≤ (J-b)/4 := by
        dsimp [η]
        have hd : 0 < (d : ℝ) + 1 := by positivity
        field_simp
        nlinarith
      change (∑ i : Fin d, ∫ p, (f i p.1 - f i p.2)^2 ∂μ) < (J-b)/4 at hsmall
      linarith only [hsum, hsmall, ha, hb]
    have hfit := forwardGaussianScore_projection ξ s hweak hs ht (f := F) hFm (hFμ _)
    have hE := forwardGaussianFisher_energy ξ s hweak hs ht hm
    have hzero : 0 ≤ ∫ p,
        squaredError (forwardGaussianScore ξ t p.2) (F p.2) ∂μ :=
      integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    change J = _ at hE
    dsimp only at hfit
    linarith only [hfit, hE, htst, hzero]
  · intro b hb
    exact hp.mono fun t ht => (forwardGaussianFisher_le ξ s hweak hs ht hm).trans_lt hb


/-- Coordinatewise almost-everywhere representatives combine into one
measurable score with the same distributional identities and energy. -/
theorem exists_measurable_weakScore_rep (ξ : Measure (Coordinates d))
    (s : Coordinates d → Coordinates d) (hweak : HasWeakScore ξ s)
    (hs : ∀ i, MemLp (fun x => s x i) 2 ξ) :
    ∃ r : Coordinates d → Coordinates d, Measurable r ∧ r =ᵐ[ξ] s ∧
      HasWeakScore ξ r ∧ (∀ i, MemLp (fun x => r x i) 2 ξ) := by
  let r (x : Coordinates d) (i : Fin d) := (hs i).aemeasurable.mk (fun x => s x i) x
  have he (i : Fin d) : (fun x => s x i) =ᵐ[ξ] fun x => r x i := (hs i).aemeasurable.ae_eq_mk
  have hae : r =ᵐ[ξ] s := by
    filter_upwards [ae_all_iff.mpr he] with x hx using (funext hx).symm
  refine ⟨r, measurable_pi_iff.mpr (fun i => (hs i).aemeasurable.measurable_mk), hae, ?_,
    fun i => (hs i).ae_eq (he i)⟩
  intro i φ hφ hφc
  rw [integral_congr_ae ((he i).mono fun x hx => congrArg (fun a => a * φ x) hx.symm)]
  exact hweak i φ hφ hφc

/-- Any probability source of positive dimension with a square-integrable
score and finite second moment has positive Fisher energy. -/
theorem weakScore_energy_pos (ξ : Measure (Coordinates d)) [IsProbabilityMeasure ξ]
    (hξ : ∀ i, MemLp (fun x : Coordinates d => x i) 2 ξ) (hd : 0 < d)
    (s : Coordinates d → Coordinates d) (hweak : HasWeakScore ξ s)
    (hs : ∀ i, MemLp (fun x => s x i) 2 ξ) :
    0 < ∫ x, squaredError (s x) 0 ∂ξ := by
  let i : Fin d := ⟨0, hd⟩
  have he : (∫ x, s x i * x i ∂ξ) = -1 := by
    simpa [Matrix.one_apply] using weak_score_mixed_moment ξ s hweak 0
      (fun j => by simpa only [Pi.zero_apply, sub_zero] using hξ j) hs i i
  have hn : 0 ≤ ∫ x, (s x i)^2 ∂ξ := integral_nonneg fun _ => sq_nonneg _
  have hi : 0 < ∫ x, (s x i)^2 ∂ξ := by
    by_contra! h
    have h₀ := le_antisymm h hn
    have hz : (fun x => (s x i)^2) =ᵐ[ξ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) (hs i).integrable_sq).mp h₀
    have hz' : (fun x => s x i * x i) =ᵐ[ξ] 0 := by
      filter_upwards [hz] with x hx
      change (s x i)^2 = 0 at hx
      change s x i * x i = 0
      rw [sq_eq_zero_iff.mp hx, zero_mul]
    rw [integral_congr_ae hz'] at he
    change (∫ _x : Coordinates d, (0:ℝ) ∂ξ) = -1 at he
    norm_num at he
  unfold squaredError
  simp only [Pi.zero_apply, sub_zero]
  rw [integral_finsetSum _ fun j _ => (hs j).integrable_sq]
  exact hi.trans_le (Finset.single_le_sum (f := fun j => ∫ x, (s x j)^2 ∂ξ)
    (fun j _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ i))

end
end InfoTheory.PaperProofs.RdpFisherWassersteinLaw
