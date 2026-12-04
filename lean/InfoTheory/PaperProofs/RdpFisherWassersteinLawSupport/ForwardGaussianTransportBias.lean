import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.ForwardGaussianTransportScore

/-!
# The short-time forward posterior transport bias

The transport and score limits have opposite half-score coefficients.
Tweedie's identity combines them into the normalized posterior
displacement. Its squared norm gives Q(t)/t² by the inverse map.
-/

open MeasureTheory Filter
open scoped ENNReal Topology

namespace InfoTheory.PaperProofs.RdpFisherWassersteinLaw

noncomputable section

variable {d : ℕ}

private abbrev Coordinates (d : ℕ) := Fin d → ℝ

private theorem energy_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {u v : Ω → Coordinates d} (hu : ∀ i, MemLp (fun x => u x i) 2 μ)
    (hv : ∀ i, MemLp (fun x => v x i) 2 μ) :
    Integrable (fun x => squaredError (u x) (v x)) μ :=
  integrable_finsetSum _ fun i _ => ((hu i).sub (hv i)).integrable_sq

private theorem norm_sq_toLp_eq_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, (f x)^2 ∂μ := by
  rw [Lp.norm_toLp, toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hf.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]

private theorem integral_square_tendsto_of_square_error {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : ℝ → Ω → ℝ} {g : Ω → ℝ} (hg : MemLp g 2 μ)
    (hf : ∀ t > 0, MemLp (f t) 2 μ)
    (h : Tendsto (fun t => ∫ x, (f t x - g x)^2 ∂μ) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto (fun t => ∫ x, (f t x)^2 ∂μ) (𝓝[>] (0 : ℝ)) (𝓝 (∫ x, (g x)^2 ∂μ)) := by
  let G := hg.toLp g
  let F (t : ℝ) : Lp ℝ 2 μ := if ht : 0 < t then (hf t ht).toLp (f t) else 0
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hN : Tendsto (fun t => ‖F t - G‖^2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine h.congr' (hp.mono fun t ht => ?_)
    change _ = ‖(if hp' : 0 < t then (hf t hp').toLp (f t) else 0) - G‖^2
    rw [dif_pos ht, ← MemLp.toLp_sub, norm_sq_toLp_eq_integral]
    rfl
  have hnorm : Tendsto (fun t => ‖F t - G‖) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hN.sqrt
  have hL := (tendsto_iff_norm_sub_tendsto_zero).mpr hnorm
  have hs := hL.norm.pow 2
  change Tendsto (fun t => ‖F t‖^2) (𝓝[>] (0 : ℝ)) (𝓝 (‖G‖^2)) at hs
  rw [show ‖G‖^2 = ∫ x, (g x)^2 ∂μ from norm_sq_toLp_eq_integral hg] at hs
  refine hs.congr' (hp.mono fun t ht => ?_)
  simpa only [F, dif_pos ht] using norm_sq_toLp_eq_integral (hf t ht)

private theorem energy_tendsto_of_square_error {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : ℝ → Ω → Coordinates d} {g : Ω → Coordinates d}
    (hg : ∀ i, MemLp (fun x => g x i) 2 μ) (hf : ∀ t > 0, ∀ i, MemLp (fun x => f t x i) 2 μ)
    (h : Tendsto (fun t => ∫ x, squaredError (f t x) (g x) ∂μ) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto (fun t => ∫ x, squaredError (f t x) 0 ∂μ)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ x, squaredError (g x) 0 ∂μ)) := by
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hcoord (i : Fin d) :
      Tendsto (fun t => ∫ x, (f t x i - g x i)^2 ∂μ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun t => integral_nonneg fun _ => sq_nonneg _) ?_ h
    filter_upwards [hp] with t ht
    exact integral_mono (((hf t ht i).sub (hg i)).integrable_sq) (energy_integrable (hf t ht) hg)
      (fun x => Finset.single_le_sum (f := fun j => (f t x j - g x j)^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  have hsum := tendsto_finsetSum (Finset.univ : Finset (Fin d)) fun i _ =>
    integral_square_tendsto_of_square_error (hg i) (fun t ht => hf t ht i) (hcoord i)
  have hE : (∫ x, squaredError (g x) 0 ∂μ) = ∑ i, ∫ x, (g x i)^2 ∂μ := by
    unfold squaredError
    simp only [Pi.zero_apply, sub_zero]
    exact integral_finsetSum _ fun i _ => (hg i).integrable_sq
  rw [hE]
  refine hsum.congr' (hp.mono fun t ht => ?_)
  unfold squaredError
  simp only [Pi.zero_apply, sub_zero]
  exact (integral_finsetSum _ fun i _ => (hf t ht i).integrable_sq).symm

/-- The paired optimal maps in both directions exist for the actual
heat and source laws. The composition is the identity source-a.e. -/
theorem exists_forwardGaussian_optimal_maps (hB : AGSQuadraticOptimalMap d)
    (ξ : Measure (Coordinates d)) [IsProbabilityMeasure ξ] (A : ForwardSobolevSource ξ) :
    ∃ S T : ℝ → Coordinates d → Coordinates d, ∀ t > 0,
      Measurable (S t) ∧ Measurable (T t) ∧
      IsQuadraticOptimalPlan ξ (forwardGaussianLaw ξ t) (ξ.map (fun x => (x,S t x))) ∧
      IsQuadraticOptimalPlan (forwardGaussianLaw ξ t) ξ ((forwardGaussianLaw ξ t).map (fun y => (y,T t y))) ∧
      (forwardGaussianLaw ξ t).map (T t) = ξ ∧ (fun x => T t (S t x)) =ᵐ[ξ] id := by
  classical
  have h (t : ℝ) (ht : 0 < t) :
      ∃ S T : Coordinates d → Coordinates d,
        Measurable S ∧ Measurable T ∧
        IsQuadraticOptimalPlan ξ (forwardGaussianLaw ξ t) (ξ.map (fun x => (x,S x))) ∧
        IsQuadraticOptimalPlan (forwardGaussianLaw ξ t) ξ ((forwardGaussianLaw ξ t).map (fun y => (y,T y))) ∧
        (forwardGaussianLaw ξ t).map T = ξ ∧ (fun x => T (S x)) =ᵐ[ξ] id := by
    let ν := forwardGaussianLaw ξ t
    have hν : ν ≪ volume := by
      dsimp only [ν]
      rw [forwardGaussianLaw_eq_density ξ ht]
      exact withDensity_absolutelyContinuous _ _
    have hN := forwardGaussianLaw_memLp ξ A.second_moment t
    obtain ⟨S,hS,hopt,_⟩ := hB ξ ν A.ac A.second_moment hN
    obtain ⟨T,hT,hmap,hinv,hopt'⟩ := quadraticOptimalMaps_ae_inverse hB ξ ν hν A.second_moment hN hS hopt
    exact ⟨S,T,hS,hT,hopt,hopt',hmap,hinv⟩
  let S (t : ℝ) : Coordinates d → Coordinates d := if ht : 0 < t then (h t ht).choose else id
  let T (t : ℝ) : Coordinates d → Coordinates d := if ht : 0 < t then (h t ht).choose_spec.choose else id
  refine ⟨S,T,fun t ht => ?_⟩
  simpa only [S,T,dif_pos ht] using (h t ht).choose_spec.choose_spec

/-- The three limits of Lemma 2 for the actual quadratic optimal maps. -/
theorem forwardGaussian_transport_paper (hd : 0 < d) [Nonempty (Fin d)]
    (hF : FriedrichsApproximationL2 (Fin d))
    (hV : MatthesMcCannSavareHeatEVI d) (hA : AGSLogEntropySubdifferential d)
    (hD : RioulPositiveTimeDeBruijn d) (hE : RioulGaussianEntropyEndpoint d)
    (ξ : Measure (Coordinates d)) [IsProbabilityMeasure ξ] (A : ForwardSobolevSource ξ)
    (S T : ℝ → Coordinates d → Coordinates d)
    (hm : ∀ t > 0, Measurable (S t)) (hmT : ∀ t > 0, Measurable (T t))
    (hopt : ∀ t > 0, IsQuadraticOptimalPlan ξ (forwardGaussianLaw ξ t) (ξ.map (fun x => (x,S t x))))
    (hInv : ∀ t > 0, (fun x => T t (S t x)) =ᵐ[ξ] id) :
    Tendsto (fun t : ℝ => ∫ x,
      squaredError ((1/t) • (S t x - x)) ((-1/2 : ℝ) • A.score x) ∂ξ) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun t : ℝ => ∫ x,
      squaredError ((1/t) • (forwardGaussianPosteriorMap ξ t (S t x) - x))
        ((1/2 : ℝ) • A.score x) ∂ξ) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun t => forwardGaussianTransportBias ξ t (T t) / t^2) (𝓝[>] (0 : ℝ))
      (𝓝 (posteriorFisherEnergy ξ A.score / 4)) := by
  let J := posteriorFisherEnergy ξ A.score
  let v (t : ℝ) (x : Coordinates d) := (1/t) • (S t x - x)
  let w (t : ℝ) (x : Coordinates d) := forwardGaussianScore ξ t (S t x)
  let g (x : Coordinates d) := (1/2 : ℝ) • A.score x
  let M (t : ℝ) (x : Coordinates d) := (1/t) • (forwardGaussianPosteriorMap ξ t (S t x) - x)
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hmap (t : ℝ) (ht : 0 < t) : ξ.map (S t) = forwardGaussianLaw ξ t :=
    quadraticOptimalPlan_map_targets (hm t ht) (hopt t ht)
  have hmon := forwardGaussianFisher_antitone ξ A.second_moment
  obtain ⟨s, hms, hws, hs, he⟩ := A.exists_measurable_score hF
  have hJ (t : ℝ) (ht : 0 < t) : forwardGaussianFisher ξ t ≤ J := by
    change forwardGaussianFisher ξ t ≤ ∫ x, squaredError (A.score x) 0 ∂ξ
    rw [← he]
    exact forwardGaussianFisher_le ξ s hws hs ht hms
  have hcost : Tendsto (fun t => ∫ x, squaredError (S t x) x ∂ξ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hId : Tendsto (fun t : ℝ => t) (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
    have hb := ((hId.pow 2).const_mul J).div_const 4
    simp only [zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero, zero_div] at hb
    refine squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_ hb
    filter_upwards [hp] with t ht
    rw [quadraticOptimalPlan_integral (hm t ht) (hopt t ht) A.second_moment
      (forwardGaussianLaw_memLp ξ A.second_moment t)]
    exact forwardGaussianWasserstein_le hV hD hE ξ A hmon hJ ht
  have hVlim := forwardGaussian_heat_map_displacement hd hF hV hA hD hE ξ A S hm hopt
  have hSlim := forwardGaussianScore_transport_tendsto ξ A.second_moment A.score (A.hasWeakScore hF)
      A.score_memLp S hm hmap hcost
  have hg (i : Fin d) : MemLp (fun x => g x i) 2 ξ := (A.score_memLp i).const_mul (1/2)
  have heM (t : ℝ) (ht : 0 < t) (x : Coordinates d) : M t x = v t x + w t x := by
    funext i
    change (1/t) * (S t x i + t * w t x i - x i) = (1/t) * (S t x i - x i) + w t x i
    field_simp
    ring
  have hVmem (t : ℝ) (ht : 0 < t) (i : Fin d) : MemLp (fun x => v t x i) 2 ξ := by
    have hS : MemLp (fun x => S t x i) 2 ξ :=
      (forwardGaussianLaw_memLp ξ A.second_moment t i).comp_measurePreserving ⟨hm t ht,hmap t ht⟩
    exact (hS.sub (A.second_moment i)).const_mul (1/t)
  have hWmem (t : ℝ) (ht : 0 < t) (i : Fin d) : MemLp (fun x => w t x i) 2 ξ :=
    (forwardGaussianScore_memLp ξ A.second_moment ht i).comp_measurePreserving ⟨hm t ht,hmap t ht⟩
  have hMmem (t : ℝ) (ht : 0 < t) (i : Fin d) : MemLp (fun x => M t x i) 2 ξ := by
    simp_rw [heM t ht, Pi.add_apply]
    exact (hVmem t ht i).add (hWmem t ht i)
  have hMlim : Tendsto (fun t => ∫ x, squaredError (M t x) (g x) ∂ξ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hsum := (hVlim.const_mul 2).add (hSlim.const_mul 2)
    simp only [mul_zero, add_zero] at hsum
    refine squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_ hsum
    filter_upwards [hp] with t ht
    have hI := energy_integrable (hMmem t ht) hg
    have hI₁ : Integrable (fun x => squaredError (v t x) ((-1/2 : ℝ) • A.score x)) ξ :=
      energy_integrable (hVmem t ht) (fun i => (A.score_memLp i).const_mul (-1/2 : ℝ))
    have hI₂ := energy_integrable (hWmem t ht) A.score_memLp
    have hP (x : Coordinates d) : squaredError (M t x) (g x) ≤
        2 * squaredError (v t x) ((-1/2 : ℝ) • A.score x) +
          2 * squaredError (w t x) (A.score x) := by
      unfold squaredError
      rw [heM t ht, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      change (v t x i + w t x i - (1/2)*A.score x i)^2 ≤
        2*(v t x i - (-1/2)*A.score x i)^2 + 2*(w t x i - A.score x i)^2
      nlinarith [sq_nonneg (v t x i - w t x i + (3/2)*A.score x i)]
    have hle := integral_mono hI ((hI₁.const_mul 2).add (hI₂.const_mul 2)) hP
    change _ ≤ ∫ x, 2 * squaredError (v t x) ((-1/2 : ℝ) • A.score x) +
      2 * squaredError (w t x) (A.score x) ∂ξ at hle
    rw [integral_add (hI₁.const_mul 2) (hI₂.const_mul 2), integral_const_mul, integral_const_mul] at hle
    exact hle
  refine ⟨hVlim,hMlim,?_⟩
  have hE := energy_tendsto_of_square_error hg hMmem hMlim
  have hs (a : ℝ) (x : Coordinates d) : squaredError (a • x) 0 = a^2 * squaredError x 0 := by
    unfold squaredError
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_zero, mul_pow, Finset.mul_sum]
  have hJg : (∫ x, squaredError (g x) 0 ∂ξ) = J/4 := by
    change (∫ x, squaredError ((1/2 : ℝ) • A.score x) 0 ∂ξ) = _
    simp_rw [hs, integral_const_mul]
    change (1/2 : ℝ)^2 * J = J/4
    ring
  rw [hJg] at hE
  refine hE.congr' (hp.mono fun t ht => ?_)
  have hmM := forwardGaussianPosteriorMap_measurable ξ A.second_moment ht
  have hmeas : Measurable (fun y => squaredError (T t y) (forwardGaussianPosteriorMap ξ t y)) := by
    unfold squaredError
    exact Finset.measurable_sum _ fun i _ =>
      ((((measurable_pi_apply i).comp (hmT t ht)).sub ((measurable_pi_apply i).comp hmM)).pow_const 2)
  have hQ : forwardGaussianTransportBias ξ t (T t) =
      ∫ x, squaredError (forwardGaussianPosteriorMap ξ t (S t x)) x ∂ξ := by
    unfold forwardGaussianTransportBias
    have hl := integral_map (μ := ξ) (hm t ht).aemeasurable hmeas.aestronglyMeasurable
    rw [hmap t ht] at hl
    rw [hl]
    apply integral_congr_ae
    filter_upwards [hInv t ht] with x hx
    change squaredError (T t (S t x)) (forwardGaussianPosteriorMap ξ t (S t x)) = _
    change T t (S t x) = x at hx
    rw [hx]
    unfold squaredError
    exact Finset.sum_congr rfl fun i _ => by ring
  change (∫ x, squaredError ((1/t) • (forwardGaussianPosteriorMap ξ t (S t x) - x)) 0 ∂ξ) = _
  simp_rw [hs]
  rw [integral_const_mul, hQ]
  simp only [squaredError, Pi.sub_apply, Pi.zero_apply, sub_zero]
  ring

end
end InfoTheory.PaperProofs.RdpFisherWassersteinLaw
