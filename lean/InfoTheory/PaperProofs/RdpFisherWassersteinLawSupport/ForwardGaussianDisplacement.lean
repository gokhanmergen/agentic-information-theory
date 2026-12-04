import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.ForwardGaussianTransport

/-!
# The first-order transport displacement of the heat law

The finite-time transport cost and entropy first variation combine
inside the squared norm. The difference tends to zero by the entropy
derivative at time zero proved from the forward Fisher limit.
-/

open MeasureTheory Filter
open scoped ContDiff ENNReal Topology

namespace InfoTheory.PaperProofs.RdpFisherWassersteinLaw

noncomputable section

variable {d : ℕ}

private abbrev Coordinates (d : ℕ) := Fin d → ℝ

theorem quadraticOptimalPlan_map_targets
    {ξ ν : Measure (Coordinates d)} {S : Coordinates d → Coordinates d}
    (hS : Measurable S) (ho : IsQuadraticOptimalPlan ξ ν (ξ.map (fun x => (x,S x)))) :
    ξ.map S = ν := by
  have hm : Measurable (fun x => (x,S x)) := measurable_id.prodMk hS
  have he := ho.2.2.1
  rwa [Measure.map_map measurable_snd hm] at he

private theorem squaredError_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → Coordinates d} (hf : ∀ i, MemLp (fun x => f x i) 2 μ)
    (hg : ∀ i, MemLp (fun x => g x i) 2 μ) :
    Integrable (fun x => squaredError (f x) (g x)) μ :=
  integrable_finsetSum _ fun i _ => ((hf i).sub (hg i)).integrable_sq

theorem quadraticOptimalPlan_integral
    {ξ ν : Measure (Coordinates d)} {S : Coordinates d → Coordinates d}
    (hS : Measurable S) (ho : IsQuadraticOptimalPlan ξ ν (ξ.map (fun x => (x,S x))))
    (hx : ∀ i, MemLp (fun x : Coordinates d => x i) 2 ξ)
    (hν : ∀ i, MemLp (fun y : Coordinates d => y i) 2 ν) :
    (∫ x, squaredError (S x) x ∂ξ) = (squaredWassersteinCost ξ ν).toReal := by
  have hS₂ (i : Fin d) : MemLp (fun x => S x i) 2 ξ :=
    (hν i).comp_measurePreserving ⟨hS, quadraticOptimalPlan_map_targets hS ho⟩
  have hi : Integrable (fun x => squaredError (S x) x) ξ := squaredError_integrable hS₂ hx
  have hm : Measurable (fun p : Coordinates d × Coordinates d =>
      ENNReal.ofReal (squaredError p.1 p.2)) := by
    apply ENNReal.measurable_ofReal.comp
    unfold squaredError
    exact Finset.measurable_sum _ fun i _ =>
      (((measurable_pi_apply i).comp measurable_fst).sub
        ((measurable_pi_apply i).comp measurable_snd)).pow_const 2
  have he := ho.2.2.2
  have hm' : Measurable (fun x => (x, S x)) := measurable_id.prodMk hS
  rw [lintegral_map hm hm'] at he
  have hsym (x : Coordinates d) : squaredError x (S x) = squaredError (S x) x := by
    unfold squaredError
    exact Finset.sum_congr rfl fun i _ => by ring
  simp_rw [hsym] at he
  rw [← he, ← ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  exact (ENNReal.toReal_ofReal (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm

private theorem energy_expansion {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {v s : Ω → Coordinates d} (hv : ∀ i, MemLp (fun x => v x i) 2 μ)
    (hs : ∀ i, MemLp (fun x => s x i) 2 μ) (a b : ℝ) :
    (∫ x, squaredError (a • v x + b • s x) 0 ∂μ) =
      a^2 * (∫ x, squaredError (v x) 0 ∂μ) +
      (2*a*b) * (∫ x, ∑ i, v x i * s x i ∂μ) +
      b^2 * (∫ x, squaredError (s x) 0 ∂μ) := by
  have hvv : Integrable (fun x => squaredError (v x) 0) μ :=
    squaredError_integrable hv (fun _ => MemLp.zero')
  have hss : Integrable (fun x => squaredError (s x) 0) μ :=
    squaredError_integrable hs (fun _ => MemLp.zero')
  have hvs : Integrable (fun x => ∑ i, v x i * s x i) μ :=
    integrable_finsetSum _ fun i _ => (hv i).integrable_mul (hs i)
  have hpoint (x : Ω) : squaredError (a • v x + b • s x) 0 =
      a^2 * squaredError (v x) 0 + (2*a*b) * (∑ i, v x i * s x i) + b^2 * squaredError (s x) 0 := by
    unfold squaredError
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_zero,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp_rw [hpoint]
  have he := integral_add ((hvv.const_mul (a^2)).add (hvs.const_mul (2*a*b))) (hss.const_mul (b^2))
  change (∫ x, a^2 * squaredError (v x) 0 + 2*a*b*(∑ i, v x i * s x i) +
    b^2 * squaredError (s x) 0 ∂μ) = _ at he
  rw [he]
  simp only [Pi.add_apply]
  have hm := integral_add (hvv.const_mul (a^2)) (hvs.const_mul (2*a*b))
  change (∫ x, a^2 * squaredError (v x) 0 + 2*a*b*(∑ i, v x i * s x i) ∂μ) = _ at hm
  rw [hm]
  simp only [Pi.add_apply, integral_const_mul]

/-- The normalized optimal heat displacement converges in squared
mean to minus half of the actual source score. -/
theorem forwardGaussian_heat_map_displacement (hd : 0 < d) [Nonempty (Fin d)]
    (hF : FriedrichsApproximationL2 (Fin d))
    (hV : MatthesMcCannSavareHeatEVI d) (hA : AGSLogEntropySubdifferential d)
    (hD : RioulPositiveTimeDeBruijn d) (hE : RioulGaussianEntropyEndpoint d)
    (ξ : Measure (Coordinates d)) [IsProbabilityMeasure ξ] (A : ForwardSobolevSource ξ)
    (S : ℝ → Coordinates d → Coordinates d) (hm : ∀ t > 0, Measurable (S t))
    (hopt : ∀ t > 0, IsQuadraticOptimalPlan ξ (forwardGaussianLaw ξ t) (ξ.map (fun x => (x,S t x)))) :
    Tendsto (fun t : ℝ => ∫ x,
      squaredError ((1/t) • (S t x - x)) ((-1/2 : ℝ) • A.score x) ∂ξ)
      (𝓝[>] 0) (𝓝 0) := by
  let J := ∫ x, squaredError (A.score x) 0 ∂ξ
  have hac : ξ ≪ volume := by rw [A.density_eq]; exact withDensity_absolutelyContinuous _ _
  have hmon := forwardGaussianFisher_antitone ξ A.second_moment
  obtain ⟨s, hms, hws, hs, he⟩ := A.exists_measurable_score hF
  have hJ (t : ℝ) (ht : 0 < t) : forwardGaussianFisher ξ t ≤ J := by
    change forwardGaussianFisher ξ t ≤ ∫ x, squaredError (A.score x) 0 ∂ξ
    rw [← he]
    exact forwardGaussianFisher_le ξ s hws hs ht hms
  have hlim := forwardGaussianDeBruijn_average hD hE ξ hac A.finite_entropy A.second_moment hws hs hms
  rw [he] at hlim
  change Tendsto _ _ (𝓝 (J/2)) at hlim
  have hB : Tendsto (fun t => J/2 - (forwardGaussianEntropy ξ t - entropyRelativeTo ξ volume) / t)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := J/2)).sub hlim
  refine squeeze_zero' (Eventually.of_forall fun t => integral_nonneg fun _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_ hB
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  filter_upwards [hpos] with t ht
  let v (x : Coordinates d) := S t x - x
  let ν := forwardGaussianLaw ξ t
  have hT : MeasurePreserving (S t) ξ ν := ⟨hm t ht, quadraticOptimalPlan_map_targets (hm t ht) (hopt t ht)⟩
  have hν := forwardGaussianLaw_memLp ξ A.second_moment t
  have hv (i : Fin d) : MemLp (fun x => v x i) 2 ξ :=
    ((hν i).comp_measurePreserving hT).sub (A.second_moment i)
  have hSq := energy_expansion hv A.score_memLp (1/t) (1/2)
  have hS (x : Coordinates d) : squaredError ((1/t) • v x) ((-1/2 : ℝ) • A.score x) =
      squaredError ((1/t) • v x + (1/2 : ℝ) • A.score x) 0 := by
    unfold squaredError
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    ring
  have hVnorm (x : Coordinates d) : squaredError (v x) 0 = squaredError (S t x) x := by
    simp [v, squaredError]
  have hPair := forwardGaussian_pairing_le hA hF ξ A ht (hm t ht) (hopt t ht)
  have hW := forwardGaussianWasserstein_le hV hD hE ξ A hmon hJ ht
  have hOpt := quadraticOptimalPlan_integral (hm t ht) (hopt t ht) A.second_moment hν
  have hP (x : Coordinates d) : (∑ i, v x i * A.score x i) = ∑ i, A.score x i * (S t x i - x i) :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  simp_rw [hVnorm, hP] at hSq
  rw [hOpt] at hSq
  change (∫ x, squaredError ((1/t) • v x) ((-1/2 : ℝ) • A.score x) ∂ξ) ≤ _
  simp_rw [hS]
  rw [hSq]
  have h₁ := mul_le_mul_of_nonneg_left hW (sq_nonneg (1/t))
  have h₂ := mul_le_mul_of_nonneg_left hPair (by positivity : 0 ≤ (2:ℝ)*(1/t)*(1/2))
  have h₁' : (1/t)^2 * (J * t^2 / 4) = J/4 := by field_simp
  rw [h₁'] at h₁
  have h₂' : (2*(1/t)*(1/2)) * (entropyRelativeTo ξ volume - forwardGaussianEntropy ξ t)
      = -(forwardGaussianEntropy ξ t - entropyRelativeTo ξ volume) / t := by ring
  rw [h₂'] at h₂
  change _ + _ + (1/2 : ℝ)^2 * J ≤ _
  calc
    _ ≤ J/4 + (-(forwardGaussianEntropy ξ t - entropyRelativeTo ξ volume) / t) + (1/2 : ℝ)^2*J :=
      add_le_add (add_le_add h₁ h₂) le_rfl
    _ = _ := by ring

end
end InfoTheory.PaperProofs.RdpFisherWassersteinLaw
