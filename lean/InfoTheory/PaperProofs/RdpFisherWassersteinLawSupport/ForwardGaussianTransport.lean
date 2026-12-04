import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.ForwardGaussianPaperStatements
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Quadratic optimal transport along the heat law

The entropy evolution variational inequality is used with the actual
Gaussian law at its physical variance. The optimal map and the
entropy first variation enter through their separate source theorems.
-/

open MeasureTheory Filter
open scoped ENNReal Topology Interval

namespace InfoTheory.PaperProofs.RdpFisherWassersteinLaw

noncomputable section

variable {d : ℕ}

private abbrev Coordinates (d : ℕ) := Fin d → ℝ

/-- Probability couplings attaining the exact quadratic cost. -/
def IsQuadraticOptimalPlan (ξ ν : Measure (Coordinates d))
    (π : Measure (Coordinates d × Coordinates d)) : Prop :=
  IsProbabilityMeasure π ∧ π.map Prod.fst = ξ ∧ π.map Prod.snd = ν ∧
    (∫⁻ p, ENNReal.ofReal (squaredError p.1 p.2) ∂π) = squaredWassersteinCost ξ ν

/-- Ambrosio, Gigli and Savaré, *Gradient Flows*, Birkhäuser, 2005,
Theorem 6.2.4, pp. 140–141, existence and uniqueness part for
`c(x,y)=|x-y|²`. The marginal second moments imply their (6.1.3)
and (6.1.4) by Remark 6.1.6. Borel measurability is used for the
map that induces the unique minimizing coupling.
<https://www2.stat.duke.edu/~sayan/ambrosio.pdf#page=149> -/
def AGSQuadraticOptimalMap (d : ℕ) : Prop :=
  ∀ (ξ ν : Measure (Coordinates d)) [IsProbabilityMeasure ξ] [IsProbabilityMeasure ν],
    ξ ≪ volume →
    (∀ i, MemLp (fun x : Coordinates d => x i) 2 ξ) →
    (∀ i, MemLp (fun y : Coordinates d => y i) 2 ν) →
    ∃ S : Coordinates d → Coordinates d, Measurable S ∧
      IsQuadraticOptimalPlan ξ ν (ξ.map (fun x => (x, S x))) ∧
      ∀ π, IsQuadraticOptimalPlan ξ ν π → π = ξ.map (fun x => (x, S x))

/-- Ambrosio, Gigli and Savaré, *Gradient Flows*, Birkhäuser, 2005,
Theorem 10.4.6 (converse of part (b)) for the logarithmic entropy and
the equivalent subdifferential inequality (10.1.7), pp. 261–262 and
231. For the logarithm their `L_F(p)` is `p`, and the displacement
convexity parameter is zero. This is the clause that a density with
weak gradient `p * s` and `s ∈ L²(p dx)` has `s` in the entropy
subdifferential, in the characterization along optimal transport.
<https://www2.stat.duke.edu/~sayan/ambrosio.pdf#page=270> -/
def AGSLogEntropySubdifferential (d : ℕ) : Prop :=
  ∀ (ξ ν : Measure (Coordinates d)) [IsProbabilityMeasure ξ] [IsProbabilityMeasure ν],
    ν ≪ volume → Integrable (llr ξ volume) ξ → Integrable (llr ν volume) ν →
    (∀ i, MemLp (fun x : Coordinates d => x i) 2 ξ) →
    (∀ i, MemLp (fun y : Coordinates d => y i) 2 ν) →
    ∀ (p : Coordinates d → ℝ) (s : Coordinates d → Coordinates d),
      (0 ≤ᵐ[volume] p) → Integrable p volume →
      ξ = volume.withDensity (fun x => ENNReal.ofReal (p x)) →
      (∀ i, Integrable (fun x => p x * s x i) volume) →
      HasWeakGradient p (fun x i => p x * s x i) →
      (∀ i, MemLp (fun x => s x i) 2 ξ) →
      ∀ S : Coordinates d → Coordinates d, Measurable S →
        IsQuadraticOptimalPlan ξ ν (ξ.map (fun x => (x, S x))) →
        (∫ x, ∑ i, s x i * (S x i - x i) ∂ξ) ≤
          entropyRelativeTo ξ volume - entropyRelativeTo ν volume

/-- The heat law with its original initial measure at time zero. -/
def forwardHeatPath (ξ : Measure (Coordinates d)) (t : ℝ) : Measure (Coordinates d) :=
  if t = 0 then ξ else forwardGaussianLaw ξ t

/-- Matthes, McCann and Savaré, “A Family of Nonlinear Fourth Order
Equations of Gradient Flow Type”, Commun. Partial Differ. Equ. 34(11),
2009, pp. 1352–1397, Thm. 2.4, Eqs. (2.17)–(2.18) and (2.20)–(2.21).
At `α = 1/2, λ = 0` their functional is half the negative entropy.
Their gradient-flow time is the variance of the Gaussian in this
statement. The EVI is in the eventual strict-upper-bound form
of the right upper derivative. The local Lipschitz regularity and
initial Wasserstein convergence in the theorem give the stated
continuity of each squared distance to a finite-entropy comparison law.
<https://www.math.utoronto.ca/mccann/papers/MattesMcCannSavare.pdf#page=12> -/
def MatthesMcCannSavareHeatEVI (d : ℕ) : Prop :=
  ∀ (ξ ν : Measure (Coordinates d)) [IsProbabilityMeasure ξ] [IsProbabilityMeasure ν],
    ξ ≪ volume → ν ≪ volume →
    Integrable (llr ξ volume) ξ → Integrable (llr ν volume) ν →
    (∀ i, MemLp (fun x : Coordinates d => x i) 2 ξ) →
    (∀ i, MemLp (fun y : Coordinates d => y i) 2 ν) →
    let q t := (squaredWassersteinCost (forwardHeatPath ξ t) ν).toReal
    ContinuousOn q (Set.Ici 0) ∧
    ∀ t > 0, ∀ c > forwardGaussianEntropy ξ t - entropyRelativeTo ν volume,
      ∀ᶠ z in 𝓝[>] t, slope q t z < c

private theorem sqError_comm (x y : Coordinates d) : squaredError x y = squaredError y x := by
  unfold squaredError
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem squaredWassersteinCost_swap_le (ξ ν : Measure (Coordinates d)) :
    squaredWassersteinCost ν ξ ≤ squaredWassersteinCost ξ ν := by
  unfold squaredWassersteinCost
  apply le_iInf
  rintro ⟨π, hp, hleft, hright⟩
  let ρ := π.map Prod.swap
  have hps : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).mpr hp
  have hsl : ρ.map Prod.fst = ν := (Measure.map_map measurable_fst measurable_swap).trans hright
  have hsr : ρ.map Prod.snd = ξ := (Measure.map_map measurable_snd measurable_swap).trans hleft
  have hm : Measurable (fun p : Coordinates d × Coordinates d =>
      ENNReal.ofReal (squaredError p.1 p.2)) := by
    apply ENNReal.measurable_ofReal.comp
    unfold squaredError
    exact Finset.measurable_sum _ fun i _ =>
      (((measurable_pi_apply i).comp measurable_fst).sub
        ((measurable_pi_apply i).comp measurable_snd)).pow_const 2
  refine (iInf_le _ ⟨ρ, hps, hsl, hsr⟩).trans_eq ?_
  change (∫⁻ p, ENNReal.ofReal (squaredError p.1 p.2) ∂π.map Prod.swap) = _
  rw [lintegral_map hm measurable_swap]
  exact lintegral_congr fun p => congrArg ENNReal.ofReal (sqError_comm p.2 p.1)

/-- Symmetry of the quadratic cost follows by swapping each coupling. -/
theorem squaredWassersteinCost_symm (ξ ν : Measure (Coordinates d)) :
    squaredWassersteinCost ξ ν = squaredWassersteinCost ν ξ :=
  le_antisymm (squaredWassersteinCost_swap_le ν ξ) (squaredWassersteinCost_swap_le ξ ν)

theorem squaredWassersteinCost_self (ξ : Measure (Coordinates d)) [IsProbabilityMeasure ξ] :
    squaredWassersteinCost ξ ξ = 0 := by
  let π := ξ.map (fun x => (x,x))
  have hm : Measurable (fun x : Coordinates d => (x,x)) := measurable_id.prodMk measurable_id
  have hπ : IsProbabilityMeasure π := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hf : π.map Prod.fst = ξ := by
    change (ξ.map _).map Prod.fst = _
    rw [Measure.map_map measurable_fst hm]
    exact Measure.map_id
  have hs : π.map Prod.snd = ξ := by
    change (ξ.map _).map Prod.snd = _
    rw [Measure.map_map measurable_snd hm]
    exact Measure.map_id
  apply le_antisymm ?_ (by positivity)
  unfold squaredWassersteinCost
  refine (iInf_le _ ⟨π, hπ, hf, hs⟩).trans_eq ?_
  change (∫⁻ p : Coordinates d × Coordinates d, ENNReal.ofReal (squaredError p.1 p.2) ∂π) = 0
  have hc : Measurable (fun p : Coordinates d × Coordinates d =>
      ENNReal.ofReal (squaredError p.1 p.2)) := by
    apply ENNReal.measurable_ofReal.comp
    unfold squaredError
    exact Finset.measurable_sum _ fun i _ =>
      (((measurable_pi_apply i).comp measurable_fst).sub
        ((measurable_pi_apply i).comp measurable_snd)).pow_const 2
  dsimp only [π]
  rw [lintegral_map hc hm]
  simp [squaredError]

private theorem isQuadraticOptimalPlan_swap {ξ ν : Measure (Coordinates d)}
    {π : Measure (Coordinates d × Coordinates d)} (h : IsQuadraticOptimalPlan ξ ν π) :
    IsQuadraticOptimalPlan ν ξ (π.map Prod.swap) := by
  obtain ⟨hp, hfst, hsnd, he⟩ := h
  refine ⟨(Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).mpr hp,
    (Measure.map_map measurable_fst measurable_swap).trans hsnd,
    (Measure.map_map measurable_snd measurable_swap).trans hfst, ?_⟩
  have hm : Measurable (fun p : Coordinates d × Coordinates d =>
      ENNReal.ofReal (squaredError p.1 p.2)) := by
    apply ENNReal.measurable_ofReal.comp
    unfold squaredError
    exact Finset.measurable_sum _ fun i _ =>
      (((measurable_pi_apply i).comp measurable_fst).sub
        ((measurable_pi_apply i).comp measurable_snd)).pow_const 2
  rw [lintegral_map hm measurable_swap, ← squaredWassersteinCost_symm ξ ν, ← he]
  exact lintegral_congr fun p => congrArg ENNReal.ofReal (sqError_comm p.2 p.1)

/-- The reverse quadratic optimal map agrees with the inverse of the
forward map almost everywhere for two absolutely continuous marginals. -/
theorem quadraticOptimalMaps_ae_inverse
    (hB : AGSQuadraticOptimalMap d)
    (ξ ν : Measure (Coordinates d)) [IsProbabilityMeasure ξ] [IsProbabilityMeasure ν]
    (hν : ν ≪ volume)
    (hξ₂ : ∀ i, MemLp (fun x : Coordinates d => x i) 2 ξ)
    (hν₂ : ∀ i, MemLp (fun y : Coordinates d => y i) 2 ν)
    {S : Coordinates d → Coordinates d} (hS : Measurable S)
    (ho : IsQuadraticOptimalPlan ξ ν (ξ.map (fun x => (x, S x)))) :
    ∃ T : Coordinates d → Coordinates d, Measurable T ∧ ν.map T = ξ ∧
      (fun x => T (S x)) =ᵐ[ξ] id ∧
      IsQuadraticOptimalPlan ν ξ (ν.map (fun y => (y, T y))) := by
  obtain ⟨T, hT, hopt, huniq⟩ := hB ν ξ hν hν₂ hξ₂
  have hS' : Measurable (fun x => (x, S x)) := measurable_id.prodMk hS
  have hT' : Measurable (fun y => (y, T y)) := measurable_id.prodMk hT
  have hTmap : ν.map T = ξ := by
    have he := hopt.2.2.1
    rwa [Measure.map_map measurable_snd hT'] at he
  refine ⟨T, hT, hTmap, ?_, hopt⟩
  have he := huniq _ (isQuadraticOptimalPlan_swap ho)
  rw [Measure.map_map measurable_swap hS'] at he
  have hA : MeasurableSet {p : Coordinates d × Coordinates d | T p.1 = p.2} :=
    measurableSet_eq_fun (hT.comp measurable_fst) measurable_snd
  have hTr : ∀ᵐ p ∂ν.map (fun y => (y,T y)), T p.1 = p.2 := by
    exact (ae_map_iff hT'.aemeasurable hA).mpr (ae_of_all _ fun _ => rfl)
  rw [← he] at hTr
  exact (ae_map_iff (measurable_swap.comp hS').aemeasurable hA).mp hTr

/-- The heat displacement has the required quadratic bound with no
assumption about the rate of Fisher convergence. -/
theorem forwardGaussianWasserstein_le (hV : MatthesMcCannSavareHeatEVI d)
    (hD : RioulPositiveTimeDeBruijn d) (hE : RioulGaussianEntropyEndpoint d)
    (ξ : Measure (Coordinates d)) [IsProbabilityMeasure ξ] (A : ForwardSobolevSource ξ)
    (hmono : AntitoneOn (forwardGaussianFisher ξ) (Set.Ioi 0))
    {J : ℝ} (hJ : ∀ t > 0, forwardGaussianFisher ξ t ≤ J)
    {t : ℝ} (ht : 0 < t) :
    (squaredWassersteinCost ξ (forwardGaussianLaw ξ t)).toReal ≤ J * t^2 / 4 := by
  have hac : ξ ≪ volume := by
    rw [A.density_eq]
    exact withDensity_absolutelyContinuous _ _
  obtain ⟨hcont, hslope⟩ := hV ξ ξ hac hac A.finite_entropy A.finite_entropy A.second_moment A.second_moment
  let q u := (squaredWassersteinCost (forwardHeatPath ξ u) ξ).toReal
  let B (u : ℝ) := J * u^2 / 4
  let B' (u : ℝ) := J * u / 2
  have hBound (u : ℝ) (hu : 0 < u) :
      forwardGaussianEntropy ξ u - entropyRelativeTo ξ volume ≤ B' u := by
    have hi := forwardGaussianFisher_intervalIntegrable ξ hmono hJ hu
    have he := forwardGaussianDeBruijn_integral hD hE ξ hac A.finite_entropy A.second_moment hmono hJ hu
    have hb := intervalIntegral.integral_mono_on_of_le_Ioo hu.le hi
      (intervalIntegrable_const (c := J)) (fun r hr => hJ r hr.1)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hb
    dsimp [B']
    linarith only [he, hb]
  have hq0 : q 0 = 0 := by simp [q, forwardHeatPath, squaredWassersteinCost_self]
  have hB : Differentiable ℝ B := by dsimp [B]; fun_prop
  have hB' (u : ℝ) : HasDerivAt B (B' u) u := by
    have h := (((hasDerivAt_id u).pow 2).const_mul J).div_const 4
    convert h using 1 <;> simp [B'] <;> ring
  have hpos (ε : ℝ) (hε : 0 < ε) (hεt : ε ≤ t) : q t ≤ B t + (q ε - B ε) := by
    let C u := B u + (q ε - B ε)
    have hC : Differentiable ℝ C := hB.add_const _
    have start : q ε ≤ C ε := by dsimp [C]; linarith
    exact image_le_of_liminf_slope_right_le_deriv_boundary
      (hcont.mono (show Set.Icc ε t ⊆ Set.Ici 0 from fun _ hx => hε.le.trans hx.1)) start
      hC.continuous.continuousOn (B' := B')
      (fun u _ => ((hB' u).add_const _).hasDerivWithinAt)
      (fun u hu c hc =>
        let hu' := hε.trans_le hu.1
        (hslope u hu' c ((hBound u hu').trans_lt hc)).frequently)
      (Set.right_mem_Icc.mpr hεt)
  have hlimq : Tendsto q (𝓝[>] 0) (𝓝 0) := by
    have hq := hcont (0:ℝ) (show (0:ℝ) ∈ Set.Ici 0 from show (0:ℝ) ≤ 0 by rfl)
    change Tendsto q (𝓝[Set.Ici 0] 0) (𝓝 (q 0)) at hq
    rw [hq0] at hq
    exact hq.mono_left (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)
  have hlimB : Tendsto B (𝓝[>] 0) (𝓝 0) := by
    have h := hB.continuous.continuousAt (x := (0:ℝ))
    simpa [B] using h.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
  have hlim : Tendsto (fun ε => B t + (q ε - B ε)) (𝓝[>] 0) (𝓝 (B t)) := by
    simpa only [sub_zero, add_zero] using tendsto_const_nhds.add (hlimq.sub hlimB)
  have hN : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hp : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have hl : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < t := (tendsto_order.1 hN).2 t ht
  have hbound : q t ≤ B t :=
    ge_of_tendsto hlim ((hp.and hl).mono fun ε h => hpos ε h.1 h.2.le)
  rw [squaredWassersteinCost_symm ξ (forwardGaussianLaw ξ t)]
  simpa [q, B, forwardHeatPath, ht.ne'] using hbound


private theorem ForwardSobolevSource.density_weakGradient [Nonempty (Fin d)]
    {ξ : Measure (Coordinates d)} (A : ForwardSobolevSource ξ) (hF : FriedrichsApproximationL2 (Fin d)) :
    (∀ i, Integrable (fun x => A.u x ^ 2 * A.score x i) volume) ∧
      HasWeakGradient (fun x => A.u x ^ 2) (fun x i => A.u x ^ 2 * A.score x i) := by
  have he (x : Coordinates d) (i : Fin d) : A.u x ^ 2 * A.score x i = 2 * (A.u x * A.g x i) := by
    unfold ForwardSobolevSource.score
    by_cases h : A.u x = 0
    · simp [h]
    · field_simp
  constructor
  · intro i
    simp_rw [he]
    exact (A.root_memLp.integrable_mul (A.gradient_memLp i)).const_mul 2
  · intro i φ hφ hφc
    simp_rw [he, mul_assoc]
    obtain ⟨v, hv₀, hv₁, hv, h₀, h₁⟩ :=
      hF A.u A.g A.root_memLp A.gradient_memLp A.weak_gradient
    simpa only [mul_assoc] using weak_square_rule_of_L2_approximation A.u A.g v A.root_memLp
      A.gradient_memLp (fun n => (hv n).1) hv₀ hv₁ h₀ h₁ i φ hφ hφc

/-- The entropy bound on the score pairing for the actual forward
coupling. Here the weak derivative of the density is proved from the
square-root hypothesis before the published subdifferential theorem
is used. -/
theorem forwardGaussian_pairing_le [Nonempty (Fin d)]
    (hA : AGSLogEntropySubdifferential d) (hF : FriedrichsApproximationL2 (Fin d))
    (ξ : Measure (Coordinates d)) [IsProbabilityMeasure ξ] (A : ForwardSobolevSource ξ)
    {t : ℝ} (ht : 0 < t) {S : Coordinates d → Coordinates d} (hS : Measurable S)
    (hopt : IsQuadraticOptimalPlan ξ (forwardGaussianLaw ξ t) (ξ.map (fun x => (x, S x)))) :
    (∫ x, ∑ i, A.score x i * (S x i - x i) ∂ξ) ≤
      entropyRelativeTo ξ volume - forwardGaussianEntropy ξ t := by
  let ν := forwardGaussianLaw ξ t
  have hν : ν ≪ volume := by
    dsimp only [ν]
    rw [forwardGaussianLaw_eq_density ξ ht]
    exact withDensity_absolutelyContinuous _ _
  have he : Integrable (llr ν volume) ν :=
    (integrable_log_forwardGaussianDensity ξ A.second_moment ht).congr
      (forwardGaussianLaw_llr ξ ht).symm
  have hS₂ := A.score_memLp
  obtain ⟨hp, hgrad⟩ := A.density_weakGradient hF
  exact hA ξ ν hν A.finite_entropy he A.second_moment (forwardGaussianLaw_memLp ξ A.second_moment t)
    (fun x => A.u x ^ 2) A.score (ae_of_all _ fun _ => sq_nonneg _) A.root_memLp.integrable_sq
    A.density_eq hp hgrad hS₂ S hS hopt

end
end InfoTheory.PaperProofs.RdpFisherWassersteinLaw
