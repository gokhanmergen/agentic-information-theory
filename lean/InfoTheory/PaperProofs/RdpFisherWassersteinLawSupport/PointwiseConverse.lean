import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.InformationTransport
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Transport lower bounds for the pointwise high-rate converse

Transporting the reconstruction marginal by its posterior-mean map bounds
its contribution to quadratic transport. Applying that estimate in the
information–transport identity gives the lower bound before taking the
high-rate limit. The limiting scalar step keeps the exact coefficient.
-/

open MeasureTheory InformationTheory Filter Set
open scoped ENNReal BigOperators Topology

namespace InfoTheory.PaperProofs.RdpFisherWassersteinLaw

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- The square root of the infimum quadratic coupling cost. -/
def rootWassersteinCost (ξ ν : Measure (ι → ℝ)) : ℝ≥0∞ :=
  squaredWassersteinCost ξ ν ^ (1 / 2 : ℝ)

private theorem measurable_squaredError {Ω : Type*} [MeasurableSpace Ω] {X Y : Ω → ι → ℝ}
    (hX : Measurable X) (hY : Measurable Y) : Measurable (fun z => squaredError (X z) (Y z)) := by
  unfold squaredError
  exact Finset.measurable_sum _ fun i _ =>
    (((measurable_pi_apply i).comp hX).sub ((measurable_pi_apply i).comp hY)).pow_const 2

private theorem squaredError_distance_eq (x y : ι → ℝ) :
    ‖WithLp.toLp 2 (x - y)‖ ^ 2 = squaredError x y := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [squaredError, Pi.sub_apply, Real.norm_eq_abs, sq_abs]

private theorem eLpNorm_squaredError {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : Ω → ι → ℝ} (hX : Measurable X) (hY : Measurable Y) :
    eLpNorm (fun z => WithLp.toLp 2 (X z - Y z)) 2 μ =
      (∫⁻ z, ENNReal.ofReal (squaredError (X z) (Y z)) ∂μ) ^ (1 / 2 : ℝ) := by
  have hmeas : Measurable (fun z => WithLp.toLp 2 (X z - Y z)) :=
    (PiLp.continuous_toLp 2 (fun _ : ι => ℝ)).measurable.comp (hX.sub hY)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hmeas.aestronglyMeasurable]
  norm_num only [ENNReal.toReal_ofNat]
  congr 1
  apply lintegral_congr
  intro z
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, ← ofReal_norm,
    ← ENNReal.ofReal_pow (norm_nonneg _), squaredError_distance_eq]

set_option maxHeartbeats 500000 in
/-- Postprocessing the second coordinate by a measurable deterministic map
changes the root transport cost by at most the root mean square displacement
under the second marginal. This transports each candidate coupling and then
takes the infimum. -/
theorem wassersteinCost_le_add_map (ξ ν : Measure (ι → ℝ)) [IsProbabilityMeasure ξ]
    [IsProbabilityMeasure ν] (m : (ι → ℝ) → ι → ℝ) (hm : Measurable m) :
    rootWassersteinCost ξ (ν.map m) ≤ rootWassersteinCost ξ ν +
      (∫⁻ y, ENNReal.ofReal (squaredError y (m y)) ∂ν) ^ (1 / 2 : ℝ) := by
  conv_rhs => rw [rootWassersteinCost, squaredWassersteinCost, ENNReal.iInf_rpow_of_pos (by norm_num), ENNReal.iInf_add]
  refine le_iInf fun π => ?_
  let T (p : (ι → ℝ) × (ι → ℝ)) := (p.1, m p.2)
  have hT : Measurable T := measurable_fst.prodMk (hm.comp measurable_snd)
  let π' := π.val.map T
  have : IsProbabilityMeasure π.val := π.property.1
  have hπ' : IsProbabilityMeasure π' :=
    (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mpr inferInstance
  have hπ₁ : π'.map Prod.fst = ξ := by
    rw [Measure.map_map measurable_fst hT]
    exact π.property.2.1
  have hπ₂ : π'.map Prod.snd = ν.map m := by
    rw [Measure.map_map measurable_snd hT]
    change π.val.map (m ∘ Prod.snd) = ν.map m
    rw [← Measure.map_map hm measurable_snd, π.property.2.2]
  have hcandidate : rootWassersteinCost ξ (ν.map m) ≤
      (∫⁻ p, ENNReal.ofReal (squaredError p.1 p.2) ∂π') ^ (1 / 2 : ℝ) := by
    let C := {ρ : Measure ((ι → ℝ) × (ι → ℝ)) //
      IsProbabilityMeasure ρ ∧ ρ.map Prod.fst = ξ ∧ ρ.map Prod.snd = ν.map m}
    let ρ : C := ⟨π', hπ', hπ₁, hπ₂⟩
    let cost (q : C) := ∫⁻ p, ENNReal.ofReal (squaredError p.1 p.2) ∂q.val
    change (⨅ q, cost q) ^ (1 / 2 : ℝ) ≤ (cost ρ) ^ (1 / 2 : ℝ)
    exact ENNReal.rpow_le_rpow (iInf_le cost ρ) (by norm_num)
  refine hcandidate.trans ?_
  have hreal := measurable_squaredError (ι := ι) measurable_fst measurable_snd
  have hsnd : (∫⁻ y, ENNReal.ofReal (squaredError y (m y)) ∂ν) =
      ∫⁻ p, ENNReal.ofReal (squaredError p.2 (m p.2)) ∂π.val := by
    conv_lhs => rw [← π.property.2.2]
    exact lintegral_map (ENNReal.measurable_ofReal.comp (measurable_squaredError measurable_id hm)) measurable_snd
  have hmap : (∫⁻ p, ENNReal.ofReal (squaredError p.1 p.2) ∂π') =
      ∫⁻ p, ENNReal.ofReal (squaredError p.1 (m p.2)) ∂π.val :=
    lintegral_map (ENNReal.measurable_ofReal.comp hreal) hT
  rw [hmap, hsnd]
  have hm' : Measurable (fun p : (ι → ℝ) × (ι → ℝ) => m p.2) := hm.comp measurable_snd
  rw [← eLpNorm_squaredError (μ := π.val) measurable_fst hm',
    ← eLpNorm_squaredError (μ := π.val) measurable_fst measurable_snd,
    ← eLpNorm_squaredError (μ := π.val) measurable_snd hm']
  have hsum : (fun p : (ι → ℝ) × (ι → ℝ) => WithLp.toLp 2 (p.1 - m p.2)) =
      (fun p => WithLp.toLp 2 (p.1 - p.2)) + (fun p => WithLp.toLp 2 (p.2 - m p.2)) := by
    funext p
    rw [Pi.add_apply, ← WithLp.toLp_add, sub_add_sub_cancel]
  rw [hsum]
  exact eLpNorm_add_le (by norm_num)

/-- Taking the real value of the rooted cost gives the square root of the real quadratic cost. -/
theorem rootWassersteinCost_toReal (ξ ν : Measure (ι → ℝ)) :
    (rootWassersteinCost ξ ν).toReal = Real.sqrt (squaredWassersteinCost ξ ν).toReal := by
  rw [rootWassersteinCost, Real.sqrt_eq_rpow, ENNReal.toReal_rpow]

private theorem finite_rootWassersteinCost {ξ ν : Measure (ι → ℝ)}
    (h : squaredWassersteinCost ξ ν ≠ ∞) : rootWassersteinCost ξ ν ≠ ∞ :=
  ENNReal.rpow_ne_top_of_nonneg (by norm_num) h

/-- A deterministic posterior map gives the finite-distortion converse
lower bound in terms of the two observable transport distances. As in
Lemma 3, the conditional Gaussian KL term retains its full coefficient. -/
theorem information_gap_ge_transport_difference {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (hd : 0 < d) (μ : Measure Ω) [IsProbabilityMeasure μ] (X Y : Ω → Fin d → ℝ)
    (hX : Measurable X) (hY : Measurable Y)
    (hx : ∀ i, MemLp (fun z => X z i) 2 μ)
    (hac : μ.map X ≪ volume) (hp : Integrable (llr (μ.map X) volume) (μ.map X))
    {D : ℝ} (hD : 0 < D) (hdist : Integrable (fun z => squaredError (X z) (Y z)) μ)
    (hbudget : (∫ z, squaredError (X z) (Y z) ∂μ) ≤ D)
    (hinfo : klDiv (μ.map (fun z => (Y z, X z))) ((μ.map Y).prod (μ.map X)) ≠ ∞)
    (hcost : squaredWassersteinCost (μ.map X) (μ.map Y) ≠ ∞) :
    let M := reconstructionPosteriorMean μ X Y
    let Z (z : Ω) := Real.sqrt ((d : ℝ) / D) • (X z - M z)
    let I := (klDiv (μ.map (fun z => (Y z, X z))) ((μ.map Y).prod (μ.map X))).toReal
    let K := (klDiv (μ.map (fun z => (Y z, Z z))) ((μ.map Y).prod (standardGaussianCoordinates d))).toReal
    let SLB := entropyRelativeTo (μ.map X) volume -
      (d : ℝ) / 2 * Real.log (2 * Real.pi * Real.exp 1 * D / (d : ℝ))
    (d : ℝ) / (2 * D) * max ((rootWassersteinCost (μ.map X) (μ.map M)).toReal -
      (rootWassersteinCost (μ.map X) (μ.map Y)).toReal) 0 ^ 2 + K ≤ I - SLB := by
  let M := reconstructionPosteriorMean μ X Y
  let ξ := μ.map X
  let ν := μ.map Y
  have : IsProbabilityMeasure ξ := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  obtain ⟨m, hm, hM⟩ := reconstructionPosteriorMean_factors μ X Y
  change M = m ∘ Y at hM
  have hj : ν.map m = μ.map M := by rw [hM, Measure.map_map hm hY]
  have htri := wassersteinCost_le_add_map ξ ν m hm
  rw [hj] at htri
  let B := ∫ z, squaredError (M z) (Y z) ∂μ
  have hq : Measurable (fun y => squaredError y (m y)) := measurable_squaredError measurable_id hm
  have hy := reconstruction_memLp_of_finite_distortion μ X Y hX hY hx hdist
  have hB : Integrable (fun z => squaredError (M z) (Y z)) μ := by
    unfold squaredError
    exact integrable_finsetSum Finset.univ fun i _ => (((hx i).condExp (by norm_num)).sub (hy i)).integrable_sq
  have hnonneg (u v : Fin d → ℝ) : 0 ≤ squaredError u v := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsym (u v : Fin d → ℝ) : squaredError u v = squaredError v u := by
    unfold squaredError
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hlintegral : (∫⁻ y, ENNReal.ofReal (squaredError y (m y)) ∂ν) = ENNReal.ofReal B := by
    have hmap : (∫⁻ y, ENNReal.ofReal (squaredError y (m y)) ∂ν) =
        ∫⁻ z, ENNReal.ofReal (squaredError (Y z) (m (Y z))) ∂μ :=
      lintegral_map (ENNReal.measurable_ofReal.comp hq) hY
    rw [hmap]
    dsimp [B]
    rw [ofReal_integral_eq_lintegral_ofReal hB (ae_of_all _ fun z => hnonneg (M z) (Y z))]
    apply lintegral_congr
    intro z
    rw [hM, Function.comp_apply, hsym (Y z) (m (Y z))]
  rw [hlintegral] at htri
  have hBnonneg : 0 ≤ B := integral_nonneg fun z => hnonneg (M z) (Y z)
  have hrootB : (ENNReal.ofReal B ^ (1 / 2 : ℝ)).toReal = Real.sqrt B := by
    rw [Real.sqrt_eq_rpow, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hBnonneg]
  have hBt : (ENNReal.ofReal B ^ (1 / 2 : ℝ)) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
  have hRt := finite_rootWassersteinCost hcost
  have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hRt, hBt⟩) htri
  rw [ENNReal.toReal_add hRt hBt, hrootB] at htr
  have hdiff : (rootWassersteinCost ξ (μ.map M)).toReal - (rootWassersteinCost ξ ν).toReal ≤
      Real.sqrt B := by
    apply sub_le_iff_le_add.mpr
    simpa only [add_comm, ξ, ν] using htr
  have hb := max_le hdiff (Real.sqrt_nonneg B)
  have hsq := pow_le_pow_left₀ (le_max_right ((rootWassersteinCost ξ (μ.map M)).toReal -
    (rootWassersteinCost ξ ν).toReal) 0) hb 2
  rw [Real.sq_sqrt hBnonneg] at hsq
  obtain ⟨_, hid, _⟩ := information_transport_identity hd μ X Y hX hY hx hac hp hD hdist hbudget hinfo
  dsimp only
  rw [hid]
  have hslack : 0 ≤ (d : ℝ) / 2 * (1 - (∫ z, squaredError (X z) (Y z) ∂μ) / D) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr ((div_le_one hD).mpr hbudget))
  exact add_le_add_left ((mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ (d : ℝ) / (2 * D))).trans
    (le_add_of_nonneg_right hslack)) _

set_option maxHeartbeats 500000 in
/-- The normalized pointwise converse bound from the posterior drift.
`drift` is the source-to-posterior transport distance divided by `D`.
`rateGap` is the normalized rate minus the Shannon lower bound. The error
allows selection of a feasible coupling within `o(D)` of the rate infimum. -/
theorem pointwise_converse_of_posterior_drift {d J α : ℝ}
    (hd : 0 < d) (hJ : 0 ≤ J) (drift rateGap error : ℝ → ℝ)
    (herror : Filter.Tendsto error (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hbase : ∀ ε > 0, ∀ᶠ D in 𝓝[>] (0 : ℝ), Real.sqrt J / (2 * d) - ε ≤ drift D)
    (hconv : ∀ᶠ D in 𝓝[>] (0 : ℝ),
      d / 2 * max (drift D - α * (Real.sqrt J / (2 * d))) 0 ^ 2 ≤ rateGap D + error D) :
    ∀ ε > 0, ∀ᶠ D in 𝓝[>] (0 : ℝ), J / (8 * d) * max (1 - α) 0 ^ 2 - ε ≤ rateGap D := by
  let a := Real.sqrt J / (2 * d)
  let g (x : ℝ) := d / 2 * max (x - α * a) 0 ^ 2
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hg : g a = J / (8 * d) * max (1 - α) 0 ^ 2 := by
    unfold g
    have hmax : max (a - α * a) 0 = a * max (1 - α) 0 := by
      rw [mul_max_of_nonneg _ _ ha, mul_zero]
      congr 1
      ring
    rw [hmax, mul_pow]
    have hsq : a ^ 2 = J / (4 * d ^ 2) := by
      dsimp [a]
      rw [div_pow, Real.sq_sqrt hJ]
      ring
    rw [hsq]
    field_simp
    ring
  have hgcont : Continuous g := by dsimp [g]; fun_prop
  have hgmono : Monotone g := fun _ _ hxy => mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (le_max_right _ 0) (max_le_max_right _ (sub_le_sub_right hxy _)) 2) (by positivity)
  intro ε hε
  have hclose : ∀ᶠ δ in 𝓝[>] (0 : ℝ), g a - ε / 2 < g (a - δ) := by
    have ht : Filter.Tendsto (fun δ : ℝ => g (a - δ)) (𝓝[>] (0 : ℝ)) (𝓝 (g a)) := by
      have hd₀ : Filter.Tendsto (fun δ : ℝ => δ) (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
      have hc : Tendsto (fun _ : ℝ => a) (𝓝[>] (0 : ℝ)) (𝓝 a) := tendsto_const_nhds
      have hs : Tendsto (fun δ : ℝ => a - δ) (𝓝[>] (0 : ℝ)) (𝓝 (a - 0)) := hc.sub hd₀
      rw [sub_zero] at hs
      exact (hgcont.continuousAt : ContinuousAt g a).tendsto.comp hs
    exact (tendsto_order.1 ht).1 _ (by linarith)
  have hpos : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ, hb, hδ⟩ := (hclose.and hpos).exists
  have he := (tendsto_order.1 herror).2 (ε / 2) (by positivity)
  filter_upwards [hbase δ hδ, hconv, he] with D h₁ h₂ h₃
  have hlo := hgmono h₁
  change g (drift D) ≤ rateGap D + error D at h₂
  linarith [hg, hlo, hb]

end
end InfoTheory.PaperProofs.RdpFisherWassersteinLaw
