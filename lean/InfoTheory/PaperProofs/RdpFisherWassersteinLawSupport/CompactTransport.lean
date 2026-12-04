import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.PosteriorCompactTests
import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.PointwiseConverse

/-!
# Quadratic transport control of compact tests

The gradient norm is taken in the actual source law. The coupling
inequality passes to the infimum over all quadratic couplings, without
assuming existence of an optimal map.
-/

open MeasureTheory Filter
open scoped BigOperators ENNReal NNReal ContDiff Topology

namespace InfoTheory.PaperProofs.RdpFisherWassersteinLaw

noncomputable section

variable {d : ℕ}

/-- The squared L² norm of the coordinate gradient in the source law. -/
def posteriorTestGradientEnergy (ξ : Measure (Fin d → ℝ))
    (φ : (Fin d → ℝ) → ℝ) : ℝ :=
  ∫ x, squaredError (posteriorTestGradient φ x) 0 ∂ξ

private theorem sqError_nonneg (x y : Fin d → ℝ) : 0 ≤ squaredError x y :=
  Finset.sum_nonneg fun i _ => sq_nonneg _

private theorem sqError_measurable {Ω : Type*} [MeasurableSpace Ω] {X Y : Ω → Fin d → ℝ}
    (hX : Measurable X) (hY : Measurable Y) :
    Measurable (fun z => squaredError (X z) (Y z)) := by
  unfold squaredError
  exact Finset.measurable_sum _ fun i _ =>
    (((measurable_pi_apply i).comp hX).sub ((measurable_pi_apply i).comp hY)).pow_const 2

private theorem sqrt_error_memLp {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X Y : Ω → Fin d → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hI : Integrable (fun z => squaredError (X z) (Y z)) μ) :
    MemLp (fun z => Real.sqrt (squaredError (X z) (Y z))) 2 μ := by
  have hm := Real.continuous_sqrt.measurable.comp (sqError_measurable hX hY)
  refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 (hI.congr ?_)
  exact ae_of_all _ fun z => (Real.sq_sqrt (sqError_nonneg (X z) (Y z))).symm

private theorem abs_test_derivative_le (φ : (Fin d → ℝ) → ℝ) (x v : Fin d → ℝ) :
    |fderiv ℝ φ x v| ≤
      Real.sqrt (squaredError (posteriorTestGradient φ x) 0) *
        Real.sqrt (squaredError v 0) := by
  have hsum : fderiv ℝ φ x v = ∑ i : Fin d, posteriorTestGradient φ x i * v i := by
    have hv : (∑ i : Fin d, v i • Pi.single i (1 : ℝ)) = v := by
      funext j
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        simp [Pi.single_eq_of_ne (Ne.symm hij)]
      · simp
    conv_lhs => rw [← hv, map_sum]
    simp [posteriorTestGradient, smul_eq_mul, mul_comm]
  rw [hsum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp_rw [abs_mul]
  simpa [squaredError, sq_abs] using
    Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
      (fun i : Fin d => |posteriorTestGradient φ x i|) (fun i => |v i|)

private theorem test_linear_error_bound (φ : (Fin d → ℝ) → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x v,
      |φ (x + v) - φ x - fderiv ℝ φ x v| ≤ C * ‖v‖ ^ 2 := by
  obtain ⟨C₂, _, hC₂, _, hR⟩ := posteriorTaylorRemainder_bounds φ hφ hc
  obtain ⟨H, hH⟩ := (hc.iteratedFDeriv 2).exists_bound_of_continuous
    (hφ.continuous_iteratedFDeriv (by simp))
  refine ⟨C₂ + max H 0 / 2, by positivity, fun x v => ?_⟩
  have hHv : |directionalHessian φ x v| ≤ max H 0 * ‖v‖ ^ 2 := by
    have hle := (iteratedFDeriv ℝ 2 φ x).le_opNorm (fun _ => v)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.norm_eq_abs] at hle
    exact hle.trans (mul_le_mul_of_nonneg_right ((hH x).trans (le_max_left _ _)) (sq_nonneg _))
  rw [show φ (x + v) - φ x - fderiv ℝ φ x v =
      posteriorTaylorRemainder φ x v + directionalHessian φ x v / 2 by
        unfold posteriorTaylorRemainder
        ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact (add_le_add (hR x v).1 (div_le_div_of_nonneg_right hHv (by norm_num))).trans_eq (by ring)

set_option maxHeartbeats 650000 in
/-- A compact smooth test and its derivative control every finite-cost
coupling, with leading coefficient given by the source L² gradient. -/
theorem abs_integral_test_sub_le_coupling (φ : (Fin d → ℝ) → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ] (X Y : Ω → Fin d → ℝ)
      (hX : Measurable X) (hY : Measurable Y)
      (hcost : Integrable (fun z => squaredError (X z) (Y z)) μ),
      |(∫ z, φ (Y z) ∂μ) - ∫ z, φ (X z) ∂μ| ≤
      Real.sqrt (posteriorTestGradientEnergy (μ.map X) φ) *
        Real.sqrt (∫ z, squaredError (X z) (Y z) ∂μ) +
        C * (∫ z, squaredError (X z) (Y z) ∂μ) := by
  obtain ⟨C, hC, hr⟩ := test_linear_error_bound φ hφ hc
  refine ⟨C, hC, ?_⟩
  intro Ω _ μ _ X Y hX hY hcost
  let K (z : Ω) := posteriorTestGradient φ (X z)
  let q (z : Ω) := squaredError (X z) (Y z)
  let f (z : Ω) := Real.sqrt (squaredError (K z) 0)
  let g (z : Ω) := Real.sqrt (q z)
  have hKm : Measurable K := measurable_pi_iff.mpr fun i =>
    ((posteriorTestGradient_contDiff φ hφ i).continuous.measurable.comp hX)
  have hKi : Integrable (fun z => squaredError (K z) 0) μ := by
    unfold squaredError
    exact integrable_finsetSum _ fun i _ => by
      have hkc := posteriorTestGradient_hasCompactSupport φ hc i
      obtain ⟨B, hB⟩ := hkc.exists_bound_of_continuous (posteriorTestGradient_contDiff φ hφ i).continuous
      simp only [Pi.zero_apply, sub_zero]
      refine (integrable_const (B ^ 2)).mono' (((measurable_pi_apply i).comp hKm).pow_const 2).aestronglyMeasurable ?_
      refine ae_of_all _ fun z => ?_
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hB (X z)) 2
  have hfm : MemLp f 2 μ := sqrt_error_memLp hKm measurable_const hKi
  have hgm : MemLp g 2 μ := sqrt_error_memLp hX hY hcost
  have hfg : Integrable (fun z => f z * g z) μ := hfm.integrable_mul hgm
  have hgi {U : Ω → Fin d → ℝ} (hU : Measurable U) : Integrable (fun z => φ (U z)) μ := by
    obtain ⟨B, hB⟩ := hc.exists_bound_of_continuous hφ.continuous
    exact (integrable_const B).mono' (hφ.continuous.measurable.comp hU).aestronglyMeasurable
      (ae_of_all _ fun z => hB (U z))
  have hqswap (x y : Fin d → ℝ) : squaredError (y - x) 0 = squaredError x y := by
    unfold squaredError
    exact Finset.sum_congr rfl fun i _ => by simp [Pi.sub_apply]; ring
  have hp (z : Ω) : ‖φ (Y z) - φ (X z)‖ ≤ f z * g z + C * q z := by
    have hre := hr (X z) (Y z - X z)
    have hsize := pow_le_pow_left₀ (norm_nonneg _) (coordinate_norm_le_sqrt_squaredError (Y z - X z)) 2
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hsize
    have hsize' : ‖Y z - X z‖ ^ 2 ≤ squaredError (Y z - X z) 0 := by
      simpa [squaredError] using hsize
    rw [hqswap] at hsize'
    have hderiv := abs_test_derivative_le φ (X z) (Y z - X z)
    rw [hqswap] at hderiv
    change |fderiv ℝ φ (X z) (Y z - X z)| ≤ f z * g z at hderiv
    rw [show X z + (Y z - X z) = Y z by abel] at hre
    rw [Real.norm_eq_abs]
    calc
      _ ≤ |φ (Y z) - φ (X z) - fderiv ℝ φ (X z) (Y z - X z)| +
          |fderiv ℝ φ (X z) (Y z - X z)| :=
        (abs_add_le (φ (Y z) - φ (X z) - fderiv ℝ φ (X z) (Y z - X z))
          (fderiv ℝ φ (X z) (Y z - X z))).trans_eq' (by rw [sub_add_cancel])
      _ ≤ C * q z + f z * g z :=
        add_le_add (hre.trans (mul_le_mul_of_nonneg_left hsize' hC)) hderiv
      _ = _ := add_comm _ _
  have hbound := norm_integral_le_of_norm_le (hfg.add (hcost.const_mul C))
    (ae_of_all _ hp)
  have hcs : (∫ z, f z * g z ∂μ) ≤ Real.sqrt (∫ z, squaredError (K z) 0 ∂μ) *
      Real.sqrt (∫ z, q z ∂μ) := by
    have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ)
      Real.HolderConjugate.two_two (f := f) (g := g)
      (ae_of_all _ fun _ => Real.sqrt_nonneg _) (ae_of_all _ fun _ => Real.sqrt_nonneg _)
      (by simpa using hfm) (by simpa using hgm)
    have hf2 (z : Ω) : f z ^ 2 = squaredError (K z) 0 := Real.sq_sqrt (sqError_nonneg _ _)
    have hg2 (z : Ω) : g z ^ 2 = q z := Real.sq_sqrt (sqError_nonneg _ _)
    simp only [Real.rpow_two, hf2, hg2] at h
    simpa [Real.sqrt_eq_rpow] using h
  have hfmap : (∫ z, squaredError (K z) 0 ∂μ) = posteriorTestGradientEnergy (μ.map X) φ := by
    unfold posteriorTestGradientEnergy
    have hmg : Measurable (fun z : Fin d → ℝ => posteriorTestGradient φ z) :=
      measurable_pi_iff.mpr fun i => (posteriorTestGradient_contDiff φ hφ i).continuous.measurable
    exact (integral_map hX.aemeasurable (sqError_measurable hmg measurable_const).aestronglyMeasurable).symm
  rw [← integral_sub (hgi hY) (hgi hX), ← Real.norm_eq_abs]
  have hqi : Integrable q μ := hcost
  have hsum : (∫ z, f z * g z + C * q z ∂μ) =
      (∫ z, f z * g z ∂μ) + C * (∫ z, q z ∂μ) := by
    rw [integral_add hfg (hqi.const_mul C), integral_const_mul]
  change ‖∫ z, φ (Y z) - φ (X z) ∂μ‖ ≤ (∫ z, f z * g z + C * q z ∂μ) at hbound
  rw [hsum] at hbound
  rw [← hfmap]
  exact hbound.trans (add_le_add hcs le_rfl)

set_option maxHeartbeats 650000 in
/-- The compact-test inequality for the actual quadratic transport infimum.
Only finite cost is needed, since the estimate applies to approximating
couplings. -/
theorem abs_integral_test_sub_le_wasserstein (φ : (Fin d → ℝ) → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ξ ν : Measure (Fin d → ℝ))
      [IsProbabilityMeasure ξ] [IsProbabilityMeasure ν],
      squaredWassersteinCost ξ ν ≠ ⊤ →
      |(∫ y, φ y ∂ν) - ∫ x, φ x ∂ξ| ≤
        Real.sqrt (posteriorTestGradientEnergy ξ φ) * (rootWassersteinCost ξ ν).toReal +
          C * (squaredWassersteinCost ξ ν).toReal := by
  obtain ⟨C, hC, hφcouple⟩ := abs_integral_test_sub_le_coupling φ hφ hc
  refine ⟨C, hC, ?_⟩
  intro ξ ν _ _ hfin
  let cost := squaredWassersteinCost ξ ν
  let w := cost.toReal
  let A := Real.sqrt (posteriorTestGradientEnergy ξ φ)
  let q (p : (Fin d → ℝ) × (Fin d → ℝ)) := squaredError p.1 p.2
  have hq : Measurable q := sqError_measurable measurable_fst measurable_snd
  have hq0 : ∀ p, 0 ≤ q p := fun p => sqError_nonneg p.1 p.2
  have ha (ε : ℝ) (hε : 0 < ε) :
      |(∫ y, φ y ∂ν) - ∫ x, φ x ∂ξ| ≤ A * Real.sqrt (w + ε) + C * (w + ε) := by
    have hlt : cost < ENNReal.ofReal (w + ε) := calc
      cost = ENNReal.ofReal w := (ENNReal.ofReal_toReal hfin).symm
      _ < _ := (ENNReal.ofReal_lt_ofReal_iff (by dsimp [w]; positivity)).mpr (lt_add_of_pos_right _ hε)
    have he : ∃ π : {π : Measure ((Fin d → ℝ) × (Fin d → ℝ)) //
        IsProbabilityMeasure π ∧ π.map Prod.fst = ξ ∧ π.map Prod.snd = ν},
        (∫⁻ p, ENNReal.ofReal (q p) ∂π.val) < ENNReal.ofReal (w + ε) :=
      iInf_lt_iff.mp hlt
    obtain ⟨π, hπ⟩ := he
    haveI : IsProbabilityMeasure π.val := π.property.1
    have hqI : Integrable q π.val :=
      ⟨hq.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hq0)).mpr
        (hπ.trans ENNReal.ofReal_lt_top)⟩
    have hI : (∫ p, q p ∂π.val) ≤ w + ε := by
      have hcost := ofReal_integral_eq_lintegral_ofReal hqI (ae_of_all _ hq0)
      rw [← hcost] at hπ
      exact (ENNReal.ofReal_lt_ofReal_iff (by dsimp [w]; positivity)).mp hπ |>.le
    have ht := hφcouple π.val Prod.fst Prod.snd measurable_fst measurable_snd hqI
    have hf := integral_map (μ := π.val) measurable_fst.aemeasurable hφ.continuous.aestronglyMeasurable
    have hs := integral_map (μ := π.val) measurable_snd.aemeasurable hφ.continuous.aestronglyMeasurable
    rw [π.property.2.1] at hf
    rw [π.property.2.2] at hs
    rw [π.property.2.1, ← hf, ← hs] at ht
    exact ht.trans (add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hI) (Real.sqrt_nonneg _))
      (mul_le_mul_of_nonneg_left hI hC))
  rw [rootWassersteinCost_toReal]
  change |(∫ y, φ y ∂ν) - ∫ x, φ x ∂ξ| ≤ A * Real.sqrt w + C * w
  have hcont : Continuous (fun ε : ℝ => A * Real.sqrt (w + ε) + C * (w + ε)) := by fun_prop
  have hlim := (hcont.continuousAt : ContinuousAt _ (0 : ℝ)).continuousWithinAt
    (s := Set.Ioi 0)
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have hle := le_of_tendsto_of_tendsto tendsto_const_nhds hlim.tendsto (hpos.mono ha)
  simpa only [add_zero] using hle

/-- Any compact test with normalized limit exceeding its gradient norm
times `a` forces the normalized root transport cost eventually above `a`. -/
theorem eventually_rootWassersteinCost_div_ge_of_test
    (ξ : Measure (Fin d → ℝ)) [IsProbabilityMeasure ξ] (ν : ℝ → Measure (Fin d → ℝ))
    [hν : ∀ D, IsProbabilityMeasure (ν D)]
    (hfin : ∀ᶠ D in 𝓝[>] (0 : ℝ), squaredWassersteinCost ξ (ν D) ≠ ⊤)
    (φ : (Fin d → ℝ) → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    {a l : ℝ} (ha : 0 ≤ a) (hl : Real.sqrt (posteriorTestGradientEnergy ξ φ) * a < l)
    (htest : Tendsto (fun D => ((∫ y, φ y ∂(ν D)) - ∫ x, φ x ∂ξ) / D)
      (𝓝[>] (0 : ℝ)) (𝓝 l)) :
    ∀ᶠ D in 𝓝[>] (0 : ℝ), a ≤ (rootWassersteinCost ξ (ν D)).toReal / D := by
  obtain ⟨C, hC, hcouple⟩ := abs_integral_test_sub_le_wasserstein φ hφ hc
  let A := Real.sqrt (posteriorTestGradientEnergy ξ φ)
  let ε := (l - A * a) / 3
  have hε : 0 < ε := by dsimp [ε, A]; linarith only [hl]
  have he := (tendsto_order.1 htest).1 (l - ε) (by linarith only [hε])
  have hs : Tendsto (fun D : ℝ => C * D * a ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have hD0 : Tendsto (fun D : ℝ => D) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [mul_zero, zero_mul] using (hD0.const_mul C).mul_const (a ^ 2)
  have hpos : ∀ᶠ D : ℝ in 𝓝[>] 0, 0 < D := self_mem_nhdsWithin
  filter_upwards [hpos, hfin, he, (tendsto_order.1 hs).2 ε hε] with D hD hf htestD hsD
  letI := hν D
  let w := (rootWassersteinCost ξ (ν D)).toReal
  let b := w / D
  have hb0 : 0 ≤ b := div_nonneg ENNReal.toReal_nonneg hD.le
  have hw : w ^ 2 = (squaredWassersteinCost ξ (ν D)).toReal := by
    rw [show w = (rootWassersteinCost ξ (ν D)).toReal from rfl, rootWassersteinCost_toReal,
      Real.sq_sqrt ENNReal.toReal_nonneg]
  change a ≤ b
  by_contra! hba
  have htestub : ((∫ y, φ y ∂(ν D)) - ∫ x, φ x ∂ξ) / D ≤ A * b + C * D * b ^ 2 := by
    have hh := hcouple ξ (ν D) hf
    have hle : (∫ y, φ y ∂(ν D)) - ∫ x, φ x ∂ξ ≤
        A * w + C * (squaredWassersteinCost ξ (ν D)).toReal :=
      (le_abs_self ((∫ y, φ y ∂(ν D)) - ∫ x, φ x ∂ξ)).trans hh
    refine (div_le_div_of_nonneg_right hle hD.le).trans_eq ?_
    change (A * w + C * (squaredWassersteinCost ξ (ν D)).toReal) / D = _
    rw [← hw]
    dsimp only [b]
    field_simp
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hh : A * b + C * D * b ^ 2 ≤ A * a + C * D * a ^ 2 :=
    add_le_add (mul_le_mul_of_nonneg_left hba.le hA)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb0 hba.le 2) (mul_nonneg hC hD.le))
  change l - ε < _ at htestD
  have hbad := htestD.trans_le (htestub.trans hh)
  dsimp [ε, A] at hbad hsD
  linarith only [hbad, hsD, hl]

end
end InfoTheory.PaperProofs.RdpFisherWassersteinLaw
