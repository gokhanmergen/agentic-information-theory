import InfoTheory.PaperProofs.CantorMmseMidpointSupport.DimensionTransfer
import InfoTheory.PaperProofs.CantorMmseMidpointSupport.StrictRisk
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Topology

namespace InfoTheory.PaperProofs.CantorMmseMidpoint

noncomputable section

/-- The limiting profile in the ordinary SNR coordinate. -/
def cantorProfileReal (M : ℕ) (γ : ℝ) : ℝ := (cantorClusterProfile M γ).toReal

theorem cantorProfileReal_eq_logProfile {M : ℕ} (hM : 2 ≤ M) {ψ : ℝ → ℝ}
    (hp : WuVerduGaussianProfile M (fun γ => (mmse (cantorLaw M) γ).toReal)
      (lowerMmseDim (cantorLaw M)) (upperMmseDim (cantorLaw M)) ψ)
    {γ : ℝ} (hg : 0 < γ) : cantorProfileReal M γ = ψ (Real.log γ) := by
  rw [cantorProfileReal, cantorClusterProfile_eq_wuVerdu hM hp γ hg,
    ENNReal.toReal_ofReal (hp.2.1 _).1]

theorem cantorProfileReal_mem_Ioc {M : ℕ} (hM : 2 ≤ M) {γ : ℝ} (hg : 0 < γ) :
    cantorProfileReal M γ ∈ Ioc (0 : ℝ) 1 := by
  have hone := cantorClusterProfile_le_one (M := M) γ hg
  have hfin := ne_top_of_le_ne_top ENNReal.one_ne_top hone
  have h := ENNReal.toReal_mono hfin
    (scaled_finiteCantorLaw_le_clusterProfile hM 1 0 γ hg)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hg.le] at h
  have hpos := (finiteAtomicLaw_scaled_mmse_mem_Ioo
    (finiteCantorAtom M 1 0) (finiteCantorMass 1 0) (finiteCantorMass_pos 1 0)
    (finiteCantorMass_sum 1 0) (finiteCantorAtom_exists_ne hM (by decide : 0 < 1+0)) hg).1
  exact ⟨hpos.trans_le h, by simpa only [cantorProfileReal, ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top hone⟩

private theorem logProfile_continuous {M : ℕ} (hM : 2 ≤ M) {ψ : ℝ → ℝ}
    (hp : WuVerduGaussianProfile M (fun γ => (mmse (cantorLaw M) γ).toReal)
      (lowerMmseDim (cantorLaw M)) (upperMmseDim (cantorLaw M)) ψ)
    (hm : ContinuousOn (fun γ => (mmse (cantorLaw M) γ).toReal) (Ioi 0)) :
    Continuous ψ := by
  let t := 2*Real.log (M : ℝ)
  let f := logSnrMmse (fun γ => (mmse (cantorLaw M) γ).toReal)
  have hM' : (1 : ℝ) < M := by exact_mod_cast (show 1 < M by omega)
  have ht : 0 < t := mul_pos two_pos (Real.log_pos hM')
  let q : ℝ → ℝ := fun γ => (mmse (cantorLaw M) γ).toReal
  have hcomp : Continuous (q ∘ Real.exp) := by
    apply continuous_iff_continuousAt.mpr
    intro u
    have hq : ContinuousAt q (Real.exp u) :=
      hm.continuousAt (isOpen_Ioi.mem_nhds (Real.exp_pos u))
    exact hq.comp (f := Real.exp) Real.continuous_exp.continuousAt
  have hf : Continuous f := Real.continuous_exp.mul hcomp
  have hu (x : ℝ) : TendstoUniformlyOn (fun (k : ℕ) u => f ((k : ℝ)*t+u))
      ψ atTop (Icc (x-1) (x+1)) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro δ hd
    have he := Metric.tendsto_nhds.mp hp.2.2.1 δ hd
    obtain ⟨b,hb⟩ := eventually_atTop.mp he
    have hdiv : Tendsto (fun k : ℕ => (k : ℝ)*t+(x-1)) atTop atTop :=
      tendsto_atTop_add_const_right _ _ (Tendsto.atTop_mul_const ht tendsto_natCast_atTop_atTop)
    filter_upwards [hdiv.eventually_ge_atTop b] with k hk u hu
    have harg := hb ((k : ℝ)*t+u) (hk.trans (by linarith only [hu.1]))
    have hper : ψ ((k:ℝ)*t+u) = ψ u := by
      simpa only [add_comm ((k:ℝ)*t), nsmul_eq_mul] using (hp.1.nsmul k) u
    have ht' : |f ((k : ℝ)*t+u) - ψ u| < δ := by
      simpa only [Real.dist_eq, hper, sub_zero] using harg
    simpa only [Real.dist_eq, abs_sub_comm] using ht'
  apply continuous_iff_continuousAt.mpr
  intro x
  have hh := (hu x).continuousOn
    (Frequently.of_forall fun k => (hf.comp (continuous_const.add continuous_id)).continuousOn)
  exact hh.continuousAt (Icc_mem_nhds (by linarith) (by linarith))

/-- The normalized cluster tail is the exact truncated Gaussian
expectation in the first truncation estimate. -/
theorem scaled_clusterRiskTail_eq (γ W gap : ℝ) (hγ : 0 < γ) :
    ENNReal.ofReal γ * clusterRiskTail W gap (√γ) =
      ∫⁻ z in {z : ℝ | √γ*gap/2 ≤ |z|},
        ENNReal.ofReal ((2*|z|+√γ*W)^2) ∂gaussianReal 0 1 := by
  let s := √γ
  let A : Set ℝ := {z | s*gap/2 ≤ |z|}
  have hs : 0 < s := Real.sqrt_pos.mpr hγ
  have hA : MeasurableSet A := isClosed_le continuous_const continuous_abs |>.measurableSet
  have hcond (z : ℝ) : gap ≤ 2*|z|/s ↔ z ∈ A := by
    change gap ≤ 2*|z|/s ↔ s*gap/2 ≤ |z|
    rw [le_div_iff₀ hs, div_le_iff₀ two_pos, mul_comm gap, mul_comm |z|]
  have hscale (z : ℝ) : γ*(W+2*|z|/s)^2 = (2*|z|+s*W)^2 := by
    rw [← Real.sq_sqrt hγ.le]
    change s^2*(W+2*|z|/s)^2 = _
    field_simp
    ring
  change ENNReal.ofReal γ * clusterRiskTail W gap s =
    ∫⁻ z in A, ENNReal.ofReal ((2*|z|+s*W)^2) ∂gaussianReal 0 1
  unfold clusterRiskTail
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator hA]
  congr 1
  funext z
  by_cases hz : z ∈ A
  · rw [ite_eq_left ((hcond z).mpr hz), Set.indicator_of_mem hz,
      ← ENNReal.ofReal_mul hγ.le, hscale]
  · rw [ite_eq_right (fun h => hz ((hcond z).mp h)), mul_zero, Set.indicator_of_notMem hz]

/-- The log profile yields the continuity, period, uniform limit and log
average in Proposition 1 in ordinary SNR. The profile input is Wu and
Verdú, IEEE Trans. Inf. Theory 57(8), 2011, Theorems 4 and 16 and Appendix F,
Lemma 9. Positive-SNR continuity follows from Guo, Wu, Shamai and Verdú,
IEEE Trans. Inf. Theory 57(4), 2011, Proposition 7. Positivity of the limit
follows from the finite one-digit risk. -/
theorem cantor_profile_coordinates {M : ℕ} (hM : 3 ≤ M) {ψ : ℝ → ℝ}
    (hp : WuVerduGaussianProfile M (fun γ => (mmse (cantorLaw M) γ).toReal)
      (lowerMmseDim (cantorLaw M)) (upperMmseDim (cantorLaw M)) ψ)
    (hm : ContinuousOn (fun γ => (mmse (cantorLaw M) γ).toReal) (Ioi 0)) :
    let Φ := cantorProfileReal M
    ContinuousOn Φ (Ioi 0) ∧
    (∀ γ > 0, Φ γ ∈ Ioc 0 1 ∧ Φ (((M : ℝ)^2)*γ) = Φ γ) ∧
    TendstoUniformlyOn (fun (k : ℕ) γ =>
      (γ*((M : ℝ)^k)^2)*(mmse (cantorLaw M) (γ*((M : ℝ)^k)^2)).toReal)
      Φ atTop (Icc 1 ((M : ℝ)^2)) ∧
    (∫ γ in 1..((M : ℝ)^2), Φ γ/γ)/(2*Real.log (M : ℝ)) =
      Real.log 2/Real.log (M : ℝ) := by
  dsimp only
  have hM₂ : 2 ≤ M := by omega
  have hM₁ : (1 : ℝ) < M := by exact_mod_cast (show 1 < M by omega)
  have hM₀ : (0 : ℝ) < M := zero_lt_one.trans hM₁
  let t := 2*Real.log (M : ℝ)
  have ht : 0 < t := mul_pos two_pos (Real.log_pos hM₁)
  have hψ := logProfile_continuous hM₂ hp hm
  have heq γ (hγ : 0 < γ) := cantorProfileReal_eq_logProfile hM₂ hp hγ
  have hc : ContinuousOn (cantorProfileReal M) (Ioi 0) :=
    (hψ.comp_continuousOn (continuousOn_log.mono (fun _ hx => (mem_Ioi.mp hx).ne')))
      |>.congr (fun γ hg => heq γ hg)
  refine ⟨hc, fun γ hg => ⟨cantorProfileReal_mem_Ioc hM₂ hg, ?_⟩, ?_, ?_⟩
  · rw [heq _ (mul_pos (pow_pos hM₀ _) hg), heq _ hg, Real.log_mul (pow_ne_zero _ hM₀.ne') hg.ne',
      Real.log_pow, Nat.cast_ofNat, add_comm (2*Real.log (M : ℝ))]
    exact hp.1 (Real.log γ)
  · have hmap : MapsTo Real.log (Icc 1 ((M : ℝ)^2)) (Icc 0 t) := by
      intro γ hγ
      have hh := Real.log_le_log (zero_lt_one.trans_le hγ.1) hγ.2
      rw [Real.log_pow, Nat.cast_ofNat] at hh
      exact ⟨Real.log_nonneg hγ.1,hh⟩
    have hbase := (hp.2.2.2.1.comp Real.log).mono hmap
    apply (hbase.congr_right (fun γ hγ => (heq γ (zero_lt_one.trans_le hγ.1)).symm)).congr
    refine Eventually.of_forall fun k γ hg => ?_
    have hγ := zero_lt_one.trans_le hg.1
    have hE : Real.exp ((k : ℝ)*t+Real.log γ) = γ*((M : ℝ)^k)^2 := by
      rw [show (k : ℝ)*t+Real.log γ = ((k : ℝ)*Real.log (M : ℝ)) +
        ((k : ℝ)*Real.log (M : ℝ))+Real.log γ by dsimp [t]; ring,
        Real.exp_add, Real.exp_add, Real.exp_nat_mul, Real.exp_log hM₀, Real.exp_log hγ]
      ring
    dsimp only [t] at hE
    simp only [Function.comp_apply, logSnrMmse, hE]
  · have hC : ContinuousOn (fun γ => cantorProfileReal M γ/γ) (Real.exp '' uIcc 0 t) := by
      apply (hc.div continuousOn_id (fun x hx => (mem_Ioi.mp hx).ne')).mono
      rintro _ ⟨u, _,rfl⟩
      exact Real.exp_pos u
    have hs := intervalIntegral.integral_comp_mul_deriv'
      (fun x _ => Real.hasDerivAt_exp x) Real.continuous_exp.continuousOn hC
    have hExp : Real.exp t = (M : ℝ)^2 := by
      rw [show t = Real.log ((M : ℝ)^2) by unfold t; rw [Real.log_pow]; norm_num,
        Real.exp_log (pow_pos hM₀ _)]
    rw [Real.exp_zero,hExp] at hs
    have hh : (fun u : ℝ => ((fun γ => cantorProfileReal M γ/γ) ∘ Real.exp) u * Real.exp u) = ψ := by
      funext u
      simp only [Function.comp_apply, heq _ (Real.exp_pos _), Real.log_exp]
      exact div_mul_cancel₀ _ (Real.exp_ne_zero _)
    rw [hh] at hs
    rw [← hs]
    exact hp.2.2.2.2.2.2

/-- The range of the strictly positive-mass Cantor atoms has the
diameter in the fine-tail estimate, including a single atom when both
digit blocks are empty. -/
theorem finiteCantorAtom_diameter (M m r : ℕ) (hM : 1 ≤ M) :
    Metric.diam (Set.range (finiteCantorAtom M m r)) =
      (M : ℝ)^m-((M : ℝ)^r)⁻¹ := by
  let a := finiteCantorAtom M m r
  let d := ((M : ℝ)^r)⁻¹/2
  let D := (M : ℝ)^m
  let b : CantorDigitBlocks m r := (fun _ => false, fun _ => false)
  have ha : a b = d := by
    unfold a finiteCantorAtom
    change (∑ j : Fin m, ((M : ℝ)-1)*0*(M : ℝ)^j.val) +
      (∑ j : Fin r, ((M : ℝ)-1)*0/(M : ℝ)^(j.val+1)) + d = d
    simp
  obtain ⟨e,he,_⟩ := finiteCantorAtom_reflect M m r hM
  have he' : a (e b) = D-d := by
    change finiteCantorAtom M m r (e b) = _
    rw [he, show finiteCantorAtom M m r b = d from ha]
  have hmem : Set.range a ⊆ Icc d (D-d) := by
    rintro _ ⟨x,rfl⟩
    exact fine_cantorAtom_mem_Icc M m r hM x
  have hx : d ≤ D-d := by
    have hh := (hmem (mem_range_self b)).2
    rwa [ha] at hh
  have hwidth : (D-d)-d = (M : ℝ)^m-((M : ℝ)^r)⁻¹ := by dsimp [D,d]; ring
  rw [← hwidth]
  refine le_antisymm ?_ ?_
  · exact (Metric.diam_mono hmem isCompact_Icc.isBounded).trans_eq (Real.diam_Icc hx)
  · have h := Metric.dist_le_diam_of_mem (Set.finite_range a).isBounded
      (mem_range_self (e b)) (mem_range_self b)
    rwa [he',ha,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hx)] at h

end
end InfoTheory.PaperProofs.CantorMmseMidpoint
