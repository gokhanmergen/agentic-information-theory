import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.RdpPosteriorTilt
import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.RdpOneDimensionalTransport

/-!
# The scalar Gibbs posterior barycenter of an RDP minimizer
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace InfoTheory.PaperProofs.RdpFisherWassersteinLaw

noncomputable section

private abbrev Line := Fin 1 → ℝ
private abbrev Joint := Line × Line

private abbrev scalar (x : Line) : ℝ := x 0

/-- The common support and pairwise likelihood ratios of the
one-dimensional Gibbs kernel in Theorem 4. -/
def HasScalarGibbsPosteriors (π : Measure Joint) [IsProbabilityMeasure π]
    (lam : ℝ) : Prop :=
  let ξ := π.map (scalar ∘ Prod.fst)
  let μ := π.map Prod.snd
  let κ := condDistrib (scalar ∘ Prod.fst) Prod.snd π
  (∀ᵐ y ∂μ, (κ y).support = ξ.support) ∧
    ∀ᵐ z : Line × Line ∂μ.prod μ, scalar z.1 < scalar z.2 →
      IsScalarExponentialTilt (κ z.1) (κ z.2) (2*lam*(scalar z.2-scalar z.1))

/-- The McCann law is the pushforward of the actual quadratic optimal
plan by the weighted linear interpolation map. -/
def squaredTransportInterpolation (θ : ℝ) (π : Measure Joint) : Measure Line :=
  π.map (fun z => (1-θ) • z.1 + θ • z.2)

private theorem sq_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {u v : Ω → Line} (hu : ∀ i, MemLp (fun x => u x i) 2 μ)
    (hv : ∀ i, MemLp (fun x => v x i) 2 μ) :
    Integrable (fun x => squaredError (u x) (v x)) μ :=
  integrable_finsetSum _ fun i _ => ((hu i).sub (hv i)).integrable_sq

set_option maxHeartbeats 950000 in
/-- The one-dimensional conclusion of Theorem 4. A version of the
actual conditional mean is strictly increasing on a set of full
reconstruction measure. The reproduction is the exact displacement
interpolation between the source and this posterior-mean law. -/
theorem rdp_scalar_gibbs_barycenter
    (hOT : SantambrogioQuadraticMonotoneSupport)
    (ξ : Measure Line) [IsProbabilityMeasure ξ]
    (π : Measure Joint) [IsProbabilityMeasure π] (hf : π.map Prod.fst = ξ)
    (hξ : ∀ i, MemLp (fun x : Line => x i) 2 ξ)
    (hy : ∀ i, MemLp (fun z : Joint => z.2 i) 2 π)
    (hnd : ∀ m : ℝ, ξ.map scalar ≠ Measure.dirac m)
    {lam ν : ℝ} (hlam : 0 < lam) (hν : 0 ≤ ν)
    (hopt : IsRdpLagrangianMinimizer lam ν ξ π)
    {T : Line → Line} (hT : Measurable T)
    (hoptT : IsQuadraticOptimalPlan (π.map Prod.snd) ξ
      ((π.map Prod.snd).map (fun y => (y,T y))))
    (hGibbs : HasScalarGibbsPosteriors π lam) :
    ∃ m : Line → Line, Measurable m ∧
      (fun z => m z.2) =ᵐ[π] reconstructionPosteriorMean π Prod.fst Prod.snd ∧
      (∃ A : Set Line, (∀ᵐ y ∂π.map Prod.snd, y ∈ A) ∧ StrictMonoOn m A) ∧
      ∃ γ : Measure Joint, IsQuadraticOptimalPlan ξ ((π.map Prod.snd).map m) γ ∧
        π.map Prod.snd = squaredTransportInterpolation (lam / (lam+ν)) γ := by
  let μ := π.map Prod.snd
  let ξ₁ := π.map (scalar ∘ Prod.fst)
  let source : Joint → ℝ := scalar ∘ Prod.fst
  let κ := condDistrib source Prod.snd π
  let m (y : Line) (_ : Fin 1) := ∫ x, x ∂κ y
  have hh : ξ₁ = ξ.map scalar := by
    rw [← hf, Measure.map_map (measurable_pi_apply 0) measurable_fst]
  have hsource : Measurable source := (measurable_pi_apply 0).comp measurable_fst
  haveI : IsProbabilityMeasure ξ₁ :=
    (Measure.isProbabilityMeasure_map_iff hsource.aemeasurable).mpr inferInstance
  haveI : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr inferInstance
  haveI (y : Line) : IsProbabilityMeasure (κ y) := by unfold κ; infer_instance
  have hx (i : Fin 1) : MemLp (fun z : Joint => z.1 i) 2 π :=
    (hξ i).comp_measurePreserving ⟨measurable_fst,hf⟩
  have hxi : Integrable source π := (hx 0).integrable (by norm_num)
  have hm : Measurable m := by
    apply measurable_pi_iff.mpr
    intro i
    exact (stronglyMeasurable_id.integral_kernel (κ := κ)).measurable
  have hC : (fun z : Joint => m z.2) =ᵐ[π] reconstructionPosteriorMean π Prod.fst Prod.snd := by
    have he (i : Fin 1) : (fun z : Joint => m z.2 i) =ᵐ[π]
        fun z => reconstructionPosteriorMean π Prod.fst Prod.snd z i := by
      have he' := (condExp_ae_eq_integral_condDistrib measurable_snd hsource.aemeasurable
        (f := (id : ℝ → ℝ)) stronglyMeasurable_id hxi).symm
      simpa [m,κ,source,scalar,Function.comp_apply,reconstructionPosteriorMean,
        Subsingleton.elim i (0 : Fin 1)] using he'
    filter_upwards [(ae_all_iff.mpr he)] with z hz
    exact funext hz
  have hmp (i : Fin 1) : MemLp (fun y => m y i) 2 μ := by
    apply (memLp_map_measure_iff ((measurable_pi_apply i).comp hm).aestronglyMeasurable
      measurable_snd.aemeasurable).mpr
    apply ((hx i).condExp (m := MeasurableSpace.comap Prod.snd inferInstance) (by norm_num)).ae_eq
    exact hC.symm.mono fun z hz => congrFun hz i
  have hI : ∀ᵐ y ∂μ, Integrable (id : ℝ → ℝ) (κ y) := by
    let F (z : Joint) := (z.2, source z)
    have hF : Measurable F := measurable_snd.prodMk hsource
    have hi : Integrable (fun q : Line × ℝ => q.2) (π.map F) :=
      (integrable_map_measure measurable_snd.aestronglyMeasurable hF.aemeasurable).mpr hxi
    have he := (measurable_snd.aestronglyMeasurable.ae_integrable_condDistrib_map_iff
      (μ := π) (X := Prod.snd) (Y := source) measurable_snd.aemeasurable hsource.aemeasurable).mpr hi
    exact he.1
  have hGsupport : ∀ᵐ y ∂μ, (κ y).support = ξ₁.support := hGibbs.1
  have hGtilt : ∀ᵐ z : Line × Line ∂μ.prod μ, scalar z.1 < scalar z.2 →
      IsScalarExponentialTilt (κ z.1) (κ z.2) (2*lam*(scalar z.2-scalar z.1)) := hGibbs.2
  have hScalar : Function.Injective scalar := by
    intro x y he
    ext i
    simpa only [Subsingleton.elim i (0 : Fin 1)] using he
  obtain ⟨y₀,hrow⟩ := exponential_tilt_family_reference μ κ scalar hScalar lam hGtilt
  let B : Set Line := {y | Integrable (id : ℝ → ℝ) (κ y) ∧
    (κ y).support = ξ₁.support ∧
    IsScalarExponentialTilt (κ y₀) (κ y) (2*lam*(scalar y-scalar y₀))}
  have hBa : ∀ᵐ y ∂μ, y ∈ B := hI.and (hGsupport.and hrow)
  have hMono : StrictMonoOn m B := by
    intro x hxB y hyB hxy
    have hscalar : scalar x < scalar y :=
      lt_of_le_of_ne ((le_of_lt hxy) 0) (fun h => hxy.ne (hScalar h))
    obtain ⟨hxi,hxS,hxG⟩ := hxB
    obtain ⟨hyi,_,hyG⟩ := hyB
    have hn (c : ℝ) : κ x ≠ Measure.dirac c := by
      intro he
      have hsub : (κ x).support ⊆ {c} :=
        (κ x).support_subset_of_isClosed isClosed_singleton (by rw [he]; simp)
      have hAE : ∀ᵐ v ∂ξ₁, v ∈ (κ x).support := by
        rw [hxS]
        exact ξ₁.support_mem_ae
      apply hnd c
      rw [← hh]
      exact eq_dirac_of_ae_eq ξ₁ (hAE.mono fun v hv => hsub hv)
    have he := hxG.symm.trans hyG
    rw [show -(2*lam*(scalar x-scalar y₀)) + 2*lam*(scalar y-scalar y₀) =
      2*lam*(scalar y-scalar x) by ring] at he
    obtain ⟨b,hb,heq⟩ := he
    have h := mean_lt_of_strict_exponential_tilt (κ x) (κ y) hn hxi hyi
      (mul_pos (by positivity) (sub_pos.mpr hscalar)) hb heq
    exact lt_of_le_of_ne (fun _ => h.le) (fun e => h.ne (congrFun e 0))
  have hTmap := quadraticOptimalPlan_map_targets hT hoptT
  have hcostT := squared_transport_cost_finite_of_coupling π Prod.snd Prod.fst measurable_snd
    measurable_fst (sq_integrable hy hx)
  rw [hf] at hcostT
  obtain ⟨A,hAa,hMonoT⟩ := quadraticMap_monotoneOn_ae hOT μ ξ hT hcostT hoptT
  let γ := μ.map (fun y => (T y,m y))
  have hmG : Measurable (fun y => (T y, m y)) := hT.prodMk hm
  have hγp : IsProbabilityMeasure γ :=
    (Measure.isProbabilityMeasure_map_iff hmG.aemeasurable).mpr inferInstance
  have hγ₁ : γ.map Prod.fst = ξ := by unfold γ; rwa [Measure.map_map measurable_fst hmG]
  have hγ₂ : γ.map Prod.snd = μ.map m := by unfold γ; rw [Measure.map_map measurable_snd hmG]; rfl
  have hTm (i : Fin 1) : MemLp (fun y => T y i) 2 μ :=
    (hξ i).comp_measurePreserving ⟨hT,hTmap⟩
  have hfin := squared_transport_cost_finite_of_coupling μ T m hT hm (sq_integrable hTm hmp)
  rw [hTmap] at hfin
  have hAB : ∀ᵐ y ∂μ, y ∈ A ∩ B := hAa.and hBa
  have hγ : IsQuadraticOptimalPlan ξ (μ.map m) γ := (hOT ξ (μ.map m) γ hγp hγ₁ hγ₂ hfin).mpr
    (comonotone_map_hasMonotoneLineSupport μ T m hT hm (A ∩ B) hAB
      (hMonoT.mono Set.inter_subset_left) (hMono.monotoneOn.mono Set.inter_subset_right))
  refine ⟨m,hm,hC,⟨B,hBa,hMono⟩,γ,hγ,?_⟩
  have hEL := rdp_lagrangian_barycenter_stationarity ξ π hf hξ hy hlam hν hopt hT hoptT
  let θ := lam/(lam+ν)
  let Bary (z : Joint) := (1-θ) • z.1 + θ • z.2
  have hBm : Measurable Bary := by
    unfold Bary
    exact (measurable_fst.const_smul (1-θ)).add (measurable_snd.const_smul θ)
  have hEq : ∀ᵐ z : Joint ∂π, z.2 = Bary (T z.2,m z.2) := by
    have hcoeff : 1 - θ = ν / (lam+ν) := by
      unfold θ
      field_simp [(add_pos_of_pos_of_nonneg hlam hν).ne'] <;> ring
    filter_upwards [hEL,hC] with z hE hC'
    calc
      z.2 = θ • reconstructionPosteriorMean π Prod.fst Prod.snd z +
          (ν/(lam+ν)) • T z.2 := hE
      _ = Bary (T z.2,m z.2) := by rw [← hC']; simp only [Bary, hcoeff, add_comm]
  change μ = γ.map Bary
  rw [show γ = μ.map (fun y => (T y,m y)) from rfl, Measure.map_map hBm hmG]
  unfold μ
  rw [Measure.map_map (hBm.comp hmG) measurable_snd]
  exact Measure.map_congr hEq

end
end InfoTheory.PaperProofs.RdpFisherWassersteinLaw
