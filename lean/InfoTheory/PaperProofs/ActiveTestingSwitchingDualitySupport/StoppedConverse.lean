module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.StoppedEpochLikelihood

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

/-- The exponential test of a real score controls its expectation on an
arbitrary event. A tangent to the exponential gives the conditional
Jensen inequality without requiring a regular conditional distribution. -/
theorem event_score_ge_log_mass_ratio {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {E : Set Ω}
    {S : Ω → ℝ} (hS : IntegrableOn S E μ) {q : ℝ} (hq : 0 < q)
    (hp : 0 < μ.real E)
    (hexp : (∫⁻ ω in E, ENNReal.ofReal (Real.exp (-S ω)) ∂μ) = ENNReal.ofReal q) :
    μ.real E * Real.log (μ.real E / q) ≤ ∫ ω in E, S ω ∂μ := by
  let p := μ.real E
  let u := q/p
  have hu : 0 < u := div_pos hq hp
  have hexpNonneg : 0 ≤ᵐ[μ.restrict E] (fun ω => Real.exp (-S ω)) :=
    ae_of_all _ fun _ => (Real.exp_pos _).le
  have hexpMeas : AEStronglyMeasurable (fun ω => Real.exp (-S ω)) (μ.restrict E) :=
    (Real.continuous_exp.comp continuous_neg).comp_aestronglyMeasurable hS.aestronglyMeasurable
  have hexpIntegrable : Integrable (fun ω => Real.exp (-S ω)) (μ.restrict E) := by
    refine ⟨hexpMeas, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hexpNonneg, hexp]
    exact ENNReal.ofReal_lt_top
  have hqIntegral : (∫ ω in E, Real.exp (-S ω) ∂μ) = q := by
    rw [integral_eq_lintegral_of_nonneg_ae hexpNonneg hexpMeas, hexp, ENNReal.toReal_ofReal hq.le]
  have hTang (ω : Ω) : u*(1-Real.log u-S ω) ≤ Real.exp (-S ω) := by
    calc
      _ = u*((-S ω-Real.log u)+1) := by ring
      _ ≤ u*Real.exp (-S ω-Real.log u) :=
        mul_le_mul_of_nonneg_left (by simpa [add_comm] using Real.add_one_le_exp (-S ω-Real.log u)) hu.le
      _ = _ := by rw [Real.exp_sub, Real.exp_log hu, ← mul_div_assoc, mul_comm u, mul_div_cancel_right₀ _ hu.ne']
  have hL : Integrable (fun ω => u*(1-Real.log u-S ω)) (μ.restrict E) :=
    ((integrable_const (1-Real.log u)).sub hS).const_mul u
  have hLe := integral_mono hL hexpIntegrable hTang
  have hconst : (μ.restrict E).real Set.univ = p := by
    rw [measureReal_def, Measure.restrict_apply_univ]
    rfl
  change (∫ ω, u*((1-Real.log u)-S ω) ∂μ.restrict E) ≤
    ∫ ω, Real.exp (-S ω) ∂μ.restrict E at hLe
  rw [integral_const_mul, integral_sub (integrable_const _) hS,
    integral_const, hconst, smul_eq_mul, hqIntegral] at hLe
  have hup : u*p = q := div_mul_cancel₀ _ hp.ne'
  rw [← hup] at hLe
  have hL' := le_of_mul_le_mul_left hLe hu
  have hlog : Real.log (p/q) = -Real.log u := by
    dsimp [u]
    rw [Real.log_div hp.ne' hq.ne', Real.log_div hq.ne' hp.ne']
    ring
  change p*Real.log (p/q) ≤ _
  rw [hlog]
  linarith only [hL']

namespace CausalTrace

universe u

variable {Ω A : Type*} {R Y : Type u} [MeasurableSpace Ω] [MeasurableSpace R]
  [MeasurableSpace Y] [MeasurableSpace A] [Countable A]

/-- The stopped log-likelihood expectation used on the terminal branch
of the macroscopic converse, with the finite-horizon exponential error
budget kept explicit. -/
theorem stopped_terminal_log_bound (trace : CausalTrace Ω R Y)
    (policy : CausalPolicy R Y A) (P Q : Kernel A Y) [IsMarkovKernel P] [IsMarkovKernel Q]
    (hPQ : ∀ a, P a ≪ Q a) (hQP : ∀ a, Q a ≪ P a)
    {μ ν : Measure Ω} [IsFiniteMeasure μ]
    (hμ : trace.HasCausalLaw μ policy P) (hν : trace.HasCausalLaw ν policy Q)
    (τ : Ω → ℕ) (E : Set Ω)
    (hE : ∀ n, MeasurableSet[trace.historySigma n] (E ∩ {ω | τ ω = n}))
    (hS : IntegrableOn (fun ω => policy.logLikelihood P Q (τ ω) (trace.atTime (τ ω) ω)) E μ)
    (hp : 0 < μ.real E) {g L ζ : ℝ}
    (hbudget : ν.real E ≤ Real.exp (-g*L+ζ)) :
    μ.real E*g*L - μ.real E*(ζ+Real.log (1/μ.real E)) ≤
      ∫ ω in E, policy.logLikelihood P Q (τ ω) (trace.atTime (τ ω) ω) ∂μ := by
  have : IsProbabilityMeasure (ν.map (trace.atTime 0)) := by
    rw [hν.map_atTime 0]
    infer_instance
  have : IsProbabilityMeasure ν :=
    Measure.isProbabilityMeasure_of_map (trace.measurable_atTime 0).aemeasurable
  have hfin : ν E ≠ ∞ := measure_ne_top _ _
  have hExp := trace.stopped_causal_likelihood policy P Q hPQ hQP hμ hν τ E hE
  have hνPos : 0 < ν E := by
    by_contra! hZero
    have hzero : ν E = 0 := le_antisymm hZero (zero_le : 0 ≤ ν E)
    let S (ω : Ω) := policy.logLikelihood P Q (τ ω) (trace.atTime (τ ω) ω)
    have hMeas : AEMeasurable (fun ω => ENNReal.ofReal (Real.exp (-S ω))) (μ.restrict E) :=
      (Real.continuous_exp.comp continuous_neg).measurable.ennreal_ofReal.comp_aemeasurable
        hS.aemeasurable
    have hAe : (fun ω => ENNReal.ofReal (Real.exp (-S ω))) =ᵐ[μ.restrict E] 0 :=
      (lintegral_eq_zero_iff' hMeas).mp (hExp.symm.trans hzero)
    have hFalse : ∀ᵐ _ω ∂μ.restrict E, False := hAe.mono fun ω hω =>
      (not_le_of_gt (Real.exp_pos (-S ω))) (ENNReal.ofReal_eq_zero.mp hω)
    have hnull : (μ.restrict E) Set.univ = 0 := by simpa [ae_iff] using hFalse
    apply hp.ne'
    rw [measureReal_def, ← Measure.restrict_apply_univ, hnull, ENNReal.toReal_zero]
  have hq : 0 < ν.real E := ENNReal.toReal_pos hνPos.ne' hfin
  have hQ : ν E = ENNReal.ofReal (ν.real E) := (ENNReal.ofReal_toReal hfin).symm
  have hRatio := event_score_ge_log_mass_ratio μ hS hq hp (hExp.symm.trans hQ)
  apply le_trans _ hRatio
  have hlog := Real.log_le_log hq hbudget
  rw [Real.log_exp] at hlog
  rw [Real.log_div one_ne_zero hp.ne', Real.log_one, Real.log_div hp.ne' hq.ne']
  nlinarith only [mul_le_mul_of_nonneg_left hlog hp.le]

end CausalTrace

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
