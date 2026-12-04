module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.MacroContinuationBudgets
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.MacroConverseBounds
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.StoppedConverse

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal BigOperators

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

private theorem abs_setIntegral_le_sqrt_mass_mul_square {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ)
    (E : Set Ω) :
    |∫ ω in E, X ω ∂μ| ≤ Real.sqrt (μ.real E) * Real.sqrt (∫ ω, (X ω)^2 ∂μ) := by
  have hX' : MemLp X 2 (μ.restrict E) := hX.mono_measure Measure.restrict_le_self
  have hone : MemLp (fun _ : Ω => (1 : ℝ)) 2 (μ.restrict E) := memLp_const _
  have htwo : (2 : ℝ).HolderConjugate 2 :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have h := integral_mul_norm_le_Lp_mul_Lq (μ := μ.restrict E) htwo
    (by simpa using hX') (by simpa using hone)
  have hle : (∫ ω in E, ‖X ω‖ ∂μ) ≤
      Real.sqrt (∫ ω in E, (X ω)^2 ∂μ) * Real.sqrt (μ.real E) := by
    simpa only [norm_one, mul_one, Real.rpow_two, Real.norm_eq_abs, sq_abs, one_pow, ← Real.sqrt_eq_rpow,
      integral_const, measureReal_restrict_apply_univ, smul_eq_mul] using h
  calc
    _ ≤ ∫ ω in E, ‖X ω‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ _ := hle.trans (by
      rw [mul_comm]
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      apply Real.sqrt_le_sqrt
      exact setIntegral_le_integral hX.integrable_sq (ae_of_all _ fun _ => sq_nonneg _))

namespace CausalTrace

universe u

variable {Ω A : Type*} {R Y : Type u} [MeasurableSpace Ω] [MeasurableSpace R]
  [MeasurableSpace Y] [MeasurableSpace A] [Fintype A] [MeasurableSingletonClass A]

/-- The retained stop branch of the macroscopic converse. The dwell
expectation is evaluated under one common prefix law, and a correct
terminal decision supplies the pairwise KL requirement. -/
theorem initialRunExit_terminal_dwell (tr : CausalTrace Ω R Y)
    (policy : CausalPolicy R Y A) (P_ref P Q : Kernel A Y)
    [IsMarkovKernel P_ref] [IsMarkovKernel P] [IsMarkovKernel Q]
    {μ_ref μ ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ_ref]
    (href : tr.HasCausalLaw μ_ref policy P_ref)
    (hμ : tr.HasCausalLaw μ policy P) (hν : tr.HasCausalLaw ν policy Q)
    (hPQ : ∀ b, P b ≪ Q b) (hQP : ∀ b, Q b ≪ P b)
    (hL2 : ∀ b, MemLp (llr (P b) (Q b)) 2 (P b))
    {v : ℝ} (hv : 0 ≤ v) (hVar : ∀ b, variance (llr (P b) (Q b)) (P b) ≤ v)
    (τ : Ω → ℕ) (hτ : ∀ n, MeasurableSet[tr.historySigma n] {ω | τ ω = n})
    (hτI : Integrable (fun ω => (τ ω : ℝ)) μ) (a : A) (ha : P_ref a = P a)
    {E E_correct : Set Ω} (hsub : E_correct ⊆ E)
    (hE : ∀ n, MeasurableSet[tr.historySigma n] (E ∩ {ω | tr.initialRunExit policy τ a ω = n}))
    (hEc : ∀ n, MeasurableSet[tr.historySigma n] (E_correct ∩ {ω | tr.initialRunExit policy τ a ω = n}))
    {η ε g L ζ V : ℝ} (hη : 0 < η) (hMass : η ≤ μ_ref.real E)
    (hε₀ : 0 ≤ ε) (hε : ε ≤ η/2) (hError : μ.real (E \ E_correct) ≤ ε)
    (hg₀ : 0 ≤ g) (hg₁ : g ≤ 1) (hL : 0 < L) (hζ : 0 ≤ ζ)
    (hbudget : ν.real E_correct ≤ Real.exp (-g*L+ζ))
    (hV : v * (∫ ω, (tr.initialRunExit policy τ a ω : ℝ) ∂μ) ≤ V) :
    let p₀ := μ_ref.real E
    let σ := tr.initialRunExit policy τ a
    g-ε/p₀-(ζ+Real.log (2/η))/L-(Real.sqrt p₀*Real.sqrt V)/(p₀*L) ≤
      ((∫ ω in E, (σ ω : ℝ) ∂μ_ref)/(p₀*L)) *
        (InformationTheory.klDiv (P a) (Q a)).toReal := by
  dsimp only
  let p₀ := μ_ref.real E
  let p := μ.real E_correct
  let σ := tr.initialRunExit policy τ a
  let S := fun ω => policy.logLikelihood P Q (σ ω) (tr.atTime (σ ω) ω)
  let D := (InformationTheory.klDiv (P a) (Q a)).toReal
  let X := fun ω => S ω - (σ ω : ℝ)*D
  have hm : μ E = μ_ref E :=
    (tr.initialRunExit_same_law policy P_ref P ha href hμ τ E hE).symm
  have hmR : μ.real E = p₀ := congrArg ENNReal.toReal hm
  have hpLower : p₀ - ε ≤ p := by
    have heq : E = E_correct ∪ (E \ E_correct) := by
      ext ω
      constructor
      · intro he
        by_cases h : ω ∈ E_correct
        · exact Or.inl h
        · exact Or.inr ⟨he,h⟩
      · exact fun h => h.elim (fun hx => hsub hx) And.left
    have h := measureReal_union_le (μ := μ) E_correct (E \ E_correct)
    rw [← heq,hmR] at h
    linarith only [h,hError]
  have hpUpper : p ≤ p₀ := (measureReal_mono hsub).trans_eq hmR
  have hpPos : 0 < p := by
    linarith only [hη, hMass, hpLower, hε]
  have hp₀₁ : p₀ ≤ 1 := by
    change μ_ref.real E ≤ _
    exact (measureReal_mono (Set.subset_univ E)).trans_eq (by simp)
  obtain ⟨hSI,hX,hVarX⟩ :=
    tr.initialRunExit_llr_memLp policy P Q hμ hPQ hL2 hv hVar τ hτ hτI a
  have hMσ := tr.measurable_initialRunExit policy τ a hτ
  have hσI : Integrable (fun ω => (σ ω : ℝ)) μ := hτI.mono'
    ((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp hMσ).aestronglyMeasurable
    (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast tr.initialRunExit_le_stop policy τ a ω)
  have hT := (tr.initialRunExit_setIntegral_nonneg_eq policy P_ref P τ a ha href hμ hMσ hE
    (fun n _ => (n : ℝ)) (fun _ => measurable_const) (fun n _ => Nat.cast_nonneg n)
    hσI.integrableOn).2
  have hlog := tr.stopped_terminal_log_bound policy P Q hPQ hQP hμ hν σ E_correct hEc
    hSI.integrableOn hpPos hbudget
  have hD : 0 ≤ D := ENNReal.toReal_nonneg
  have hfluct : (∫ ω in E_correct, X ω ∂μ) ≤ Real.sqrt p₀ * Real.sqrt V := by
    calc
      _ ≤ |∫ ω in E_correct, X ω ∂μ| := le_abs_self _
      _ ≤ _ := abs_setIntegral_le_sqrt_mass_mul_square hX _
      _ ≤ _ := mul_le_mul (Real.sqrt_le_sqrt hpUpper)
        (Real.sqrt_le_sqrt (hVarX.trans hV)) (Real.sqrt_nonneg _)
        (Real.sqrt_nonneg _)
  have hSsplit : (∫ ω in E_correct, S ω ∂μ) =
      (∫ ω in E_correct, (σ ω : ℝ) ∂μ)*D + ∫ ω in E_correct, X ω ∂μ := by
    have hfun : S = fun ω => (σ ω : ℝ)*D + X ω := by
      funext ω
      dsimp only [X]
      ring
    rw [hfun, integral_add (hσI.mul_const D).integrableOn
      (hX.integrable (by norm_num)).integrableOn, integral_mul_const]
  have hterm : p*g*L-p*(ζ+Real.log (1/p)) ≤
      (∫ ω in E, (σ ω : ℝ) ∂μ_ref)*D + Real.sqrt p₀*Real.sqrt V := by
    apply hlog.trans
    change (∫ ω in E_correct, S ω ∂μ) ≤ _
    rw [hSsplit, hT]
    exact add_le_add (mul_le_mul_of_nonneg_right
      (setIntegral_mono_set hσI.integrableOn (ae_of_all _ fun _ => Nat.cast_nonneg _) hsub.eventuallySubset) hD) hfluct
  exact terminal_branch_normalized_requirement hη hMass hp₀₁ hε₀ hε hpLower hpUpper
    hg₀ hg₁ hL hζ hterm

end CausalTrace

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
