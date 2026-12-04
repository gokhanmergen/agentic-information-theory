module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.WeightedDeficit
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.MacroStopBranch

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

universe u

variable {Ω A J I : Type*} {R Y : Type u} [MeasurableSpace Ω] [MeasurableSpace R]
    [MeasurableSpace Y] [MeasurableSpace A] [Fintype A] [DecidableEq A]
    [MeasurableSingletonClass A] [Fintype J] [Fintype I]

/-- The mean absolute value on a rare event uses only the probability
of that event and a second moment under the original law. -/
theorem abs_setIntegral_reward_le {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ℝ}
    (hX : MemLp X 2 μ) (E : Set Ω) :
    (∫ ω in E, |X ω| ∂μ) ≤ Real.sqrt (μ.real E)*Real.sqrt (∫ ω, (X ω)^2 ∂μ) := by
  have hh : MemLp (fun ω => |X ω|) 2 μ := by simpa [Real.norm_eq_abs] using hX.norm
  have h := abs_setIntegral_le_sqrt_mass_mul_square hh E
  simpa only [abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _),sq_abs] using h

namespace CausalTrace

/-- The finite prefix samples only from actions whose dual constraints are
tight. Its expected sampling cost therefore differs from the benchmark
by the expected active shortfalls at its actual terminal time. -/
theorem fixed_prefix_mean_cost_identity (tr : CausalTrace Ω R Y) (policy : CausalPolicy R Y A)
    (P : Kernel A Y) (Q : J → Kernel A Y) [IsMarkovKernel P] [∀ j, IsMarkovKernel (Q j)]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hμ : tr.HasCausalLaw μ policy P)
    (τ : Ω → ℕ) (hτ : Measurable τ)
    (hτfinite : (∫⁻ ω, (τ ω : ℝ≥0∞) ∂μ) ≠ ∞)
    (hpredict : ∀ n, MeasurableSet[tr.historySigma n] {ω | n < τ ω})
    (support : Finset A) (hsupport : ∀ ω n, n < τ ω → tr.sampleAction policy n ω ∈ support)
    (s : A → ℝ) (ν : J → ℝ)
    (hSlack : ∀ a ∈ support, actionDualSlack P Q s ν a = 0) (Lthr : ℝ)
    (hMom : ∀ j a, Integrable (CausalPolicy.actionLogRatio P (Q j) a) (P a)) :
    let r (j : J) (ω : Ω) := Lthr-policy.logLikelihood P (Q j) (τ ω) (tr.atTime (τ ω) ω)
    let C := stoppedSum τ (fun n ω => s (tr.sampleAction policy n ω))
    (∀ j, Integrable (r j) μ) ∧ Integrable C μ ∧
      (∫ ω, C ω ∂μ) = Lthr*(∑ j, ν j)-∑ j, ν j*(∫ ω, r j ω ∂μ) := by
  dsimp only
  obtain ⟨hS,hC,hΔ,hCost⟩ := tr.stopped_causal_weighted_cost_identity policy P Q hμ hτ hτfinite
    hpredict s ν Lthr hMom
  dsimp only at hS hC hΔ hCost
  have hZero : stoppedSum τ (fun n ω => actionDualSlack P Q s ν (tr.sampleAction policy n ω)) =
      fun _ => (0:ℝ) := by
    funext ω
    unfold stoppedSum
    exact Finset.sum_eq_zero fun n hn => hSlack _ (hsupport ω n (Finset.mem_range.mp hn))
  rw [hZero, integral_zero,zero_add] at hCost
  refine ⟨fun j => (integrable_const Lthr).sub (hS j),hC,?_⟩
  have he (j : J) : (∫ ω, Lthr-policy.logLikelihood P (Q j) (τ ω) (tr.atTime (τ ω) ω) ∂μ) =
      -(∫ ω, policy.logLikelihood P (Q j) (τ ω) (tr.atTime (τ ω) ω)-Lthr ∂μ) := by
    rw [← integral_neg]
    congr 1
    funext ω
    ring
  simp_rw [he,mul_neg,Finset.sum_neg_distrib,sub_neg_eq_add]
  linarith only [hCost]

end CausalTrace

/-- Weighted terminal shortfalls are bounded by the expected canonical
overshoot on success plus the Cauchy--Schwarz error on fallback paths. -/
theorem fixed_prefix_weighted_shortfall_bound {μ : Measure Ω} [IsProbabilityMeasure μ]
    (success : Set Ω) (hSuccess : MeasurableSet success)
    (D : I → J → ℝ) (ν : J → ℝ) (θ : I → Ω → ℝ) (r : J → Ω → ℝ)
    (hD : ∀ a j, 0 ≤ D a j) (hν : ∀ j, 0 ≤ ν j)
    (hθ : ∀ a, Integrable (θ a) μ) (hLp : ∀ j, MemLp (r j) 2 μ)
    (hShort : ∀ j ω, r j ω = ∑ a, D a j*θ a ω) :
    -(∑ j, ν j*(∫ ω, r j ω ∂μ)) ≤
      (∑ j, ν j*∑ a, D a j * (∫ ω in success, |θ a ω| ∂μ)) +
        Real.sqrt (μ.real successᶜ)*∑ j, ν j*Real.sqrt (∫ ω, (r j ω)^2 ∂μ) := by
  rw [← Finset.sum_neg_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j hj
  rw [← mul_neg, mul_left_comm (Real.sqrt _) (ν j), ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (hν j)
  have hInt := (hLp j).integrable (by norm_num)
  have hSplit := integral_add_compl hSuccess hInt
  have hOn : -(∫ ω in success, r j ω ∂μ) ≤ ∑ a, D a j*(∫ ω in success, |θ a ω| ∂μ) := by
    rw [← integral_neg]
    have hInt' : IntegrableOn (fun ω => ∑ a, D a j*|θ a ω|) success μ :=
      (integrable_finsetSum _ fun a _ => (hθ a).abs.const_mul _).integrableOn
    calc
      _ ≤ ∫ ω in success, ∑ a, D a j*|θ a ω| ∂μ := by
        apply integral_mono hInt.neg.integrableOn hInt'
        intro ω
        change -(r j ω) ≤ ∑ a, D a j*|θ a ω|
        rw [hShort, ← Finset.sum_neg_distrib]
        exact Finset.sum_le_sum fun a _ => by
          rw [← mul_neg]
          exact mul_le_mul_of_nonneg_left (neg_le_abs _) (hD a j)
      _ = _ := by
        rw [integral_finsetSum _ (fun a _ => ((hθ a).abs.const_mul _).integrableOn)]
        simp_rw [integral_const_mul]
  have hOff : -(∫ ω in successᶜ, r j ω ∂μ) ≤
      Real.sqrt (μ.real successᶜ)*Real.sqrt (∫ ω, (r j ω)^2 ∂μ) :=
    (neg_le_abs _).trans (abs_setIntegral_le_sqrt_mass_mul_square (hLp j) _)
  linarith only [hSplit,hOn,hOff]

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
