module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.StoppedLikelihood
public import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
public import Mathlib.Probability.Kernel.Composition.WithDensity
public import Mathlib.Probability.Kernel.RadonNikodym

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

universe u

/-- A finite observation history consists of the policy's initial seed and
the observations in chronological order. -/
def CausalHistory (R Y : Type u) : ℕ → Type u
  | 0 => R
  | n + 1 => CausalHistory R Y n × Y

instance instMeasurableSpaceCausalHistory {R Y : Type u} [mR : MeasurableSpace R] [mY : MeasurableSpace Y] :
    (n : ℕ) → MeasurableSpace (CausalHistory R Y n)
  | 0 => mR
  | n + 1 => (@instMeasurableSpaceCausalHistory R Y mR mY n).prod mY

/-- A common initial random seed and predictable actions for every sample.
A hypothesis changes only the kernel generating the observations. -/
structure CausalPolicy (R Y : Type u) (A : Type*) [MeasurableSpace R] [MeasurableSpace Y]
    [MeasurableSpace A] where
  seed : Measure R
  seed_probability : IsProbabilityMeasure seed
  next : (n : ℕ) → CausalHistory R Y n → A
  next_measurable : ∀ n, Measurable (next n)

namespace CausalPolicy

variable {R Y : Type u} {A : Type*} [MeasurableSpace R] [MeasurableSpace Y] [MeasurableSpace A]

noncomputable section

/-- The law of the seed and first `n` samples under the observation kernel. -/
def historyLaw (policy : CausalPolicy R Y A) (P : Kernel A Y) :
    (n : ℕ) → Measure (CausalHistory R Y n)
  | 0 => policy.seed
  | n + 1 => historyLaw policy P n ⊗ₘ P.comap (policy.next n) (policy.next_measurable n)

instance instIsProbabilityMeasureHistoryLaw (policy : CausalPolicy R Y A) (P : Kernel A Y) [IsMarkovKernel P] :
    ∀ n, IsProbabilityMeasure (policy.historyLaw P n)
  | 0 => policy.seed_probability
  | n + 1 => by
      change IsProbabilityMeasure (policy.historyLaw P n ⊗ₘ
        P.comap (policy.next n) (policy.next_measurable n))
      have := instIsProbabilityMeasureHistoryLaw policy P n
      infer_instance

variable [Countable A]

/-- A jointly measurable representative of the single-sample log-likelihood
ratio. For each action it agrees with Mathlib's measure-level ratio. -/
def actionLogRatio (P Q : Kernel A Y) [IsFiniteKernel P] [IsFiniteKernel Q]
    (a : A) (y : Y) : ℝ := Real.log ((P.rnDeriv Q a y).toReal)

theorem measurable_actionLogRatio (P Q : Kernel A Y) [IsFiniteKernel P] [IsFiniteKernel Q] :
    Measurable (Function.uncurry (actionLogRatio P Q)) :=
  (Kernel.measurable_rnDeriv P Q).ennreal_toReal.log

theorem actionLogRatio_eq_llr (P Q : Kernel A Y) [IsFiniteKernel P] [IsFiniteKernel Q]
    (a : A) (h : P a ≪ Q a) :
    actionLogRatio P Q a =ᵐ[P a] llr (P a) (Q a) := by
  filter_upwards [h.ae_le (Kernel.rnDeriv_eq_rnDeriv_measure (κ := P) (η := Q) (a := a))]
    with y hy using by simp [actionLogRatio, llr, hy]

private theorem reverse_action_density (P Q : Kernel A Y) [IsMarkovKernel P] [IsMarkovKernel Q]
    (hPQ : ∀ a, P a ≪ Q a) (hQP : ∀ a, Q a ≪ P a) (a : A) :
    Q a = (P a).withDensity (fun y => ENNReal.ofReal (Real.exp (-actionLogRatio P Q a y))) := by
  rw [← Measure.withDensity_rnDeriv_eq _ _ (hQP a)]
  apply withDensity_congr_ae
  filter_upwards [actionLogRatio_eq_llr P Q a (hPQ a),
    exp_neg_llr (hPQ a), Measure.rnDeriv_ne_top (Q a) (P a)] with y h₁ h₂ h₃
  rw [h₁, h₂, ENNReal.ofReal_toReal h₃]

private theorem measurable_step_density (policy : CausalPolicy R Y A) (P Q : Kernel A Y)
    [IsMarkovKernel P] [IsMarkovKernel Q] (n : ℕ) :
    Measurable (Function.uncurry (fun (x : CausalHistory R Y n) (y : Y) =>
      ENNReal.ofReal (Real.exp (-actionLogRatio P Q (policy.next n x) y)))) := by
  have ha : Measurable (fun p : CausalHistory R Y n × Y => (policy.next n p.1, p.2)) :=
    ((policy.next_measurable n).comp measurable_fst).prodMk measurable_snd
  exact (((measurable_actionLogRatio P Q).comp ha).neg.exp.ennreal_ofReal)

/-- The accumulated log-likelihood ratio, with no contribution from the
hypothesis-independent initial seed. -/
def logLikelihood (policy : CausalPolicy R Y A) (P Q : Kernel A Y)
    [IsMarkovKernel P] [IsMarkovKernel Q] : (n : ℕ) → CausalHistory R Y n → ℝ
  | 0 => fun _ => 0
  | n + 1 => fun p => logLikelihood policy P Q n p.1 + actionLogRatio P Q (policy.next n p.1) p.2

theorem measurable_logLikelihood (policy : CausalPolicy R Y A) (P Q : Kernel A Y)
    [IsMarkovKernel P] [IsMarkovKernel Q] :
    ∀ n, Measurable (policy.logLikelihood P Q n)
  | 0 => measurable_const
  | n + 1 => by
      change Measurable (fun p : CausalHistory R Y n × Y =>
        policy.logLikelihood P Q n p.1 + actionLogRatio P Q (policy.next n p.1) p.2)
      exact ((measurable_logLikelihood policy P Q n).comp measurable_fst).add
        ((measurable_actionLogRatio P Q).comp
          (((policy.next_measurable n).comp measurable_fst).prodMk measurable_snd))

/-- Exact causal likelihood factorization with a predictable action at each
step. This applies to arbitrary measurable observations and initial seeds. -/
theorem historyLaw_withDensity (policy : CausalPolicy R Y A) (P Q : Kernel A Y)
    [IsMarkovKernel P] [IsMarkovKernel Q] (hPQ : ∀ a, P a ≪ Q a) (hQP : ∀ a, Q a ≪ P a)
    (n : ℕ) :
    policy.historyLaw Q n = (policy.historyLaw P n).withDensity
      (fun x => ENNReal.ofReal (Real.exp (-policy.logLikelihood P Q n x))) := by
  induction n with
  | zero =>
      simp only [historyLaw, logLikelihood, neg_zero, Real.exp_zero, ENNReal.ofReal_one]
      exact (withDensity_one (μ := policy.seed)).symm
  | succ n ih =>
    let g (x : CausalHistory R Y n) (y : Y) :=
      ENNReal.ofReal (Real.exp (-actionLogRatio P Q (policy.next n x) y))
    have hg : Measurable (Function.uncurry g) := measurable_step_density policy P Q n
    have hk : Q.comap (policy.next n) (policy.next_measurable n) =
        (P.comap (policy.next n) (policy.next_measurable n)).withDensity g := by
      ext x s hs
      rw [Kernel.withDensity_apply _ hg, Kernel.comap_apply, Kernel.comap_apply]
      exact congrArg (fun μ : Measure Y => μ s) (reverse_action_density P Q hPQ hQP (policy.next n x))
    have hfinite : IsMarkovKernel
        ((P.comap (policy.next n) (policy.next_measurable n)).withDensity g) :=
      hk ▸ inferInstanceAs (IsMarkovKernel (Q.comap (policy.next n) (policy.next_measurable n)))
    change policy.historyLaw Q n ⊗ₘ Q.comap (policy.next n) (policy.next_measurable n) =
      (policy.historyLaw P n ⊗ₘ P.comap (policy.next n) (policy.next_measurable n)).withDensity
        (fun x : CausalHistory R Y n × Y =>
          ENNReal.ofReal (Real.exp (-(policy.logLikelihood P Q n x.1 +
            actionLogRatio P Q (policy.next n x.1) x.2))))
    rw [ih, hk, Measure.withDensity_compProd_withDensity
      (f := fun x => ENNReal.ofReal (Real.exp (-policy.logLikelihood P Q n x)))
      ((policy.measurable_logLikelihood P Q n).neg.exp.ennreal_ofReal) hg]
    congr 1
    funext x
    change ENNReal.ofReal (Real.exp (-policy.logLikelihood P Q n x.1)) *
      ENNReal.ofReal (Real.exp (-actionLogRatio P Q (policy.next n x.1) x.2)) =
        ENNReal.ofReal (Real.exp (-(policy.logLikelihood P Q n x.1 +
          actionLogRatio P Q (policy.next n x.1) x.2)))
    rw [neg_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]

end

end CausalPolicy

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
