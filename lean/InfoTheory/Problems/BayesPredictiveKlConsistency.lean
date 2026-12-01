import InfoTheory.Core
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Are Bayes Predictive Densities Consistent in Relative Entropy? (Barron 1987)

Let `X₁, X₂, …` be i.i.d. with law `P₀`, and let `μ` be a prior on probability laws with the
*Kullback–Leibler support* property `μ {P : D(P₀ ‖ P) < ε} > 0` for every `ε > 0`.  The Bayes
predictive density (posterior mean) after `n` observations is
`p̂ₙ(x) = ∫ p(x) ∏ᵢ p(Xᵢ) μ(dP) / ∫ ∏ᵢ p(Xᵢ) μ(dP)`.
Barron (1987, in Cover–Gopinath, *Open Problems in Communication and Computation*, §3.20) asks
whether `E_{P₀} D(P₀ ‖ p̂ₙ) → 0`.  He proves `liminf = 0` and Cesàro convergence: by the chain
rule, `∑_{k<n} E D(P₀ ‖ p̂ₖ) = D(P₀ⁿ ‖ Mⁿ)` (the redundancy of the Bayes mixture code `Mⁿ`), and
the KL-support condition gives `D(P₀ⁿ ‖ Mⁿ) = o(n)`.  Whether the individual risks themselves
tend to zero is open.

This file formalizes a faithful special case: countable alphabet `ℕ` and a prior with countable
support, i.e. prior weights `w : PMF ℕ` on components `Q : ℕ → PMF ℕ`.  A counterexample of this
form answers Barron's question negatively; a proof settles only this case.

Relative entropy is written as a sum of nonnegative terms `q · φ(p / q)` with
`φ(t) = t log t − t + 1`.  Because both arguments are probability mass functions this equals the
usual `∑ p log (p / q)` (in nats), and it is `⊤` when `P` is not absolutely continuous with
respect to `Q`.
-/

open scoped ENNReal

namespace InfoTheory.Problems.BayesPredictiveKlConsistency

/-- Relative entropy `D(P ‖ Q)` in nats on the alphabet `ℕ`, as the sum of the nonnegative terms
    `q(x) φ(p(x) / q(x))`, `φ(t) = t log t − t + 1`: the term is `q(x)` where `p(x) = 0`, `⊤` where
    `p(x) > 0 = q(x)`, and `p log (p / q) − p + q ≥ 0` otherwise. -/
noncomputable def klNat (P Q : PMF ℕ) : ℝ≥0∞ :=
  ∑' x, if P x = 0 then Q x else if Q x = 0 then ⊤ else
    ENNReal.ofReal ((P x).toReal * Real.log ((P x).toReal / (Q x).toReal)
      - (P x).toReal + (Q x).toReal)

/-- Marginal (mixture) likelihood `∑ₖ w(k) ∏ᵢ Qₖ(xᵢ)` of a sample `xs` under the prior. -/
noncomputable def mixLik (w : PMF ℕ) (Q : ℕ → PMF ℕ) {n : ℕ} (xs : Fin n → ℕ) : ℝ≥0∞ :=
  ∑' k, w k * ∏ i, Q k (xs i)

/-- The mixture likelihood is at most `1` (each likelihood is a product of masses `≤ 1`). -/
theorem mixLik_le_one (w : PMF ℕ) (Q : ℕ → PMF ℕ) {n : ℕ} (xs : Fin n → ℕ) :
    mixLik w Q xs ≤ 1 := by
  calc mixLik w Q xs ≤ ∑' k, w k := by
        refine tsum_le_tsum fun k => ?_
        exact mul_le_of_le_one_right' (Finset.prod_le_one fun i _ => PMF.coe_le_one _ _)
    _ = 1 := w.tsum_coe

theorem mixLik_ne_top (w : PMF ℕ) (Q : ℕ → PMF ℕ) {n : ℕ} (xs : Fin n → ℕ) :
    mixLik w Q xs ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (mixLik_le_one w Q xs)

/-- Posterior weights `w(k) ∏ᵢ Qₖ(xᵢ) / mixLik` on the components after observing `xs`.  If the
    sample has mixture likelihood `0` (never the case `P₀ⁿ`-almost surely under the
    KL-support hypothesis) the prior is returned. -/
noncomputable def posterior (w : PMF ℕ) (Q : ℕ → PMF ℕ) {n : ℕ} (xs : Fin n → ℕ) : PMF ℕ :=
  if h : mixLik w Q xs = 0 then w
  else PMF.normalize (fun k => w k * ∏ i, Q k (xs i)) h (mixLik_ne_top w Q xs)

/-- The Bayes predictive pmf (posterior mean) after observing `xs`:
    `x ↦ ∑ₖ posterior(k) Qₖ(x)`. -/
noncomputable def predictive (w : PMF ℕ) (Q : ℕ → PMF ℕ) {n : ℕ} (xs : Fin n → ℕ) : PMF ℕ :=
  (posterior w Q xs).bind Q

/-- Expected relative-entropy risk `E_{P₀ⁿ} D(P₀ ‖ p̂ₙ)` of the Bayes predictive after `n`
    i.i.d. observations from `P₀`. -/
noncomputable def bayesRisk (P₀ w : PMF ℕ) (Q : ℕ → PMF ℕ) (n : ℕ) : ℝ≥0∞ :=
  ∑' xs : Fin n → ℕ, (∏ i, P₀ (xs i)) * klNat P₀ (predictive w Q xs)

/-- Barron's condition (1) for a countable prior: every KL neighbourhood `{P : D(P₀ ‖ P) < ε}`
    has positive prior mass, i.e. contains a component of positive weight. -/
def HasKLSupport (P₀ w : PMF ℕ) (Q : ℕ → PMF ℕ) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ k, w k ≠ 0 ∧ klNat P₀ (Q k) < ε

/-- **Barron's question (1987), countable case.**  For every true law `P₀` on `ℕ` and every
    countable prior (weights `w` on components `Q`) with the KL-support property, the expected
    relative-entropy risk of the Bayes predictive tends to `0`. -/
def Statement : Prop :=
  ∀ (P₀ w : PMF ℕ) (Q : ℕ → PMF ℕ), HasKLSupport P₀ w Q →
    Filter.Tendsto (bayesRisk P₀ w Q) Filter.atTop (nhds 0)

def problem : OpenProblem where
  id := "bayes-predictive-kl-consistency"
  title := "Are Bayes Predictive Densities Consistent in Relative Entropy?"
  category := .statisticalInfoTheory
  status := .open
  posedBy := "Andrew R. Barron"
  posedYear := 1987
  statement := Statement

end InfoTheory.Problems.BayesPredictiveKlConsistency
