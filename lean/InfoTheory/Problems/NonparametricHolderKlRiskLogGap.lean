import InfoTheory.Core

open scoped BigOperators ENNReal
open MeasureTheory

namespace InfoTheory.Problems.NonparametricHolderKlRiskLogGap

/-- The class `F_1(1, 1)` of 1-Lipschitz probability densities on `[0, 1]` (with no uniform
    positive lower bound assumed). -/
def IsLipschitzDensity (f : ℝ → ℝ) : Prop :=
  (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x) ∧
  (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, |f x - f y| ≤ |x - y|) ∧
  (∫ x in Set.Icc (0 : ℝ) 1, f x) = 1

/-- Nonnegative pointwise KL integrand `a log(a / b) + b - a ∈ [0, ∞]` (in nats) for densities
    `a, b ≥ 0`, equal to `⊤` whenever `a > 0` and `b ≤ 0`. Because `∫ (g - f) = 1 - 1 = 0` for
    any two probability densities `f, g` on `[0, 1]`, integrating `klIntegrand (f t) (g t)`
    yields the exact KL divergence `D(f ‖ g) ∈ [0, ∞]` with no sign or integrability issues and
    an exact `+∞` penalty if `g` vanishes on a positive-measure subset of `supp(f)`. -/
noncomputable def klIntegrand (a b : ℝ) : ENNReal :=
  if a ≤ 0 then ENNReal.ofReal (max b 0)
  else if b ≤ 0 then ⊤
  else ENNReal.ofReal (a * Real.log (a / b) + b - a)

/-- Kullback–Leibler divergence `D(f ‖ g) ∈ [0, ∞]` (in nats) between densities `f, g` on
    `[0, 1]`, defined via the everywhere-nonnegative integrand `klIntegrand`. -/
noncomputable def klDivDensity (f g : ℝ → ℝ) : ENNReal :=
  ∫⁻ t in Set.Icc (0 : ℝ) 1, klIntegrand (f t) (g t)

/-- Expected KL risk `E_{X^n ~ f^⊗n}[D(f ‖ f̂(X^n))] ∈ [0, ∞]` (in nats) of a density
    estimator `f̂` at a target density `f` on `[0, 1]`. -/
noncomputable def expectedKlRisk (n : ℕ) (f : ℝ → ℝ) (fhat : (Fin n → ℝ) → ℝ → ℝ) : ENNReal :=
  ∫⁻ x in Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) 1),
    ENNReal.ofReal (∏ i : Fin n, f (x i)) * klDivDensity f (fhat x)

/-- Admissibility predicate for a density estimator `f̂ : [0, 1]^n × [0, 1] → [0, ∞)`:
    jointly measurable in `(x, t)` and outputting a probability density on `[0, 1]` for every
    sample `x`. -/
def IsValidDensityEstimator (n : ℕ) (fhat : (Fin n → ℝ) → ℝ → ℝ) : Prop :=
  Measurable (Function.uncurry fhat) ∧
  ∀ x : Fin n → ℝ,
    (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ fhat x t) ∧
    (∫ t in Set.Icc (0 : ℝ) 1, fhat x t) = 1

/-- Minimax expected KL risk `R*_KL(n; F_1(1, 1)) ∈ [0, ∞]` for estimating an unknown
    1-Lipschitz probability density on `[0, 1]` from `n` i.i.d. samples. -/
noncomputable def minimaxKlRiskLipschitz (n : ℕ) : ENNReal :=
  ⨅ (fhat : (Fin n → ℝ) → ℝ → ℝ) (_ : IsValidDensityEstimator n fhat),
    ⨆ (f : ℝ → ℝ) (_ : IsLipschitzDensity f), expectedKlRisk n f fhat

/-- Logarithmic gap in the minimax KL risk for nonparametric Hölder / Lipschitz density
    estimation without a uniform lower bound (Birgé 1983; Yang and Barron 1999; Polyanskiy and
    Wu 2024, Ch. 32, §32.4, eq. (32.57), pp. 624–625). For the canonical class `F_1(1, 1)` of
    1-Lipschitz densities on `[0, 1]` (`d = 1, β = 1`), the minimax squared Hellinger risk is
    `Θ(n^{-2/3})` when bounded away from zero, and without a lower bound the minimax KL risk
    satisfies `n^{-1/2} ≲ R*_KL(n; F_1) ≲ n^{-1/2} (log n)^{1/2}`. Does the minimax KL risk
    achieve the Birgé lower-bound rate `O(n^{-1/2})` without the `(log n)^{1/2}` factor? -/
def Statement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
    minimaxKlRiskLipschitz n ≤ ENNReal.ofReal (C * (n : ℝ) ^ (-(1 / 2 : ℝ)))

def problem : OpenProblem where
  id := "nonparametric-holder-kl-risk-log-gap"
  title := "Logarithmic Gap in Minimax KL Risk for Nonparametric Lipschitz Density Estimation"
  category := .statisticalInfoTheory
  status := .open
  posedBy := "Lucien Birgé; Yuhong Yang and Andrew Barron; Yury Polyanskiy and Yihong Wu"
  posedYear := 1983
  statement := Statement

end InfoTheory.Problems.NonparametricHolderKlRiskLogGap
