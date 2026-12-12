import InfoTheory.Problems.VonNeumannNoisyCircuitThreshold
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Linear response of noisy circuits (von Neumann threshold, fan-in 3)

Machine-checked pieces of the reduction in
`attempts/von-neumann-noisy-circuit-threshold/2026-12-11-claude-opus-5-5-balanced-slope.md`.

* `reliable_majority_correlation`: if `δ` admits reliable computation in the exact sense of the
  frozen `IsReliablyComputable 3 δ`, then for every `n ≥ 1` there is a circuit whose output
  correlation with the spin sum `S(x) = ∑ᵢ (±1)` is at least `2 ε₀ ∑ₓ |S(x)|`.  Divided by
  `2ⁿ`, the left side is the first-order Fourier mass `∑ᵢ F̂({i})` (the weak-signal slope).
* `iterate_slope`, `slope_le_one_of_bounded`: the slope dichotomy for balanced maps
  (`f 0 = 0`): bounded iterated slopes force slope `≤ 1`.
* `symmetrized_slope`: the slope and the balance of `ρ/2 (a + b + c - a b c)` with
  `b(t) = -a(-t)` and `c(t) = t` (noisy majority of a circuit, its dual and a fresh input).
-/

open scoped BigOperators
open InfoTheory.Problems.VonNeumannNoisyCircuitThreshold

namespace InfoTheory.PaperProofs.NoisyCircuitLinearResponse

/-- Spin sum `S(x) = ∑ᵢ (+1 if xᵢ else -1)`. -/
noncomputable def spinSum {n : ℕ} (x : Fin n → Bool) : ℝ :=
  ∑ i, (if x i then (1 : ℝ) else -1)

/-- Majority (ties go to `false`). -/
noncomputable def majority {n : ℕ} (x : Fin n → Bool) : Bool :=
  decide (0 < spinSum x)

/-- Pointwise step: a margin-`ε` prediction of majority correlates with the spin sum. -/
lemma pointwise_correlation {p s ε : ℝ}
    (h : |p - (if decide (0 < s) then (1 : ℝ) else 0)| ≤ 1 / 2 - ε) :
    2 * ε * |s| ≤ (2 * p - 1) * s := by
  by_cases hs : 0 < s
  · simp only [hs, decide_true, ite_true] at h
    have h1 := (abs_le.mp h).1
    rw [abs_of_pos hs]
    nlinarith
  · simp only [hs, decide_false] at h
    have h1 := (abs_le.mp h).2
    have hs' : s ≤ 0 := le_of_not_gt hs
    rw [abs_of_nonpos hs']
    simp at h1
    nlinarith

/-- **Reliable computation forces a large weak-signal slope.**  If `δ` admits reliable
computation by fan-in-3 circuits (frozen definition), then with the same margin `ε₀`, for
every `n ≥ 1` some circuit satisfies
`∑ₓ (2 p_C(δ,x) - 1) S(x) ≥ 2 ε₀ ∑ₓ |S(x)|`. -/
theorem reliable_majority_correlation {δ : ℝ} (h : IsReliablyComputable 3 δ) :
    ∃ ε₀ > 0, ∀ n : ℕ, 1 ≤ n → ∃ (G : ℕ) (C : BoolCircuit n 3 G),
      2 * ε₀ * ∑ x : Fin n → Bool, |spinSum x| ≤
        ∑ x : Fin n → Bool, (2 * circuitOutputProb C δ x - 1) * spinSum x := by
  obtain ⟨_, _, ε₀, hε₀, hrel⟩ := h
  refine ⟨ε₀, hε₀, fun n hn => ?_⟩
  obtain ⟨G, C, hC⟩ := hrel n hn majority
  refine ⟨G, C, ?_⟩
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun x _ => pointwise_correlation (hC x)

/-- Chain rule along iterates of a balanced map. -/
theorem iterate_slope {f : ℝ → ℝ} {Γ : ℝ} (hf : HasDerivAt f Γ 0) (h0 : f 0 = 0) (k : ℕ) :
    HasDerivAt f^[k] (Γ ^ k) 0 :=
  HasDerivAt.iterate (0 : ℝ) hf h0 k

/-- **Slope dichotomy.**  If all iterated slopes `Γᵏ` are bounded, then `Γ ≤ 1`. -/
theorem slope_le_one_of_bounded {Γ B : ℝ} (hB : ∀ k : ℕ, Γ ^ k ≤ B) : Γ ≤ 1 := by
  by_contra hΓ
  push Not at hΓ
  obtain ⟨k, hk⟩ := (tendsto_pow_atTop_atTop_of_one_lt hΓ).eventually_gt_atTop B |>.exists
  exact absurd (hB k) (not_le.mpr hk)

/-- Balanced iterates of a balanced map with slope `> 1` have unbounded slope. -/
theorem iterate_slope_unbounded {f : ℝ → ℝ} {Γ : ℝ} (hf : HasDerivAt f Γ 0) (h0 : f 0 = 0)
    (hΓ : 1 < Γ) (B : ℝ) : ∃ k : ℕ, (f^[k]) 0 = 0 ∧ HasDerivAt f^[k] (Γ ^ k) 0 ∧ B < Γ ^ k := by
  obtain ⟨k, hk⟩ := (tendsto_pow_atTop_atTop_of_one_lt hΓ).eventually_gt_atTop B |>.exists
  exact ⟨k, Function.iterate_fixed h0 k, iterate_slope hf h0 k, hk⟩

/-- **Symmetrization.**  Let `a` be the contrast map of a circuit (slope `Γ`, mean `μ` at
`t = 0`).  The noisy majority of `a`, its dual `b(t) = -a(-t)` and a fresh input `c(t) = t`
has contrast map `g(t) = ρ/2 (a + b + c - a b c)`, which is balanced (`g 0 = 0`) and has
slope `ρ Γ + ρ (1 + μ²)/2`. -/
theorem symmetrized_slope {a : ℝ → ℝ} {Γ μ ρ : ℝ} (ha : HasDerivAt a Γ 0) (hμ : a 0 = μ) :
    (ρ / 2 * (a 0 + -a (-0) + 0 - a 0 * -a (-0) * 0) = 0) ∧
    HasDerivAt (fun t => ρ / 2 * (a t + -a (-t) + t - a t * -a (-t) * t))
      (ρ * Γ + ρ * (1 + μ ^ 2) / 2) 0 := by
  constructor
  · simp
  · have hb : HasDerivAt (fun t => -a (-t)) Γ 0 := by
      have h1 : HasDerivAt (fun t : ℝ => -t) (-1) 0 := hasDerivAt_neg' 0
      have h2 : HasDerivAt a Γ (-(0 : ℝ)) := by simpa using ha
      have h3 : HasDerivAt (fun t => a (-t)) (Γ * (-1)) 0 := HasDerivAt.comp (0 : ℝ) h2 h1
      have h4 := h3.neg
      convert h4 using 1
      ring
    have hc : HasDerivAt (fun t : ℝ => t) 1 0 := hasDerivAt_id 0
    have hprod := (ha.mul hb).mul hc
    have hsum := ((ha.add hb).add hc).sub hprod
    have hfin := hsum.const_mul (ρ / 2)
    convert hfin using 1
    simp [hμ]
    ring

run_cmd do
  for result in #[``reliable_majority_correlation, ``iterate_slope, ``slope_le_one_of_bounded,
      ``iterate_slope_unbounded, ``symmetrized_slope] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.NoisyCircuitLinearResponse
