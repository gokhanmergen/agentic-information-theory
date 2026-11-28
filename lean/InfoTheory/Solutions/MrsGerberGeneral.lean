import InfoTheory.Solutions.MrsGerberTernaryPrime
import InfoTheory.Problems.MrsGerberGeneral
import InfoTheory.Bridge.CoverThomas
import InfoTheory.Known.Entropy
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Formal Disproof of the Generalized Mrs. Gerber's Lemma Conjecture on Cyclic Groups

We disprove `InfoTheory.Problems.MrsGerberGeneral.Statement` on the cyclic group `ℤ/6ℤ`
with zero computer assistance, following the elementary analytic proof in
`attempts/mrs-gerber-general/2026-11-27-gemini-4-neon.md`:

1. **Secant upper bounds** at `u₁ = 1`, `u₂ = log₂ 3`, `v = log₂ 3 - 1/100`,
   `λ = (1/100) / (log₂ 3 - 1)`:
   - `f₆(1, v) ≤ v` via an `H₂`-invariant pair `(X, Y)` with `X ~ U_{H₂}` and `X + Y = Y`.
   - `f₆(log₂ 3, v) ≤ log₂ 3` via an `H₃`-supported pair `(X, Y)` with `X ~ U_{H₃}` and `X + Y = X`.
   Hence `λ f₆(1, v) + (1 - λ) f₆(log₂ 3, v) ≤ log₂ 3 - (1/100)² / (log₂ 3 - 1)`.

2. **Global lower bound** `f₆(v, v) ≥ log₂ 3 - (9 / (8 ln 2)) · (1/100)²`:
   - Factor `ℤ/6ℤ ≃ ℤ/2ℤ × ℤ/3ℤ` via the Chinese Remainder Theorem, giving
     `H(X + Y) ≥ max(H(X₂), H(Y₂)) + H(X₃ + Y₃ | X₂, Y₂)`.
   - On `Δ₃`, define the normalized squared Fourier coefficient
     `t(p) = (3 (p₀² + p₁² + p₂²) - 1) / 2 ∈ [0, 1]`, which is strictly multiplicative
     under cyclic convolution (`t(p * q) = t(p) t(q)`).
   - Three elementary 1D calculus inequalities on `Δ₃` (Lemmas 1–3) together with Jensen's
     inequality reduce the global lower bound to a scalar parameter `m = max(H(X₂), H(Y₂)) ∈ [0, 1]`,
     which splits cleanly into `m ∈ [0, 1/2]` and `m ∈ [1/2, 1]`.

3. **Strict contradiction**: `9 / (8 ln 2) < 1 / (log₂ 3 - 1)` (equivalently
   `9 ln(3/2) < 8 (ln 2)²`), refuting convexity of `u ↦ f₆(u, v)`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Known InfoTheory.Problems.MrsGerberGeneral

namespace InfoTheory.Solutions.MrsGerberGeneral

noncomputable section

/-! ### Section 1: Elementary Bounds on `ln 2`, `ln(3/2)`, `log₂ 3`, and `log₂ 6` -/

private lemma log_two_pos : (0 : ℝ) < Real.log 2 :=
  Real.log_pos (by norm_num)

private lemma log_two_ne_zero : Real.log 2 ≠ 0 :=
  ne_of_gt log_two_pos

/-- Derivative of `L(x) = ln((1 + x)/(1 - x))` on `[0, 1)` is `2 / (1 - x²)`. -/
private lemma hasDerivAt_log_ratio {x : ℝ} (hx0 : -1 < x) (hx1 : x < 1) :
    HasDerivAt (fun t : ℝ => Real.log ((1 + t) / (1 - t))) (2 / (1 - x ^ 2)) x := by
  have hp : 0 < 1 + x := by linarith
  have hm : 0 < 1 - x := by linarith
  have hsq : 1 - x ^ 2 ≠ 0 := by nlinarith
  have h1 : HasDerivAt (fun t : ℝ => (1 + t) / (1 - t)) (2 / (1 - x) ^ 2) x := by
    have ha : HasDerivAt (fun t : ℝ => 1 + t) 1 x := (hasDerivAt_id x).const_add 1
    have hb : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := (hasDerivAt_id x).const_sub 1
    convert ha.div hb (ne_of_gt hm) using 1
    field_simp [ne_of_gt hm]
    ring
  have hratio : (1 + x) / (1 - x) ≠ 0 := ne_of_gt (div_pos hp hm)
  have hcomp := h1.log hratio
  convert hcomp using 1
  field_simp [ne_of_gt hp, ne_of_gt hm, hsq]
  ring

/-- Lower bound `2(x + x³/3 + x⁵/5) ≤ ln((1 + x)/(1 - x))` for `x ∈ [0, 1)`. -/
private lemma log_ratio_lower {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    2 * (x + x ^ 3 / 3 + x ^ 5 / 5) ≤ Real.log ((1 + x) / (1 - x)) := by
  let ψ : ℝ → ℝ := fun t => Real.log ((1 + t) / (1 - t)) - 2 * (t + t ^ 3 / 3 + t ^ 5 / 5)
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) x,
      HasDerivAt ψ (2 / (1 - t ^ 2) - 2 * (1 + t ^ 2 + t ^ 4)) t := by
    intro t ht
    have h1 := hasDerivAt_log_ratio (by linarith [ht.1]) (lt_of_le_of_lt ht.2 hx1)
    have h2 : HasDerivAt (fun s : ℝ => 2 * (s + s ^ 3 / 3 + s ^ 5 / 5))
        (2 * (1 + t ^ 2 + t ^ 4)) t := by
      have ha : HasDerivAt (fun s : ℝ => s ^ 3 / 3) (t ^ 2) t := by
        convert (hasDerivAt_pow 3 t).div_const 3 using 1; ring
      have hb : HasDerivAt (fun s : ℝ => s ^ 5 / 5) (t ^ 4) t := by
        convert (hasDerivAt_pow 5 t).div_const 5 using 1; ring
      exact (((hasDerivAt_id t).add ha).add hb).const_mul 2
    exact h1.sub h2
  have hcont : ContinuousOn ψ (Set.Icc 0 x) :=
    fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ ψ (interior (Set.Icc 0 x)) := by
    rw [interior_Icc]
    intro t ht
    exact (hderiv t ⟨le_of_lt ht.1, le_of_lt ht.2⟩).differentiableAt.differentiableWithinAt
  have hdn : ∀ t ∈ interior (Set.Icc 0 x), 0 ≤ deriv ψ t := by
    rw [interior_Icc]
    intro t ht
    rw [(hderiv t ⟨le_of_lt ht.1, le_of_lt ht.2⟩).deriv]
    have hden : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2, hx1]
    have hident : 2 / (1 - t ^ 2) - 2 * (1 + t ^ 2 + t ^ 4) = 2 * t ^ 6 / (1 - t ^ 2) := by
      field_simp [ne_of_gt hden]; ring
    rw [hident]
    positivity
  have hmono : MonotoneOn ψ (Set.Icc 0 x) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 x) hcont hdiff hdn
  have hle := hmono ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
  have h0 : ψ 0 = 0 := by simp [ψ]
  rw [h0] at hle
  dsimp only [ψ] at hle
  linarith

/-- Upper bound `ln((1 + r)/(1 - r)) ≤ 2(r + r³ / (3(1 - r²)))` for `r ∈ [0, 1)`. -/
private lemma log_ratio_upper {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Real.log ((1 + r) / (1 - r)) ≤ 2 * (r + r ^ 3 / (3 * (1 - r ^ 2))) := by
  have h1mr2 : 0 < 1 - r ^ 2 := by nlinarith
  let c : ℝ := 1 / (1 - r ^ 2)
  let ψ : ℝ → ℝ := fun t => 2 * (t + c * t ^ 3 / 3) - Real.log ((1 + t) / (1 - t))
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) r,
      HasDerivAt ψ (2 * (1 + c * t ^ 2) - 2 / (1 - t ^ 2)) t := by
    intro t ht
    have h1 := hasDerivAt_log_ratio (by linarith [ht.1]) (lt_of_le_of_lt ht.2 hr1)
    have h2 : HasDerivAt (fun s : ℝ => 2 * (s + c * s ^ 3 / 3))
        (2 * (1 + c * t ^ 2)) t := by
      have ha : HasDerivAt (fun s : ℝ => c * s ^ 3 / 3) (c * t ^ 2) t := by
        convert ((hasDerivAt_pow 3 t).const_mul c).div_const 3 using 1; ring
      exact ((hasDerivAt_id t).add ha).const_mul 2
    exact h2.sub h1
  have hcont : ContinuousOn ψ (Set.Icc 0 r) :=
    fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ ψ (interior (Set.Icc 0 r)) := by
    rw [interior_Icc]
    intro t ht
    exact (hderiv t ⟨le_of_lt ht.1, le_of_lt ht.2⟩).differentiableAt.differentiableWithinAt
  have hdn : ∀ t ∈ interior (Set.Icc 0 r), 0 ≤ deriv ψ t := by
    rw [interior_Icc]
    intro t ht
    rw [(hderiv t ⟨le_of_lt ht.1, le_of_lt ht.2⟩).deriv]
    have hden : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2, hr1]
    have hcmp : 1 - r ^ 2 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hident : 2 * (1 + c * t ^ 2) - 2 / (1 - t ^ 2) =
        2 * t ^ 2 * (1 / (1 - r ^ 2) - 1 / (1 - t ^ 2)) := by
      dsimp only [c]
      field_simp [ne_of_gt hden, ne_of_gt h1mr2]
      ring
    rw [hident]
    have hinv : 1 / (1 - t ^ 2) ≤ 1 / (1 - r ^ 2) :=
      one_div_le_one_div_of_le h1mr2 hcmp
    nlinarith [sq_nonneg t]
  have hmono : MonotoneOn ψ (Set.Icc 0 r) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 r) hcont hdiff hdn
  have hle := hmono ⟨le_rfl, hr0⟩ ⟨hr0, le_rfl⟩ hr0
  have h0 : ψ 0 = 0 := by simp [ψ]
  rw [h0] at hle
  dsimp only [ψ, c] at hle
  have heq : 2 * (r + 1 / (1 - r ^ 2) * r ^ 3 / 3) = 2 * (r + r ^ 3 / (3 * (1 - r ^ 2))) := by
    field_simp [ne_of_gt h1mr2]
  linarith

private lemma log_two_ge : (842 : ℝ) / 1215 ≤ Real.log 2 := by
  have h := log_ratio_lower (x := (1 : ℝ) / 3) (by norm_num) (by norm_num)
  have hrat : (1 + (1 : ℝ) / 3) / (1 - 1 / 3) = 2 := by norm_num
  rw [hrat] at h
  linarith

private lemma log_two_le : Real.log 2 ≤ 25 / 36 := by
  have h := log_ratio_upper (r := (1 : ℝ) / 3) (by norm_num) (by norm_num)
  have hrat : (1 + (1 : ℝ) / 3) / (1 - 1 / 3) = 2 := by norm_num
  rw [hrat] at h
  linarith

private lemma log_three_halves_ge : (2 : ℝ) / 5 ≤ Real.log (3 / 2) := by
  have h := log_ratio_lower (x := (1 : ℝ) / 5) (by norm_num) (by norm_num)
  have hrat : (1 + (1 : ℝ) / 5) / (1 - 1 / 5) = 3 / 2 := by norm_num
  rw [hrat] at h
  linarith

private lemma log_three_halves_le : Real.log (3 / 2) ≤ 73 / 180 := by
  have h := log_ratio_upper (r := (1 : ℝ) / 5) (by norm_num) (by norm_num)
  have hrat : (1 + (1 : ℝ) / 5) / (1 - 1 / 5) = 3 / 2 := by norm_num
  rw [hrat] at h
  linarith

private lemma log2_three_eq : log2 3 = 1 + Real.log (3 / 2) / Real.log 2 := by
  unfold log2
  rw [show Real.log 3 = Real.log (2 * (3 / 2)) by norm_num,
    Real.log_mul (by norm_num) (by norm_num), add_div, div_self log_two_ne_zero]

private lemma log2_six_eq : log2 6 = 1 + log2 3 := by
  unfold log2
  have h6 : (6 : ℝ) = 2 * 3 := by norm_num
  rw [h6, Real.log_mul (by norm_num) (by norm_num), add_div, div_self log_two_ne_zero]

private lemma log2_two : log2 2 = 1 := by
  unfold log2
  exact div_self log_two_ne_zero

private lemma log2_three_ge : (197 : ℝ) / 125 ≤ log2 3 := by
  rw [log2_three_eq]
  have h1 : (2 : ℝ) / 5 / (25 / 36) ≤ Real.log (3 / 2) / Real.log 2 := by
    calc (2 : ℝ) / 5 / (25 / 36)
        ≤ Real.log (3 / 2) / (25 / 36) :=
          div_le_div_of_nonneg_right log_three_halves_ge (by norm_num)
      _ ≤ Real.log (3 / 2) / Real.log 2 :=
          div_le_div_of_nonneg_left (by linarith [log_three_halves_ge]) log_two_pos log_two_le
  linarith

private lemma log2_three_le : log2 3 ≤ 1586 / 1000 := by
  rw [log2_three_eq]
  have h1 : Real.log (3 / 2) / Real.log 2 ≤ (73 / 180) / (842 / 1215) := by
    calc Real.log (3 / 2) / Real.log 2
        ≤ (73 / 180) / Real.log 2 :=
          div_le_div_of_nonneg_right log_three_halves_le (le_of_lt log_two_pos)
      _ ≤ (73 / 180) / (842 / 1215) :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) log_two_ge
  linarith

/-- Key asymptotic-coefficient inequality: `9 / (8 ln 2) < 1 / (log₂ 3 - 1)`. -/
private lemma key_coeff_ineq : 9 / (8 * Real.log 2) < 1 / (log2 3 - 1) := by
  have hsub : log2 3 - 1 = Real.log (3 / 2) / Real.log 2 := by
    linarith [log2_three_eq]
  have hpos32 : 0 < Real.log (3 / 2) := by linarith [log_three_halves_ge]
  have hsub_pos : 0 < log2 3 - 1 := by
    rw [hsub]; exact div_pos hpos32 log_two_pos
  rw [div_lt_div_iff₀ (by positivity) hsub_pos, hsub]
  have hmul : 9 * Real.log (3 / 2) < 8 * (Real.log 2) ^ 2 := by
    have h1 : 9 * Real.log (3 / 2) ≤ 9 * (73 / 180) := by linarith [log_three_halves_le]
    have h2 : 8 * ((842 : ℝ) / 1215) ^ 2 ≤ 8 * (Real.log 2) ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num) log_two_ge 2
      linarith
    have h3 : (9 : ℝ) * (73 / 180) < 8 * ((842 : ℝ) / 1215) ^ 2 := by norm_num
    linarith
  have heq : 9 * (Real.log (3 / 2) / Real.log 2) = 9 * Real.log (3 / 2) / Real.log 2 := by ring
  rw [heq, div_lt_iff₀ log_two_pos]
  nlinarith

/-! ### Section 2: General 1D Calculus Helpers -/

/-- If `f` is continuous on `[a, b]`, `f' = deriv f` on `[a, b)`, `f'' ≤ 0` on `[a, b)`,
    and `f'(a) = 0`, then `f` is antitone on `[a, b]`. -/
private lemma antitoneOn_of_deriv2_nonpos_Icc {a b : ℝ} (f f' : ℝ → ℝ)
    (hab : a < b)
    (hf_cont : ContinuousOn f (Set.Icc a b))
    (hf_deriv : ∀ x ∈ Set.Ico a b, HasDerivAt f (f' x) x)
    (hf'_deriv : ∀ x ∈ Set.Ico a b, ∃ d, HasDerivAt f' d x ∧ d ≤ 0)
    (hf'a : f' a = 0) :
    AntitoneOn f (Set.Icc a b) := by
  have hf'_cont : ContinuousOn f' (Set.Ico a b) := fun x hx =>
    let ⟨_, hd, _⟩ := hf'_deriv x hx; hd.continuousAt.continuousWithinAt
  have hf'_diff : DifferentiableOn ℝ f' (interior (Set.Ico a b)) := by
    rw [interior_Ico]
    intro x hx
    obtain ⟨_, hd, _⟩ := hf'_deriv x ⟨le_of_lt hx.1, hx.2⟩
    exact hd.differentiableAt.differentiableWithinAt
  have hf'_dnonpos : ∀ x ∈ interior (Set.Ico a b), deriv f' x ≤ 0 := by
    rw [interior_Ico]
    intro x hx
    obtain ⟨d, hd, hd0⟩ := hf'_deriv x ⟨le_of_lt hx.1, hx.2⟩
    rw [hd.deriv]; exact hd0
  have hf'_anti : AntitoneOn f' (Set.Ico a b) :=
    antitoneOn_of_deriv_nonpos (convex_Ico a b) hf'_cont hf'_diff hf'_dnonpos
  have hf'_nonpos : ∀ x ∈ Set.Ico a b, f' x ≤ 0 := fun x hx => by
    rw [← hf'a]
    exact hf'_anti ⟨le_rfl, hab⟩ hx hx.1
  have hf_diff : DifferentiableOn ℝ f (interior (Set.Icc a b)) := by
    rw [interior_Icc]
    intro x hx
    exact (hf_deriv x ⟨le_of_lt hx.1, hx.2⟩).differentiableAt.differentiableWithinAt
  have hf_dnonpos : ∀ x ∈ interior (Set.Icc a b), deriv f x ≤ 0 := by
    rw [interior_Icc]
    intro x hx
    rw [(hf_deriv x ⟨le_of_lt hx.1, hx.2⟩).deriv]
    exact hf'_nonpos x ⟨le_of_lt hx.1, hx.2⟩
  exact antitoneOn_of_deriv_nonpos (convex_Icc a b) hf_cont hf_diff hf_dnonpos

/-- Endpoint maximum principle: if `f` is continuous on `[a, b]` and has a monotone derivative
    `f'` on `(a, b)`, then `f(x) ≤ max (f a) (f b)` for all `x ∈ [a, b]`. -/
private lemma le_max_endpoints_of_deriv_monotoneOn {a b : ℝ} (f f' : ℝ → ℝ)
    (hf_cont : ContinuousOn f (Set.Icc a b))
    (hf_deriv : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x)
    (hf'_mono : MonotoneOn f' (Set.Ioo a b)) :
    ∀ x ∈ Set.Icc a b, f x ≤ max (f a) (f b) := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hax
  · exact le_max_left _ _
  rcases eq_or_lt_of_le hx.2 with rfl | hxb
  · exact le_max_right _ _
  by_contra hgt
  push Not at hgt
  have h1 : f a < f x := lt_of_le_of_lt (le_max_left _ _) hgt
  have h2 : f b < f x := lt_of_le_of_lt (le_max_right _ _) hgt
  obtain ⟨c₁, hc₁, hs₁⟩ := exists_hasDerivAt_eq_slope f f' hax
    (hf_cont.mono (Set.Icc_subset_Icc_right hx.2))
    (fun t ht => hf_deriv t ⟨ht.1, lt_trans ht.2 hxb⟩)
  obtain ⟨c₂, hc₂, hs₂⟩ := exists_hasDerivAt_eq_slope f f' hxb
    (hf_cont.mono (Set.Icc_subset_Icc_left hx.1))
    (fun t ht => hf_deriv t ⟨lt_trans hax ht.1, ht.2⟩)
  have hc₁_mem : c₁ ∈ Set.Ioo a b := ⟨hc₁.1, lt_trans hc₁.2 hxb⟩
  have hc₂_mem : c₂ ∈ Set.Ioo a b := ⟨lt_trans hax hc₂.1, hc₂.2⟩
  have hle : f' c₁ ≤ f' c₂ := hf'_mono hc₁_mem hc₂_mem (le_of_lt (lt_trans hc₁.2 hc₂.1))
  have hpos1 : 0 < f' c₁ := by
    rw [hs₁]; exact div_pos (by linarith) (by linarith)
  have hneg2 : f' c₂ < 0 := by
    rw [hs₂]; exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  linarith

/-- Endpoint minimum principle: if `f` is continuous on `[a, b]` and has an antitone derivative
    `f'` on `(a, b)`, then `min (f a) (f b) ≤ f(x)` for all `x ∈ [a, b]`. -/
private lemma min_endpoints_le_of_deriv_antitoneOn {a b : ℝ} (f f' : ℝ → ℝ)
    (hf_cont : ContinuousOn f (Set.Icc a b))
    (hf_deriv : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x)
    (hf'_anti : AntitoneOn f' (Set.Ioo a b)) :
    ∀ x ∈ Set.Icc a b, min (f a) (f b) ≤ f x := by
  intro x hx
  have h := le_max_endpoints_of_deriv_monotoneOn (fun t => -f t) (fun t => -f' t)
    hf_cont.neg (fun t ht => (hf_deriv t ht).neg)
    (fun u hu v hv huv => neg_le_neg (hf'_anti hu hv huv)) x hx
  have hmin : max (-f a) (-f b) = -min (f a) (f b) := by
    rcases le_total (f a) (f b) with hab | hba
    · rw [min_eq_left hab, max_eq_left (neg_le_neg hab)]
    · rw [min_eq_right hba, max_eq_right (neg_le_neg hba)]
  linarith

/-- `negPLogP` is continuous on `[0, ∞)`. -/
private lemma continuousOn_negPLogP : ContinuousOn negPLogP (Set.Ici 0) := by
  have hcont : Continuous (fun p : ℝ => Real.negMulLog p / Real.log 2) :=
    Real.continuous_negMulLog.div_const (Real.log 2)
  exact hcont.continuousOn.congr (fun p hp => negPLogP_eq_negMulLog hp)

/-- Derivative of `negPLogP` on `(0, ∞)` is `-(ln p + 1) / ln 2`. -/
private lemma hasDerivAt_negPLogP {p : ℝ} (hp : 0 < p) :
    HasDerivAt negPLogP (-(Real.log p + 1) / Real.log 2) p := by
  have h1 : HasDerivAt (fun t : ℝ => -t * Real.log t / Real.log 2)
      (-(Real.log p + 1) / Real.log 2) p := by
    have ha : HasDerivAt (fun t : ℝ => -t) (-1) p := (hasDerivAt_id p).neg
    have hb : HasDerivAt Real.log p⁻¹ p := Real.hasDerivAt_log (ne_of_gt hp)
    have hm := (ha.mul hb).div_const (Real.log 2)
    convert hm using 1
    field_simp [ne_of_gt hp, log_two_ne_zero]
    ring
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hp] with t ht
  unfold negPLogP log2
  rw [ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr ht))]
  ring

/-! ### Section 3: Fourier Parameter `t(p)` and the Three `Δ₃` Lemmas -/

/-- Normalized squared Fourier coefficient on `ℤ/3ℤ`:
    `t(p) = (3 (p₀² + p₁² + p₂²) - 1) / 2`. -/
private def t3 (p : ProbDist (Fin 3)) : ℝ :=
  (3 * (p.pmf 0 ^ 2 + p.pmf 1 ^ 2 + p.pmf 2 ^ 2) - 1) / 2

private lemma t3_nonneg (p : ProbDist (Fin 3)) : 0 ≤ t3 p := by
  unfold t3
  have hs : p.pmf 0 + p.pmf 1 + p.pmf 2 = 1 := by
    simpa [Fin.sum_univ_three] using p.sum_one
  nlinarith [sq_nonneg (p.pmf 0 - p.pmf 1), sq_nonneg (p.pmf 1 - p.pmf 2),
    sq_nonneg (p.pmf 2 - p.pmf 0)]

private lemma t3_le_one (p : ProbDist (Fin 3)) : t3 p ≤ 1 := by
  unfold t3
  have hs : p.pmf 0 + p.pmf 1 + p.pmf 2 = 1 := by
    simpa [Fin.sum_univ_three] using p.sum_one
  have h0 := p.nonneg 0; have h1 := p.nonneg 1; have h2 := p.nonneg 2
  nlinarith [mul_nonneg h0 h1, mul_nonneg h1 h2, mul_nonneg h2 h0]

/-- Addition modulo `3` on `Fin 3`. -/
private def add3 (xy : Fin 3 × Fin 3) : Fin 3 :=
  ⟨(xy.1.1 + xy.2.1) % 3, Nat.mod_lt _ (by omega)⟩

/-- Cyclic convolution on `ℤ/3ℤ`. -/
private def conv3 (p q : ProbDist (Fin 3)) : ProbDist (Fin 3) :=
  (p.prod q).map add3

private lemma conv3_pmf (p q : ProbDist (Fin 3)) :
    (conv3 p q).pmf 0 = p.pmf 0 * q.pmf 0 + p.pmf 1 * q.pmf 2 + p.pmf 2 * q.pmf 1 ∧
    (conv3 p q).pmf 1 = p.pmf 0 * q.pmf 1 + p.pmf 1 * q.pmf 0 + p.pmf 2 * q.pmf 2 ∧
    (conv3 p q).pmf 2 = p.pmf 0 * q.pmf 2 + p.pmf 1 * q.pmf 1 + p.pmf 2 * q.pmf 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · unfold conv3 ProbDist.map ProbDist.prod
    dsimp only
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_three, add3]
    norm_num

/-- **Lemma 0 (Fourier multiplicativity on `ℤ/3ℤ`)**: `t(p * q) = t(p) t(q)`. -/
private lemma t3_conv3 (p q : ProbDist (Fin 3)) :
    t3 (conv3 p q) = t3 p * t3 q := by
  unfold t3
  obtain ⟨h0, h1, h2⟩ := conv3_pmf p q
  rw [h0, h1, h2]
  have hp : p.pmf 0 + p.pmf 1 + p.pmf 2 = 1 := by simpa [Fin.sum_univ_three] using p.sum_one
  have hq : q.pmf 0 + q.pmf 1 + q.pmf 2 = 1 := by simpa [Fin.sum_univ_three] using q.sum_one
  have hp2 : p.pmf 2 = 1 - p.pmf 0 - p.pmf 1 := by linarith
  have hq2 : q.pmf 2 = 1 - q.pmf 0 - q.pmf 1 := by linarith
  rw [hp2, hq2]
  ring

/-- **Lemma 3a (Rényi-2 lower bound on `Δ₃`)**:
    `log₂ 3 - log₂(1 + 2 t(p)) ≤ H(p)`. -/
private lemma lemma3a (p : ProbDist (Fin 3)) :
    log2 3 - log2 (1 + 2 * t3 p) ≤ shannonEntropy p := by
  set S : ℝ := p.pmf 0 ^ 2 + p.pmf 1 ^ 2 + p.pmf 2 ^ 2
  have hs : p.pmf 0 + p.pmf 1 + p.pmf 2 = 1 := by simpa [Fin.sum_univ_three] using p.sum_one
  have hS_ge : (1 : ℝ) / 3 ≤ S := by
    dsimp only [S]
    nlinarith [sq_nonneg (p.pmf 0 - p.pmf 1), sq_nonneg (p.pmf 1 - p.pmf 2),
      sq_nonneg (p.pmf 2 - p.pmf 0)]
  have hS_pos : 0 < S := by linarith
  have h12t : 1 + 2 * t3 p = 3 * S := by unfold t3; dsimp only [S]; ring
  have hlhs : log2 3 - log2 (1 + 2 * t3 p) = -Real.log S / Real.log 2 := by
    rw [h12t]
    unfold log2
    rw [Real.log_mul (by norm_num) (ne_of_gt hS_pos)]
    ring
  rw [hlhs, shannonEntropy_eq_sum_negMulLog]
  refine div_le_div_of_nonneg_right ?_ (le_of_lt log_two_pos)
  have hterm : ∀ i : Fin 3,
      p.pmf i * Real.log (p.pmf i) - p.pmf i * Real.log S ≤ p.pmf i ^ 2 / S - p.pmf i := by
    intro i
    rcases (p.nonneg i).eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    · have hlog := Real.log_le_sub_one_of_pos (div_pos hpos hS_pos)
      rw [Real.log_div (ne_of_gt hpos) (ne_of_gt hS_pos)] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hpos)
      have heq : p.pmf i * (p.pmf i / S - 1) = p.pmf i ^ 2 / S - p.pmf i := by ring
      linarith
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 3))) (fun i _ => hterm i)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div,
    p.sum_one, one_mul] at hsum
  have hsum_sq : ∑ i : Fin 3, p.pmf i ^ 2 = S := by
    simp only [Fin.sum_univ_three, S]
  rw [hsum_sq, div_self (ne_of_gt hS_pos), sub_self] at hsum
  have hneg : ∑ i : Fin 3, Real.negMulLog (p.pmf i) = -(∑ i : Fin 3, p.pmf i * Real.log (p.pmf i)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Real.negMulLog]
  linarith

/-- Parametrized functional `Ψ_b(x, y) = t(x, y) + b H(x, y)` on the ordered 2-simplex. -/
private def psiB (b x y : ℝ) : ℝ :=
  (3 * x - 1) ^ 2 / 4 + 3 * y ^ 2 +
    b * (negPLogP x + negPLogP ((1 - x) / 2 + y) + negPLogP ((1 - x) / 2 - y))

/-- Unified `y`-concavity monotonicity (eq. (2)–(3) of the proof):
    for any `b > ln 2` and `x ∈ [1/3, 1)`, `y ↦ Ψ_b(x, y)` is antitone on `[0, (1 - x) / 2]`. -/
private lemma psiB_antitone_y {b x : ℝ} (hb : Real.log 2 < b)
    (hxlo : 1 / 3 ≤ x) (hxhi : x < 1) :
    AntitoneOn (psiB b x) (Set.Icc 0 ((1 - x) / 2)) := by
  set r : ℝ := (1 - x) / 2
  have hr_pos : 0 < r := by dsimp only [r]; linarith
  have hr_le : r ≤ 1 / 3 := by dsimp only [r]; linarith
  let f' : ℝ → ℝ := fun y => 6 * y - b * (Real.log (r + y) - Real.log (r - y)) / Real.log 2
  have hcont : ContinuousOn (psiB b x) (Set.Icc 0 r) := by
    unfold psiB
    have h1 : ContinuousOn (fun y : ℝ => negPLogP (r + y)) (Set.Icc 0 r) :=
      continuousOn_negPLogP.comp (continuous_const.add continuous_id).continuousOn
        (fun y hy => Set.mem_Ici.mpr (by linarith [hy.1, hr_pos]))
    have h2 : ContinuousOn (fun y : ℝ => negPLogP (r - y)) (Set.Icc 0 r) :=
      continuousOn_negPLogP.comp (continuous_const.sub continuous_id).continuousOn
        (fun y hy => Set.mem_Ici.mpr (by linarith [hy.2]))
    exact (continuousOn_const.add (continuousOn_const.mul (continuous_pow 2).continuousOn)).add
      (continuousOn_const.mul ((continuousOn_const.add h1).add h2))
  refine antitoneOn_of_deriv2_nonpos_Icc (psiB b x) f' hr_pos hcont ?_ ?_ (by simp [f'])
  · intro y hy
    have hp : 0 < r + y := by linarith [hy.1, hr_pos]
    have hm : 0 < r - y := by linarith [hy.2]
    have hd1 : HasDerivAt (fun t : ℝ => (3 * x - 1) ^ 2 / 4 + 3 * t ^ 2) (6 * y) y := by
      have hsq : HasDerivAt (fun t : ℝ => 3 * t ^ 2) (6 * y) y := by
        convert (hasDerivAt_pow 2 y).const_mul 3 using 1; ring
      exact hsq.const_add _
    have hd2 : HasDerivAt (fun t : ℝ => negPLogP (r + t))
        (-(Real.log (r + y) + 1) / Real.log 2) y := by
      have hc : HasDerivAt (fun t : ℝ => negPLogP (r + t))
          (-(Real.log (r + y) + 1) / Real.log 2 * 1) y :=
        (hasDerivAt_negPLogP hp).comp y ((hasDerivAt_id y).const_add r)
      convert hc using 1; ring
    have hd3 : HasDerivAt (fun t : ℝ => negPLogP (r - t))
        ((Real.log (r - y) + 1) / Real.log 2) y := by
      have hc : HasDerivAt (fun t : ℝ => negPLogP (r - t))
          (-(Real.log (r - y) + 1) / Real.log 2 * (-1)) y :=
        (hasDerivAt_negPLogP hm).comp y ((hasDerivAt_id y).const_sub r)
      convert hc using 1; ring
    have htot : HasDerivAt (psiB b x)
        (6 * y + b * (0 + -(Real.log (r + y) + 1) / Real.log 2 +
          (Real.log (r - y) + 1) / Real.log 2)) y :=
      hd1.fun_add ((((hasDerivAt_const y (negPLogP x)).fun_add hd2).fun_add hd3).const_mul b)
    convert htot using 1
    dsimp only [f']
    field_simp [log_two_ne_zero]
    ring
  · intro y hy
    have hp : 0 < r + y := by linarith [hy.1, hr_pos]
    have hm : 0 < r - y := by linarith [hy.2]
    have hsq_pos : 0 < r ^ 2 - y ^ 2 := by nlinarith [hy.1, hy.2, hr_pos]
    have hd1 : HasDerivAt (fun t : ℝ => 6 * t) 6 y := by
      simpa using (hasDerivAt_id y).const_mul 6
    have hd2 : HasDerivAt (fun t : ℝ => Real.log (r + t)) ((r + y)⁻¹) y := by
      have hc : HasDerivAt (fun t : ℝ => Real.log (r + t)) ((r + y)⁻¹ * 1) y :=
        (Real.hasDerivAt_log (ne_of_gt hp)).comp y ((hasDerivAt_id y).const_add r)
      convert hc using 1; ring
    have hd3 : HasDerivAt (fun t : ℝ => Real.log (r - t)) (-(r - y)⁻¹) y := by
      have hc : HasDerivAt (fun t : ℝ => Real.log (r - t)) ((r - y)⁻¹ * (-1)) y :=
        (Real.hasDerivAt_log (ne_of_gt hm)).comp y ((hasDerivAt_id y).const_sub r)
      convert hc using 1; ring
    have htot : HasDerivAt f' (6 - b * ((r + y)⁻¹ - -(r - y)⁻¹) / Real.log 2) y :=
      hd1.fun_sub (((hd2.fun_sub hd3).const_mul b).div_const (Real.log 2))
    refine ⟨6 - b * (2 * r / (r ^ 2 - y ^ 2)) / Real.log 2, ?_, ?_⟩
    · convert htot using 1
      field_simp [ne_of_gt hp, ne_of_gt hm, ne_of_gt hsq_pos, log_two_ne_zero]
      ring
    · have hfrac : 6 ≤ 2 * r / (r ^ 2 - y ^ 2) := by
        rw [le_div_iff₀ hsq_pos]
        have h3r : 6 * r ^ 2 ≤ 2 * r := by nlinarith [hr_pos, hr_le]
        nlinarith [sq_nonneg y]
      have hmul : b * 6 ≤ b * (2 * r / (r ^ 2 - y ^ 2)) :=
        mul_le_mul_of_nonneg_left hfrac (by linarith [log_two_pos, hb])
      have hdiv : 6 * b / Real.log 2 ≤ b * (2 * r / (r ^ 2 - y ^ 2)) / Real.log 2 :=
        div_le_div_of_nonneg_right (by linarith) (le_of_lt log_two_pos)
      have h6 : 6 < 6 * b / Real.log 2 := by
        rw [lt_div_iff₀ log_two_pos]; linarith
      linarith

/-- One-variable upper envelope `g_b(x) = Ψ_b(x, 0) - b log₂ 3` on `[1/3, 1]`. -/
private def gEnv (b x : ℝ) : ℝ :=
  psiB b x 0 - b * log2 3

/-- Derivative `g_b'(x) = (3/2)(3x - 1) - b log₂(2x / (1 - x))` on `(1/3, 1)`. -/
private def gEnv' (b x : ℝ) : ℝ :=
  (3 / 2 : ℝ) * (3 * x - 1) - b * Real.log (2 * x / (1 - x)) / Real.log 2

private lemma gEnv_third (b : ℝ) : gEnv b (1 / 3) = 0 := by
  unfold gEnv psiB negPLogP log2
  have h13 : ¬ ((1 : ℝ) / 3 ≤ 0) := by norm_num
  have h13' : (1 - (1 : ℝ) / 3) / 2 + 0 = 1 / 3 := by norm_num
  have h13'' : (1 - (1 : ℝ) / 3) / 2 - 0 = 1 / 3 := by norm_num
  rw [h13', h13'']
  simp only [h13, ↓reduceIte]
  rw [one_div, Real.log_inv]
  field_simp [log_two_ne_zero]
  ring

private lemma gEnv'_third (b : ℝ) : gEnv' b (1 / 3) = 0 := by
  unfold gEnv'
  have h : 2 * ((1 : ℝ) / 3) / (1 - 1 / 3) = 1 := by norm_num
  rw [h, Real.log_one]
  ring

private lemma hasDerivAt_gEnv {b x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt (gEnv b) (gEnv' b x) x := by
  have h1mx : 0 < 1 - x := by linarith
  have hr : 0 < (1 - x) / 2 := by linarith
  have hd1 : HasDerivAt (fun t : ℝ => (3 * t - 1) ^ 2 / 4 + 3 * (0 : ℝ) ^ 2)
      ((3 / 2 : ℝ) * (3 * x - 1)) x := by
    have ha : HasDerivAt (fun t : ℝ => 3 * t - 1) 3 x := by
      simpa using ((hasDerivAt_id x).const_mul 3).sub_const 1
    have hb := (ha.pow 2).div_const 4
    have hc := hb.add_const (3 * (0 : ℝ) ^ 2)
    convert hc using 1; ring
  have hd2 : HasDerivAt negPLogP (-(Real.log x + 1) / Real.log 2) x :=
    hasDerivAt_negPLogP hx0
  have hd3 : HasDerivAt (fun t : ℝ => negPLogP ((1 - t) / 2 + 0))
      ((Real.log ((1 - x) / 2) + 1) / (2 * Real.log 2)) x := by
    have hin : HasDerivAt (fun t : ℝ => (1 - t) / 2 + 0) (-(1 / 2 : ℝ)) x := by
      have h' : HasDerivAt (fun t : ℝ => (1 - t) / 2 + 0) ((-1 : ℝ) / 2) x :=
        (((hasDerivAt_id x).const_sub 1).div_const 2).add_const 0
      convert h' using 1; ring
    have hc := (hasDerivAt_negPLogP (by linarith : 0 < (1 - x) / 2 + 0)).comp x hin
    change HasDerivAt (fun t : ℝ => negPLogP ((1 - t) / 2 + 0)) _ x at hc
    convert hc using 1
    rw [add_zero]
    ring
  have hd4 : HasDerivAt (fun t : ℝ => negPLogP ((1 - t) / 2 - 0))
      ((Real.log ((1 - x) / 2) + 1) / (2 * Real.log 2)) x := by
    simpa only [sub_zero, add_zero] using hd3
  have htot : HasDerivAt (gEnv b)
      ((3 / 2 : ℝ) * (3 * x - 1) +
        b * (-(Real.log x + 1) / Real.log 2 +
          (Real.log ((1 - x) / 2) + 1) / (2 * Real.log 2) +
          (Real.log ((1 - x) / 2) + 1) / (2 * Real.log 2))) x :=
    (hd1.fun_add (((hd2.fun_add hd3).fun_add hd4).const_mul b)).sub_const (b * log2 3)
  convert htot using 1
  unfold gEnv'
  have hlog : Real.log (2 * x / (1 - x)) = Real.log x - Real.log ((1 - x) / 2) := by
    have heq : 2 * x / (1 - x) = x / ((1 - x) / 2) := by
      field_simp [ne_of_gt h1mx]
    rw [heq, Real.log_div (ne_of_gt hx0) (ne_of_gt hr)]
  rw [hlog]
  field_simp [log_two_ne_zero]
  ring

private lemma hasDerivAt_gEnv' {b x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt (gEnv' b) (9 / 2 - b / (Real.log 2 * x * (1 - x))) x := by
  have h1mx : 0 < 1 - x := by linarith
  have hfrac_pos : 0 < 2 * x / (1 - x) := div_pos (by linarith) h1mx
  have hd1 : HasDerivAt (fun t : ℝ => (3 / 2 : ℝ) * (3 * t - 1)) (9 / 2) x := by
    have ha : HasDerivAt (fun t : ℝ => 3 * t - 1) 3 x := by
      simpa using ((hasDerivAt_id x).const_mul 3).sub_const 1
    convert ha.const_mul (3 / 2 : ℝ) using 1; ring
  have hd2 : HasDerivAt (fun t : ℝ => 2 * t / (1 - t)) (2 / (1 - x) ^ 2) x := by
    have ha : HasDerivAt (fun t : ℝ => 2 * t) 2 x := by
      simpa using (hasDerivAt_id x).const_mul 2
    have hb : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := (hasDerivAt_id x).const_sub 1
    convert ha.div hb (ne_of_gt h1mx) using 1
    field_simp [ne_of_gt h1mx]; ring
  have hdlog := hd2.log (ne_of_gt hfrac_pos)
  have hd3 := (hdlog.const_mul b).div_const (Real.log 2)
  have htot : HasDerivAt (gEnv' b)
      (9 / 2 - b * ((2 / (1 - x) ^ 2) / (2 * x / (1 - x))) / Real.log 2) x :=
    hd1.fun_sub hd3
  convert htot using 1
  field_simp [ne_of_gt hx0, ne_of_gt h1mx, log_two_ne_zero]

/-- Unified upper-envelope maximization (eq. (4) of the proof):
    if `ln 2 < b < (9/8) ln 2` and `x* ∈ [2/3, 1)` satisfies `g_b'(x*) = 0`, then
    `g_b(x) ≤ max 0 (g_b(x*))` for all `x ∈ [1/3, 1]`. -/
private lemma gEnv_le_max_zero_peak {b xstar : ℝ}
    (hb_lo : Real.log 2 < b) (hb_hi : b < (9 / 8) * Real.log 2)
    (hxs_lo : 2 / 3 ≤ xstar) (hxs_hi : xstar < 1)
    (hxs_crit : gEnv' b xstar = 0) :
    ∀ x ∈ Set.Icc (1 / 3 : ℝ) 1, gEnv b x ≤ max 0 (gEnv b xstar) := by
  have hb_pos : 0 < b := lt_trans log_two_pos hb_lo
  -- Explicit inflection points x₁ = 1/2 - δ, x₂ = 1/2 + δ where x(1 - x) = 2b / (9 ln 2)
  set c : ℝ := 2 * b / (9 * Real.log 2)
  have hc_lo : (2 : ℝ) / 9 < c := by
    dsimp only [c]; rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
  have hc_hi : c < 1 / 4 := by
    dsimp only [c]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  set δ : ℝ := Real.sqrt (1 / 4 - c)
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (by linarith)
  have hδ_sq : δ ^ 2 = 1 / 4 - c := Real.sq_sqrt (by linarith)
  have hδ_lt : δ < 1 / 6 := by
    have hsq : δ ^ 2 < (1 / 6 : ℝ) ^ 2 := by rw [hδ_sq]; linarith
    nlinarith [hδ_pos]
  set x₁ : ℝ := 1 / 2 - δ
  set x₂ : ℝ := 1 / 2 + δ
  have hx₁_gt : (1 : ℝ) / 3 < x₁ := by dsimp only [x₁]; linarith
  have hx₁_lt : x₁ < x₂ := by dsimp only [x₁, x₂]; linarith
  have hx₂_lt : x₂ < xstar := by dsimp only [x₂]; linarith
  -- Continuity of g_b on [1/3, 1]
  have hg_cont : ContinuousOn (gEnv b) (Set.Icc (1 / 3 : ℝ) 1) := by
    unfold gEnv psiB
    have h1 : ContinuousOn negPLogP (Set.Icc (1 / 3 : ℝ) 1) :=
      continuousOn_negPLogP.mono (fun t ht => Set.mem_Ici.mpr (by linarith [ht.1]))
    have h2 : ContinuousOn (fun t : ℝ => negPLogP ((1 - t) / 2 + 0)) (Set.Icc (1 / 3 : ℝ) 1) :=
      continuousOn_negPLogP.comp
        (((continuous_const.sub continuous_id).div_const 2).add continuous_const).continuousOn
        (fun t ht => Set.mem_Ici.mpr (by linarith [ht.2]))
    have h3 : ContinuousOn (fun t : ℝ => negPLogP ((1 - t) / 2 - 0)) (Set.Icc (1 / 3 : ℝ) 1) :=
      continuousOn_negPLogP.comp
        (((continuous_const.sub continuous_id).div_const 2).sub continuous_const).continuousOn
        (fun t ht => Set.mem_Ici.mpr (by linarith [ht.2]))
    have hpoly : ContinuousOn (fun t : ℝ => (3 * t - 1) ^ 2 / 4 + 3 * (0 : ℝ) ^ 2)
        (Set.Icc (1 / 3 : ℝ) 1) :=
      ((((continuous_const.mul continuous_id).sub continuous_const).pow 2).div_const 4 |>.add
        continuous_const).continuousOn
    exact (hpoly.add (continuousOn_const.mul ((h1.add h2).add h3))).sub continuousOn_const
  -- Sign of g_b''(t) in terms of (t - x₁)(x₂ - t)
  have hdd_sign : ∀ t : ℝ, 0 < t → t < 1 →
      9 / 2 - b / (Real.log 2 * t * (1 - t)) =
        (9 / 2) * ((t - x₁) * (x₂ - t)) / (t * (1 - t)) := by
    intro t ht0 ht1
    have hprod : (t - x₁) * (x₂ - t) = t * (1 - t) - c := by
      have : (t - x₁) * (x₂ - t) = δ ^ 2 - (t - 1 / 2) ^ 2 := by
        dsimp only [x₁, x₂]; ring
      rw [this, hδ_sq]; ring
    rw [hprod]
    dsimp only [c]
    field_simp [ne_of_gt ht0, ne_of_gt (sub_pos.mpr ht1), log_two_ne_zero]
  -- Interval 1: [1/3, x₁] -> g_b'' ≤ 0 and g_b'(1/3) = 0 -> g_b antitone, so g_b ≤ g_b(1/3) = 0
  have hI1 : ∀ x ∈ Set.Icc (1 / 3 : ℝ) x₁, gEnv b x ≤ 0 := by
    have hanti : AntitoneOn (gEnv b) (Set.Icc (1 / 3 : ℝ) x₁) :=
      antitoneOn_of_deriv2_nonpos_Icc (gEnv b) (gEnv' b) hx₁_gt
        (hg_cont.mono (Set.Icc_subset_Icc_right (by linarith)))
        (fun t ht => hasDerivAt_gEnv (by linarith [ht.1]) (by linarith [ht.2]))
        (fun t ht => by
          refine ⟨9 / 2 - b / (Real.log 2 * t * (1 - t)),
            hasDerivAt_gEnv' (by linarith [ht.1]) (by linarith [ht.2]), ?_⟩
          rw [hdd_sign t (by linarith [ht.1]) (by linarith [ht.2])]
          have hnum : (t - x₁) * (x₂ - t) ≤ 0 := by nlinarith [ht.2, hx₁_lt]
          have hden : 0 < t * (1 - t) := mul_pos (by linarith [ht.1]) (by linarith [ht.2])
          exact div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hden))
        (gEnv'_third b)
    intro x hx
    rw [← gEnv_third b]
    exact hanti ⟨le_rfl, le_of_lt hx₁_gt⟩ hx hx.1
  -- Interval 3: [x₂, 1) -> g_b'' ≤ 0 -> g_b' antitone on [x₂, 1)
  have hg'_anti_right : AntitoneOn (gEnv' b) (Set.Ico x₂ 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ico x₂ 1)
      (fun t ht => (hasDerivAt_gEnv' (by linarith [ht.1]) ht.2).continuousAt.continuousWithinAt)
      (fun t ht => by
        rw [interior_Ico] at ht
        exact (hasDerivAt_gEnv' (by linarith [ht.1]) ht.2).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [interior_Ico] at ht
        rw [(hasDerivAt_gEnv' (by linarith [ht.1]) ht.2).deriv,
          hdd_sign t (by linarith [ht.1]) ht.2]
        have hnum : (t - x₁) * (x₂ - t) ≤ 0 := by nlinarith [ht.1, hx₁_lt]
        have hden : 0 < t * (1 - t) := mul_pos (by linarith [ht.1]) (by linarith [ht.2])
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hden))
  -- On [x₂, xstar], g_b' ≥ g_b'(xstar) = 0 -> g_b monotone -> g_b(x) ≤ g_b(xstar)
  have hI3a : ∀ x ∈ Set.Icc x₂ xstar, gEnv b x ≤ gEnv b xstar := by
    have hmono : MonotoneOn (gEnv b) (Set.Icc x₂ xstar) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc x₂ xstar)
        (hg_cont.mono (Set.Icc_subset_Icc (by linarith) (le_of_lt hxs_hi)))
        (fun t ht => by
          rw [interior_Icc] at ht
          exact (hasDerivAt_gEnv (by linarith [ht.1]) (by linarith [ht.2])).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [interior_Icc] at ht
          rw [(hasDerivAt_gEnv (by linarith [ht.1]) (by linarith [ht.2])).deriv, ← hxs_crit]
          exact hg'_anti_right ⟨le_of_lt ht.1, lt_trans ht.2 hxs_hi⟩ ⟨le_of_lt hx₂_lt, hxs_hi⟩
            (le_of_lt ht.2))
    intro x hx
    exact hmono hx ⟨le_of_lt hx₂_lt, le_rfl⟩ hx.2
  -- On [xstar, 1], g_b' ≤ g_b'(xstar) = 0 -> g_b antitone -> g_b(x) ≤ g_b(xstar)
  have hI3b : ∀ x ∈ Set.Icc xstar 1, gEnv b x ≤ gEnv b xstar := by
    have hanti : AntitoneOn (gEnv b) (Set.Icc xstar 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc xstar 1)
        (hg_cont.mono (Set.Icc_subset_Icc_left (by linarith)))
        (fun t ht => by
          rw [interior_Icc] at ht
          exact (hasDerivAt_gEnv (by linarith [ht.1]) ht.2).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [interior_Icc] at ht
          rw [(hasDerivAt_gEnv (by linarith [ht.1]) ht.2).deriv, ← hxs_crit]
          exact hg'_anti_right ⟨le_of_lt hx₂_lt, hxs_hi⟩ ⟨le_of_lt (lt_trans hx₂_lt ht.1), ht.2⟩
            (le_of_lt ht.1))
    intro x hx
    exact hanti ⟨le_rfl, le_of_lt hxs_hi⟩ hx hx.1
  -- Interval 2: [x₁, x₂] -> g_b'' ≥ 0 -> g_b' monotone -> g_b(x) ≤ max (g_b x₁) (g_b x₂)
  have hI2 : ∀ x ∈ Set.Icc x₁ x₂, gEnv b x ≤ max 0 (gEnv b xstar) := by
    have hg'_mono_mid : MonotoneOn (gEnv' b) (Set.Ioo x₁ x₂) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ioo x₁ x₂)
        (fun t ht => (hasDerivAt_gEnv' (by linarith [ht.1]) (by linarith [ht.2])).continuousAt.continuousWithinAt)
        (fun t ht => by
          rw [interior_Ioo] at ht
          exact (hasDerivAt_gEnv' (by linarith [ht.1]) (by linarith [ht.2])).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [interior_Ioo] at ht
          rw [(hasDerivAt_gEnv' (by linarith [ht.1]) (by linarith [ht.2])).deriv,
            hdd_sign t (by linarith [ht.1]) (by linarith [ht.2])]
          have hnum : 0 ≤ (t - x₁) * (x₂ - t) := by nlinarith [ht.1, ht.2]
          have hden : 0 < t * (1 - t) := mul_pos (by linarith [ht.1]) (by linarith [ht.2])
          exact div_nonneg (by linarith) (le_of_lt hden))
    intro x hx
    have hle := le_max_endpoints_of_deriv_monotoneOn (gEnv b) (gEnv' b)
      (hg_cont.mono (Set.Icc_subset_Icc (le_of_lt hx₁_gt) (by linarith)))
      (fun t ht => hasDerivAt_gEnv (by linarith [ht.1]) (by linarith [ht.2]))
      hg'_mono_mid x hx
    have h1 : gEnv b x₁ ≤ 0 := hI1 x₁ ⟨le_of_lt hx₁_gt, le_rfl⟩
    have h2 : gEnv b x₂ ≤ gEnv b xstar := hI3a x₂ ⟨le_rfl, le_of_lt hx₂_lt⟩
    exact le_trans hle (max_le_max h1 h2)
  -- Assemble all four subintervals covering [1/3, 1]
  intro x hx
  by_cases h1 : x ≤ x₁
  · exact le_trans (hI1 x ⟨hx.1, h1⟩) (le_max_left _ _)
  · by_cases h2 : x ≤ x₂
    · exact hI2 x ⟨le_of_not_ge h1, h2⟩
    · by_cases h3 : x ≤ xstar
      · exact le_trans (hI3a x ⟨le_of_not_ge h2, h3⟩) (le_max_right _ _)
      · exact le_trans (hI3b x ⟨le_of_not_ge h3, hx.2⟩) (le_max_right _ _)

/-- Reduction of symmetric `Δ₃` inequalities to ordered triples `a ≥ b ≥ c ≥ 0`. -/
private lemma ordered_triple_of_probDist (p : ProbDist (Fin 3)) :
    ∃ x y : ℝ, 1 / 3 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ (1 - x) / 2 ∧ y ≤ (3 * x - 1) / 2 ∧
      t3 p = (3 * x - 1) ^ 2 / 4 + 3 * y ^ 2 ∧
      shannonEntropy p = negPLogP x + negPLogP ((1 - x) / 2 + y) + negPLogP ((1 - x) / 2 - y) := by
  set a := p.pmf 0; set b := p.pmf 1; set c := p.pmf 2
  have ha : 0 ≤ a := p.nonneg 0; have hb : 0 ≤ b := p.nonneg 1; have hc : 0 ≤ c := p.nonneg 2
  have hsum : a + b + c = 1 := by simpa [Fin.sum_univ_three, a, b, c] using p.sum_one
  have ht_eq : t3 p = (3 * (a ^ 2 + b ^ 2 + c ^ 2) - 1) / 2 := rfl
  have hH_eq : shannonEntropy p = negPLogP a + negPLogP b + negPLogP c := by
    unfold shannonEntropy; simp only [Fin.sum_univ_three, a, b, c]
  have hsort : ∃ u v w : ℝ, u ≥ v ∧ v ≥ w ∧ w ≥ 0 ∧ u + v + w = 1 ∧
      u ^ 2 + v ^ 2 + w ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 ∧
      negPLogP u + negPLogP v + negPLogP w = negPLogP a + negPLogP b + negPLogP c := by
    rcases le_total a b with hab | hba
    · rcases le_total b c with hbc | hcb
      · exact ⟨c, b, a, hbc, hab, ha, by linarith, by ring, by ring⟩
      · rcases le_total a c with hac | hca
        · exact ⟨b, c, a, hcb, hac, ha, by linarith, by ring, by ring⟩
        · exact ⟨b, a, c, hab, hca, hc, by linarith, by ring, by ring⟩
    · rcases le_total a c with hac | hca
      · exact ⟨c, a, b, hac, hba, hb, by linarith, by ring, by ring⟩
      · rcases le_total b c with hbc | hcb
        · exact ⟨a, c, b, hca, hbc, hb, by linarith, by ring, by ring⟩
        · exact ⟨a, b, c, hba, hcb, hc, by linarith, by ring, by ring⟩
  obtain ⟨u, v, w, huv, hvw, hw0, huvw, hsq, hH⟩ := hsort
  set y : ℝ := (v - w) / 2
  refine ⟨u, y, by linarith, by linarith, by dsimp only [y]; linarith,
    by dsimp only [y]; linarith, by dsimp only [y]; linarith, ?_, ?_⟩
  · rw [ht_eq, ← hsq]
    have hv : v = (1 - u) / 2 + y := by dsimp only [y]; linarith
    have hw : w = (1 - u) / 2 - y := by dsimp only [y]; linarith
    rw [hv, hw]; ring
  · rw [hH_eq, ← hH]
    have hv : (1 - u) / 2 + y = v := by dsimp only [y]; linarith
    have hw : (1 - u) / 2 - y = w := by dsimp only [y]; linarith
    rw [hv, hw]

/-- **Lemma 1**: For every `p ∈ Δ₃`, `t(p) ≤ (3/4) (log₂ 3 - H(p))`. -/
private lemma lemma1 (p : ProbDist (Fin 3)) :
    t3 p ≤ (3 / 4 : ℝ) * (log2 3 - shannonEntropy p) := by
  obtain ⟨x, y, hxlo, hxhi, hy0, hymax1, _, ht, hH⟩ := ordered_triple_of_probDist p
  have hpsi_eq : t3 p + (3 / 4 : ℝ) * shannonEntropy p = psiB (3 / 4) x y := by
    rw [ht, hH]; rfl
  have hle_y0 : psiB (3 / 4) x y ≤ psiB (3 / 4) x 0 := by
    rcases eq_or_lt_of_le hxhi with rfl | hxlt
    · have hy : y = 0 := by linarith
      rw [hy]
    · exact psiB_antitone_y (by linarith [log_two_le]) hxlo hxlt
        ⟨le_rfl, by linarith⟩ ⟨hy0, hymax1⟩ hy0
  have hcrit : gEnv' (3 / 4) (2 / 3) = 0 := by
    unfold gEnv'
    have h4 : 2 * ((2 : ℝ) / 3) / (1 - 2 / 3) = 2 ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow]
    push_cast
    field_simp [log_two_ne_zero]
    ring
  have hpeak : gEnv (3 / 4) (2 / 3) = 0 := by
    unfold gEnv psiB negPLogP log2
    have h23 : ¬ ((2 : ℝ) / 3 ≤ 0) := by norm_num
    have h16 : ¬ ((1 : ℝ) / 6 ≤ 0) := by norm_num
    have heq1 : (1 - (2 : ℝ) / 3) / 2 + 0 = 1 / 6 := by norm_num
    have heq2 : (1 - (2 : ℝ) / 3) / 2 - 0 = 1 / 6 := by norm_num
    rw [heq1, heq2]
    simp only [h23, h16, ↓reduceIte]
    have hl1 : Real.log ((2 : ℝ) / 3) = Real.log 2 - Real.log 3 :=
      Real.log_div (by norm_num) (by norm_num)
    have hl2 : Real.log ((1 : ℝ) / 6) = -(Real.log 2 + Real.log 3) := by
      rw [one_div, Real.log_inv, show (6 : ℝ) = 2 * 3 by norm_num,
        Real.log_mul (by norm_num) (by norm_num)]
    rw [hl1, hl2]
    field_simp [log_two_ne_zero]
    ring
  have hb_lo : Real.log 2 < (3 / 4 : ℝ) := by linarith [log_two_le]
  have hb_hi : (3 / 4 : ℝ) < (9 / 8) * Real.log 2 := by linarith [log_two_ge]
  have hg_le := gEnv_le_max_zero_peak hb_lo hb_hi (by norm_num) (by norm_num) hcrit x ⟨hxlo, hxhi⟩
  rw [hpeak, max_self] at hg_le
  unfold gEnv at hg_le
  linarith

/-- **Lemma 2**: For every `p ∈ Δ₃`, `t(p) ≤ 1/25 + (7/10) (log₂ 3 - H(p))`. -/
private lemma lemma2 (p : ProbDist (Fin 3)) :
    t3 p ≤ 1 / 25 + (7 / 10 : ℝ) * (log2 3 - shannonEntropy p) := by
  obtain ⟨x, y, hxlo, hxhi, hy0, hymax1, _, ht, hH⟩ := ordered_triple_of_probDist p
  have hpsi_eq : t3 p + (7 / 10 : ℝ) * shannonEntropy p = psiB (7 / 10) x y := by
    rw [ht, hH]; rfl
  have hb_lo : Real.log 2 < (7 / 10 : ℝ) := by linarith [log_two_le]
  have hb_hi : (7 / 10 : ℝ) < (9 / 8) * Real.log 2 := by linarith [log_two_ge]
  have hle_y0 : psiB (7 / 10) x y ≤ psiB (7 / 10) x 0 := by
    rcases eq_or_lt_of_le hxhi with rfl | hxlt
    · have hy : y = 0 := by linarith
      rw [hy]
    · exact psiB_antitone_y hb_lo hxlo hxlt ⟨le_rfl, by linarith⟩ ⟨hy0, hymax1⟩ hy0
  have hcrit : gEnv' (7 / 10) (4 / 5) = 0 := by
    unfold gEnv'
    have h8 : 2 * ((4 : ℝ) / 5) / (1 - 4 / 5) = 2 ^ (3 : ℕ) := by norm_num
    rw [h8, Real.log_pow]
    push_cast
    field_simp [log_two_ne_zero]
    ring
  have hpeak : gEnv (7 / 10) (4 / 5) ≤ 1 / 25 := by
    unfold gEnv psiB negPLogP log2
    have h45 : ¬ ((4 : ℝ) / 5 ≤ 0) := by norm_num
    have h110 : ¬ ((1 : ℝ) / 10 ≤ 0) := by norm_num
    have heq1 : (1 - (4 : ℝ) / 5) / 2 + 0 = 1 / 10 := by norm_num
    have heq2 : (1 - (4 : ℝ) / 5) / 2 - 0 = 1 / 10 := by norm_num
    rw [heq1, heq2]
    simp only [h45, h110, ↓reduceIte]
    have hl45 : Real.log ((4 : ℝ) / 5) = 2 * Real.log 2 - Real.log 5 := by
      rw [Real.log_div (by norm_num) (by norm_num),
        show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
      push_cast; ring
    have hl110 : Real.log ((1 : ℝ) / 10) = -(Real.log 2 + Real.log 5) := by
      rw [one_div, Real.log_inv, show (10 : ℝ) = 2 * 5 by norm_num,
        Real.log_mul (by norm_num) (by norm_num)]
    rw [hl45, hl110]
    -- Use (5/3)^4 = 625/81 < 8 = 2^3, hence 4(ln 5 - ln 3) < 3 ln 2
    have h53 : 4 * (Real.log 5 - Real.log 3) < 3 * Real.log 2 := by
      have hpow : ((5 : ℝ) / 3) ^ (4 : ℕ) < (2 : ℝ) ^ (3 : ℕ) := by norm_num
      have hlog := Real.log_lt_log (by positivity) hpow
      rw [Real.log_pow, Real.log_pow, Real.log_div (by norm_num) (by norm_num)] at hlog
      push_cast at hlog
      linarith
    have hident : (3 * (4 / 5 : ℝ) - 1) ^ 2 / 4 + 3 * 0 ^ 2 +
        7 / 10 * (-(4 / 5) * ((2 * Real.log 2 - Real.log 5) / Real.log 2) +
          -(1 / 10) * (-(Real.log 2 + Real.log 5) / Real.log 2) +
          -(1 / 10) * (-(Real.log 2 + Real.log 5) / Real.log 2)) -
        7 / 10 * (Real.log 3 / Real.log 2) =
        (7 / 10) * ((Real.log 5 - Real.log 3) / Real.log 2) - 49 / 100 := by
      field_simp [log_two_ne_zero]; ring
    rw [hident]
    have hdiv : (Real.log 5 - Real.log 3) / Real.log 2 < 3 / 4 := by
      rw [div_lt_iff₀ log_two_pos]; linarith
    linarith
  have hg_le := gEnv_le_max_zero_peak hb_lo hb_hi (by norm_num) (by norm_num) hcrit x ⟨hxlo, hxhi⟩
  have hmax : max (0 : ℝ) (gEnv (7 / 10) (4 / 5)) ≤ 1 / 25 := max_le (by norm_num) hpeak
  have hg_le' : gEnv (7 / 10) x ≤ 1 / 25 := le_trans hg_le hmax
  unfold gEnv at hg_le'
  linarith

/-- Boundary Segment 1 of Lemma 3b: `4x(1 - x) ≤ h₂(x)` on `[1/2, 1]`. -/
private lemma binaryEntropy_ge_four_mul {x : ℝ} (hx0 : 1 / 2 ≤ x) (hx1 : x ≤ 1) :
    4 * x * (1 - x) ≤ binaryEntropy x := by
  let φ : ℝ → ℝ := fun t => binaryEntropy t - 4 * t * (1 - t)
  let φ' : ℝ → ℝ := fun t => (Real.log (1 - t) - Real.log t) / Real.log 2 - 4 + 8 * t
  have hφ_cont : ContinuousOn φ (Set.Icc (1 / 2 : ℝ) 1) := by
    have h1 : ContinuousOn negPLogP (Set.Icc (1 / 2 : ℝ) 1) :=
      continuousOn_negPLogP.mono (fun t ht => Set.mem_Ici.mpr (by linarith [ht.1]))
    have h2 : ContinuousOn (fun t : ℝ => negPLogP (1 - t)) (Set.Icc (1 / 2 : ℝ) 1) :=
      continuousOn_negPLogP.comp (continuous_const.sub continuous_id).continuousOn
        (fun t ht => Set.mem_Ici.mpr (by linarith [ht.2]))
    have h3 : ContinuousOn (fun t : ℝ => 4 * t * (1 - t)) (Set.Icc (1 / 2 : ℝ) 1) :=
      ((continuous_const.mul continuous_id).mul (continuous_const.sub continuous_id)).continuousOn
    exact (h1.add h2).sub h3
  have hφ_deriv : ∀ t ∈ Set.Ico (1 / 2 : ℝ) 1, HasDerivAt φ (φ' t) t := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have ht1 : 0 < 1 - t := by linarith [ht.2]
    have hd1 := hasDerivAt_negPLogP ht0
    have hd2 : HasDerivAt (fun s : ℝ => negPLogP (1 - s)) ((Real.log (1 - t) + 1) / Real.log 2) t := by
      have hc : HasDerivAt (fun s : ℝ => negPLogP (1 - s))
          (-(Real.log (1 - t) + 1) / Real.log 2 * (-1)) t :=
        (hasDerivAt_negPLogP ht1).comp t ((hasDerivAt_id t).const_sub 1)
      convert hc using 1; ring
    have hd3 : HasDerivAt (fun s : ℝ => 4 * s * (1 - s)) (4 - 8 * t) t := by
      have ha : HasDerivAt (fun s : ℝ => 4 * s) 4 t := by
        simpa using (hasDerivAt_id t).const_mul 4
      have hb : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := (hasDerivAt_id t).const_sub 1
      convert ha.mul hb using 1; ring
    have htot : HasDerivAt φ
        (-(Real.log t + 1) / Real.log 2 + (Real.log (1 - t) + 1) / Real.log 2 - (4 - 8 * t)) t :=
      (hd1.fun_add hd2).fun_sub hd3
    convert htot using 1
    dsimp only [φ']
    field_simp [log_two_ne_zero]; ring
  have hφ'_deriv : ∀ t ∈ Set.Ico (1 / 2 : ℝ) 1,
      HasDerivAt φ' (8 - 1 / (Real.log 2 * t * (1 - t))) t := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have ht1 : 0 < 1 - t := by linarith [ht.2]
    have hd1 : HasDerivAt (fun s : ℝ => Real.log (1 - s)) (-(1 - t)⁻¹) t := by
      have hc : HasDerivAt (fun s : ℝ => Real.log (1 - s)) ((1 - t)⁻¹ * (-1)) t :=
        (Real.hasDerivAt_log (ne_of_gt ht1)).comp t ((hasDerivAt_id t).const_sub 1)
      convert hc using 1; ring
    have hd2 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log (ne_of_gt ht0)
    have hd3 : HasDerivAt (fun s : ℝ => 8 * s) 8 t := by
      simpa using (hasDerivAt_id t).const_mul 8
    have htot : HasDerivAt φ' ((-(1 - t)⁻¹ - t⁻¹) / Real.log 2 + 8) t :=
      (((hd1.fun_sub hd2).div_const (Real.log 2)).sub_const 4).fun_add hd3
    convert htot using 1
    field_simp [ne_of_gt ht0, ne_of_gt ht1, log_two_ne_zero]
    ring
  -- Inflection point xc = 1/2 + √(1/4 - 1/(8 ln 2)) ∈ (1/2, 1)
  set c : ℝ := 1 / (8 * Real.log 2)
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have hc_lt : c < 1 / 4 := by
    dsimp only [c]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith [log_two_ge]
  set δ : ℝ := Real.sqrt (1 / 4 - c)
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (by linarith)
  have hδ_sq : δ ^ 2 = 1 / 4 - c := Real.sq_sqrt (by linarith)
  have hδ_lt : δ < 1 / 2 := by
    have : δ ^ 2 < (1 / 2 : ℝ) ^ 2 := by rw [hδ_sq]; linarith
    nlinarith [hδ_pos]
  set xc : ℝ := 1 / 2 + δ
  have hxc_gt : (1 : ℝ) / 2 < xc := by dsimp only [xc]; linarith
  have hxc_lt : xc < 1 := by dsimp only [xc]; linarith
  have hdd_sign : ∀ t : ℝ, 1 / 2 ≤ t → t < 1 →
      8 - 1 / (Real.log 2 * t * (1 - t)) =
        8 * ((xc - t) * (t - (1 / 2 - δ))) / (t * (1 - t)) := by
    intro t ht0 ht1
    have hprod : (xc - t) * (t - (1 / 2 - δ)) = t * (1 - t) - c := by
      have : (xc - t) * (t - (1 / 2 - δ)) = δ ^ 2 - (t - 1 / 2) ^ 2 := by
        dsimp only [xc]; ring
      rw [this, hδ_sq]; ring
    rw [hprod]; dsimp only [c]
    field_simp [ne_of_gt (by linarith : 0 < t), ne_of_gt (sub_pos.mpr ht1), log_two_ne_zero]
  have hφ_half : φ (1 / 2) = 0 := by
    dsimp only [φ]
    rw [binaryEntropy_half]; norm_num
  have hφ_one : φ 1 = 0 := by
    dsimp only [φ, binaryEntropy, negPLogP]
    simp [log2]
  -- Left interval [1/2, xc]: φ'' ≥ 0 and φ'(1/2) = 0 -> φ monotone -> φ ≥ 0
  have hleft : ∀ t ∈ Set.Icc (1 / 2 : ℝ) xc, 0 ≤ φ t := by
    have hφ'_mono : MonotoneOn φ' (Set.Icc (1 / 2 : ℝ) xc) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc (1 / 2 : ℝ) xc)
        (fun t ht => (hφ'_deriv t ⟨ht.1, lt_of_le_of_lt ht.2 hxc_lt⟩).continuousAt.continuousWithinAt)
        (fun t ht => by
          rw [interior_Icc] at ht
          exact (hφ'_deriv t ⟨le_of_lt ht.1, lt_trans ht.2 hxc_lt⟩).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [interior_Icc] at ht
          rw [(hφ'_deriv t ⟨le_of_lt ht.1, lt_trans ht.2 hxc_lt⟩).deriv,
            hdd_sign t (le_of_lt ht.1) (lt_trans ht.2 hxc_lt)]
          have hden : 0 < t * (1 - t) := mul_pos (by linarith [ht.1]) (by linarith [ht.2, hxc_lt])
          have hnum : 0 ≤ (xc - t) * (t - (1 / 2 - δ)) := by nlinarith [ht.1, ht.2, hδ_pos]
          exact div_nonneg (by linarith) (le_of_lt hden))
    have hφ'_half : φ' (1 / 2) = 0 := by
      dsimp only [φ']; norm_num
    have hφ_mono : MonotoneOn φ (Set.Icc (1 / 2 : ℝ) xc) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc (1 / 2 : ℝ) xc)
        (hφ_cont.mono (Set.Icc_subset_Icc_right (le_of_lt hxc_lt)))
        (fun t ht => by
          rw [interior_Icc] at ht
          exact (hφ_deriv t ⟨le_of_lt ht.1, lt_trans ht.2 hxc_lt⟩).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [interior_Icc] at ht
          rw [(hφ_deriv t ⟨le_of_lt ht.1, lt_trans ht.2 hxc_lt⟩).deriv, ← hφ'_half]
          exact hφ'_mono ⟨le_rfl, le_of_lt hxc_gt⟩ ⟨le_of_lt ht.1, le_of_lt ht.2⟩ (le_of_lt ht.1))
    intro t ht
    rw [← hφ_half]
    exact hφ_mono ⟨le_rfl, le_of_lt hxc_gt⟩ ht ht.1
  -- Right interval [xc, 1]: φ'' ≤ 0 -> φ' antitone -> min(φ xc, φ 1) ≤ φ
  have hright : ∀ t ∈ Set.Icc xc 1, 0 ≤ φ t := by
    have hφ'_anti : AntitoneOn φ' (Set.Ioo xc 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ioo xc 1)
        (fun t ht => (hφ'_deriv t ⟨by linarith [ht.1], ht.2⟩).continuousAt.continuousWithinAt)
        (fun t ht => by
          rw [interior_Ioo] at ht
          exact (hφ'_deriv t ⟨by linarith [ht.1], ht.2⟩).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [interior_Ioo] at ht
          rw [(hφ'_deriv t ⟨by linarith [ht.1], ht.2⟩).deriv,
            hdd_sign t (by linarith [ht.1]) ht.2]
          have hden : 0 < t * (1 - t) := mul_pos (by linarith [ht.1]) (by linarith [ht.2])
          have hnum : (xc - t) * (t - (1 / 2 - δ)) ≤ 0 := by nlinarith [ht.1, hδ_pos]
          exact div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hden))
    intro t ht
    have hmin := min_endpoints_le_of_deriv_antitoneOn φ φ'
      (hφ_cont.mono (Set.Icc_subset_Icc_left (le_of_lt hxc_gt)))
      (fun s hs => hφ_deriv s ⟨by linarith [hs.1], hs.2⟩) hφ'_anti t ht
    have hxc0 : 0 ≤ φ xc := hleft xc ⟨le_of_lt hxc_gt, le_rfl⟩
    rw [hφ_one] at hmin
    exact le_trans (le_min hxc0 le_rfl) hmin
  have hge : 0 ≤ φ x := by
    by_cases h : x ≤ xc
    · exact hleft x ⟨hx0, h⟩
    · exact hright x ⟨le_of_not_ge h, hx1⟩
  dsimp only [φ] at hge
  linarith

/-- Boundary Segment 2 of Lemma 3b:
    `4/3 ≤ 2 negPLogP x + negPLogP (1 - 2x) + (4/3)(3x - 1)²` on `[1/3, 1/2]`. -/
private lemma seg2_lower {x : ℝ} (hx0 : 1 / 3 ≤ x) (hx1 : x ≤ 1 / 2) :
    (4 : ℝ) / 3 ≤ 2 * negPLogP x + negPLogP (1 - 2 * x) + (4 / 3 : ℝ) * (3 * x - 1) ^ 2 := by
  let F : ℝ → ℝ := fun t => 2 * negPLogP t + negPLogP (1 - 2 * t) + (4 / 3 : ℝ) * (3 * t - 1) ^ 2
  let F' : ℝ → ℝ := fun t => 2 * (Real.log (1 - 2 * t) - Real.log t) / Real.log 2 + 8 * (3 * t - 1)
  have hcont : ContinuousOn F (Set.Icc (1 / 3 : ℝ) (1 / 2)) := by
    have h1 : ContinuousOn negPLogP (Set.Icc (1 / 3 : ℝ) (1 / 2)) :=
      continuousOn_negPLogP.mono (fun t ht => Set.mem_Ici.mpr (by linarith [ht.1]))
    have h2 : ContinuousOn (fun t : ℝ => negPLogP (1 - 2 * t)) (Set.Icc (1 / 3 : ℝ) (1 / 2)) :=
      continuousOn_negPLogP.comp (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn
        (fun t ht => Set.mem_Ici.mpr (by linarith [ht.2]))
    have h3 : ContinuousOn (fun t : ℝ => (4 / 3 : ℝ) * (3 * t - 1) ^ 2) (Set.Icc (1 / 3 : ℝ) (1 / 2)) :=
      (continuous_const.mul (((continuous_const.mul continuous_id).sub continuous_const).pow 2)).continuousOn
    exact ((continuousOn_const.mul h1).add h2).add h3
  have hanti : AntitoneOn F (Set.Icc (1 / 3 : ℝ) (1 / 2)) := by
    refine antitoneOn_of_deriv2_nonpos_Icc F F' (by norm_num) hcont ?_ ?_ ?_
    · intro t ht
      have ht0 : 0 < t := by linarith [ht.1]
      have h1m : 0 < 1 - 2 * t := by linarith [ht.2]
      have hd1 := (hasDerivAt_negPLogP ht0).const_mul 2
      have hd2 : HasDerivAt (fun s : ℝ => negPLogP (1 - 2 * s))
          (2 * (Real.log (1 - 2 * t) + 1) / Real.log 2) t := by
        have hin : HasDerivAt (fun s : ℝ => 1 - 2 * s) (-2) t := by
          simpa using ((hasDerivAt_id t).const_mul 2).const_sub 1
        have hc := (hasDerivAt_negPLogP h1m).comp t hin
        change HasDerivAt (fun s : ℝ => negPLogP (1 - 2 * s)) _ t at hc
        convert hc using 1; ring
      have hd3 : HasDerivAt (fun s : ℝ => (4 / 3 : ℝ) * (3 * s - 1) ^ 2) (8 * (3 * t - 1)) t := by
        have hin : HasDerivAt (fun s : ℝ => 3 * s - 1) 3 t := by
          simpa using ((hasDerivAt_id t).const_mul 3).sub_const 1
        convert (hin.pow 2).const_mul (4 / 3 : ℝ) using 1; ring
      have htot : HasDerivAt F
          (2 * (-(Real.log t + 1) / Real.log 2) +
            2 * (Real.log (1 - 2 * t) + 1) / Real.log 2 + 8 * (3 * t - 1)) t :=
        (hd1.fun_add hd2).fun_add hd3
      convert htot using 1
      dsimp only [F']
      field_simp [log_two_ne_zero]; ring
    · intro t ht
      have ht0 : 0 < t := by linarith [ht.1]
      have h1m : 0 < 1 - 2 * t := by linarith [ht.2]
      have hd1 : HasDerivAt (fun s : ℝ => Real.log (1 - 2 * s)) (-(2 * (1 - 2 * t)⁻¹)) t := by
        have hin : HasDerivAt (fun s : ℝ => 1 - 2 * s) (-2) t := by
          simpa using ((hasDerivAt_id t).const_mul 2).const_sub 1
        have hc := hin.log (ne_of_gt h1m)
        convert hc using 1; ring
      have hd2 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log (ne_of_gt ht0)
      have hd3 : HasDerivAt (fun s : ℝ => 8 * (3 * s - 1)) 24 t := by
        have hin : HasDerivAt (fun s : ℝ => 3 * s - 1) 3 t := by
          simpa using ((hasDerivAt_id t).const_mul 3).sub_const 1
        convert hin.const_mul 8 using 1; ring
      have htot : HasDerivAt F'
          (2 * (-(2 * (1 - 2 * t)⁻¹) - t⁻¹) / Real.log 2 + 24) t :=
        (((hd1.fun_sub hd2).const_mul 2).div_const (Real.log 2)).fun_add hd3
      refine ⟨24 - 2 / (Real.log 2 * t * (1 - 2 * t)), ?_, ?_⟩
      · convert htot using 1
        field_simp [ne_of_gt ht0, ne_of_gt h1m, log_two_ne_zero]; ring
      · have hprod_pos : 0 < t * (1 - 2 * t) := mul_pos ht0 h1m
        have hprod_le : t * (1 - 2 * t) ≤ 1 / 9 := by
          have : 0 ≤ (3 * t - 1) * (6 * t - 1) := mul_nonneg (by linarith [ht.1]) (by linarith [ht.1])
          linarith
        have hden_le : Real.log 2 * t * (1 - 2 * t) ≤ (25 / 36) * (1 / 9) := by
          have h1 : Real.log 2 * (t * (1 - 2 * t)) ≤ (25 / 36) * (1 / 9) :=
            mul_le_mul log_two_le hprod_le (le_of_lt hprod_pos) (by norm_num)
          linarith
        have hinv : 2 / ((25 / 36) * (1 / 9)) ≤ 2 / (Real.log 2 * t * (1 - 2 * t)) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hden_le
        linarith
    · dsimp only [F']
      have h13 : 1 - 2 * ((1 : ℝ) / 3) = 1 / 3 := by norm_num
      rw [h13]; ring
  have hF_half : F (1 / 2) = 4 / 3 := by
    dsimp only [F]
    have h0 : 1 - 2 * ((1 : ℝ) / 2) = 0 := by norm_num
    rw [h0, negPLogP_zero]
    have hhalf : 2 * negPLogP (1 / 2) = 1 := by
      have hb := binaryEntropy_half
      unfold binaryEntropy at hb
      have : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
      rw [this] at hb
      linarith
    linarith
  have hle := hanti ⟨hx0, hx1⟩ ⟨by norm_num, le_rfl⟩ hx1
  rw [hF_half] at hle
  exact hle

/-- **Lemma 3b**: For every `p ∈ Δ₃`, `(4/3) (1 - t(p)) ≤ H(p)`. -/
private lemma lemma3b (p : ProbDist (Fin 3)) :
    (4 / 3 : ℝ) * (1 - t3 p) ≤ shannonEntropy p := by
  obtain ⟨x, y, hxlo, hxhi, hy0, hymax1, hymax2, ht, hH⟩ := ordered_triple_of_probDist p
  have hpsi_eq : t3 p + (3 / 4 : ℝ) * shannonEntropy p = psiB (3 / 4) x y := by
    rw [ht, hH]; rfl
  suffices h1 : (1 : ℝ) ≤ psiB (3 / 4) x y by linarith
  rcases eq_or_lt_of_le hxhi with rfl | hxlt
  · have hy : y = 0 := by linarith
    rw [hy]
    unfold psiB negPLogP log2
    simp
    norm_num
  · have hb : Real.log 2 < (3 / 4 : ℝ) := by linarith [log_two_le]
    have hanti := psiB_antitone_y hb hxlo hxlt
    by_cases hhalf : 1 / 2 ≤ x
    · -- Segment 1: y_max = (1 - x) / 2 -> 2-point distribution (x, 1 - x, 0)
      have hge := hanti ⟨hy0, hymax1⟩ ⟨by linarith, le_rfl⟩ hymax1
      have hbdry : psiB (3 / 4) x ((1 - x) / 2) =
          1 - 3 * x * (1 - x) + (3 / 4 : ℝ) * binaryEntropy x := by
        unfold psiB binaryEntropy
        have h1 : (1 - x) / 2 + (1 - x) / 2 = 1 - x := by ring
        have h2 : (1 - x) / 2 - (1 - x) / 2 = 0 := by ring
        rw [h1, h2, negPLogP_zero]
        ring
      rw [hbdry] at hge
      have hbin := binaryEntropy_ge_four_mul hhalf hxhi
      linarith
    · -- Segment 2: y_max = (3x - 1) / 2 -> (x, x, 1 - 2x)
      have hxle : x ≤ 1 / 2 := le_of_not_ge hhalf
      have hge := hanti ⟨hy0, hymax1⟩ ⟨by linarith, by linarith⟩ hymax2
      have hbdry : psiB (3 / 4) x ((3 * x - 1) / 2) =
          (3 / 4 : ℝ) * (2 * negPLogP x + negPLogP (1 - 2 * x) + (4 / 3 : ℝ) * (3 * x - 1) ^ 2) := by
        unfold psiB
        have h1 : (1 - x) / 2 + (3 * x - 1) / 2 = x := by ring
        have h2 : (1 - x) / 2 - (3 * x - 1) / 2 = 1 - 2 * x := by ring
        rw [h1, h2]
        ring
      rw [hbdry] at hge
      have hs2 := seg2_lower hxlo hxle
      linarith

/-! ### Section 4: CRT Factoring on `ℤ/6ℤ ≃ ℤ/2ℤ × ℤ/3ℤ` and Global Lower Bound -/

/-- Addition modulo `6` on `Fin 6`. -/
private def add6 (xy : Fin 6 × Fin 6) : Fin 6 :=
  ⟨(xy.1.1 + xy.2.1) % 6, Nat.mod_lt _ (by omega)⟩

/-- Addition modulo `2` on `Fin 2`. -/
private def add2 (xy : Fin 2 × Fin 2) : Fin 2 :=
  ⟨(xy.1.1 + xy.2.1) % 2, Nat.mod_lt _ (by omega)⟩

/-- Chinese Remainder Theorem isomorphism `ℤ/6ℤ ≃ ℤ/2ℤ × ℤ/3ℤ`. -/
private def crtEquiv : Fin 6 ≃ Fin 2 × Fin 3 where
  toFun k := (⟨k.1 % 2, Nat.mod_lt _ (by omega)⟩, ⟨k.1 % 3, Nat.mod_lt _ (by omega)⟩)
  invFun ab := ⟨(3 * ab.1.1 + 4 * ab.2.1) % 6, Nat.mod_lt _ (by omega)⟩
  left_inv k := by fin_cases k <;> decide
  right_inv ab := by rcases ab with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> decide

private lemma crtEquiv_add6 (x y : Fin 6) :
    crtEquiv (add6 (x, y)) =
      (add2 ((crtEquiv x).1, (crtEquiv y).1), add3 ((crtEquiv x).2, (crtEquiv y).2)) := by
  fin_cases x <;> fin_cases y <;> decide

/-- Scaling law for `negPLogP`: `-w r log₂(w r) = w (-r log₂ r) + r (-w log₂ w)` for `w, r ≥ 0`. -/
private lemma negPLogP_mul {w r : ℝ} (hw : 0 ≤ w) (hr : 0 ≤ r) :
    negPLogP (w * r) = w * negPLogP r + r * negPLogP w := by
  rcases hw.eq_or_lt with rfl | hwpos
  · simp [negPLogP]
  rcases hr.eq_or_lt with rfl | hrpos
  · simp [negPLogP]
  have hwr : 0 < w * r := mul_pos hwpos hrpos
  unfold negPLogP
  rw [ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr hwr)),
    ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr hrpos)),
    ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr hwpos)),
    log2_mul_pos hwpos hrpos]
  ring

/-- Conditional entropy expansion `H(A | I) = ∑ i, P_I(i) H(W_i)` whenever `P(a, i) = P_I(i) W_i(a)`. -/
private lemma condEntropy_eq_sum_cond {α ι : Type*} [Fintype α] [Fintype ι]
    (M : ProbDist (α × ι)) (W : ι → ProbDist α)
    (hW : ∀ i a, M.pmf (a, i) = M.snd.pmf i * (W i).pmf a) :
    condEntropy M = ∑ i : ι, M.snd.pmf i * shannonEntropy (W i) := by
  unfold condEntropy shannonEntropy
  rw [Fintype.sum_prod_type_right]
  have hinner : ∀ i : ι,
      ∑ a : α, negPLogP (M.pmf (a, i)) =
        M.snd.pmf i * (∑ a : α, negPLogP ((W i).pmf a)) + negPLogP (M.snd.pmf i) := by
    intro i
    calc ∑ a : α, negPLogP (M.pmf (a, i))
        = ∑ a : α, (M.snd.pmf i * negPLogP ((W i).pmf a) + (W i).pmf a * negPLogP (M.snd.pmf i)) :=
          Finset.sum_congr rfl fun a _ => by
            rw [hW i a, negPLogP_mul (M.snd.nonneg i) ((W i).nonneg a)]
      _ = M.snd.pmf i * (∑ a : α, negPLogP ((W i).pmf a)) +
            (∑ a : α, (W i).pmf a) * negPLogP (M.snd.pmf i) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      _ = M.snd.pmf i * (∑ a : α, negPLogP ((W i).pmf a)) + negPLogP (M.snd.pmf i) := by
          rw [(W i).sum_one, one_mul]
  simp_rw [hinner, Finset.sum_add_distrib]
  ring

/-- Conditional law of the second coordinate of `P : ProbDist (Fin 2 × Fin 3)` given `a : Fin 2`. -/
private def condLaw3 (P : ProbDist (Fin 2 × Fin 3)) (a : Fin 2) : ProbDist (Fin 3) :=
  if h : P.fst.pmf a = 0 then ProbDist.uniform
  else
    { pmf := fun b => P.pmf (a, b) / P.fst.pmf a
      nonneg := fun b => div_nonneg (P.nonneg (a, b)) (P.fst.nonneg a)
      sum_one := by
        rw [← Finset.sum_div]
        exact div_self h }

private lemma condLaw3_mul (P : ProbDist (Fin 2 × Fin 3)) (a : Fin 2) (b : Fin 3) :
    P.pmf (a, b) = P.fst.pmf a * (condLaw3 P a).pmf b := by
  unfold condLaw3
  split_ifs with h
  · have hle : P.pmf (a, b) ≤ P.fst.pmf a := pmf_le_fst P a b
    have h0 : P.pmf (a, b) = 0 := le_antisymm (by linarith) (P.nonneg (a, b))
    rw [h0, h, zero_mul]
  · dsimp only
    field_simp [h]

/-- Clean pushforward pmf formula using the standard `[DecidableEq β]` instance. -/
private lemma pmf_map_apply {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) (P : ProbDist α) (b : β) :
    (P.map f).pmf b = ∑ a : α, if f a = b then P.pmf a else 0 := by
  unfold ProbDist.map
  dsimp only
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : f a = b <;> simp [h]

/-- On `ℤ/2ℤ`, adding an independent random variable cannot decrease entropy:
    `max (H(X)) (H(Y)) ≤ H(X + Y)`. -/
private lemma entropy_add2_ge_max (X Y : ProbDist (Fin 2)) :
    max (shannonEntropy X) (shannonEntropy Y) ≤ shannonEntropy ((X.prod Y).map add2) := by
  have h1 : shannonEntropy X ≤ shannonEntropy ((X.prod Y).map add2) := by
    let e : Fin 2 × Fin 2 ≃ Fin 2 × Fin 2 :=
      { toFun := fun ab => (add2 ab, ab.2)
        invFun := fun ab => (add2 ab, ab.2)
        left_inv := fun ⟨a, b⟩ => by fin_cases a <;> fin_cases b <;> decide
        right_inv := fun ⟨a, b⟩ => by fin_cases a <;> fin_cases b <;> decide }
    have he : ∀ ab : Fin 2 × Fin 2, e ab = (add2 ab, ab.2) := fun _ => rfl
    let U := (X.prod Y).map e
    have hU_ent : shannonEntropy U = shannonEntropy X + shannonEntropy Y := by
      rw [shannonEntropy_map_equiv e, shannonEntropy_prod]
    have hU_fst : U.fst = (X.prod Y).map add2 := by
      unfold U ProbDist.fst
      congr; funext z
      simp_rw [pmf_map_apply, he]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ab _ => ?_
      rw [Finset.sum_eq_single ab.2]
      · simp
      · intro b _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hU_snd : U.snd = Y := by
      unfold U ProbDist.snd
      congr; funext b
      simp_rw [pmf_map_apply, he]
      rw [Finset.sum_comm, Fintype.sum_prod_type_right]
      have hinner : ∀ b' : Fin 2, ∑ a : Fin 2, ∑ z : Fin 2,
          (if (add2 (a, b'), b') = (z, b) then (X.prod Y).pmf (a, b') else 0) =
          if b' = b then Y.pmf b else 0 := by
        intro b'
        by_cases hbb : b' = b
        · subst hbb
          simp only [↓reduceIte, Prod.mk.injEq, and_true, ProbDist.prod]
          have hsum_a : ∑ a : Fin 2, ∑ z : Fin 2,
              (if add2 (a, b') = z then X.pmf a * Y.pmf b' else 0) =
              ∑ a : Fin 2, X.pmf a * Y.pmf b' :=
            Finset.sum_congr rfl fun a _ => by simp
          rw [hsum_a, ← Finset.sum_mul, X.sum_one, one_mul]
        · simp only [hbb, ↓reduceIte]
          refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun z _ => ?_
          simp [hbb]
      simp_rw [hinner]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hsub := shannonEntropy_subadd U
    rw [hU_ent, hU_fst, hU_snd] at hsub
    linarith
  have h2 : shannonEntropy Y ≤ shannonEntropy ((X.prod Y).map add2) := by
    let e : Fin 2 × Fin 2 ≃ Fin 2 × Fin 2 :=
      { toFun := fun ab => (add2 ab, ab.1)
        invFun := fun ab => (ab.2, add2 ab)
        left_inv := fun ⟨a, b⟩ => by fin_cases a <;> fin_cases b <;> decide
        right_inv := fun ⟨a, b⟩ => by fin_cases a <;> fin_cases b <;> decide }
    have he : ∀ ab : Fin 2 × Fin 2, e ab = (add2 ab, ab.1) := fun _ => rfl
    let U := (X.prod Y).map e
    have hU_ent : shannonEntropy U = shannonEntropy X + shannonEntropy Y := by
      rw [shannonEntropy_map_equiv e, shannonEntropy_prod]
    have hU_fst : U.fst = (X.prod Y).map add2 := by
      unfold U ProbDist.fst
      congr; funext z
      simp_rw [pmf_map_apply, he]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ab _ => ?_
      rw [Finset.sum_eq_single ab.1]
      · simp
      · intro a _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hU_snd : U.snd = X := by
      unfold U ProbDist.snd
      congr; funext a
      simp_rw [pmf_map_apply, he]
      rw [Finset.sum_comm, Fintype.sum_prod_type]
      have hinner : ∀ a' : Fin 2, ∑ b : Fin 2, ∑ z : Fin 2,
          (if (add2 (a', b), a') = (z, a) then (X.prod Y).pmf (a', b) else 0) =
          if a' = a then X.pmf a else 0 := by
        intro a'
        by_cases haa : a' = a
        · subst haa
          simp only [↓reduceIte, Prod.mk.injEq, and_true, ProbDist.prod]
          have hsum_b : ∑ b : Fin 2, ∑ z : Fin 2,
              (if add2 (a', b) = z then X.pmf a' * Y.pmf b else 0) =
              ∑ b : Fin 2, X.pmf a' * Y.pmf b :=
            Finset.sum_congr rfl fun b _ => by simp
          rw [hsum_b, ← Finset.mul_sum, Y.sum_one, mul_one]
        · simp only [haa, ↓reduceIte]
          refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun z _ => ?_
          simp [haa]
      simp_rw [hinner]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hsub := shannonEntropy_subadd U
    rw [hU_ent, hU_fst, hU_snd] at hsub
    linarith
  exact max_le h1 h2

/-- Elementary Jensen inequality for `z ↦ -log₂(1 + 2z)` via `ln(u) ≤ u - 1`. -/
private lemma jensen_log2_one_add_two {ι : Type*} [Fintype ι]
    (w z : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i : ι, w i = 1) (hz : ∀ i, 0 ≤ z i) :
    log2 3 - log2 (1 + 2 * ∑ i : ι, w i * z i) ≤
      ∑ i : ι, w i * (log2 3 - log2 (1 + 2 * z i)) := by
  set zbar : ℝ := ∑ i : ι, w i * z i
  have hzbar : 0 ≤ zbar := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hz i)
  have hA : 0 < 1 + 2 * zbar := by linarith
  have hterm : ∀ i : ι, w i * (Real.log (1 + 2 * z i) - Real.log (1 + 2 * zbar)) ≤
      w i * ((1 + 2 * z i) / (1 + 2 * zbar) - 1) := by
    intro i
    have hpos : 0 < 1 + 2 * z i := by linarith [hz i]
    have hlog := Real.log_le_sub_one_of_pos (div_pos hpos hA)
    rw [Real.log_div (ne_of_gt hpos) (ne_of_gt hA)] at hlog
    exact mul_le_mul_of_nonneg_left hlog (hw i)
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hterm i)
  have hrhs : ∑ i : ι, w i * ((1 + 2 * z i) / (1 + 2 * zbar) - 1) = 0 := by
    have h1 : ∀ i : ι, w i * ((1 + 2 * z i) / (1 + 2 * zbar) - 1) =
        (w i + 2 * (w i * z i)) / (1 + 2 * zbar) - w i := fun i => by ring
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib,
      ← Finset.mul_sum, hw1]
    change (1 + 2 * zbar) / (1 + 2 * zbar) - 1 = 0
    rw [div_self (ne_of_gt hA), sub_self]
  rw [hrhs] at hsum
  have hlhs : ∑ i : ι, w i * (Real.log (1 + 2 * z i) - Real.log (1 + 2 * zbar)) =
      (∑ i : ι, w i * Real.log (1 + 2 * z i)) - Real.log (1 + 2 * zbar) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul]
  rw [hlhs] at hsum
  have hdiv : (∑ i : ι, w i * Real.log (1 + 2 * z i)) / Real.log 2 ≤
      Real.log (1 + 2 * zbar) / Real.log 2 :=
    div_le_div_of_nonneg_right (by linarith) (le_of_lt log_two_pos)
  have hrew : ∑ i : ι, w i * (log2 3 - log2 (1 + 2 * z i)) =
      log2 3 - (∑ i : ι, w i * Real.log (1 + 2 * z i)) / Real.log 2 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul, log2]
    rw [Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hrew]
  unfold log2
  linarith

/-- Concave quadratic lower bound on `[1/2, 1]` used in Case 2 of `global_lower_bound`. -/
private lemma B2_ge {m : ℝ} (h1 : 1 / 2 ≤ m) (h2 : m ≤ 1) :
    (1586 : ℝ) / 1000 ≤
      m + (4 / 3 : ℝ) * (1 - (1 / 25 + (7 / 10 : ℝ) * (1 / 100 + m)) ^ 2) := by
  have hq : 0 ≤ (m - 1 / 2) * (1 - m) := mul_nonneg (by linarith) (by linarith)
  have hident : m + (4 / 3 : ℝ) * (1 - (1 / 25 + (7 / 10 : ℝ) * (1 / 100 + m)) ^ 2) =
      (49 / 75 : ℝ) * ((m - 1 / 2) * (1 - m)) +
      (2 - 2 * m) * (1 / 2 + (4 / 3 : ℝ) * (1 - (397 / 1000 : ℝ) ^ 2)) +
      (2 * m - 1) * (1 + (4 / 3 : ℝ) * (1 - (747 / 1000 : ℝ) ^ 2)) := by ring
  rw [hident]
  linarith

/-- **Global lower bound on `ℤ/6ℤ`** (Step 3–4 of the proof):
    for any independent `P, Q : ProbDist (Fin 6)` with `H(P) ≥ log₂ 3 - 1/100`
    and `H(Q) ≥ log₂ 3 - 1/100`,
    `H(P * Q) ≥ log₂ 3 - (9 / (8 ln 2)) · (1/100)²`. -/
private lemma global_lower_bound (P Q : ProbDist (Fin 6))
    (hP : log2 3 - 1 / 100 ≤ shannonEntropy P)
    (hQ : log2 3 - 1 / 100 ≤ shannonEntropy Q) :
    log2 3 - 9 / (8 * Real.log 2) * (1 / 100 : ℝ) ^ 2 ≤
      shannonEntropy ((P.prod Q).map add6) := by
  classical
  -- Push P, Q through CRT isomorphism Fin 6 ≃ Fin 2 × Fin 3
  let P' : ProbDist (Fin 2 × Fin 3) := P.map crtEquiv
  let Q' : ProbDist (Fin 2 × Fin 3) := Q.map crtEquiv
  have hP'_ent : shannonEntropy P' = shannonEntropy P := shannonEntropy_map_equiv crtEquiv P
  have hQ'_ent : shannonEntropy Q' = shannonEntropy Q := shannonEntropy_map_equiv crtEquiv Q
  -- Joint law R of (X₃ + Y₃, (X₂, Y₂)) on Fin 3 × (Fin 2 × Fin 2)
  let gR : (Fin 2 × Fin 3) × (Fin 2 × Fin 3) → Fin 3 × (Fin 2 × Fin 2) :=
    fun xy => (add3 (xy.1.2, xy.2.2), (xy.1.1, xy.2.1))
  let R : ProbDist (Fin 3 × (Fin 2 × Fin 2)) := (P'.prod Q').map gR
  -- Marginal of R on (X₂, Y₂) is P'.fst × Q'.fst
  have hR_snd : R.snd = P'.fst.prod Q'.fst := by
    unfold R ProbDist.snd ProbDist.map ProbDist.prod
    congr; funext ⟨a, b⟩
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    have hinner : ∀ x : Fin 2 × Fin 3, ∑ y : Fin 2 × Fin 3, ∑ c : Fin 3,
        (if gR (x, y) = (c, (a, b)) then P'.pmf x * Q'.pmf y else 0) =
        if x.1 = a then P'.pmf x * Q'.fst.pmf b else 0 := by
      intro x
      by_cases hxa : x.1 = a
      · simp only [hxa, ↓reduceIte]
        rw [Fintype.sum_prod_type]
        have hy_in : ∀ b' : Fin 2, ∑ y₃ : Fin 3, ∑ c : Fin 3,
            (if gR (x, (b', y₃)) = (c, (a, b)) then P'.pmf x * Q'.pmf (b', y₃) else 0) =
            if b' = b then ∑ y₃ : Fin 3, P'.pmf x * Q'.pmf (b, y₃) else 0 := by
          intro b'
          by_cases hbb : b' = b
          · subst hbb
            simp only [↓reduceIte, gR, hxa, Prod.mk.injEq, and_true]
            refine Finset.sum_congr rfl fun y₃ _ => by simp
          · simp only [hbb, ↓reduceIte]
            refine Finset.sum_eq_zero fun y₃ _ => Finset.sum_eq_zero fun c _ => ?_
            simp [gR, hbb]
        simp_rw [hy_in]
        simp [ProbDist.fst, ← Finset.mul_sum]
      · simp only [hxa, ↓reduceIte]
        refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun c _ => ?_
        simp [gR, hxa]
    simp_rw [hinner]
    rw [Fintype.sum_prod_type]
    have houter : ∀ a' : Fin 2, (∑ x₃ : Fin 3, if a' = a then P'.pmf (a', x₃) * Q'.fst.pmf b else 0) =
        if a' = a then P'.fst.pmf a * Q'.fst.pmf b else 0 := by
      intro a'
      by_cases haa : a' = a
      · subst haa
        simp only [↓reduceIte, ← Finset.sum_mul]
        rfl
      · simp [haa]
    simp_rw [houter]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  -- Explicit pmf factorization of R: R(c, (a, b)) = P'_2(a) Q'_2(b) (p_a * q_b)(c)
  have hR_pmf : ∀ (ab : Fin 2 × Fin 2) (c : Fin 3),
      R.pmf (c, ab) = R.snd.pmf ab * (conv3 (condLaw3 P' ab.1) (condLaw3 Q' ab.2)).pmf c := by
    rintro ⟨a, b⟩ c
    rw [hR_snd]
    unfold R ProbDist.map ProbDist.prod conv3
    dsimp only [gR]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have houter : ∀ a' : Fin 2,
        (∑ x₃ : Fin 3, ∑ b' : Fin 2, ∑ y₃ : Fin 3,
          if (add3 (x₃, y₃), (a', b')) = (c, (a, b)) then P'.pmf (a', x₃) * Q'.pmf (b', y₃) else 0) =
        if a' = a then
          ∑ x₃ : Fin 3, ∑ y₃ : Fin 3,
            if add3 (x₃, y₃) = c then P'.pmf (a, x₃) * Q'.pmf (b, y₃) else 0
        else 0 := by
      intro a'
      by_cases haa : a' = a
      · subst haa
        simp only [↓reduceIte]
        refine Finset.sum_congr rfl fun x₃ _ => ?_
        rw [Finset.sum_eq_single b]
        · refine Finset.sum_congr rfl fun y₃ _ => by simp
        · intro b' _ hne
          exact Finset.sum_eq_zero fun y₃ _ => by simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [haa, ↓reduceIte]
        exact Finset.sum_eq_zero fun x₃ _ => Finset.sum_eq_zero fun b' _ =>
          Finset.sum_eq_zero fun y₃ _ => by simp [haa]
    simp_rw [houter]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [pmf_map_apply, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₃ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y₃ _ => ?_
    simp only [ProbDist.prod]
    rw [condLaw3_mul P' a x₃, condLaw3_mul Q' b y₃]
    split_ifs <;> ring
  -- Pushforward of R by (id × add2) has the exact same entropy as (P.prod Q).map add6
  have hsum_eq : shannonEntropy ((P.prod Q).map add6) =
      shannonEntropy (R.map (Prod.map id add2)) := by
    have hprod_map : P'.prod Q' = (P.prod Q).map (Prod.map crtEquiv crtEquiv) := by
      unfold P' Q' ProbDist.prod
      congr; funext ⟨u, v⟩
      simp_rw [pmf_map_apply]
      rw [Fintype.sum_prod_type]
      simp only [Prod.map, Prod.mk.injEq]
      have h1 : ∀ x : Fin 6, ∑ y : Fin 6,
          (if crtEquiv x = u ∧ crtEquiv y = v then P.pmf x * Q.pmf y else 0) =
          (if crtEquiv x = u then P.pmf x else 0) *
            ∑ y : Fin 6, (if crtEquiv y = v then Q.pmf y else 0) := by
        intro x
        by_cases hx : crtEquiv x = u
        · simp only [hx, true_and, ↓reduceIte, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
        · simp [hx]
      simp_rw [h1, ← Finset.sum_mul]
    have hmap_eq : R.map (Prod.map id add2) =
        (((P.prod Q).map add6).map crtEquiv).map Prod.swap := by
      unfold R
      rw [hprod_map, map_comp_eq, map_comp_eq, map_comp_eq, map_comp_eq]
      congr 1
      funext ⟨x, y⟩
      simp only [Function.comp_apply, Prod.map, id_eq, gR, Prod.swap]
      rw [crtEquiv_add6 x y]
    rw [hmap_eq, shannonEntropy_swap, shannonEntropy_map_equiv crtEquiv]
  -- Marginal of R.map (Prod.map id add2) on the second coordinate is (P'.fst × Q'.fst).map add2
  have hRmap_snd : (R.map (Prod.map id add2)).snd = (P'.fst.prod Q'.fst).map add2 := by
    have hsnd_general : ∀ (M : ProbDist (Fin 3 × (Fin 2 × Fin 2))),
        (M.map (Prod.map id add2)).snd = M.snd.map add2 := by
      intro M
      unfold ProbDist.snd ProbDist.map
      congr; funext z
      rw [Finset.sum_comm, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun ab _ => ?_
      by_cases hab : add2 ab = z
      · subst hab
        simp only [Prod.map, id_eq, Prod.mk.injEq, and_true, ↓reduceIte]
        refine Finset.sum_congr rfl fun c _ => by simp
      · simp only [hab, ↓reduceIte]
        exact Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun c' _ => by
          simp [Prod.map, hab]
    rw [hsnd_general R, hR_snd]
  -- Conditioning reduces entropy (eq. (5)) via DPI `mutualInfo_map_right_le`:
  -- H(X + Y) ≥ H(X₂ + Y₂) + H(X₃ + Y₃ | X₂, Y₂)
  have hdpi := mutualInfo_map_right_le R add2
  have hRmap_fst : (R.map (Prod.map id add2)).fst = R.fst := by
    unfold ProbDist.fst
    congr; funext c
    simp_rw [pmf_map_apply]
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    have h1 : ∀ c' : Fin 3, ∑ ab : Fin 2 × Fin 2, ∑ z : Fin 2,
        (if Prod.map id add2 (c', ab) = (c, z) then R.pmf (c', ab) else 0) =
        if c' = c then ∑ ab : Fin 2 × Fin 2, R.pmf (c, ab) else 0 := by
      intro c'
      by_cases hc : c' = c
      · subst hc
        simp only [Prod.map, id_eq, Prod.mk.injEq, true_and, ↓reduceIte]
        refine Finset.sum_congr rfl fun ab _ => by simp
      · simp only [hc, ↓reduceIte]
        exact Finset.sum_eq_zero fun ab _ => Finset.sum_eq_zero fun z _ => by
          simp [Prod.map, hc]
    simp_rw [h1]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hcond_step :
      shannonEntropy ((P'.fst.prod Q'.fst).map add2) + condEntropy R ≤
        shannonEntropy ((P.prod Q).map add6) := by
    unfold mutualInfo at hdpi
    unfold condEntropy
    rw [hRmap_fst, hRmap_snd, ← hsum_eq] at hdpi
    linarith
  -- Step (6): H(X₂ + Y₂) ≥ m := max(H(X₂), H(Y₂))
  set m : ℝ := max (shannonEntropy P'.fst) (shannonEntropy Q'.fst)
  have hm_ge : 0 ≤ m := le_trans (shannonEntropy_nonneg P'.fst) (le_max_left _ _)
  have hm_le : m ≤ 1 := by
    have h1 : shannonEntropy P'.fst ≤ 1 := by
      have := shannonEntropy_le_log2_card P'.fst
      simp only [Fintype.card_fin, Nat.cast_ofNat, log2_two] at this
      exact this
    have h2 : shannonEntropy Q'.fst ≤ 1 := by
      have := shannonEntropy_le_log2_card Q'.fst
      simp only [Fintype.card_fin, Nat.cast_ofNat, log2_two] at this
      exact this
    exact max_le h1 h2
  have hadd2_ge : m ≤ shannonEntropy ((P'.fst.prod Q'.fst).map add2) :=
    entropy_add2_ge_max P'.fst Q'.fst
  -- Expand H(X₃ | X₂), H(Y₃ | Y₂), and H(X₃ + Y₃ | X₂, Y₂)
  have hP'_cond : shannonEntropy P' - shannonEntropy P'.fst =
      ∑ a : Fin 2, P'.fst.pmf a * shannonEntropy (condLaw3 P' a) := by
    have h := condEntropy_eq_sum_cond (P'.map Prod.swap) (condLaw3 P') (fun a b => by
      have hpmf : ∀ x : Fin 3 × Fin 2, (P'.map Prod.swap).pmf x = P'.pmf (x.2, x.1) := by
        rintro ⟨b', a'⟩
        unfold ProbDist.map
        dsimp only
        rw [Finset.sum_eq_single (a', b')]
        · simp [Prod.swap]
        · rintro ⟨a'', b''⟩ _ hne
          simp only [Prod.swap, Prod.mk.injEq]
          split_ifs with heq
          · exfalso; exact hne (Prod.ext heq.2 heq.1)
          · rfl
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hpmf, snd_map_swap]
      exact condLaw3_mul P' a b)
    unfold condEntropy at h
    rw [shannonEntropy_swap, snd_map_swap] at h
    exact h
  have hQ'_cond : shannonEntropy Q' - shannonEntropy Q'.fst =
      ∑ b : Fin 2, Q'.fst.pmf b * shannonEntropy (condLaw3 Q' b) := by
    have h := condEntropy_eq_sum_cond (Q'.map Prod.swap) (condLaw3 Q') (fun b c => by
      have hpmf : ∀ x : Fin 3 × Fin 2, (Q'.map Prod.swap).pmf x = Q'.pmf (x.2, x.1) := by
        rintro ⟨c', b'⟩
        unfold ProbDist.map
        dsimp only
        rw [Finset.sum_eq_single (b', c')]
        · simp [Prod.swap]
        · rintro ⟨b'', c''⟩ _ hne
          simp only [Prod.swap, Prod.mk.injEq]
          split_ifs with heq
          · exfalso; exact hne (Prod.ext heq.2 heq.1)
          · rfl
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hpmf, snd_map_swap]
      exact condLaw3_mul Q' b c)
    unfold condEntropy at h
    rw [shannonEntropy_swap, snd_map_swap] at h
    exact h
  have hR_cond : condEntropy R =
      ∑ ab : Fin 2 × Fin 2,
        (P'.fst.prod Q'.fst).pmf ab * shannonEntropy (conv3 (condLaw3 P' ab.1) (condLaw3 Q' ab.2)) := by
    have h := condEntropy_eq_sum_cond R (fun ab => conv3 (condLaw3 P' ab.1) (condLaw3 Q' ab.2)) hR_pmf
    rwa [hR_snd] at h
  -- Define average Fourier parameters t̄_X, t̄_Y and show E[t(p_a * q_b)] = t̄_X t̄_Y
  set tX : ℝ := ∑ a : Fin 2, P'.fst.pmf a * t3 (condLaw3 P' a)
  set tY : ℝ := ∑ b : Fin 2, Q'.fst.pmf b * t3 (condLaw3 Q' b)
  have htX_nonneg : 0 ≤ tX :=
    Finset.sum_nonneg fun a _ => mul_nonneg (P'.fst.nonneg a) (t3_nonneg _)
  have htY_nonneg : 0 ≤ tY :=
    Finset.sum_nonneg fun b _ => mul_nonneg (Q'.fst.nonneg b) (t3_nonneg _)
  have ht_prod :
      ∑ ab : Fin 2 × Fin 2,
        (P'.fst.prod Q'.fst).pmf ab * t3 (conv3 (condLaw3 P' ab.1) (condLaw3 Q' ab.2)) =
      tX * tY := by
    rw [Fintype.sum_prod_type]
    dsimp only [tX, tY, ProbDist.prod]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [t3_conv3]
    ring
  -- Entropy-deficit bounds: E[log₂ 3 - H(p_a)] ≤ 1/100 + m, same for q_b
  have hdefX : ∑ a : Fin 2, P'.fst.pmf a * (log2 3 - shannonEntropy (condLaw3 P' a)) ≤
      1 / 100 + m := by
    have hrew : ∑ a : Fin 2, P'.fst.pmf a * (log2 3 - shannonEntropy (condLaw3 P' a)) =
        log2 3 - (shannonEntropy P' - shannonEntropy P'.fst) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, P'.fst.sum_one, one_mul, hP'_cond]
    rw [hrew, hP'_ent]
    linarith [le_max_left (shannonEntropy P'.fst) (shannonEntropy Q'.fst)]
  have hdefY : ∑ b : Fin 2, Q'.fst.pmf b * (log2 3 - shannonEntropy (condLaw3 Q' b)) ≤
      1 / 100 + m := by
    have hrew : ∑ b : Fin 2, Q'.fst.pmf b * (log2 3 - shannonEntropy (condLaw3 Q' b)) =
        log2 3 - (shannonEntropy Q' - shannonEntropy Q'.fst) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, Q'.fst.sum_one, one_mul, hQ'_cond]
    rw [hrew, hQ'_ent]
    linarith [le_max_right (shannonEntropy P'.fst) (shannonEntropy Q'.fst)]
  -- Average Lemma 1 and Lemma 2
  have htX_L1 : tX ≤ (3 / 4 : ℝ) * (1 / 100 + m) := by
    have h := Finset.sum_le_sum (s := Finset.univ) fun a _ =>
      mul_le_mul_of_nonneg_left (lemma1 (condLaw3 P' a)) (P'.fst.nonneg a)
    have hrew : ∑ a : Fin 2, P'.fst.pmf a * ((3 / 4 : ℝ) * (log2 3 - shannonEntropy (condLaw3 P' a))) =
        (3 / 4 : ℝ) * ∑ a : Fin 2, P'.fst.pmf a * (log2 3 - shannonEntropy (condLaw3 P' a)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
    rw [hrew] at h
    linarith
  have htY_L1 : tY ≤ (3 / 4 : ℝ) * (1 / 100 + m) := by
    have h := Finset.sum_le_sum (s := Finset.univ) fun b _ =>
      mul_le_mul_of_nonneg_left (lemma1 (condLaw3 Q' b)) (Q'.fst.nonneg b)
    have hrew : ∑ b : Fin 2, Q'.fst.pmf b * ((3 / 4 : ℝ) * (log2 3 - shannonEntropy (condLaw3 Q' b))) =
        (3 / 4 : ℝ) * ∑ b : Fin 2, Q'.fst.pmf b * (log2 3 - shannonEntropy (condLaw3 Q' b)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
    rw [hrew] at h
    linarith
  have htX_L2 : tX ≤ 1 / 25 + (7 / 10 : ℝ) * (1 / 100 + m) := by
    have h := Finset.sum_le_sum (s := Finset.univ) fun a _ =>
      mul_le_mul_of_nonneg_left (lemma2 (condLaw3 P' a)) (P'.fst.nonneg a)
    have hrew : ∑ a : Fin 2, P'.fst.pmf a * (1 / 25 + (7 / 10 : ℝ) * (log2 3 - shannonEntropy (condLaw3 P' a))) =
        1 / 25 + (7 / 10 : ℝ) * ∑ a : Fin 2, P'.fst.pmf a * (log2 3 - shannonEntropy (condLaw3 P' a)) := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, P'.fst.sum_one, one_mul, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun a _ => by ring
    rw [hrew] at h
    linarith
  have htY_L2 : tY ≤ 1 / 25 + (7 / 10 : ℝ) * (1 / 100 + m) := by
    have h := Finset.sum_le_sum (s := Finset.univ) fun b _ =>
      mul_le_mul_of_nonneg_left (lemma2 (condLaw3 Q' b)) (Q'.fst.nonneg b)
    have hrew : ∑ b : Fin 2, Q'.fst.pmf b * (1 / 25 + (7 / 10 : ℝ) * (log2 3 - shannonEntropy (condLaw3 Q' b))) =
        1 / 25 + (7 / 10 : ℝ) * ∑ b : Fin 2, Q'.fst.pmf b * (log2 3 - shannonEntropy (condLaw3 Q' b)) := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, Q'.fst.sum_one, one_mul, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun b _ => by ring
    rw [hrew] at h
    linarith
  -- Split into Case 1 (m ≤ 1/2) and Case 2 (1/2 < m)
  by_cases hm : m ≤ 1 / 2
  · -- Case 1: Rényi-2 branch (Lemma 3a) + Lemma 1
    have hR_ge : log2 3 - log2 (1 + 2 * (tX * tY)) ≤ condEntropy R := by
      rw [hR_cond]
      calc log2 3 - log2 (1 + 2 * (tX * tY))
          = log2 3 - log2 (1 + 2 * ∑ ab : Fin 2 × Fin 2,
              (P'.fst.prod Q'.fst).pmf ab * t3 (conv3 (condLaw3 P' ab.1) (condLaw3 Q' ab.2))) := by
            rw [ht_prod]
        _ ≤ ∑ ab : Fin 2 × Fin 2, (P'.fst.prod Q'.fst).pmf ab *
              (log2 3 - log2 (1 + 2 * t3 (conv3 (condLaw3 P' ab.1) (condLaw3 Q' ab.2)))) :=
            jensen_log2_one_add_two (P'.fst.prod Q'.fst).pmf
              (fun ab => t3 (conv3 (condLaw3 P' ab.1) (condLaw3 Q' ab.2)))
              (P'.fst.prod Q'.fst).nonneg (P'.fst.prod Q'.fst).sum_one (fun _ => t3_nonneg _)
        _ ≤ ∑ ab : Fin 2 × Fin 2, (P'.fst.prod Q'.fst).pmf ab *
              shannonEntropy (conv3 (condLaw3 P' ab.1) (condLaw3 Q' ab.2)) :=
            Finset.sum_le_sum fun ab _ =>
              mul_le_mul_of_nonneg_left (lemma3a _) ((P'.fst.prod Q'.fst).nonneg ab)
    have hprod_le : tX * tY ≤ (9 / 16 : ℝ) * (1 / 100 + m) ^ 2 := by
      have := mul_le_mul htX_L1 htY_L1 htY_nonneg (by linarith)
      nlinarith
    have hlog_le : log2 (1 + 2 * (tX * tY)) ≤ 9 / (8 * Real.log 2) * (1 / 100 + m) ^ 2 := by
      unfold log2
      have hpos : 0 < 1 + 2 * (tX * tY) := by nlinarith [mul_nonneg htX_nonneg htY_nonneg]
      have hln : Real.log (1 + 2 * (tX * tY)) ≤ 2 * (tX * tY) := by
        linarith [Real.log_le_sub_one_of_pos hpos]
      have h1 : Real.log (1 + 2 * (tX * tY)) ≤ (9 / 8 : ℝ) * (1 / 100 + m) ^ 2 := by linarith
      calc Real.log (1 + 2 * (tX * tY)) / Real.log 2
          ≤ ((9 / 8 : ℝ) * (1 / 100 + m) ^ 2) / Real.log 2 :=
            div_le_div_of_nonneg_right h1 (le_of_lt log_two_pos)
        _ = 9 / (8 * Real.log 2) * (1 / 100 + m) ^ 2 := by ring
    -- Show m - (9/(8 ln 2))(1/100 + m)^2 ≥ -(9/(8 ln 2))(1/100)^2 on [0, 1/2]
    have hcoeff : 9 / (8 * Real.log 2) * (2 / 100 + m) ≤ 1 := by
      have h9 : 9 / (8 * Real.log 2) ≤ 9 / (8 * (842 / 1215)) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith [log_two_ge])
      nlinarith
    have hquad : -(9 / (8 * Real.log 2)) * (1 / 100 : ℝ) ^ 2 ≤
        m - 9 / (8 * Real.log 2) * (1 / 100 + m) ^ 2 := by
      have hident : m - 9 / (8 * Real.log 2) * (1 / 100 + m) ^ 2 -
          (-(9 / (8 * Real.log 2)) * (1 / 100 : ℝ) ^ 2) =
          m * (1 - 9 / (8 * Real.log 2) * (2 / 100 + m)) := by ring
      have hnonneg : 0 ≤ m * (1 - 9 / (8 * Real.log 2) * (2 / 100 + m)) :=
        mul_nonneg hm_ge (by linarith)
      linarith
    linarith
  · -- Case 2: Linear branch (Lemma 3b) + Lemma 2 on [1/2, 1]
    have hm_gt : 1 / 2 ≤ m := le_of_not_ge hm
    have hR_ge : (4 / 3 : ℝ) * (1 - tX * tY) ≤ condEntropy R := by
      rw [hR_cond]
      calc (4 / 3 : ℝ) * (1 - tX * tY)
          = ∑ ab : Fin 2 × Fin 2, (P'.fst.prod Q'.fst).pmf ab *
              ((4 / 3 : ℝ) * (1 - t3 (conv3 (condLaw3 P' ab.1) (condLaw3 Q' ab.2)))) := by
            have h1 : ∑ ab : Fin 2 × Fin 2, (P'.fst.prod Q'.fst).pmf ab * (4 / 3 : ℝ) = 4 / 3 := by
              rw [← Finset.sum_mul, (P'.fst.prod Q'.fst).sum_one, one_mul]
            have h2 : ∑ ab : Fin 2 × Fin 2,
                (P'.fst.prod Q'.fst).pmf ab * ((4 / 3 : ℝ) * t3 (conv3 (condLaw3 P' ab.1) (condLaw3 Q' ab.2))) =
                (4 / 3 : ℝ) * (tX * tY) := by
              rw [← ht_prod, Finset.mul_sum]
              refine Finset.sum_congr rfl fun ab _ => by ring
            have hrew : ∀ ab : Fin 2 × Fin 2,
                (P'.fst.prod Q'.fst).pmf ab * ((4 / 3 : ℝ) * (1 - t3 (conv3 (condLaw3 P' ab.1) (condLaw3 Q' ab.2)))) =
                (P'.fst.prod Q'.fst).pmf ab * (4 / 3 : ℝ) -
                  (P'.fst.prod Q'.fst).pmf ab * ((4 / 3 : ℝ) * t3 (conv3 (condLaw3 P' ab.1) (condLaw3 Q' ab.2))) :=
              fun _ => by ring
            simp_rw [hrew, Finset.sum_sub_distrib, h1, h2]
            ring
        _ ≤ ∑ ab : Fin 2 × Fin 2, (P'.fst.prod Q'.fst).pmf ab *
              shannonEntropy (conv3 (condLaw3 P' ab.1) (condLaw3 Q' ab.2)) :=
            Finset.sum_le_sum fun ab _ =>
              mul_le_mul_of_nonneg_left (lemma3b _) ((P'.fst.prod Q'.fst).nonneg ab)
    have hprod_le : tX * tY ≤ (1 / 25 + (7 / 10 : ℝ) * (1 / 100 + m)) ^ 2 := by
      have hmul := mul_le_mul htX_L2 htY_L2 htY_nonneg (by linarith)
      rwa [← sq] at hmul
    -- Concave quadratic B₂(m) = m + (4/3)(1 - (0.047 + 0.7m)²) > 1.586 ≥ log₂ 3 on [1/2, 1]
    have hB2 := B2_ge hm_gt hm_le
    have hlog3_le := log2_three_le
    have hsub_pos : 0 ≤ 9 / (8 * Real.log 2) * (1 / 100 : ℝ) ^ 2 := by
      have := log_two_pos; positivity
    linarith only [hcond_step, hadd2_ge, hR_ge, hprod_le, hB2, hlog3_le, hsub_pos]

/-! ### Section 5: Endpoint Upper Bounds `f₆(1, v) ≤ v` and `f₆(log₂ 3, v) ≤ log₂ 3` -/

private lemma minCyclicSumEntropy_bddBelow (u v : ℝ) :
    BddBelow { r : ℝ | ∃ (P Q : ProbDist (Fin 6)),
      u ≤ shannonEntropy P ∧ v ≤ shannonEntropy Q ∧
      r = shannonEntropy ((P.prod Q).map add6) } :=
  ⟨0, by rintro r ⟨P, Q, _, _, rfl⟩; exact shannonEntropy_nonneg _⟩

/-- Upper bound `f₆(1, v) ≤ v` for `v = log₂ 3 - 1/100` using an `H₂`-invariant pair. -/
private lemma upper_bound_u1 :
    minCyclicSumEntropy 6 (by omega) 1 (log2 3 - 1 / 100) ≤ log2 3 - 1 / 100 := by
  set v : ℝ := log2 3 - 1 / 100
  have hv_lo : 1 ≤ v := by dsimp only [v]; linarith [log2_three_ge]
  have hv_hi : v ≤ 2 := by dsimp only [v]; linarith [log2_three_le]
  -- Pick θ ∈ [0, 1/2] with binaryEntropy θ = v - 1 by IVT
  have hbin_cont : ContinuousOn binaryEntropy (Set.Icc (0 : ℝ) (1 / 2)) := by
    unfold binaryEntropy
    exact (continuousOn_negPLogP.mono (fun t (ht : t ∈ Set.Icc (0 : ℝ) (1 / 2)) => ht.1)).add
      (continuousOn_negPLogP.comp (continuous_const.sub continuous_id).continuousOn
        (fun t ht => Set.mem_Ici.mpr (by linarith [ht.2])))
  have hbin0 : binaryEntropy 0 = 0 := by
    unfold binaryEntropy negPLogP log2; simp
  have hivt := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2) hbin_cont
  have hmem : v - 1 ∈ Set.Icc (binaryEntropy 0) (binaryEntropy (1 / 2)) := by
    rw [hbin0, binaryEntropy_half]; exact ⟨by linarith, by linarith⟩
  obtain ⟨θ, ⟨hθ0, hθhalf⟩, hθeq⟩ := hivt hmem
  -- Construct P = U_{H₂} = (1/2, 0, 0, 1/2, 0, 0) and Q = ((1-θ)/2, θ/2, 0, (1-θ)/2, θ/2, 0)
  let P : ProbDist (Fin 6) :=
    { pmf := fun k => if k = 0 ∨ k = 3 then (1 : ℝ) / 2 else 0
      nonneg := fun k => by fin_cases k <;> norm_num
      sum_one := by rw [Fin.sum_univ_six]; norm_num }
  let Q : ProbDist (Fin 6) :=
    { pmf := fun k =>
        if k = 0 ∨ k = 3 then (1 - θ) / 2
        else if k = 1 ∨ k = 4 then θ / 2
        else 0
      nonneg := fun k => by fin_cases k <;> simp <;> linarith
      sum_one := by rw [Fin.sum_univ_six]; simp; ring }
  have hHP : shannonEntropy P = 1 := by
    unfold shannonEntropy
    rw [Fin.sum_univ_six]
    dsimp only [P]
    simp only [↓reduceIte, Fin.isValue, Fin.reduceEq, or_self, or_true, or_false, negPLogP_zero,
      add_zero]
    have hb := binaryEntropy_half
    unfold binaryEntropy at hb
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hb
    linarith
  have hHQ : shannonEntropy Q = v := by
    unfold shannonEntropy
    rw [Fin.sum_univ_six]
    dsimp only [Q]
    simp only [↓reduceIte, Fin.isValue, Fin.reduceEq, or_self, or_true, or_false, negPLogP_zero,
      add_zero]
    have h1 : negPLogP ((1 - θ) / 2) = (1 / 2 : ℝ) * negPLogP (1 - θ) + (1 - θ) * negPLogP (1 / 2) := by
      rw [show (1 - θ) / 2 = (1 / 2 : ℝ) * (1 - θ) by ring]
      exact negPLogP_mul (by norm_num) (by linarith)
    have h2 : negPLogP (θ / 2) = (1 / 2 : ℝ) * negPLogP θ + θ * negPLogP (1 / 2) := by
      rw [show θ / 2 = (1 / 2 : ℝ) * θ by ring]
      exact negPLogP_mul (by norm_num) hθ0
    have hhalf : negPLogP (1 / 2) = 1 / 2 := by
      have hb := binaryEntropy_half
      unfold binaryEntropy at hb
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hb
      linarith
    rw [h1, h2, hhalf]
    unfold binaryEntropy at hθeq
    linarith
  have hconv : (P.prod Q).map add6 = Q := by
    unfold ProbDist.map ProbDist.prod
    congr; funext k
    dsimp only
    rw [Fintype.sum_prod_type]
    fin_cases k <;>
    · simp only [Fin.sum_univ_six, add6, P, Q]
      norm_num <;> ring
  have hmem_set : v ∈ { r : ℝ | ∃ (P Q : ProbDist (Fin 6)),
      1 ≤ shannonEntropy P ∧ v ≤ shannonEntropy Q ∧
      r = shannonEntropy ((P.prod Q).map add6) } :=
    ⟨P, Q, by linarith, by linarith, by rw [hconv, hHQ]⟩
  exact csInf_le (minCyclicSumEntropy_bddBelow 1 v) hmem_set

/-- Upper bound `f₆(log₂ 3, v) ≤ log₂ 3` for `v = log₂ 3 - 1/100` using an `H₃`-supported pair. -/
private lemma upper_bound_u2 :
    minCyclicSumEntropy 6 (by omega) (log2 3) (log2 3 - 1 / 100) ≤ log2 3 := by
  set v : ℝ := log2 3 - 1 / 100
  have hv_lo : 0 ≤ v := by dsimp only [v]; linarith [log2_three_ge]
  have hv_hi : v ≤ log2 3 := by dsimp only [v]; linarith
  -- Pick x ∈ [1/3, 1] with H(x, (1-x)/2, (1-x)/2) = v by IVT
  let hSym : ℝ → ℝ := fun x => negPLogP x + 2 * negPLogP ((1 - x) / 2)
  have hSym_cont : ContinuousOn hSym (Set.Icc (1 / 3 : ℝ) 1) := by
    have h1 : ContinuousOn negPLogP (Set.Icc (1 / 3 : ℝ) 1) :=
      continuousOn_negPLogP.mono (fun t ht => Set.mem_Ici.mpr (by linarith [ht.1]))
    have h2 : ContinuousOn (fun t : ℝ => negPLogP ((1 - t) / 2)) (Set.Icc (1 / 3 : ℝ) 1) :=
      continuousOn_negPLogP.comp ((continuous_const.sub continuous_id).div_const 2).continuousOn
        (fun t ht => Set.mem_Ici.mpr (by linarith [ht.2]))
    exact h1.add (continuousOn_const.mul h2)
  have hSym_13 : hSym (1 / 3) = log2 3 := by
    dsimp only [hSym]
    rw [show (1 - (1 : ℝ) / 3) / 2 = 1 / 3 by norm_num]
    unfold negPLogP log2
    rw [ite_eq_right_iff.mpr (by norm_num), one_div, Real.log_inv]
    ring
  have hSym_1 : hSym 1 = 0 := by
    dsimp only [hSym]
    rw [show (1 - (1 : ℝ)) / 2 = 0 by norm_num, negPLogP_zero]
    unfold negPLogP log2; simp
  have hivt := intermediate_value_Icc' (by norm_num : (1 : ℝ) / 3 ≤ 1) hSym_cont
  have hmem : v ∈ Set.Icc (hSym 1) (hSym (1 / 3)) := by
    rw [hSym_1, hSym_13]; exact ⟨hv_lo, hv_hi⟩
  obtain ⟨x, ⟨hx13, hx1⟩, hxeq⟩ := hivt hmem
  -- Construct P = U_{H₃} = (1/3, 0, 1/3, 0, 1/3, 0) and Q = (x, 0, (1-x)/2, 0, (1-x)/2, 0)
  let P : ProbDist (Fin 6) :=
    { pmf := fun k => if k = 0 ∨ k = 2 ∨ k = 4 then (1 : ℝ) / 3 else 0
      nonneg := fun k => by fin_cases k <;> norm_num
      sum_one := by rw [Fin.sum_univ_six]; norm_num }
  let Q : ProbDist (Fin 6) :=
    { pmf := fun k =>
        if k = 0 then x
        else if k = 2 ∨ k = 4 then (1 - x) / 2
        else 0
      nonneg := fun k => by fin_cases k <;> simp <;> linarith
      sum_one := by rw [Fin.sum_univ_six]; simp; ring }
  have hHP : shannonEntropy P = log2 3 := by
    unfold shannonEntropy
    rw [Fin.sum_univ_six]
    dsimp only [P]
    simp only [↓reduceIte, Fin.isValue, Fin.reduceEq, or_self, or_true, or_false, negPLogP_zero,
      add_zero]
    unfold negPLogP log2
    rw [ite_eq_right_iff.mpr (by norm_num), one_div, Real.log_inv]
    ring
  have hHQ : shannonEntropy Q = v := by
    unfold shannonEntropy
    rw [Fin.sum_univ_six]
    dsimp only [Q]
    simp only [↓reduceIte, Fin.isValue, Fin.reduceEq, or_self, or_true, or_false, negPLogP_zero,
      add_zero]
    dsimp only [hSym] at hxeq
    linarith
  have hconv : (P.prod Q).map add6 = P := by
    unfold ProbDist.map ProbDist.prod
    congr; funext k
    dsimp only
    rw [Fintype.sum_prod_type]
    fin_cases k <;>
    · simp only [Fin.sum_univ_six, add6, P, Q]
      norm_num <;> ring
  have hmem_set : log2 3 ∈ { r : ℝ | ∃ (P Q : ProbDist (Fin 6)),
      log2 3 ≤ shannonEntropy P ∧ v ≤ shannonEntropy Q ∧
      r = shannonEntropy ((P.prod Q).map add6) } :=
    ⟨P, Q, hHP.symm.le, by linarith, by rw [hconv, hHP]⟩
  exact csInf_le (minCyclicSumEntropy_bddBelow (log2 3) v) hmem_set

/-! ### Section 6: Disproof of `InfoTheory.Problems.MrsGerberGeneral.Statement` -/

/-- **Disproof of Generalized Mrs. Gerber's Lemma on Cyclic Groups (`ℤ/6ℤ`)**:
    for `q = 6`, `v = log₂ 3 - 1/100`, `u₁ = 1`, `u₂ = log₂ 3`, and
    `λ = (1/100) / (log₂ 3 - 1)`, we have
    `f₆(λ u₁ + (1 - λ) u₂, v) > λ f₆(u₁, v) + (1 - λ) f₆(u₂, v)`. -/
theorem disproof : ¬ InfoTheory.Problems.MrsGerberGeneral.Statement := by
  intro hStmt
  set v : ℝ := log2 3 - 1 / 100
  set lam : ℝ := (1 / 100 : ℝ) / (log2 3 - 1)
  have hlog3_gt1 : 0 < log2 3 - 1 := by linarith [log2_three_ge]
  have hlog6 : log2 (6 : ℕ) = 1 + log2 3 := by
    norm_num; exact log2_six_eq
  have hv_lo : 0 ≤ v := by dsimp only [v]; linarith [log2_three_ge]
  have hv_hi : v ≤ log2 (6 : ℕ) := by rw [hlog6]; dsimp only [v]; linarith
  have hu1_hi : (1 : ℝ) ≤ log2 (6 : ℕ) := by rw [hlog6]; linarith [log2_three_ge]
  have hu2_lo : 0 ≤ log2 3 := by linarith [log2_three_ge]
  have hu2_hi : log2 3 ≤ log2 (6 : ℕ) := by rw [hlog6]; linarith
  have hlam_lo : 0 ≤ lam := div_nonneg (by norm_num) (le_of_lt hlog3_gt1)
  have hlam_hi : lam ≤ 1 := by
    dsimp only [lam]
    rw [div_le_one hlog3_gt1]
    linarith [log2_three_ge]
  have hconv_arg : lam * 1 + (1 - lam) * log2 3 = v := by
    dsimp only [lam, v]
    field_simp [ne_of_gt hlog3_gt1]
    ring
  -- Instantiate Statement at q = 6, v = log₂ 3 - 1/100, u₁ = 1, u₂ = log₂ 3, λ
  have hconvex := hStmt 6 (by omega) (by omega) v 1 (log2 3) lam
    hv_lo hv_hi (by norm_num) hu1_hi hu2_lo hu2_hi hlam_lo hlam_hi
  rw [hconv_arg] at hconvex
  -- Nonemptiness of the feasible set at (v, v) witnessed by (U_6, U_6)
  have hne : { r : ℝ | ∃ (P Q : ProbDist (Fin 6)),
      v ≤ shannonEntropy P ∧ v ≤ shannonEntropy Q ∧
      r = shannonEntropy ((P.prod Q).map add6) }.Nonempty := by
    have hunif : v ≤ shannonEntropy (ProbDist.uniform : ProbDist (Fin 6)) := by
      rw [shannonEntropy_uniform, Fintype.card_fin]
      exact hv_hi
    exact ⟨shannonEntropy ((ProbDist.uniform.prod ProbDist.uniform).map add6),
      ProbDist.uniform, ProbDist.uniform, hunif, hunif, rfl⟩
  -- Global lower bound at (v, v)
  have hLB : log2 3 - 9 / (8 * Real.log 2) * (1 / 100 : ℝ) ^ 2 ≤
      minCyclicSumEntropy 6 (by omega) v v :=
    le_csInf hne (by rintro r ⟨P, Q, hP, hQ, rfl⟩; exact global_lower_bound P Q hP hQ)
  -- Secant upper bound from upper_bound_u1 and upper_bound_u2
  have hUB : lam * minCyclicSumEntropy 6 (by omega) 1 v +
      (1 - lam) * minCyclicSumEntropy 6 (by omega) (log2 3) v ≤
      log2 3 - (1 / (log2 3 - 1)) * (1 / 100 : ℝ) ^ 2 := by
    have h1 : lam * minCyclicSumEntropy 6 (by omega) 1 v ≤ lam * v :=
      mul_le_mul_of_nonneg_left upper_bound_u1 hlam_lo
    have h2 : (1 - lam) * minCyclicSumEntropy 6 (by omega) (log2 3) v ≤ (1 - lam) * log2 3 :=
      mul_le_mul_of_nonneg_left upper_bound_u2 (sub_nonneg.mpr hlam_hi)
    have hsec : lam * v + (1 - lam) * log2 3 =
        log2 3 - (1 / (log2 3 - 1)) * (1 / 100 : ℝ) ^ 2 := by
      dsimp only [lam, v]
      field_simp [ne_of_gt hlog3_gt1]
      ring
    linarith
  -- Strict contradiction from 9 / (8 ln 2) < 1 / (log₂ 3 - 1)
  have hstrict : log2 3 - (1 / (log2 3 - 1)) * (1 / 100 : ℝ) ^ 2 <
      log2 3 - 9 / (8 * Real.log 2) * (1 / 100 : ℝ) ^ 2 := by
    have hk := key_coeff_ineq
    nlinarith [show (0 : ℝ) < (1 / 100 : ℝ) ^ 2 by norm_num]
  linarith

end

end InfoTheory.Solutions.MrsGerberGeneral

-- Check the accompanying ternary prime-case results when the catalogue verifies this module.
run_cmd do
  for result in [
      ``InfoTheory.Solutions.MrsGerberGeneral.exact_entropy_reverse_jensen,
      ``InfoTheory.Solutions.MrsGerberGeneral.ternary_disproof] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
