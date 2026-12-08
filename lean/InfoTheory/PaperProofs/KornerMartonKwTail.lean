import Mathlib

/-!
# Exponential tail bound for the Kakishima–Watanabe multi-letter Ahlswede–Han rate

Companion to `attempts/korner-marton-modulo-sum/2026-12-08-claude-opus-5-5-kw-tail-bound.md`.

For the binary modulo-two sum problem with source `θ : Bool × Bool → ℝ` (all cells positive),
the `m`-letter Ahlswede–Han scheme with adjacent-XOR auxiliaries `U_i = X_i ⊕ X_{i+1}`,
`V_i = Y_i ⊕ Y_{i+1}` has per-letter sum-rate

  `KW_m = H(X,Y) + (1/m) [H(Z^m | U,V) - H(X^m | U,V,Z^m)]`.

Given `(U, V, Z^m)`, the pair `(X^m, Y^m)` is one of `s = (x, y)` or its global complement
`flip ∘ s = (x̄, ȳ)`, so (in nats)

  `H(X^m | U,V,Z^m) = ∑_s P(s) log ((P(s) + P(flip ∘ s)) / P(s)) = pairEntropy θ m`.

This file proves, in nats, the analytic core of the lower tail bound:

* `mul_log_pair_le` : `a log((a+b)/a) + b log((a+b)/b) ≤ 2 √(ab)` for `a, b > 0`
  (a Bhattacharyya bound on binary entropy);
* `pairEntropy_le` : `pairEntropy θ m ≤ ρ^m`, `ρ = ∑_c √(θ c · θ (flip c))
  = 2(√(θ₀₀θ₁₁) + √(θ₀₁θ₁₀))`;
* `rho_le_one` : `ρ ≤ 1` when `θ` sums to one.

Hence `KW_m ≥ H(X,Y) - ρ^m / (m ln 2)` (bits), using `H(Z^m|U,V) ≥ 0`.
The identification of `pairEntropy` with the conditional entropy is the elementary
counting step written out in the attempt file; it is not formalized here.
-/

open Real

namespace InfoTheory.PaperProofs.KornerMartonKwTail

/-- One-term bound: `a log((a+b)/a) ≤ 2 (√(a(a+b)) - a)` for `a > 0`, `b ≥ 0`. -/
lemma mul_log_le (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b) :
    a * log ((a + b) / a) ≤ 2 * (√(a * (a + b)) - a) := by
  have hab : 0 < a + b := by linarith
  set r : ℝ := √((a + b) / a) with hr
  have hq : 0 < (a + b) / a := div_pos hab ha
  have hr0 : 0 < r := Real.sqrt_pos.2 hq
  have hr2 : r ^ 2 = (a + b) / a := Real.sq_sqrt hq.le
  have hlog : log ((a + b) / a) = 2 * log r := by
    rw [← hr2, Real.log_pow]; norm_num
  have hlr : log r ≤ r - 1 := Real.log_le_sub_one_of_pos hr0
  have hsq : √(a * (a + b)) = a * r := by
    have e : a * (a + b) = (a * r) ^ 2 := by
      rw [mul_pow, hr2]; field_simp
    rw [e]
    exact Real.sqrt_sq (by positivity)
  rw [hlog, hsq]
  nlinarith

/-- Bhattacharyya bound on a binary-entropy term: for `a, b > 0`,
    `a log((a+b)/a) + b log((a+b)/b) ≤ 2 √(ab)` (nats). -/
theorem mul_log_pair_le (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    a * log ((a + b) / a) + b * log ((a + b) / b) ≤ 2 * √(a * b) := by
  have h1 := mul_log_le a b ha hb.le
  have h2 := mul_log_le b a hb ha.le
  rw [add_comm b a] at h2
  set s := √a
  set t := √b
  set r := √(a + b)
  have hs : s ^ 2 = a := Real.sq_sqrt ha.le
  have ht : t ^ 2 = b := Real.sq_sqrt hb.le
  have hr : r ^ 2 = a + b := Real.sq_sqrt (by linarith)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have e1 : √(a * (a + b)) = s * r := Real.sqrt_mul ha.le _
  have e2 : √(b * (a + b)) = t * r := Real.sqrt_mul hb.le _
  have e3 : √(a * b) = s * t := Real.sqrt_mul ha.le _
  rw [e1] at h1
  rw [e2] at h2
  rw [e3]
  -- need r (s + t) ≤ r² + s t, from (r² + st)² - r²(s+t)² = s²t² ≥ 0
  have key : r * (s + t) ≤ r ^ 2 + s * t := by
    have hsq : (r * (s + t)) ^ 2 ≤ (r ^ 2 + s * t) ^ 2 := by
      have : (r ^ 2 + s * t) ^ 2 - (r * (s + t)) ^ 2 = (s * t) ^ 2 := by
        have : r ^ 2 = s ^ 2 + t ^ 2 := by rw [hr, hs, ht]
        nlinarith [this]
      nlinarith [sq_nonneg (s * t)]
    have hnn : 0 ≤ r ^ 2 + s * t := by positivity
    nlinarith [hsq, hnn, (by positivity : 0 ≤ r * (s + t))]
  nlinarith [key]

/-- Global complement of a letter pair: `(x, y) ↦ (¬x, ¬y)`. -/
def flip (c : Bool × Bool) : Bool × Bool := (!c.1, !c.2)

lemma flip_flip (c : Bool × Bool) : flip (flip c) = c := by
  cases c; simp [flip]

/-- The involution `s ↦ flip ∘ s` on `m`-letter pair sequences. -/
def flipEquiv (m : ℕ) : (Fin m → Bool × Bool) ≃ (Fin m → Bool × Bool) where
  toFun s := fun i => flip (s i)
  invFun s := fun i => flip (s i)
  left_inv s := by funext i; simp [flip_flip]
  right_inv s := by funext i; simp [flip_flip]

/-- `m`-letter i.i.d. probability of a pair sequence. -/
noncomputable def seqProb (θ : Bool × Bool → ℝ) {m : ℕ} (s : Fin m → Bool × Bool) : ℝ :=
  ∏ i, θ (s i)

/-- `H(X^m | U, V, Z^m)` in nats for the adjacent-XOR auxiliaries: the posterior given
    `(U, V, Z^m)` is supported on `{s, flip ∘ s}`. -/
noncomputable def pairEntropy (θ : Bool × Bool → ℝ) (m : ℕ) : ℝ :=
  ∑ s : Fin m → Bool × Bool,
    seqProb θ s * log ((seqProb θ s + seqProb θ (flipEquiv m s)) / seqProb θ s)

/-- Bhattacharyya coefficient between the source and its global complement,
    `ρ = 2(√(θ₀₀θ₁₁) + √(θ₀₁θ₁₀))`. -/
noncomputable def rho (θ : Bool × Bool → ℝ) : ℝ := ∑ c, √(θ c * θ (flip c))

lemma seqProb_pos (θ : Bool × Bool → ℝ) (hθ : ∀ c, 0 < θ c) {m : ℕ}
    (s : Fin m → Bool × Bool) : 0 < seqProb θ s :=
  Finset.prod_pos fun i _ => hθ (s i)

/-- **Tail lemma.** `H(X^m | U, V, Z^m) ≤ ρ^m` (nats) for every blocklength `m`. -/
theorem pairEntropy_le (θ : Bool × Bool → ℝ) (hθ : ∀ c, 0 < θ c) (m : ℕ) :
    pairEntropy θ m ≤ rho θ ^ m := by
  classical
  set σ := flipEquiv m
  let F : (Fin m → Bool × Bool) → ℝ := fun s =>
    seqProb θ s * log ((seqProb θ s + seqProb θ (σ s)) / seqProb θ s)
  have hσσ : ∀ s, σ (σ s) = s := fun s => σ.left_inv s
  -- symmetrize
  have hsym : ∑ s, F s = ∑ s, F (σ s) := (Equiv.sum_comp σ F).symm
  have hpair : ∀ s, F s + F (σ s) ≤ 2 * √(seqProb θ s * seqProb θ (σ s)) := by
    intro s
    have h := mul_log_pair_le (seqProb θ s) (seqProb θ (σ s))
      (seqProb_pos θ hθ s) (seqProb_pos θ hθ _)
    simp only [F, hσσ]
    rw [add_comm (seqProb θ (σ s)) (seqProb θ s)]
    exact h
  have h2 : 2 * ∑ s, F s ≤ ∑ s, 2 * √(seqProb θ s * seqProb θ (σ s)) := by
    calc 2 * ∑ s, F s = ∑ s, (F s + F (σ s)) := by
          rw [Finset.sum_add_distrib, ← hsym]; ring
      _ ≤ _ := Finset.sum_le_sum fun s _ => hpair s
  have hfac : ∀ s : Fin m → Bool × Bool,
      √(seqProb θ s * seqProb θ (σ s)) = ∏ i, √(θ (s i) * θ (flip (s i))) := by
    intro s
    unfold seqProb
    rw [← Finset.prod_mul_distrib]
    rw [Real.sqrt_prod _ (fun i _ => (mul_pos (hθ _) (hθ _)).le)]
    rfl
  have hsum : ∑ s : Fin m → Bool × Bool, √(seqProb θ s * seqProb θ (σ s)) = rho θ ^ m := by
    simp_rw [hfac]
    unfold rho
    rw [Fintype.sum_pow]
  have : pairEntropy θ m = ∑ s, F s := rfl
  rw [this]
  rw [← Finset.mul_sum, hsum] at h2
  linarith

/-- `ρ ≤ 1` for a probability vector (AM–GM), so the tail bound is nontrivial. -/
theorem rho_le_one (θ : Bool × Bool → ℝ) (hθ : ∀ c, 0 ≤ θ c) (hsum : ∑ c, θ c = 1) :
    rho θ ≤ 1 := by
  unfold rho
  have hle : ∀ c, √(θ c * θ (flip c)) ≤ (θ c + θ (flip c)) / 2 := by
    intro c
    rw [Real.sqrt_le_left (by have := hθ c; have := hθ (flip c); positivity)]
    nlinarith [sq_nonneg (θ c - θ (flip c))]
  have hflip : ∑ c, θ (flip c) = ∑ c, θ c := by
    let e : (Bool × Bool) ≃ (Bool × Bool) :=
      ⟨flip, flip, fun c => flip_flip c, fun c => flip_flip c⟩
    exact Equiv.sum_comp e θ
  calc ∑ c, √(θ c * θ (flip c)) ≤ ∑ c, (θ c + θ (flip c)) / 2 :=
        Finset.sum_le_sum fun c _ => hle c
    _ = 1 := by rw [← Finset.sum_div, Finset.sum_add_distrib, hflip, hsum]; norm_num

end InfoTheory.PaperProofs.KornerMartonKwTail

run_cmd do
  for result in [
      ``InfoTheory.PaperProofs.KornerMartonKwTail.mul_log_le,
      ``InfoTheory.PaperProofs.KornerMartonKwTail.mul_log_pair_le,
      ``InfoTheory.PaperProofs.KornerMartonKwTail.pairEntropy_le,
      ``InfoTheory.PaperProofs.KornerMartonKwTail.rho_le_one] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
