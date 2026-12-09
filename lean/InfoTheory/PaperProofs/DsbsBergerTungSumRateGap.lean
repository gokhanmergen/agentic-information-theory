import Mathlib

/-!
# DSBS two-terminal lossy coding: analytic core of the uniform Berger–Tung sum-rate gap

Analytic certificate for the attempt
`attempts/multiterminal-source-coding/2026-12-08-claude-opus-5-5-uniform-sumrate-gap.md`.

Everything is in nats, with `h = Real.binEntropy` and `conv a b = a + b - 2ab`
(binary convolution `a * b`). For `DSBS(p)`, `0 < p < 1/2`, and `0 ≤ D₁ ≤ D₂ ≤ 1/2`:

* `L = max (log 2 - h D₁) (log 2 + h p - h D₁ - h D₂)` is an operational lower bound on the
  sum rate (paper proof: rate–distortion converse for `X₁`, and Shannon lower bound);
* `log 2 - h D'` is the Berger–Tung sum rate of one-encoder coding at distortion `D'`
  (achieving `(D', conv D' p)`);
* `log 2 + h (conv (conv p D₁) D₂) - h D₁ - h D₂` is the Berger–Tung sum rate of
  independent BSC quantizers.

The lemmas below prove that in each distortion regime one of these schemes is within the
stated gap of `L`. The coding-theoretic steps (achievability, converses) are paper proofs.
-/

namespace InfoTheory.PaperProofs.DsbsBergerTungSumRateGap

open Real Set

/-- Binary convolution `a * b = a(1-b) + b(1-a)`. -/
def conv (a b : ℝ) : ℝ := a + b - 2 * a * b

/-- Operational sum-rate lower bound (nats) used in the attempt. -/
noncomputable def lowerL (p D₁ D₂ : ℝ) : ℝ :=
  max (log 2 - binEntropy D₁) (log 2 + binEntropy p - binEntropy D₁ - binEntropy D₂)

/-- Sum rate of independent BSC quantizers (nats). -/
noncomputable def symRate (p D₁ D₂ : ℝ) : ℝ :=
  log 2 + binEntropy (conv (conv p D₁) D₂) - binEntropy D₁ - binEntropy D₂

/-- Sum rate of one-encoder coding at distortion `D` (nats). -/
noncomputable def oneRate (D : ℝ) : ℝ := log 2 - binEntropy D

/-- Gibbs / tangent-line inequality for the binary entropy:
`h q ≤ h p + (q - p) (log (1-p) - log p)` for `0 < p < 1`, `0 ≤ q ≤ 1`. -/
theorem binEntropy_le_tangent {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    binEntropy q ≤ binEntropy p + (q - p) * (log (1 - p) - log p) := by
  have e : ∀ r : ℝ, binEntropy r = -(r * log r) - (1 - r) * log (1 - r) := by
    intro r; simp [binEntropy, Real.log_inv]; ring
  rw [e q, e p]
  -- q log p - q log q ≤ p - q
  have k1 : q * log p - q * log q ≤ p - q := by
    rcases eq_or_lt_of_le hq0 with h | h
    · subst h; simp; linarith
    · have := Real.log_le_sub_one_of_pos (div_pos hp0 h)
      rw [Real.log_div hp0.ne' h.ne'] at this
      have h2 := mul_le_mul_of_nonneg_left this h.le
      have h3 : q * (p / q - 1) = p - q := by field_simp
      nlinarith
  have k2 : (1 - q) * log (1 - p) - (1 - q) * log (1 - q) ≤ q - p := by
    have hp' : 0 < 1 - p := by linarith
    rcases eq_or_lt_of_le (show 0 ≤ 1 - q by linarith) with h | h
    · rw [← h]; simp; linarith
    · have := Real.log_le_sub_one_of_pos (div_pos hp' h)
      rw [Real.log_div hp'.ne' h.ne'] at this
      have h2 := mul_le_mul_of_nonneg_left this h.le
      have h3 : (1 - q) * ((1 - p) / (1 - q) - 1) = q - p := by field_simp; ring
      nlinarith
  nlinarith

/-- Subadditivity of binary entropy (concavity and `h 0 = 0`). -/
theorem binEntropy_add_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x + y ≤ 1) :
    binEntropy (x + y) ≤ binEntropy x + binEntropy y := by
  rcases eq_or_lt_of_le (add_nonneg hx hy) with h | h
  · have hx0 : x = 0 := by linarith
    have hy0 : y = 0 := by linarith
    subst hx0; subst hy0; simp
  set s := x + y with hs
  have hc := strictConcave_binEntropy.concaveOn
  have mem0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_refl _, zero_le_one⟩
  have mems : s ∈ Icc (0 : ℝ) 1 := ⟨h.le, hxy⟩
  have key : ∀ t : ℝ, 0 ≤ t → t ≤ s → (t / s) * binEntropy s ≤ binEntropy t := by
    intro t ht0 hts
    have a0 : 0 ≤ 1 - t / s := by
      rw [sub_nonneg, div_le_one h]; exact hts
    have b0 : 0 ≤ t / s := div_nonneg ht0 h.le
    have := hc.2 mem0 mems a0 b0 (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, binEntropy_zero] at this
    have ht : t / s * s = t := by field_simp
    rw [ht] at this
    linarith
  have k1 := key x hx (by linarith)
  have k2 := key y hy (by linarith)
  have : (x / s) * binEntropy s + (y / s) * binEntropy s = binEntropy s := by
    rw [← add_mul, ← add_div, ← hs, div_self h.ne', one_mul]
  linarith

/-- Monotonicity of `h` on `[0, 1/2]`. -/
theorem binEntropy_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1 / 2) :
    binEntropy a ≤ binEntropy b :=
  binEntropy_strictMonoOn.monotoneOn ⟨ha, by linarith⟩ ⟨by linarith, by norm_num; linarith⟩ hab

/-- The Shannon lower bound part of `L`. -/
theorem slb_le_lowerL (p D₁ D₂ : ℝ) :
    log 2 + binEntropy p - binEntropy D₁ - binEntropy D₂ ≤ lowerL p D₁ D₂ :=
  le_max_right _ _

/-- (a) Independent BSC quantizers are always within `log 2 - h p` of `L`. -/
theorem sym_gap_universal (p D₁ D₂ : ℝ) :
    symRate p D₁ D₂ - lowerL p D₁ D₂ ≤ log 2 - binEntropy p := by
  have := slb_le_lowerL p D₁ D₂
  have := binEntropy_le_log_two (p := conv (conv p D₁) D₂)
  unfold symRate; linarith

/-- (b) Dominated regime `D₂ ≥ D₁ * p`: one-encoder coding at `D₁` meets `L` exactly. -/
theorem one_gap_dominated (p D₁ D₂ : ℝ) : oneRate D₁ - lowerL p D₁ D₂ ≤ 0 := by
  have := le_max_left (log 2 - binEntropy D₁) (log 2 + binEntropy p - binEntropy D₁ - binEntropy D₂)
  unfold oneRate lowerL; linarith

/-- (c) Middle regime `p ≤ D₂ ≤ D₁ * p`: one-encoder coding at `D' = (D₂ - p)/(1 - 2p)`
is feasible (`D' ≤ D₁`, `D' * p = D₂`) and within `h p` of `L`. -/
theorem one_gap_middle {p D₁ D₂ : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (_hD1 : 0 ≤ D₁) (h12 : D₁ ≤ D₂) (hD2 : D₂ ≤ 1 / 2)
    (hpD : p ≤ D₂) (hdom : D₂ ≤ conv D₁ p) :
    let D' := (D₂ - p) / (1 - 2 * p)
    0 ≤ D' ∧ D' ≤ D₁ ∧ conv D' p = D₂ ∧ oneRate D' - lowerL p D₁ D₂ ≤ binEntropy p := by
  intro D'
  have hden : 0 < 1 - 2 * p := by linarith
  have hD'0 : 0 ≤ D' := div_nonneg (by linarith) hden.le
  have hD'1 : D' ≤ D₁ := by
    rw [div_le_iff₀ hden]; unfold conv at hdom; nlinarith
  have hconv : conv D' p = D₂ := by
    have hne : 1 - 2 * p ≠ 0 := hden.ne'
    have h1 : D' * (1 - 2 * p) = D₂ - p := div_mul_cancel₀ _ hne
    unfold conv; linear_combination h1
  -- D₁ - D' ≤ p, from D₁ ≤ D₂ = D' + p(1 - 2D')
  have hdiff : D₁ - D' ≤ p := by
    have : D₂ = D' + p - 2 * D' * p := by rw [← hconv]; unfold conv; ring
    nlinarith
  refine ⟨hD'0, hD'1, hconv, ?_⟩
  have hsub := binEntropy_add_le hD'0 (show 0 ≤ D₁ - D' by linarith) (by linarith)
  rw [show D' + (D₁ - D') = D₁ by ring] at hsub
  have hmono := binEntropy_mono (show 0 ≤ D₁ - D' by linarith) hdiff (by linarith)
  have := le_max_left (log 2 - binEntropy D₁) (log 2 + binEntropy p - binEntropy D₁ - binEntropy D₂)
  unfold oneRate lowerL; linarith

/-- (d) Fine regime `D₁ ≤ D₂ ≤ p`: independent BSC quantizers are within
`2p(1-p)(1-2p)(log(1-p) - log p)` of `L`. -/
theorem sym_gap_fine {p D₁ D₂ : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hD1 : 0 ≤ D₁) (h12 : D₁ ≤ D₂) (hD2p : D₂ ≤ p) :
    symRate p D₁ D₂ - lowerL p D₁ D₂ ≤
      2 * p * (1 - p) * (1 - 2 * p) * (log (1 - p) - log p) := by
  set c := conv (conv p D₁) D₂ with hc
  set q := conv (conv p p) p with hq
  have hc0 : 0 ≤ c := by
    simp only [hc, conv]; nlinarith [mul_nonneg hp0.le hD1, mul_nonneg (mul_nonneg hp0.le hD1) (hD1.trans h12)]
  have hcq : c ≤ q := by
    simp only [hc, hq, conv]
    have hD2 : 0 ≤ D₂ := hD1.trans h12
    nlinarith [mul_nonneg (sub_nonneg.2 hD2p) (sub_nonneg.2 h12),
      mul_nonneg (sub_nonneg.2 hD2p) hp0.le, mul_nonneg (sub_nonneg.2 (h12.trans hD2p)) hp0.le,
      mul_nonneg (mul_nonneg (sub_nonneg.2 (h12.trans hD2p)) hp0.le) hp0.le,
      mul_nonneg (mul_nonneg (sub_nonneg.2 hD2p) hp0.le) hD1,
      mul_nonneg (mul_nonneg (sub_nonneg.2 hD2p) hp0.le) hp0.le,
      mul_nonneg (sub_nonneg.2 (show p ≤ 1/2 by linarith)) (sub_nonneg.2 (h12.trans hD2p)),
      mul_nonneg (mul_nonneg (sub_nonneg.2 (show p ≤ 1/2 by linarith)) (sub_nonneg.2 hD2p)) hp0.le,
      mul_nonneg (mul_nonneg (sub_nonneg.2 (show p ≤ 1/2 by linarith)) (sub_nonneg.2 (h12.trans hD2p))) hp0.le,
      mul_nonneg (mul_nonneg (sub_nonneg.2 (show p ≤ 1/2 by linarith)) (sub_nonneg.2 (h12.trans hD2p))) hD2]
  have hq2 : q ≤ 1 / 2 := by
    simp only [hq, conv]; nlinarith [sq_nonneg (1 - 2 * p), mul_pos hp0 hp0, mul_nonneg (mul_nonneg hp0.le hp0.le) (sub_nonneg.2 hp1.le)]
  have hmono := binEntropy_mono hc0 hcq hq2
  have htan := binEntropy_le_tangent hp0 (by linarith) (le_trans hc0 hcq) (by linarith)
  have hqp : q - p = 2 * p * (1 - p) * (1 - 2 * p) := by simp only [hq, conv]; ring
  have := slb_le_lowerL p D₁ D₂
  rw [hqp] at htan
  unfold symRate
  rw [← hc]
  linarith

run_cmd do
  for result in [``binEntropy_le_tangent, ``binEntropy_add_le, ``binEntropy_mono,
      ``sym_gap_universal, ``one_gap_dominated, ``one_gap_middle, ``sym_gap_fine] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DsbsBergerTungSumRateGap
