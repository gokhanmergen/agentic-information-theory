import Mathlib

/-!
# Binary transport lemma for two-description coding of a fair bit (covariance form)

Elementary real-arithmetic facts behind the binary-symmetric-source threshold
`D₁ + D₂ ≥ √2 - 1` of multiple-description coding (Berger–Zhang 1983, Ahlswede 1985),
in an unconditioned, covariance-stable form.

A single letter is a joint law `p x y₁ y₂` on `{0,1}³` (eight nonnegative masses),
where `x` is the source bit (required to be fair) and `y₁, y₂` are the two side
reconstructions.  With `a = P(y₁ = 1)`, `b = P(y₂ = 1)` and
`cov = P(y₁ = y₂ = 1) - a b`, we prove

* `transport_lower` : the side-distortion sum `P(x ≠ y₁) + P(x ≠ y₂)` is at least each
  of `1 - r₀₀ - r₁₁`, `r₀₀ - r₁₁`, `r₁₁ - r₀₀`;
* `prod_threshold` : `max (a + b - 2ab) |1 - a - b| ≥ √2 - 1` on `[0,1]²`;
* `side_sum_ge` : `P(x ≠ y₁) + P(x ≠ y₂) ≥ √2 - 1 - 2 max(cov, 0)`;
* `threshold_attained` : equality `√2 - 1` with independent sides
  (`a = b = 1 - 1/√2`, `x = y₁ ∨ y₂`), so the constant is sharp;
* `block_average` : the per-letter bound averaged over a block of letters.
-/

namespace InfoTheory.PaperProofs.MdBinaryTransportCovariance

/-- The transport lower bound: three affine lower bounds on the side-distortion sum of a
fair source bit.  Masses are indexed `p x y₁ y₂`. -/
theorem transport_lower
    (p000 p001 p010 p011 p100 p101 p110 p111 : ℝ)
    (h000 : 0 ≤ p000) (h001 : 0 ≤ p001) (h010 : 0 ≤ p010) (h011 : 0 ≤ p011)
    (h100 : 0 ≤ p100) (h101 : 0 ≤ p101) (h110 : 0 ≤ p110) (h111 : 0 ≤ p111)
    (hsum : p000 + p001 + p010 + p011 + p100 + p101 + p110 + p111 = 1)
    (hfair : p100 + p101 + p110 + p111 = 1 / 2) :
    let d := (p010 + p011 + p100 + p101) + (p001 + p011 + p100 + p110)
    let r00 := p000 + p100
    let r11 := p011 + p111
    1 - r00 - r11 ≤ d ∧ r00 - r11 ≤ d ∧ r11 - r00 ≤ d := by
  intro d r00 r11
  refine ⟨?_, ?_, ?_⟩ <;> simp only [d, r00, r11] <;> linarith

/-- Product-law threshold: for side marginals `a, b ∈ [0,1]`,
`max (a + b - 2ab) |1 - a - b| ≥ √2 - 1`. -/
theorem prod_threshold (a b : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    Real.sqrt 2 - 1 ≤ max (a + b - 2 * a * b) |1 - a - b| := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  by_cases hlo : a + b ≤ 2 - Real.sqrt 2
  · refine le_trans ?_ (le_max_right _ _)
    rw [abs_of_nonneg (by nlinarith)]
    linarith
  by_cases hhi : Real.sqrt 2 ≤ a + b
  · refine le_trans ?_ (le_max_right _ _)
    rw [abs_of_nonpos (by nlinarith)]
    linarith
  have hlo := lt_of_not_ge hlo
  have hhi := lt_of_not_ge hhi
  refine le_trans ?_ (le_max_left _ _)
  -- `2ab ≤ (a+b)^2/2` and `p - p^2/2 - (√2-1) = -(p-(2-√2))(p-√2)/2 ≥ 0` on the middle range.
  have hab : 2 * a * b ≤ (a + b) ^ 2 / 2 := by nlinarith [sq_nonneg (a - b)]
  have hmid : 0 ≤ -((a + b) - (2 - Real.sqrt 2)) * ((a + b) - Real.sqrt 2) / 2 := by
    have h1 : 0 ≤ (a + b) - (2 - Real.sqrt 2) := by linarith
    have h2 : 0 ≤ Real.sqrt 2 - (a + b) := by linarith
    nlinarith [mul_nonneg h1 h2]
  nlinarith [hab, hmid, hs]

/-- Covariance-stable transport bound: for any joint law of a fair source bit `x` and two
side bits, `P(x ≠ y₁) + P(x ≠ y₂) ≥ √2 - 1 - 2 max(cov(y₁,y₂), 0)`. -/
theorem side_sum_ge
    (p000 p001 p010 p011 p100 p101 p110 p111 : ℝ)
    (h000 : 0 ≤ p000) (h001 : 0 ≤ p001) (h010 : 0 ≤ p010) (h011 : 0 ≤ p011)
    (h100 : 0 ≤ p100) (h101 : 0 ≤ p101) (h110 : 0 ≤ p110) (h111 : 0 ≤ p111)
    (hsum : p000 + p001 + p010 + p011 + p100 + p101 + p110 + p111 = 1)
    (hfair : p100 + p101 + p110 + p111 = 1 / 2) :
    let d := (p010 + p011 + p100 + p101) + (p001 + p011 + p100 + p110)
    let a := p010 + p011 + p110 + p111
    let b := p001 + p011 + p101 + p111
    let cov := (p011 + p111) - a * b
    Real.sqrt 2 - 1 - 2 * max cov 0 ≤ d := by
  intro d a b cov
  obtain ⟨t1, t2, t3⟩ :=
    transport_lower p000 p001 p010 p011 p100 p101 p110 p111
      h000 h001 h010 h011 h100 h101 h110 h111 hsum hfair
  have ha0 : 0 ≤ a := by simp only [a]; linarith
  have ha1 : a ≤ 1 := by simp only [a]; linarith
  have hb0 : 0 ≤ b := by simp only [b]; linarith
  have hb1 : b ≤ 1 := by simp only [b]; linarith
  have hth := prod_threshold a b ha0 ha1 hb0 hb1
  have hcov : cov ≤ max cov 0 := le_max_left _ _
  have hcov0 : 0 ≤ max cov 0 := le_max_right _ _
  -- the two affine pieces in terms of `a, b, cov`
  have e1 : 1 - (p000 + p100) - (p011 + p111) = a + b - 2 * a * b - 2 * cov := by
    simp only [a, b, cov]; linarith
  have e2 : (p000 + p100) - (p011 + p111) = 1 - a - b := by
    simp only [a, b]; linarith
  rcases le_max_iff.mp hth with h | h
  · simp only [d] at t1 ⊢
    linarith
  · rcases abs_cases (1 - a - b) with ⟨habs, _⟩ | ⟨habs, _⟩
    · simp only [d] at t2 ⊢; linarith
    · simp only [d] at t3 ⊢; linarith

/-- Sharpness: independent sides with `a = b = 1 - 1/√2` and the coupling `x = y₁ ∨ y₂`
give a fair source bit and side-distortion sum exactly `√2 - 1`. -/
theorem threshold_attained :
    let q : ℝ := 1 - 1 / Real.sqrt 2
    -- masses p x y₁ y₂ with x = y₁ ∨ y₂ and independent Bern(q) sides
    let p000 := (1 - q) * (1 - q)
    let p101 := (1 - q) * q
    let p110 := q * (1 - q)
    let p111 := q * q
    (0 ≤ q ∧ q ≤ 1) ∧ p101 + p110 + p111 = 1 / 2 ∧
      p000 + p101 + p110 + p111 = 1 ∧
      (0 + 0 + 0 + p101) + (0 + 0 + 0 + p110) = Real.sqrt 2 - 1 := by
  intro q p000 p101 p110 p111
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 2 := by positivity
  have hq : q = 1 - Real.sqrt 2 / 2 := by
    simp only [q]; field_simp; nlinarith
  have hlt : Real.sqrt 2 < 2 := by nlinarith
  simp only [p000, p101, p110, p111]
  rw [hq]
  refine ⟨⟨by nlinarith, by nlinarith⟩, by nlinarith, by nlinarith, by nlinarith⟩

/-- Block form: if every letter `t` satisfies the per-letter bound, the average
side-distortion sum is at least `√2 - 1` minus twice the average positive covariance. -/
theorem block_average (n : ℕ) (hn : 0 < n) (d cov : Fin n → ℝ)
    (h : ∀ t, Real.sqrt 2 - 1 - 2 * max (cov t) 0 ≤ d t) :
    Real.sqrt 2 - 1 - 2 * ((∑ t, max (cov t) 0) / n) ≤ (∑ t, d t) / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [le_div_iff₀ hn']
  have hsum : ∑ t : Fin n, (Real.sqrt 2 - 1 - 2 * max (cov t) 0) ≤ ∑ t, d t :=
    Finset.sum_le_sum fun t _ => h t
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have : (Real.sqrt 2 - 1 - 2 * ((∑ t, max (cov t) 0) / n)) * n
      = n * Real.sqrt 2 - n * 1 - 2 * ∑ t, max (cov t) 0 := by
    field_simp
  rw [this]
  linarith

end InfoTheory.PaperProofs.MdBinaryTransportCovariance

run_cmd do
  for result in [
      ``InfoTheory.PaperProofs.MdBinaryTransportCovariance.transport_lower,
      ``InfoTheory.PaperProofs.MdBinaryTransportCovariance.prod_threshold,
      ``InfoTheory.PaperProofs.MdBinaryTransportCovariance.side_sum_ge,
      ``InfoTheory.PaperProofs.MdBinaryTransportCovariance.threshold_attained,
      ``InfoTheory.PaperProofs.MdBinaryTransportCovariance.block_average] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
