import Mathlib

/-!
# Real-analysis lemmas for the primitive-relay embedding into the relay without delay

Elementary lemmas behind the attempt
`attempts/relay-without-delay/2026-12-08-claude-opus-5-5-orthogonal-delay-primitive-embedding.md`
(Corollary 3 there: computability of the relay-without-delay capacity would give computability of
primitive relay channel capacities at every rational link rate).

* `concave_increment_le`: a function concave on `[0, ∞)` with `0 ≤ f 0` and `f a ≤ B` satisfies
  `f b - f a ≤ (b - a) * B / a` for `0 < a ≤ b`.  This is the explicit continuity modulus of the
  primitive relay capacity `C_P(R₀)` in the link rate `R₀` (take `B = log₂ |X|`).
* `floor_pow_log_approx`: with `m = ⌊2 ^ (L R)⌋`, `L ≥ 1` and `L R ≥ 1`, the link rate
  `log₂ m / L` of an `m`-ary noiseless link used once per `L` channel uses lies in
  `(R - 1/L, R]`.

The operational (coding) parts of the argument are not formalized.
-/

namespace InfoTheory.PaperProofs.RelayWithoutDelayPrimitiveEmbedding

/-- Explicit modulus for a concave function on `[0, ∞)` that is nonnegative at `0` and
bounded by `B` at `a`. -/
theorem concave_increment_le {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Set.Ici 0) f)
    (h0 : 0 ≤ f 0) {a b B : ℝ} (ha : 0 < a) (hab : a ≤ b) (hB : f a ≤ B) :
    f b - f a ≤ (b - a) * B / a := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  set t := a / b with ht
  have ht0 : 0 ≤ t := div_nonneg ha.le hb.le
  have ht1 : t ≤ 1 := (div_le_one hb).mpr hab
  have htpos : 0 < t := div_pos ha hb
  have hmem0 : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr le_rfl
  have hmemb : b ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr hb.le
  have hconc := hf.2 hmem0 hmemb (sub_nonneg.mpr ht1) ht0 (by ring)
  have hpt : (1 - t) • (0 : ℝ) + t • b = a := by
    simp only [smul_eq_mul, mul_zero, zero_add, ht]
    field_simp
  rw [hpt] at hconc
  simp only [smul_eq_mul] at hconc
  -- hconc : (1 - t) * f 0 + t * f b ≤ f a
  have h1 : t * f b ≤ f a := by nlinarith [mul_nonneg (sub_nonneg.mpr ht1) h0]
  have h2 : f b ≤ f a * b / a := by
    rw [le_div_iff₀ ha]
    have : t * f b * b = a * f b := by rw [ht]; field_simp
    nlinarith [mul_le_mul_of_nonneg_right h1 hb.le]
  have h3 : f b - f a ≤ f a * (b - a) / a := by
    have : f a * b / a - f a = f a * (b - a) / a := by field_simp
    linarith
  calc f b - f a ≤ f a * (b - a) / a := h3
    _ ≤ B * (b - a) / a := by
        apply div_le_div_of_nonneg_right _ ha.le
        exact mul_le_mul_of_nonneg_right hB (sub_nonneg.mpr hab)
    _ = (b - a) * B / a := by ring

/-- The `m`-ary noiseless link used once every `L` channel uses, `m = ⌊2^(L R)⌋`, has rate
`log₂ m / L ∈ (R - 1/L, R]` whenever `L R ≥ 1`. -/
theorem floor_pow_log_approx {L : ℕ} (hL : 1 ≤ L) {R : ℝ} (hLR : 1 ≤ (L : ℝ) * R) :
    R - 1 / (L : ℝ) < Real.logb 2 (Nat.floor ((2 : ℝ) ^ ((L : ℝ) * R)) : ℝ) / L ∧
    Real.logb 2 (Nat.floor ((2 : ℝ) ^ ((L : ℝ) * R)) : ℝ) / L ≤ R := by
  set x : ℝ := (2 : ℝ) ^ ((L : ℝ) * R) with hx
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  have hx2 : (2 : ℝ) ≤ x := by
    have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hLR
    simpa [hx] using this
  have hxpos : 0 < x := by linarith
  set m : ℕ := Nat.floor x with hm
  have hmle : (m : ℝ) ≤ x := Nat.floor_le hxpos.le
  have hmlt : x < (m : ℝ) + 1 := Nat.lt_floor_add_one x
  have hm1 : (1 : ℝ) ≤ m := by
    have : (1 : ℕ) ≤ m := Nat.le_floor (by exact_mod_cast (by linarith : (1 : ℝ) ≤ x))
    exact_mod_cast this
  have hmpos : (0 : ℝ) < m := by linarith
  have hlogx : Real.logb 2 x = (L : ℝ) * R := by
    rw [hx, Real.logb_rpow (by norm_num) (by norm_num)]
  constructor
  · -- m > x / 2, hence log₂ m > L R - 1
    have hhalf : x / 2 < (m : ℝ) := by linarith
    have hlog : Real.logb 2 (x / 2) < Real.logb 2 m :=
      Real.logb_lt_logb (by norm_num) (by positivity) hhalf
    have hsplit : Real.logb 2 (x / 2) = (L : ℝ) * R - 1 := by
      rw [Real.logb_div hxpos.ne' (by norm_num), hlogx, Real.logb_self_eq_one (by norm_num)]
    rw [hsplit] at hlog
    rw [lt_div_iff₀ hLpos]
    have : (R - 1 / (L : ℝ)) * L = (L : ℝ) * R - 1 := by field_simp
    linarith
  · have hlog : Real.logb 2 m ≤ Real.logb 2 x :=
      Real.logb_le_logb_of_le (by norm_num) hmpos hmle
    rw [hlogx] at hlog
    rw [div_le_iff₀ hLpos]
    linarith

run_cmd do
  for result in #[``concave_increment_le, ``floor_pow_log_approx] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RelayWithoutDelayPrimitiveEmbedding
