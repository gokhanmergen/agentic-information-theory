import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# The golden-ratio ceiling of the CGP slice problem for the fair binary switch MAC

Slice problem (all logarithms natural here; divide by `log 2` for bits). A state
`S ∈ {0,1}` and binary "would-be inputs" `V₁, V₂` with `V₁ - S - V₂`; the switch output is
`Y = V₁` if `S = 0` and `Y = V₂` if `S = 1`. Write the joint law of `(S, Y)` as the four cell
masses `p₀ = P(S=0,Y=0)`, `p₁ = P(S=0,Y=1)`, `q₀ = P(S=1,Y=0)`, `q₁ = P(S=1,Y=1)`, and let
`β_y = P(V₂ = y | S = 0)`, `γ_y = P(V₁ = y | S = 1)` be the inactive laws. Then

`H(S | V₁ V₂ Y) = K(p₀β₀, q₀γ₀) + K(p₁β₁, q₁γ₁)`,  `K(x,y) = η(x) + η(y) - η(x+y)`,

with `η = negMulLog`, because `S` is ambiguous only on the event `V₁ = V₂ = Y`.

* `slice_relax_le_log_goldenRatio` — for every such law,
  `H(S|V₁V₂Y) + (H(Y) - H(S))/2 ≤ log φ`.
  Since `I(V₁;V₂) ≥ 0`, this bounds the slice functional `Φ` of the CGP ceiling,
  so `Φ* ≤ log₂ φ` in bits.
* `slice_relax_le_log_goldenRatio'` — the same bound in the five original parameters
  `σ = P(S=1)`, `α₁ = P(V₁=1|S=0)`, `β₁ = P(V₂=1|S=0)`, `γ₁ = P(V₁=1|S=1)`,
  `δ₁ = P(V₂=1|S=1)`.
* `golden_slice_value` — the golden slice attains `log φ`, so `Φ* = log₂ φ` exactly.
-/

open Real

namespace InfoTheory.PaperProofs.MacSwitchCgpGolden

/-- `K(x,y) = η(x) + η(y) - η(x+y)`, the mixing entropy `(x+y) h(y/(x+y))` (nats). -/
noncomputable def K (x y : ℝ) : ℝ := negMulLog x + negMulLog y - negMulLog (x + y)

/-- `A(x,y) = x log((x+y)/x)`, written without division. -/
noncomputable def A (x y : ℝ) : ℝ := x * (log (x + y) - log x)

lemma K_comm (x y : ℝ) : K x y = K y x := by
  unfold K; rw [add_comm y x]; ring

lemma K_zero_left (y : ℝ) : K 0 y = 0 := by simp [K]

lemma K_zero_right (x : ℝ) : K x 0 = 0 := by simp [K]

lemma K_eq_A (x y : ℝ) : K x y = A x y + A y x := by
  unfold K A negMulLog; rw [add_comm y x]; ring

/-- `x - c ≤ x (log x - log c)` for `x ≥ 0`, `c > 0` (i.e. `x log(x/c) ≥ x - c`). -/
lemma sub_le_mul_log_sub {x c : ℝ} (hx : 0 ≤ x) (hc : 0 < c) :
    x - c ≤ x * (log x - log c) := by
  rcases hx.eq_or_lt with h | h
  · subst h; simp; exact hc.le
  · have h1 := one_sub_inv_le_log_of_pos (div_pos h hc)
    rw [log_div h.ne' hc.ne', inv_div] at h1
    have h2 : x * (1 - c / x) = x - c := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left h1 h.le]

/-- Two-point Gibbs inequality: `K(x,y) ≤ x log(s'/x') + y log(s'/y')`, `s' = x' + y'`. -/
lemma K_le_gibbs {x y x' y' : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hx' : 0 < x') (hy' : 0 < y') :
    K x y ≤ x * (log (x' + y') - log x') + y * (log (x' + y') - log y') := by
  rcases (add_nonneg hx hy).eq_or_lt with h | h
  · have hx0 : x = 0 := by linarith
    have hy0 : y = 0 := by linarith
    subst hx0; subst hy0; simp [K]
  · have hs' : 0 < x' + y' := by linarith
    have c1 : 0 < x' * (x + y) / (x' + y') := by positivity
    have c2 : 0 < y' * (x + y) / (x' + y') := by positivity
    have t1 := sub_le_mul_log_sub hx c1
    have t2 := sub_le_mul_log_sub hy c2
    rw [log_div (by positivity) hs'.ne', log_mul hx'.ne' h.ne'] at t1
    rw [log_div (by positivity) hs'.ne', log_mul hy'.ne' h.ne'] at t2
    have e : x' * (x + y) / (x' + y') + y' * (x + y) / (x' + y') = x + y := by
      field_simp
    unfold K negMulLog
    nlinarith [t1, t2, e]

/-- Variational bound: `K(pβ, qγ) ≤ β A(p,q) + γ A(q,p)`. -/
lemma K_mul_le {p q b g : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hb : 0 ≤ b) (hg : 0 ≤ g) :
    K (p * b) (q * g) ≤ b * A p q + g * A q p := by
  rcases hp.eq_or_lt with hp0 | hp0
  · subst hp0; simp [K_zero_left, A]
  rcases hq.eq_or_lt with hq0 | hq0
  · subst hq0; simp [K_zero_right, A]
  have := K_le_gibbs (mul_nonneg hp hb) (mul_nonneg hq hg) hp0 hq0
  unfold A; rw [add_comm q p]; nlinarith [this]

/-- Midpoint concavity of `K` in its second argument (via Gibbs at the midpoint). -/
lemma K_add_K_le {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    K x y + K x z ≤ 2 * K x ((y + z) / 2) := by
  rcases hx.eq_or_lt with h0 | h0
  · subst h0; simp [K_zero_left]
  rcases (add_nonneg hy hz).eq_or_lt with hm | hm
  · have hy0 : y = 0 := by linarith
    have hz0 : z = 0 := by linarith
    subst hy0; subst hz0; simp [K_zero_right]
  have hm' : 0 < (y + z) / 2 := by linarith
  have t1 := K_le_gibbs hx hy h0 hm'
  have t2 := K_le_gibbs hx hz h0 hm'
  have e : K x ((y + z) / 2) = x * (log (x + (y + z) / 2) - log x)
      + (y + z) / 2 * (log (x + (y + z) / 2) - log ((y + z) / 2)) := by
    unfold K negMulLog; ring
  rw [e]; nlinarith [t1, t2]

/-- `1/φ² + 1/φ = 1`. -/
lemma inv_sq_add_inv_goldenRatio : (goldenRatio ^ 2)⁻¹ + goldenRatio⁻¹ = 1 := by
  have h := goldenRatio_sq
  have hp := goldenRatio_pos
  have h5 := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  field_simp
  nlinarith [h, h5]

/-- Golden-mean entropy bound: if `2u + v = 1` then `K(u,v) ≤ log φ`. -/
lemma K_golden {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (h : 2 * u + v = 1) :
    K u v ≤ log goldenRatio := by
  have hlogφ : 0 < log goldenRatio := log_pos one_lt_goldenRatio
  rcases hu.eq_or_lt with hu0 | hu0
  · subst hu0; simp [K_zero_left]; exact hlogφ.le
  rcases hv.eq_or_lt with hv0 | hv0
  · subst hv0; simp [K_zero_right]; exact hlogφ.le
  have hφ := goldenRatio_pos
  have h1u : 0 < 1 - u := by linarith
  have c1 : 0 < (1 - u) / goldenRatio ^ 2 := by positivity
  have c2 : 0 < (1 - u) / goldenRatio := by positivity
  have t1 := sub_le_mul_log_sub hu c1
  have t2 := sub_le_mul_log_sub hv c2
  rw [log_div h1u.ne' (by positivity), log_pow] at t1
  rw [log_div h1u.ne' hφ.ne'] at t2
  have e : (1 - u) / goldenRatio ^ 2 + (1 - u) / goldenRatio = 1 - u := by
    have := inv_sq_add_inv_goldenRatio
    rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_add, this, mul_one]
  have huv : u + v = 1 - u := by linarith
  have eK : K u v = u * (log (1 - u) - log u) + v * (log (1 - u) - log v) := by
    unfold K negMulLog; rw [huv]
    have hv' : v = 1 - 2 * u := by linarith
    subst hv'; ring
  rw [eK]
  push_cast at t1
  nlinarith [t1, t2, e]

/-- Piece A (`y = y'`): `K(a,b) + (h(a+b) - h(b+d))/2 ≤ log φ` on the 4-simplex. -/
lemma pieceA {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : a + b + c + d = 1) :
    K a b + (binEntropy (a + b) - binEntropy (b + d)) / 2 ≤ log goldenRatio := by
  set e := c + d with he
  have he0 : 0 ≤ e := by positivity
  have hmin : min (binEntropy b) (binEntropy (1 - a)) ≤ binEntropy (b + d) :=
    strictConcave_binEntropy.concaveOn.min_le_of_mem_Icc
      ⟨hb, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  rw [binEntropy_one_sub] at hmin
  have hab : binEntropy (a + b) = negMulLog (a + b) + negMulLog e := by
    rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    congr 1; congr 1; linarith
  have hb' : binEntropy b = negMulLog b + negMulLog (a + e) := by
    rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    congr 1; congr 1; linarith
  have ha' : binEntropy a = negMulLog a + negMulLog (b + e) := by
    rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    congr 1; congr 1; linarith
  rcases le_total (binEntropy b) (binEntropy a) with hba | hab'
  · -- min is h(b): reduce to (K(a,b) + K(a,e))/2 ≤ K(a,(b+e)/2)
    rw [min_eq_left hba] at hmin
    have i1 : K a b + (binEntropy (a + b) - binEntropy b) / 2 = (K a b + K a e) / 2 := by
      rw [hab, hb']; unfold K; ring
    have i2 := K_add_K_le ha hb he0
    have i3 := K_golden (u := (b + e) / 2) (v := a) (by positivity) ha (by linarith)
    have : K a ((b + e) / 2) = K ((b + e) / 2) a := K_comm _ _
    linarith [i1]
  · rw [min_eq_right hab'] at hmin
    have i1 : K a b + (binEntropy (a + b) - binEntropy a) / 2 = (K b a + K b e) / 2 := by
      rw [hab, ha']; unfold K; rw [add_comm b a]; ring
    have i2 := K_add_K_le hb ha he0
    have i3 := K_golden (u := (a + e) / 2) (v := b) (by positivity) hb (by linarith)
    have : K b ((a + e) / 2) = K ((a + e) / 2) b := K_comm _ _
    linarith [i1]

/-- `A(x,y) - A(y,x) ≤ (x+y)/4`. -/
lemma A_sub_A_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : A x y - A y x ≤ (x + y) / 4 := by
  rcases hx.eq_or_lt with hx0 | hx0
  · subst hx0; simp [A]; linarith
  rcases hy.eq_or_lt with hy0 | hy0
  · subst hy0; simp [A]; linarith
  have hs : 0 < x + y := by linarith
  unfold A
  rw [add_comm y x]
  rcases le_total y x with hyx | hxy
  · -- log(s/x) ≤ s/x - 1 and log(y/s) ≤ y/s - 1
    have t1 := log_le_sub_one_of_pos (div_pos hs hx0)
    have t2 := log_le_sub_one_of_pos (div_pos hy0 hs)
    rw [log_div hs.ne' hx0.ne'] at t1
    rw [log_div hy0.ne' hs.ne'] at t2
    have u1 : x * (log (x + y) - log x) ≤ y := by
      have := mul_le_mul_of_nonneg_left t1 hx0.le
      have e : x * ((x + y) / x - 1) = y := by field_simp; ring
      linarith
    have u2 : -(y * (log (x + y) - log y)) ≤ y * (y / (x + y) - 1) := by
      have := mul_le_mul_of_nonneg_left t2 hy0.le
      linarith
    have e2 : y * (y / (x + y) - 1) = -(x * y) / (x + y) := by field_simp; ring
    have key : y - x * y / (x + y) ≤ (x + y) / 4 := by
      have : y - x * y / (x + y) = y * y / (x + y) := by field_simp; ring
      rw [this, div_le_div_iff₀ hs (by norm_num : (0:ℝ) < 4)]
      nlinarith
    rw [e2] at u2
    have : -(x * y) / (x + y) = -(x * y / (x + y)) := by ring
    linarith
  · -- y log(s/y) ≥ xy/s ≥ x/2 and x log(s/x) ≤ s/4 - x + x log 4
    have t1 := one_sub_inv_le_log_of_pos (div_pos hs hy0)
    rw [log_div hs.ne' hy0.ne', inv_div] at t1
    have u1 : x / 2 ≤ y * (log (x + y) - log y) := by
      have := mul_le_mul_of_nonneg_left t1 hy0.le
      have e : y * (1 - y / (x + y)) = x * y / (x + y) := by field_simp; ring
      have : x / 2 ≤ x * y / (x + y) := by
        rw [le_div_iff₀ hs]; nlinarith
      linarith
    have t2 := log_le_sub_one_of_pos (div_pos hs (by positivity : (0:ℝ) < 4 * x))
    rw [log_div hs.ne' (by positivity), log_mul (by norm_num) hx0.ne'] at t2
    have u2 : x * (log (x + y) - log x) ≤ (x + y) / 4 - x + x * log 4 := by
      have := mul_le_mul_of_nonneg_left t2 hx0.le
      have e : x * ((x + y) / (4 * x) - 1) = (x + y) / 4 - x := by field_simp
      nlinarith
    have hl4 : log 4 ≤ 3 / 2 := by
      have : log 4 = 2 * log 2 := by
        rw [show (4:ℝ) = 2 ^ 2 by norm_num, log_pow]; push_cast; ring
      rw [this]; linarith [log_two_lt_d9]
    nlinarith

/-- `K(x,y) ≤ (x+y) log 2`. -/
lemma K_le_log_two {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : K x y ≤ (x + y) * log 2 := by
  have := K_le_gibbs hx hy one_pos one_pos
  norm_num at this; linarith

/-- `1/8 + log 2 / 2 < log φ`. -/
lemma eighth_add_half_log_two_lt : 1 / 8 + log 2 / 2 < log goldenRatio := by
  have he : exp (1 / 4) < 1.29 := by
    have h4 : exp (1 / 4) ^ 4 = exp 1 := by rw [← exp_nat_mul]; norm_num
    have : exp (1 / 4) ^ 4 < (1.29 : ℝ) ^ 4 := by rw [h4]; linarith [exp_one_lt_d9]
    exact lt_of_pow_lt_pow_left₀ 4 (by norm_num) this
  have hφ : (2.58 : ℝ) < goldenRatio ^ 2 := by
    rw [goldenRatio_sq]
    have : (2.2 : ℝ) < √5 := by
      rw [show (2.2 : ℝ) = √(2.2 ^ 2) by rw [sqrt_sq (by norm_num)]]
      exact sqrt_lt_sqrt (by norm_num) (by norm_num)
    unfold goldenRatio; linarith
  have h1 : 1 / 4 + log 2 < log (goldenRatio ^ 2) := by
    rw [← log_exp (1 / 4), ← log_mul (exp_pos _).ne' (by norm_num)]
    apply log_lt_log (by positivity)
    nlinarith
  rw [log_pow] at h1; push_cast at h1; linarith

/-- Piece B (`y ≠ y'`): `A(p₀,q₀) + A(q₁,p₁) + (h(p₁+q₁) - h(q₀+q₁))/2 ≤ log φ`. -/
lemma pieceB {p0 p1 q0 q1 : ℝ} (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hq0 : 0 ≤ q0) (hq1 : 0 ≤ q1)
    (h : p0 + p1 + q0 + q1 = 1) :
    A p0 q0 + A q1 p1 + (binEntropy (p1 + q1) - binEntropy (q0 + q1)) / 2
      ≤ log goldenRatio := by
  have hY : binEntropy (p1 + q1) = negMulLog (p1 + q1) + negMulLog (p0 + q0) := by
    rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]; congr 2; linarith
  have hS : binEntropy (q0 + q1) = negMulLog (q0 + q1) + negMulLog (p0 + p1) := by
    rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]; congr 2; linarith
  have ident : A p0 q0 + A q1 p1 + (binEntropy (p1 + q1) - binEntropy (q0 + q1)) / 2
      = (A p0 q0 - A q0 p0) / 2 + (A q1 p1 - A p1 q1) / 2 + (K p0 p1 + K q0 q1) / 2 := by
    rw [hY, hS]; unfold A K negMulLog
    rw [add_comm q0 p0, add_comm q1 p1]; ring
  rw [ident]
  have b1 := A_sub_A_le hp0 hq0
  have b2 := A_sub_A_le hq1 hp1
  have b3 := K_le_log_two hp0 hp1
  have b4 := K_le_log_two hq0 hq1
  have := eighth_add_half_log_two_lt
  have e : (p0 + p1) * log 2 + (q0 + q1) * log 2 = log 2 := by linear_combination (log 2) * h
  have e2 : (p0 + q0) / 4 + (q1 + p1) / 4 = 1 / 4 := by linarith
  linarith

/-- **Main theorem (relaxed slice bound).** For cell masses `p₀,p₁,q₀,q₁ ≥ 0` of `(S,Y)` summing
    to one and inactive laws `β, γ` on `{0,1}`,
    `K(p₀β₀,q₀γ₀) + K(p₁β₁,q₁γ₁) + (h(P_Y(1)) - h(P_S(1)))/2 ≤ log φ`. -/
theorem slice_relax_le_log_goldenRatio {p0 p1 q0 q1 b0 b1 g0 g1 : ℝ}
    (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hq0 : 0 ≤ q0) (hq1 : 0 ≤ q1)
    (h : p0 + p1 + q0 + q1 = 1)
    (hb0 : 0 ≤ b0) (hb1 : 0 ≤ b1) (hb : b0 + b1 = 1)
    (hg0 : 0 ≤ g0) (hg1 : 0 ≤ g1) (hg : g0 + g1 = 1) :
    K (p0 * b0) (q0 * g0) + K (p1 * b1) (q1 * g1)
      + (binEntropy (p1 + q1) - binEntropy (q0 + q1)) / 2 ≤ log goldenRatio := by
  have v0 := K_mul_le hp0 hq0 hb0 hg0
  have v1 := K_mul_le hp1 hq1 hb1 hg1
  set D := (binEntropy (p1 + q1) - binEntropy (q0 + q1)) / 2 with hD
  -- the four "corner" bounds
  have c11 : A p1 q1 + A q1 p1 + D ≤ log goldenRatio := by
    have := pieceA hp1 hq1 hp0 hq0 (by linarith)
    rw [K_eq_A, add_comm q1 q0] at this; rw [hD]; linarith
  have c00 : A p0 q0 + A q0 p0 + D ≤ log goldenRatio := by
    have := pieceA hp0 hq0 hp1 hq1 (by linarith)
    rw [K_eq_A] at this
    have e : binEntropy (p0 + q0) = binEntropy (p1 + q1) := by
      rw [← binEntropy_one_sub (p1 + q1)]; congr 1; linarith
    rw [e] at this; rw [hD]; linarith
  have c01 : A p0 q0 + A q1 p1 + D ≤ log goldenRatio := pieceB hp0 hp1 hq0 hq1 h
  have c10 : A p1 q1 + A q0 p0 + D ≤ log goldenRatio := by
    have := pieceB hp1 hp0 hq1 hq0 (by linarith)
    have e : binEntropy (p0 + q0) = binEntropy (p1 + q1) := by
      rw [← binEntropy_one_sub (p1 + q1)]; congr 1; linarith
    rw [e, add_comm q1 q0] at this; rw [hD]; linarith
  have hb1' : b1 = 1 - b0 := by linarith
  have hg1' : g1 = 1 - g0 := by linarith
  subst hb1' hg1'
  -- convex combinations are at most the larger corner
  rcases le_total (A p0 q0) (A p1 q1) with h1 | h1 <;>
  rcases le_total (A q0 p0) (A q1 p1) with h2 | h2
  · nlinarith [mul_le_mul_of_nonneg_left h1 hb0, mul_le_mul_of_nonneg_left h2 hg0]
  · nlinarith [mul_le_mul_of_nonneg_left h1 hb0, mul_le_mul_of_nonneg_left h2 hg1]
  · nlinarith [mul_le_mul_of_nonneg_left h1 hb1, mul_le_mul_of_nonneg_left h2 hg0]
  · nlinarith [mul_le_mul_of_nonneg_left h1 hb1, mul_le_mul_of_nonneg_left h2 hg1]

/-- The same bound in the five original slice parameters `σ, α₁, β₁, γ₁, δ₁ ∈ [0,1]`
    (`p_y = (1-σ)α_y`, `q_y = σδ_y`; ambiguous masses `p_yβ_y`, `q_yγ_y`). -/
theorem slice_relax_le_log_goldenRatio' {σ α β γ δ : ℝ}
    (hσ : σ ∈ Set.Icc (0:ℝ) 1) (hα : α ∈ Set.Icc (0:ℝ) 1) (hβ : β ∈ Set.Icc (0:ℝ) 1)
    (hγ : γ ∈ Set.Icc (0:ℝ) 1) (hδ : δ ∈ Set.Icc (0:ℝ) 1) :
    K ((1 - σ) * (1 - α) * (1 - β)) (σ * (1 - δ) * (1 - γ))
      + K ((1 - σ) * α * β) (σ * δ * γ)
      + (binEntropy ((1 - σ) * α + σ * δ) - binEntropy σ) / 2 ≤ log goldenRatio := by
  obtain ⟨hσ0, hσ1⟩ := hσ; obtain ⟨hα0, hα1⟩ := hα; obtain ⟨hβ0, hβ1⟩ := hβ
  obtain ⟨hγ0, hγ1⟩ := hγ; obtain ⟨hδ0, hδ1⟩ := hδ
  have := slice_relax_le_log_goldenRatio (p0 := (1 - σ) * (1 - α)) (p1 := (1 - σ) * α)
    (q0 := σ * (1 - δ)) (q1 := σ * δ) (b0 := 1 - β) (b1 := β) (g0 := 1 - γ) (g1 := γ)
    (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith) (by ring)
    (by linarith) hβ0 (by ring) (by linarith) hγ0 (by ring)
  have e : σ * (1 - δ) + σ * δ = σ := by ring
  rw [e] at this
  convert this using 3

/-- Attainment computation for any `x > 0` with `x² = x + 1`. -/
lemma golden_slice_aux (x : ℝ) (hx : 0 < x) (hsq : x ^ 2 = x + 1) :
    let σ := x ^ 2 / (1 + x ^ 2)
    K ((1 - σ) * (1 - 1) * (1 - 1)) (σ * (1 - x⁻¹) * (1 - 1))
      + K ((1 - σ) * 1 * 1) (σ * x⁻¹ * 1)
      + (binEntropy ((1 - σ) * 1 + σ * x⁻¹) - binEntropy σ) / 2
      = log x := by
  intro σ
  have hD : 0 < 1 + x ^ 2 := by positivity
  have h1 : 1 - σ = 1 / (1 + x ^ 2) := by
    simp only [σ]; field_simp; ring
  have h2 : σ * x⁻¹ = x / (1 + x ^ 2) := by
    simp only [σ]; field_simp
  have h3 : (1 - σ) * 1 + σ * x⁻¹ = σ := by
    rw [mul_one, h1, h2]; simp only [σ]; field_simp; linarith [hsq]
  simp only [sub_self, mul_zero, mul_one, K_zero_left, zero_add]
  rw [show 1 - σ + σ * x⁻¹ = σ by simpa using h3, sub_self, zero_div, add_zero, h1, h2]
  have hsum : 1 / (1 + x ^ 2) + x / (1 + x ^ 2) = x ^ 2 / (1 + x ^ 2) := by
    field_simp; linarith [hsq]
  unfold K negMulLog
  rw [hsum, log_div one_ne_zero hD.ne', log_div hx.ne' hD.ne',
    log_div (by positivity) hD.ne', log_one, log_pow]
  have hDv : 1 + x ^ 2 = 2 + x := by linarith
  rw [hDv]
  have h2x : (0:ℝ) < 2 + x := by linarith
  field_simp
  push_cast
  linear_combination (2 * log x - log (2 + x)) * hsq

/-- **Attainment.** The golden slice (`σ = φ²/(1+φ²)`, `V₁ ≡ 1`, `V₂ = 1` at `S = 0`,
    `P(V₂ = 1 | S = 1) = 1/φ`) gives exactly `log φ`. -/
theorem golden_slice_value :
    let σ := goldenRatio ^ 2 / (1 + goldenRatio ^ 2)
    K ((1 - σ) * (1 - 1) * (1 - 1)) (σ * (1 - goldenRatio⁻¹) * (1 - 1))
      + K ((1 - σ) * 1 * 1) (σ * goldenRatio⁻¹ * 1)
      + (binEntropy ((1 - σ) * 1 + σ * goldenRatio⁻¹) - binEntropy σ) / 2
      = log goldenRatio :=
  golden_slice_aux goldenRatio goldenRatio_pos goldenRatio_sq

run_cmd do
  for result in #[``slice_relax_le_log_goldenRatio, ``slice_relax_le_log_goldenRatio',
      ``golden_slice_value, ``pieceA, ``pieceB, ``K_golden] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MacSwitchCgpGolden
