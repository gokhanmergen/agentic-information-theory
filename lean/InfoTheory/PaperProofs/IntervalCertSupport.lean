import Mathlib

/-!
# Interval-certificate support library

Kernel-checked replay of rational interval-arithmetic certificates.  The companion generator
`scripts/interval_cert_to_lean.py` turns a JSON certificate (an expression, a box, and a cover of
the box by cells) into a Lean file whose proofs only use the lemmas of this module.

## Design

* `Encl x lo hi` says `lo ≤ x ≤ hi` for rational `lo hi`.  Every enclosure lemma takes the
  *result* endpoints as explicit rationals together with one closed rational side condition
  (a conjunction of comparisons between rational literals).  The generator chooses the result
  endpoints (rounded outward to keep numerators small) and closes the side condition with
  `decide +kernel`, which is checked by the kernel's GMP-accelerated `Nat` arithmetic.  No
  `native_decide`, no extra axioms.
* Transcendental point bounds are reduced to rational arithmetic:
  * `exp`: Taylor polynomials `expPoly` (a lower bound for nonnegative arguments,
    `Real.sum_le_exp_of_nonneg`) and the remainder bound `Real.exp_bound'` on `[0, 1]`, with
    argument reduction `exp a = (exp (a/k))^k` and `exp (-a) = 1 / exp a`
    (`expLo`, `expHi`);
  * `log`: `lo ≤ log a ⇐ expHi lo ≤ a` and `log b ≤ hi ⇐ b ≤ expLo hi`;
  * `x ^ (n/d)` (rational exponent, nonnegative base): `lo ≤ a^(n/d) ⇐ lo^d ≤ a^n`;
  * `√x`: `lo ≤ √a ⇐ lo² ≤ a`.
* Box covers: `Cover1/2/3 P box` says `P` holds on the closed box; `*.split*` lemmas glue two
  halves of a guillotine cut, so a bisection tree (or any guillotine partition) of the box
  proves the statement on the whole box.

All functions are monotone or handled by corner evaluation, so each cell's enclosure is the
natural interval extension of the expression.
-/

namespace InfoTheory.PaperProofs.IntervalCert

open Real

/-! ### Enclosures -/

/-- `x` lies in the closed rational interval `[lo, hi]`. -/
def Encl (x : ℝ) (lo hi : ℚ) : Prop := (lo : ℝ) ≤ x ∧ x ≤ (hi : ℝ)

theorem encl_of_le {x : ℝ} {lo hi : ℚ} (h1 : (lo : ℝ) ≤ x) (h2 : x ≤ hi) : Encl x lo hi :=
  ⟨h1, h2⟩

/-- A real literal `x` that equals the rational `q`. -/
theorem encl_const {x : ℝ} (q : ℚ) (h : (q : ℝ) = x) : Encl x q q := ⟨h.le, h.ge⟩

/-- Weakening of an enclosure to wider rational endpoints. -/
theorem encl_widen {x : ℝ} {a b : ℚ} (lo hi : ℚ) (hx : Encl x a b) (h : lo ≤ a ∧ b ≤ hi) :
    Encl x lo hi := by
  obtain ⟨h1, h2⟩ := h
  have h1' : (lo : ℝ) ≤ a := by exact_mod_cast h1
  have h2' : (b : ℝ) ≤ hi := by exact_mod_cast h2
  exact ⟨h1'.trans hx.1, hx.2.trans h2'⟩

theorem encl_add {x y : ℝ} {a b c d : ℚ} (lo hi : ℚ) (hx : Encl x a b) (hy : Encl y c d)
    (h : lo ≤ a + c ∧ b + d ≤ hi) : Encl (x + y) lo hi := by
  obtain ⟨h1, h2⟩ := h
  have h1' : (lo : ℝ) ≤ a + c := by exact_mod_cast h1
  have h2' : (b : ℝ) + d ≤ hi := by exact_mod_cast h2
  exact ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩

theorem encl_sub {x y : ℝ} {a b c d : ℚ} (lo hi : ℚ) (hx : Encl x a b) (hy : Encl y c d)
    (h : lo ≤ a - d ∧ b - c ≤ hi) : Encl (x - y) lo hi := by
  obtain ⟨h1, h2⟩ := h
  have h1' : (lo : ℝ) ≤ a - d := by exact_mod_cast h1
  have h2' : (b : ℝ) - c ≤ hi := by exact_mod_cast h2
  exact ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩

theorem encl_neg {x : ℝ} {a b : ℚ} (lo hi : ℚ) (hx : Encl x a b) (h : lo ≤ -b ∧ -a ≤ hi) :
    Encl (-x) lo hi := by
  obtain ⟨h1, h2⟩ := h
  have h1' : (lo : ℝ) ≤ -b := by exact_mod_cast h1
  have h2' : -(a : ℝ) ≤ hi := by exact_mod_cast h2
  exact ⟨by linarith [hx.2], by linarith [hx.1]⟩

private lemma lo_le_mul_of_corners {x y : ℝ} {a b lo : ℝ} (hx : a ≤ x ∧ x ≤ b)
    (ha : lo ≤ a * y) (hb : lo ≤ b * y) : lo ≤ x * y := by
  rcases le_total 0 y with hy | hy
  · exact ha.trans (mul_le_mul_of_nonneg_right hx.1 hy)
  · exact hb.trans (mul_le_mul_of_nonpos_right hx.2 hy)

private lemma mul_le_hi_of_corners {x y : ℝ} {a b hi : ℝ} (hx : a ≤ x ∧ x ≤ b)
    (ha : a * y ≤ hi) (hb : b * y ≤ hi) : x * y ≤ hi := by
  rcases le_total 0 y with hy | hy
  · exact (mul_le_mul_of_nonneg_right hx.2 hy).trans hb
  · exact (mul_le_mul_of_nonpos_right hx.1 hy).trans ha

/-- General product: the result interval must contain the four corner products. -/
theorem encl_mul {x y : ℝ} {a b c d : ℚ} (lo hi : ℚ) (hx : Encl x a b) (hy : Encl y c d)
    (h : (lo ≤ a * c ∧ lo ≤ a * d ∧ lo ≤ b * c ∧ lo ≤ b * d) ∧
      (a * c ≤ hi ∧ a * d ≤ hi ∧ b * c ≤ hi ∧ b * d ≤ hi)) : Encl (x * y) lo hi := by
  obtain ⟨⟨l1, l2, l3, l4⟩, ⟨u1, u2, u3, u4⟩⟩ := h
  have hx' : (a : ℝ) ≤ x ∧ x ≤ b := hx
  have hy' : (c : ℝ) ≤ y ∧ y ≤ d := hy
  have cast_le : ∀ {p q : ℚ}, p ≤ q → (p : ℝ) ≤ q := fun h => by exact_mod_cast h
  have e : ∀ p q : ℚ, ((p * q : ℚ) : ℝ) = (p : ℝ) * q := fun p q => by push_cast; ring
  have l1' := cast_le l1; have l2' := cast_le l2; have l3' := cast_le l3; have l4' := cast_le l4
  have u1' := cast_le u1; have u2' := cast_le u2; have u3' := cast_le u3; have u4' := cast_le u4
  rw [e] at l1' l2' l3' l4' u1' u2' u3' u4'
  refine ⟨lo_le_mul_of_corners hx' ?_ ?_, mul_le_hi_of_corners hx' ?_ ?_⟩
  · rw [mul_comm]; exact lo_le_mul_of_corners hy' (by linarith) (by linarith)
  · rw [mul_comm]; exact lo_le_mul_of_corners hy' (by linarith) (by linarith)
  · rw [mul_comm]; exact mul_le_hi_of_corners hy' (by linarith) (by linarith)
  · rw [mul_comm]; exact mul_le_hi_of_corners hy' (by linarith) (by linarith)

/-- Quotient by a positive interval. -/
theorem encl_div {x y : ℝ} {a b c d : ℚ} (lo hi : ℚ) (hx : Encl x a b) (hy : Encl y c d)
    (h : 0 < c ∧ (lo ≤ a / c ∧ lo ≤ a / d) ∧ (b / c ≤ hi ∧ b / d ≤ hi)) :
    Encl (x / y) lo hi := by
  obtain ⟨hc, ⟨l1, l2⟩, ⟨u1, u2⟩⟩ := h
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have hcd : (c : ℝ) ≤ d := hy.1.trans hy.2
  have hd' : (0 : ℝ) < d := hc'.trans_le hcd
  have hy0 : 0 < y := hc'.trans_le hy.1
  have cast_le : ∀ {p q : ℚ}, p ≤ q → (p : ℝ) ≤ q := fun h => by exact_mod_cast h
  have e : ∀ p q : ℚ, ((p / q : ℚ) : ℝ) = (p : ℝ) / q := fun p q => by push_cast; ring
  have l1' := cast_le l1; have l2' := cast_le l2; have u1' := cast_le u1; have u2' := cast_le u2
  rw [e] at l1' l2' u1' u2'
  have hinv : (d : ℝ)⁻¹ ≤ y⁻¹ ∧ y⁻¹ ≤ (c : ℝ)⁻¹ :=
    ⟨inv_anti₀ hy0 hy.2, inv_anti₀ hc' hy.1⟩
  simp only [div_eq_mul_inv] at l1' l2' u1' u2' ⊢
  have hx' : (a : ℝ) ≤ x ∧ x ≤ b := hx
  refine ⟨lo_le_mul_of_corners hx' ?_ ?_, mul_le_hi_of_corners hx' ?_ ?_⟩
  · rw [mul_comm]; rw [mul_comm] at l1' l2'
    exact lo_le_mul_of_corners hinv (by linarith) (by linarith)
  · rw [mul_comm]
    have : (lo : ℝ) ≤ b * (d : ℝ)⁻¹ ∧ (lo : ℝ) ≤ b * (c : ℝ)⁻¹ := by
      constructor <;> nlinarith [hx.1, hx.2, inv_pos.mpr hd', inv_pos.mpr hc']
    rw [mul_comm] at this
    exact lo_le_mul_of_corners hinv (by linarith [this.1, mul_comm (b : ℝ) (d : ℝ)⁻¹])
      (by linarith [this.2, mul_comm (b : ℝ) (c : ℝ)⁻¹])
  · rw [mul_comm]
    have : (a : ℝ) * (d : ℝ)⁻¹ ≤ hi ∧ (a : ℝ) * (c : ℝ)⁻¹ ≤ hi := by
      constructor <;> nlinarith [hx.1, hx.2, inv_pos.mpr hd', inv_pos.mpr hc']
    exact mul_le_hi_of_corners hinv (by linarith [this.1, mul_comm (a : ℝ) (d : ℝ)⁻¹])
      (by linarith [this.2, mul_comm (a : ℝ) (c : ℝ)⁻¹])
  · rw [mul_comm]
    exact mul_le_hi_of_corners hinv (by linarith [mul_comm (b : ℝ) (d : ℝ)⁻¹])
      (by linarith [mul_comm (b : ℝ) (c : ℝ)⁻¹])

/-- Natural power of a nonnegative interval. -/
theorem encl_pow {x : ℝ} {a b : ℚ} (n : ℕ) (lo hi : ℚ) (hx : Encl x a b)
    (h : 0 ≤ a ∧ lo ≤ a ^ n ∧ b ^ n ≤ hi) : Encl (x ^ n) lo hi := by
  obtain ⟨ha, h1, h2⟩ := h
  have ha' : (0 : ℝ) ≤ a := by exact_mod_cast ha
  have h1' : (lo : ℝ) ≤ (a : ℝ) ^ n := by exact_mod_cast h1
  have h2' : (b : ℝ) ^ n ≤ hi := by exact_mod_cast h2
  exact ⟨h1'.trans (pow_le_pow_left₀ ha' hx.1 n),
    (pow_le_pow_left₀ (ha'.trans hx.1) hx.2 n).trans h2'⟩

/-! ### Rational powers -/

private lemma rpow_div_pow (z : ℝ) (hz : 0 ≤ z) (n d : ℕ) (hd : 0 < d) :
    (z ^ ((n : ℝ) / d)) ^ d = z ^ n := by
  rw [← Real.rpow_mul_natCast hz, div_mul_cancel₀ _ (by exact_mod_cast hd.ne'),
    Real.rpow_natCast]

private lemma le_rpow_of_pow_le {z lo : ℝ} (hz : 0 ≤ z) {n d : ℕ} (hd : 0 < d)
    (h : lo ≤ 0 ∨ lo ^ d ≤ z ^ n) : lo ≤ z ^ ((n : ℝ) / d) := by
  rcases h with h | h
  · exact h.trans (Real.rpow_nonneg hz _)
  · rcases le_total lo 0 with h0 | h0
    · exact h0.trans (Real.rpow_nonneg hz _)
    · rw [← rpow_div_pow z hz n d hd] at h
      exact (pow_le_pow_iff_left₀ h0 (Real.rpow_nonneg hz _) hd.ne').mp h

private lemma rpow_le_of_pow_le {z hi : ℝ} (hz : 0 ≤ z) {n d : ℕ} (hd : 0 < d)
    (hhi : 0 ≤ hi) (h : z ^ n ≤ hi ^ d) : z ^ ((n : ℝ) / d) ≤ hi := by
  rw [← rpow_div_pow z hz n d hd] at h
  exact (pow_le_pow_iff_left₀ (Real.rpow_nonneg hz _) hhi hd.ne').mp h

/-- `x ^ r` for a rational exponent `r = n / d ≥ 0` and a nonnegative base interval. -/
theorem encl_rpow {x : ℝ} {a b : ℚ} (r : ℝ) (n d : ℕ) (hr : (n : ℝ) / d = r) (lo hi : ℚ)
    (hx : Encl x a b)
    (h : 0 < d ∧ 0 ≤ a ∧ (lo ≤ 0 ∨ lo ^ d ≤ a ^ n) ∧ 0 ≤ hi ∧ b ^ n ≤ hi ^ d) :
    Encl (x ^ r) lo hi := by
  subst hr
  obtain ⟨hd, ha, h1, hhi, h2⟩ := h
  have ha' : (0 : ℝ) ≤ a := by exact_mod_cast ha
  have hb' : (0 : ℝ) ≤ b := ha'.trans (hx.1.trans hx.2)
  have h1' : (lo : ℝ) ≤ 0 ∨ (lo : ℝ) ^ d ≤ (a : ℝ) ^ n := by
    rcases h1 with h | h
    · exact Or.inl (by exact_mod_cast h)
    · exact Or.inr (by exact_mod_cast h)
  have h2' : (b : ℝ) ^ n ≤ (hi : ℝ) ^ d := by exact_mod_cast h2
  have hhi' : (0 : ℝ) ≤ hi := by exact_mod_cast hhi
  have hr0 : (0 : ℝ) ≤ (n : ℝ) / d := by positivity
  exact ⟨(le_rpow_of_pow_le ha' hd h1').trans (Real.rpow_le_rpow ha' hx.1 hr0),
    (Real.rpow_le_rpow (ha'.trans hx.1) hx.2 hr0).trans (rpow_le_of_pow_le hb' hd hhi' h2')⟩

/-- Square root of an interval. -/
theorem encl_sqrt {x : ℝ} {a b : ℚ} (lo hi : ℚ) (hx : Encl x a b)
    (h : (lo ≤ 0 ∨ (0 ≤ a ∧ lo ^ 2 ≤ a)) ∧ 0 ≤ hi ∧ b ≤ hi ^ 2) :
    Encl (√x) lo hi := by
  obtain ⟨h1, hhi, h2⟩ := h
  have hhi' : (0 : ℝ) ≤ hi := by exact_mod_cast hhi
  have h2' : (b : ℝ) ≤ (hi : ℝ) ^ 2 := by exact_mod_cast h2
  refine ⟨?_, ?_⟩
  · rcases h1 with h | ⟨_, h⟩
    · exact (show (lo : ℝ) ≤ 0 by exact_mod_cast h).trans (Real.sqrt_nonneg _)
    · have h' : (lo : ℝ) ^ 2 ≤ a := by exact_mod_cast h
      rcases le_total (lo : ℝ) 0 with h0 | h0
      · exact h0.trans (Real.sqrt_nonneg _)
      · exact Real.le_sqrt_of_sq_le (h'.trans hx.1)
  · exact Real.sqrt_le_iff.mpr ⟨hhi', hx.2.trans h2'⟩

/-! ### Exponential: rational Taylor bounds -/

/-- `∑_{i<n} x^i / i!` in `ℚ`. -/
def expPoly (x : ℚ) : ℕ → ℚ
  | 0 => 0
  | n + 1 => expPoly x n + x ^ n / (Nat.factorial n : ℚ)

theorem expPoly_cast (x : ℚ) (n : ℕ) :
    ((expPoly x n : ℚ) : ℝ) = ∑ i ∈ Finset.range n, (x : ℝ) ^ i / (i.factorial : ℝ) := by
  induction n with
  | zero => simp [expPoly]
  | succ n ih => rw [Finset.sum_range_succ, ← ih, expPoly]; push_cast; ring

/-- Upper Taylor bound on `[0, 1]` (`Real.exp_bound'`). -/
def expUnitHi (y : ℚ) (n : ℕ) : ℚ :=
  expPoly y n + y ^ n * ((n : ℚ) + 1) / ((Nat.factorial n : ℚ) * n)

/-- A certified upper bound for `exp a` (`n` Taylor terms, `k`-fold argument reduction). -/
def expHi (a : ℚ) (n k : ℕ) : ℚ :=
  if 0 ≤ a then expUnitHi (a / k) n ^ k else 1 / expPoly (-a) n

/-- A certified lower bound for `exp a`. -/
def expLo (a : ℚ) (n k : ℕ) : ℚ :=
  if 0 ≤ a then expPoly a n else 1 / expUnitHi (-a / k) n ^ k

theorem expPoly_le_exp {x : ℚ} (hx : 0 ≤ x) (n : ℕ) : (expPoly x n : ℝ) ≤ Real.exp x := by
  rw [expPoly_cast]; exact Real.sum_le_exp_of_nonneg (by exact_mod_cast hx) n

theorem exp_le_expUnitHi {y : ℚ} (h0 : 0 ≤ y) (h1 : y ≤ 1) {n : ℕ} (hn : 0 < n) :
    Real.exp y ≤ (expUnitHi y n : ℝ) := by
  have := Real.exp_bound' (x := (y : ℝ)) (by exact_mod_cast h0) (by exact_mod_cast h1) hn
  rw [expUnitHi]; push_cast; rw [expPoly_cast]; exact this

private lemma exp_eq_pow (a : ℝ) {k : ℕ} (hk : 0 < k) : Real.exp a = Real.exp (a / k) ^ k := by
  rw [← Real.exp_nat_mul, mul_div_cancel₀ _ (by exact_mod_cast hk.ne')]

/-- Side condition under which `expHi a n k` is a valid upper bound. -/
def ExpOK (a : ℚ) (n k : ℕ) : Prop := 0 < n ∧ 0 < k ∧ |a| ≤ k

instance (a : ℚ) (n k : ℕ) : Decidable (ExpOK a n k) := by unfold ExpOK; infer_instance

theorem exp_le_expHi {a : ℚ} {n k : ℕ} (h : ExpOK a n k) : Real.exp a ≤ (expHi a n k : ℝ) := by
  obtain ⟨hn, hk, hak⟩ := h
  unfold expHi
  split_ifs with ha
  · have hk' : (0 : ℚ) < k := by exact_mod_cast hk
    have hy0 : 0 ≤ a / k := div_nonneg ha hk'.le
    have hy1 : a / k ≤ 1 := by rw [div_le_one hk']; exact (le_abs_self a).trans hak
    rw [exp_eq_pow (a : ℝ) hk]
    push_cast
    have he := exp_le_expUnitHi hy0 hy1 hn
    push_cast at he
    exact pow_le_pow_left₀ (Real.exp_pos _).le he k
  · push Not at ha
    have hpos : (0 : ℝ) < (expPoly (-a) n : ℝ) := by
      rw [expPoly_cast]
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [Finset.sum_range_succ']
      have : 0 ≤ ∑ i ∈ Finset.range m, ((-a : ℚ) : ℝ) ^ (i + 1) / ((i + 1).factorial : ℝ) :=
        Finset.sum_nonneg fun i _ => div_nonneg (pow_nonneg (by push_cast; linarith [
          (show (a : ℝ) < 0 by exact_mod_cast ha)]) _) (by positivity)
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
      linarith
    have hle := expPoly_le_exp (x := -a) (by linarith) n
    push_cast at hle ⊢
    rw [show Real.exp (a : ℝ) = 1 / Real.exp (-(a : ℝ)) by rw [Real.exp_neg, one_div, inv_inv]]
    exact one_div_le_one_div_of_le hpos hle

theorem expLo_le_exp {a : ℚ} {n k : ℕ} (h : ExpOK a n k) : (expLo a n k : ℝ) ≤ Real.exp a := by
  obtain ⟨hn, hk, hak⟩ := h
  unfold expLo
  split_ifs with ha
  · exact expPoly_le_exp ha n
  · push Not at ha
    have hk' : (0 : ℚ) < k := by exact_mod_cast hk
    have hy0 : 0 ≤ -a / k := div_nonneg (by linarith) hk'.le
    have hy1 : -a / k ≤ 1 := by
      rw [div_le_one hk']; exact (neg_le_abs a).trans hak
    have he := exp_le_expUnitHi hy0 hy1 hn
    have hE : Real.exp (-(a : ℝ)) ≤ (expUnitHi (-a / k) n : ℝ) ^ k := by
      rw [exp_eq_pow (-(a : ℝ)) hk]
      push_cast at he ⊢
      exact pow_le_pow_left₀ (Real.exp_pos _).le he k
    push_cast
    rw [show Real.exp (a : ℝ) = 1 / Real.exp (-(a : ℝ)) by rw [Real.exp_neg, one_div, inv_inv]]
    exact one_div_le_one_div_of_le (Real.exp_pos _) hE

/-- Exponential of an interval (`exp` is increasing). -/
theorem encl_exp {x : ℝ} {a b : ℚ} (n k : ℕ) (lo hi : ℚ) (hx : Encl x a b)
    (h : (ExpOK a n k ∧ lo ≤ expLo a n k) ∧ (ExpOK b n k ∧ expHi b n k ≤ hi)) :
    Encl (Real.exp x) lo hi := by
  obtain ⟨⟨ha, h1⟩, ⟨hb, h2⟩⟩ := h
  have h1' : (lo : ℝ) ≤ expLo a n k := by exact_mod_cast h1
  have h2' : (expHi b n k : ℝ) ≤ hi := by exact_mod_cast h2
  exact ⟨h1'.trans ((expLo_le_exp ha).trans (Real.exp_le_exp.mpr hx.1)),
    ((Real.exp_le_exp.mpr hx.2).trans (exp_le_expHi hb)).trans h2'⟩

/-- Logarithm of a positive interval: `lo ≤ log a ⇐ exp lo ≤ a`, `log b ≤ hi ⇐ b ≤ exp hi`. -/
theorem encl_log {x : ℝ} {a b : ℚ} (n k : ℕ) (lo hi : ℚ) (hx : Encl x a b)
    (h : 0 < a ∧ (ExpOK lo n k ∧ expHi lo n k ≤ a) ∧ (ExpOK hi n k ∧ b ≤ expLo hi n k)) :
    Encl (Real.log x) lo hi := by
  obtain ⟨ha, ⟨hl, h1⟩, ⟨hh, h2⟩⟩ := h
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hx0 : 0 < x := ha'.trans_le hx.1
  have h1' : (expHi lo n k : ℝ) ≤ a := by exact_mod_cast h1
  have h2' : (b : ℝ) ≤ expLo hi n k := by exact_mod_cast h2
  refine ⟨?_, ?_⟩
  · rw [Real.le_log_iff_exp_le hx0]
    exact (exp_le_expHi hl).trans (h1'.trans hx.1)
  · rw [Real.log_le_iff_le_exp hx0]
    exact hx.2.trans (h2'.trans (expLo_le_exp hh))

/-! ### Conclusions -/

theorem lt_of_encl {x : ℝ} {lo hi : ℚ} {c : ℚ} (hx : Encl x lo hi) (h : hi < c) :
    x < (c : ℝ) := hx.2.trans_lt (by exact_mod_cast h)

theorem le_of_encl {x : ℝ} {lo hi : ℚ} {c : ℚ} (hx : Encl x lo hi) (h : hi ≤ c) :
    x ≤ (c : ℝ) := hx.2.trans (by exact_mod_cast h)

theorem gt_of_encl {x : ℝ} {lo hi : ℚ} {c : ℚ} (hx : Encl x lo hi) (h : c < lo) :
    (c : ℝ) < x := (show (c : ℝ) < lo by exact_mod_cast h).trans_le hx.1

theorem ge_of_encl {x : ℝ} {lo hi : ℚ} {c : ℚ} (hx : Encl x lo hi) (h : c ≤ lo) :
    (c : ℝ) ≤ x := (show (c : ℝ) ≤ lo by exact_mod_cast h).trans hx.1

/-! ### Box covers (guillotine subdivision) -/

/-- `P` holds on the interval `[a, b]`. -/
def Cover1 (P : ℝ → Prop) (a b : ℚ) : Prop :=
  ∀ x : ℝ, (a : ℝ) ≤ x → x ≤ (b : ℝ) → P x

/-- `P` holds on the box `[a, b] × [c, d]`. -/
def Cover2 (P : ℝ → ℝ → Prop) (a b c d : ℚ) : Prop :=
  ∀ x y : ℝ, (a : ℝ) ≤ x → x ≤ (b : ℝ) → (c : ℝ) ≤ y → y ≤ (d : ℝ) → P x y

/-- `P` holds on the box `[a, b] × [c, d] × [e, f]`. -/
def Cover3 (P : ℝ → ℝ → ℝ → Prop) (a b c d e f : ℚ) : Prop :=
  ∀ x y z : ℝ, (a : ℝ) ≤ x → x ≤ (b : ℝ) → (c : ℝ) ≤ y → y ≤ (d : ℝ) → (e : ℝ) ≤ z →
    z ≤ (f : ℝ) → P x y z

private lemma split_real {x : ℝ} (m : ℚ) : x ≤ (m : ℝ) ∨ (m : ℝ) ≤ x := le_total _ _

theorem Cover1.split {P : ℝ → Prop} {a b : ℚ} (m : ℚ) (h₁ : Cover1 P a m) (h₂ : Cover1 P m b) :
    Cover1 P a b := fun x ha hb => (split_real (x := x) m).elim
  (fun h => h₁ x ha h) (fun h => h₂ x h hb)

theorem Cover2.split1 {P : ℝ → ℝ → Prop} {a b c d : ℚ} (m : ℚ) (h₁ : Cover2 P a m c d)
    (h₂ : Cover2 P m b c d) : Cover2 P a b c d := fun x y ha hb hc hd =>
  (split_real (x := x) m).elim (fun h => h₁ x y ha h hc hd) (fun h => h₂ x y h hb hc hd)

theorem Cover2.split2 {P : ℝ → ℝ → Prop} {a b c d : ℚ} (m : ℚ) (h₁ : Cover2 P a b c m)
    (h₂ : Cover2 P a b m d) : Cover2 P a b c d := fun x y ha hb hc hd =>
  (split_real (x := y) m).elim (fun h => h₁ x y ha hb hc h) (fun h => h₂ x y ha hb h hd)

theorem Cover3.split1 {P : ℝ → ℝ → ℝ → Prop} {a b c d e f : ℚ} (m : ℚ)
    (h₁ : Cover3 P a m c d e f) (h₂ : Cover3 P m b c d e f) : Cover3 P a b c d e f :=
  fun x y z ha hb hc hd he hf => (split_real (x := x) m).elim
    (fun h => h₁ x y z ha h hc hd he hf) (fun h => h₂ x y z h hb hc hd he hf)

theorem Cover3.split2 {P : ℝ → ℝ → ℝ → Prop} {a b c d e f : ℚ} (m : ℚ)
    (h₁ : Cover3 P a b c m e f) (h₂ : Cover3 P a b m d e f) : Cover3 P a b c d e f :=
  fun x y z ha hb hc hd he hf => (split_real (x := y) m).elim
    (fun h => h₁ x y z ha hb hc h he hf) (fun h => h₂ x y z ha hb h hd he hf)

theorem Cover3.split3 {P : ℝ → ℝ → ℝ → Prop} {a b c d e f : ℚ} (m : ℚ)
    (h₁ : Cover3 P a b c d e m) (h₂ : Cover3 P a b c d m f) : Cover3 P a b c d e f :=
  fun x y z ha hb hc hd he hf => (split_real (x := z) m).elim
    (fun h => h₁ x y z ha hb hc hd he h) (fun h => h₂ x y z ha hb hc hd h hf)

/-! ### Self-tests (small kernel-checked instances) -/

example : Real.exp (1 : ℚ) ≤ ((2718281829 / 1000000000 : ℚ) : ℝ) := by
  have := exp_le_expHi (a := 1) (n := 20) (k := 1) (by decide +kernel)
  exact this.trans (by exact_mod_cast (by decide +kernel : expHi 1 20 1 ≤ 2718281829 / 1000000000))

example : Encl (Real.log 2) (693147180 / 1000000000) (693147181 / 1000000000) :=
  encl_log 25 1 _ _ (encl_const (2 : ℚ) (by norm_num)) (by decide +kernel)

end InfoTheory.PaperProofs.IntervalCert

run_cmd do
  let env ← Lean.getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for n in [``InfoTheory.PaperProofs.IntervalCert.encl_log,
      ``InfoTheory.PaperProofs.IntervalCert.encl_exp,
      ``InfoTheory.PaperProofs.IntervalCert.encl_rpow,
      ``InfoTheory.PaperProofs.IntervalCert.encl_sqrt,
      ``InfoTheory.PaperProofs.IntervalCert.encl_div,
      ``InfoTheory.PaperProofs.IntervalCert.encl_mul,
      ``InfoTheory.PaperProofs.IntervalCert.Cover3.split3] do
    let axs ← Lean.collectAxioms n
    for a in axs do
      unless allowed.contains a do
        throwError m!"{n} depends on non-standard axiom {a}"
  let _ := env
