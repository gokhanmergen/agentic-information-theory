import InfoTheory.PaperProofs.RenewalCtwRedundancySupport.Tree
import Mathlib.Analysis.Real.Pi.Wallis
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp

/-! Finite KT bounds for a pure leaf and for an arbitrary Bernoulli leaf. -/

namespace InfoTheory.PaperProofs.RenewalCtwRedundancy

open scoped BigOperators Nat

/-- The KT probability of a constant string of the specified length. -/
noncomputable def pureKT : ℕ → ℝ
  | 0 => 1
  | n + 1 => ((n + 1 / 2 : ℝ) / (n + 1)) * pureKT n

private theorem ktRatio_pos (n : ℕ) : 0 < ((n + 1 / 2 : ℝ) / (n + 1)) := by positivity

private theorem ktRatio_le_one (n : ℕ) : ((n + 1 / 2 : ℝ) / (n + 1)) ≤ 1 := by
  rw [div_le_one (by positivity)]
  linarith

private theorem ktRatio_mono {a b : ℕ} (h : a ≤ b) :
    ((a + 1 / 2 : ℝ) / (a + 1)) ≤ ((b + 1 / 2 : ℝ) / (b + 1)) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : (a : ℝ) ≤ b := by exact_mod_cast h
  nlinarith

theorem pureKT_pos (n : ℕ) : 0 < pureKT n := by
  induction n with
  | zero => simp [pureKT]
  | succ n ih => exact mul_pos (ktRatio_pos _) ih

theorem pureKT_antitone : Antitone pureKT := by
  apply antitone_nat_of_succ_le
  intro n
  exact mul_le_of_le_one_left (pureKT_pos _).le (ktRatio_le_one _)

theorem pureKT_mul_le (a b : ℕ) : pureKT a * pureKT b ≤ pureKT (a + b) := by
  induction b with
  | zero => simp [pureKT]
  | succ b ih =>
    simp only [pureKT]
    calc
      _ = ((b + 1 / 2 : ℝ) / (b + 1)) * (pureKT a * pureKT b) := by ring
      _ ≤ _ := mul_le_mul (ktRatio_mono (Nat.le_add_left b a)) ih (mul_pos (pureKT_pos _) (pureKT_pos _)).le
        (ktRatio_pos _).le

theorem pureKT_sq_le (n : ℕ) : pureKT n ^ 2 ≤ 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => norm_num [pureKT]
  | succ n ih =>
    rw [pureKT, mul_pow, Nat.cast_succ]
    refine (mul_le_mul_of_nonneg_left ih (sq_nonneg _)).trans ?_
    have h : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have h1 : 0 < (n : ℝ) + 1 := by positivity
    have h2 : 0 < (n : ℝ) + 1 + 1 := by positivity
    field_simp
    nlinarith only [h]

private noncomputable def ktCounts (zeros ones : ℕ) : ℝ :=
  pureKT zeros * pureKT ones * (zeros ! : ℝ) * (ones ! : ℝ) / ((zeros + ones)! : ℝ)

private theorem ktCounts_step_zero (a b : ℕ) :
    ktCounts (a + 1) b = ktStep a b false * ktCounts a b := by
  unfold ktCounts
  rw [show a + 1 + b = a + b + 1 by omega, pureKT, Nat.factorial_succ,
    Nat.factorial_succ (a + b)]
  simp only [ktStep, outcome, Bool.false_eq_true, ↓reduceIte, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one]
  have ha : 0 < (a : ℝ) + 1 := by positivity
  have hab : 0 < (a : ℝ) + b + 1 := by positivity
  have hf : 0 < ((a + b)! : ℝ) := by positivity
  field_simp

private theorem ktCounts_symm (a b : ℕ) : ktCounts a b = ktCounts b a := by
  unfold ktCounts
  rw [Nat.add_comm a b]
  ring

private theorem ktCounts_step_one (a b : ℕ) :
    ktCounts a (b + 1) = ktStep a b true * ktCounts a b := by
  rw [ktCounts_symm a, ktCounts_step_zero b a, ktCounts_symm b a]
  congr 1
  simp [ktStep, outcome, add_comm (a : ℝ) b]

private theorem ktFrom_counts (a b : ℕ) (bits : List Bool) :
    ktFrom a b bits * ktCounts a b =
      ktCounts (a + bits.count false) (b + bits.count true) := by
  induction bits generalizing a b with
  | nil => simp [ktFrom]
  | cons bit rest ih =>
    cases bit
    · simp [ktFrom]
      rw [mul_comm (ktStep _ _ _) _, mul_assoc, ← ktCounts_step_zero, ih]
      congr 1
      omega
    · simp [ktFrom]
      rw [mul_comm (ktStep _ _ _) _, mul_assoc, ← ktCounts_step_one, ih]
      congr 1
      omega

theorem kt_eq_count_formula (bits : List Bool) :
    kt bits = pureKT (bits.count false) * pureKT (bits.count true) /
      ((bits.count false + bits.count true).choose (bits.count false) : ℝ) := by
  have h := ktFrom_counts 0 0 bits
  simp only [show ktCounts 0 0 = 1 by norm_num [ktCounts, pureKT], mul_one, zero_add] at h
  rw [kt, h, ktCounts]
  set a := bits.count false
  set b := bits.count true
  have hchoose : (0 : ℝ) < ((a + b).choose a : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_add_right a b)
  have hf : ((a + b)! : ℝ) = ((a + b).choose a : ℝ) * a ! * b ! := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)
    rw [Nat.add_sub_cancel_left] at h
    exact_mod_cast h.symm
  rw [hf]
  have ha : 0 < (a ! : ℝ) := by positivity
  have hb : 0 < (b ! : ℝ) := by positivity
  field_simp

private theorem pureKT_factorial (n : ℕ) :
    pureKT n = ((2 * n)! : ℝ) / (2 ^ (2 * n) * (n ! : ℝ) ^ 2) := by
  induction n with
  | zero => norm_num [pureKT]
  | succ n ih =>
    rw [pureKT, ih, show 2 * (n + 1) = 2 * n + 1 + 1 by omega,
      Nat.factorial_succ (2 * n + 1), Nat.factorial_succ (2 * n),
      Nat.factorial_succ n, pow_succ _ (2 * n + 1), pow_succ _ (2 * n)]
    push_cast
    have hn : (0 : ℝ) < n + 1 := by positivity
    have hf : 0 < (n ! : ℝ) := by positivity
    field_simp
    ring

private theorem wallis_mul_pureKT_sq (n : ℕ) :
    Real.Wallis.W n * (pureKT n ^ 2 * (2 * (n : ℝ) + 1)) = 1 := by
  rw [Real.Wallis.W_eq_factorial_ratio, pureKT_factorial,
    show 4 * n = 2 * n + 2 * n by omega, pow_add]
  have hf : 0 < ((2 * n)! : ℝ) := by positivity
  have hg : 0 < (n ! : ℝ) := by positivity
  have hn : 0 < 2 * (n : ℝ) + 1 := by positivity
  field_simp

private theorem pureKT_mul_ge (a b : ℕ) :
    2 / (Real.pi * ((a : ℝ) + b + 1)) ≤ pureKT a * pureKT b := by
  have hw (n : ℕ) : 1 ≤ (Real.pi / 2) * (pureKT n ^ 2 * (2 * (n : ℝ) + 1)) := by
    calc
      1 = Real.Wallis.W n * (pureKT n ^ 2 * (2 * (n : ℝ) + 1)) :=
        (wallis_mul_pureKT_sq n).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.Wallis.W_le n)
        (mul_nonneg (sq_nonneg _) (by positivity))
  have hm := mul_le_mul (hw a) (hw b) zero_le_one (zero_le_one.trans (hw a))
  have hab : (2 * (a : ℝ) + 1) * (2 * (b : ℝ) + 1) ≤ ((a : ℝ) + b + 1)^2 := by
    nlinarith only [sq_nonneg ((a : ℝ) - b)]
  have hsq : 1 ≤ ((Real.pi / 2) * (pureKT a * pureKT b) * ((a : ℝ) + b + 1)) ^ 2 := by
    calc
      1 = 1 * 1 := by norm_num
      _ ≤ _ := hm
      _ = ((Real.pi / 2) * (pureKT a * pureKT b))^2 *
          ((2 * (a : ℝ) + 1) * (2 * (b : ℝ) + 1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hab (by positivity)
      _ = _ := by ring
  have ha := pureKT_pos a
  have hb := pureKT_pos b
  have hpos : 0 ≤ (Real.pi / 2) * (pureKT a * pureKT b) * ((a : ℝ) + b + 1) :=
    by positivity
  have h1 : 1 ≤ (Real.pi / 2) * (pureKT a * pureKT b) * ((a : ℝ) + b + 1) := by
    exact (sq_le_sq₀ (by norm_num) hpos).mp (by simpa using hsq)
  apply (div_le_iff₀ (by positivity)).2
  linarith only [show (pureKT a * pureKT b) * (Real.pi * ((a : ℝ) + b + 1)) =
      2 * ((Real.pi / 2) * (pureKT a * pureKT b) * ((a : ℝ) + b + 1)) by ring, h1]

/-- Exact (2/(pi(b+1))) domination of the likelihood at any fixed Bernoulli parameter. -/
theorem kt_ge_bernoulli (bits : List Bool) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) :
    (2 / (Real.pi * ((bits.length : ℝ) + 1))) *
      ((1 - q) ^ bits.count false * q ^ bits.count true) ≤ kt bits := by
  rw [kt_eq_count_formula]
  set a := bits.count false
  set b := bits.count true
  have hlen : bits.length = a + b := by
    induction bits with
    | nil => rfl
    | cons bit rest ih =>
      cases bit <;> simp_all [a, b] <;> omega
  rw [hlen, Nat.cast_add]
  have hc : 0 < ((a + b).choose a : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_add_right a b)
  have hterm :
      (1 - q) ^ a * q ^ b * ((a + b).choose a : ℝ) ≤ 1 := by
    have hmem : a ∈ Finset.range (a + b + 1) := Finset.mem_range.mpr (by omega)
    have hh := Finset.single_le_sum
      (f := fun i => (1 - q) ^ i * q ^ (a + b - i) * ((a + b).choose i : ℝ))
      (fun i _ => mul_nonneg (mul_nonneg (pow_nonneg (sub_nonneg.mpr hq') _)
        (pow_nonneg hq _)) (Nat.cast_nonneg _)) hmem
    simpa [← add_pow, show a + b - a = b by omega] using hh
  apply (le_div_iff₀ hc).2
  rw [mul_assoc]
  exact (mul_le_of_le_one_right (by positivity) hterm).trans (pureKT_mul_ge a b)

theorem ktStep_le_one (a b : ℕ) (bit : Bool) : ktStep a b bit ≤ 1 := by
  cases bit <;> simp [ktStep, outcome, div_le_one (show (0 : ℝ) < a + b + 1 by positivity)] <;>
    linarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) b]

theorem ktFrom_le_one (a b : ℕ) (bits : List Bool) : ktFrom a b bits ≤ 1 := by
  induction bits generalizing a b with
  | nil => rfl
  | cons bit rest ih =>
    exact (mul_le_of_le_one_right (ktStep_pos a b bit).le (ih _ _)).trans
      (ktStep_le_one a b bit)

theorem ktFrom_append (a b : ℕ) (u v : List Bool) :
    ktFrom a b (u ++ v) = ktFrom a b u *
      ktFrom (a + u.count false) (b + u.count true) v := by
  induction u generalizing a b with
  | nil => simp [ktFrom]
  | cons bit rest ih =>
    cases bit <;> simp [ktFrom, ih, mul_assoc, Nat.add_left_comm, Nat.add_comm]

theorem ktFrom_eq_of_counts (a b : ℕ) {u v : List Bool}
    (hz : u.count false = v.count false) (ho : u.count true = v.count true) :
    ktFrom a b u = ktFrom a b v := by
  have ha := pureKT_pos a
  have hb := pureKT_pos b
  have hp : 0 < ktCounts a b := by unfold ktCounts; positivity
  apply mul_right_cancel₀ hp.ne'
  rw [ktFrom_counts, ktFrom_counts, hz, ho]

theorem kt_eq_of_counts {u v : List Bool}
    (hz : u.count false = v.count false) (ho : u.count true = v.count true) :
    kt u = kt v := by simp only [kt_eq_count_formula, hz, ho]

theorem kt_le_of_count_le {xs ys : List Bool} (hx : xs.count false ≤ ys.count false)
    (hy : xs.count true ≤ ys.count true) : kt ys ≤ kt xs := by
  let extra := List.replicate (ys.count false - xs.count false) false ++
    List.replicate (ys.count true - xs.count true) true
  have hcount (bit : Bool) : (xs ++ extra).count bit = ys.count bit := by
    cases bit <;> simp [extra, List.count_append, List.count_replicate] <;> omega
  rw [← kt_eq_of_counts (hcount false) (hcount true)]
  change ktFrom 0 0 (xs ++ extra) ≤ ktFrom 0 0 xs
  rw [ktFrom_append]
  exact mul_le_of_le_one_right (ktFrom_pos _ _ _).le (ktFrom_le_one _ _ _)

theorem kt_sublist_mono {xs ys : List Bool} (h : xs.Sublist ys) : kt ys ≤ kt xs :=
  kt_le_of_count_le (h.count_le _) (h.count_le _)

theorem kt_eq_pureKT {bits : List Bool} (h : ∀ b ∈ bits, b = false) :
    kt bits = pureKT bits.length := by
  have hc : bits.count true = 0 := by
    apply List.count_eq_zero.2
    intro ht
    exact Bool.noConfusion (h _ ht)
  have hz : bits.count false = bits.length :=
    List.count_eq_length.2 (fun b hb => (h b hb).symm)
  rw [kt_eq_count_formula, hc, hz]
  simp [pureKT]

end InfoTheory.PaperProofs.RenewalCtwRedundancy
