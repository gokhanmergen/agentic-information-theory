import InfoTheory.Solutions.PolarCodeScalingExponentSupport.PrefixHash

/-! Entropy deficit from a uniform reference, as used for the left prefix. -/

open scoped BigOperators

namespace InfoTheory.Solutions.PolarCodeScalingExponent

private theorem uniformDeficit_term_le {n p : ℝ} (hn : 1 ≤ n) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    p * (Real.log n + Real.log p) ≤ (1 + Real.log n) * |p - 1 / n| := by
  have hn₀ : 0 < n := by linarith
  have hlog₀ : 0 ≤ Real.log n := Real.log_nonneg hn
  rcases hp₀.eq_or_lt with rfl | hp
  · simp only [zero_mul]
    positivity
  rw [← Real.log_mul hn₀.ne' hp.ne']
  by_cases h : 1 / n ≤ p
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    have hupper : Real.log (n * p) ≤ Real.log n := Real.log_le_log (by positivity) (by nlinarith)
    have hleft : (1 / n) * Real.log (n * p) ≤ p - 1 / n := by
      have hlog := Real.log_le_sub_one_of_pos (mul_pos hn₀ hp)
      have hb := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ (1 : ℝ) / n)
      refine hb.trans_eq ?_
      field_simp
    have hright : (p - 1 / n) * Real.log (n * p) ≤ (p - 1 / n) * Real.log n :=
      mul_le_mul_of_nonneg_left hupper (sub_nonneg.mpr h)
    linarith only [hleft, hright]
  · have hsmall : n * p ≤ 1 := by
      have h' := (le_div_iff₀ hn₀).mp (le_of_not_ge h)
      linarith [mul_comm n p]
    exact (mul_nonpos_of_nonneg_of_nonpos hp.le (Real.log_nonpos (by positivity) hsmall)).trans
      (mul_nonneg (by linarith) (abs_nonneg _))

/-- For a finite distribution, an explicit entropy deficit bound linear in
the distance to uniform. This avoids a separate entropy continuity step. -/
theorem entropy_deficit_le_uniform_l1 {Y : Type*} [Fintype Y] [Nonempty Y] (R : ProbDist Y) :
    log2 (Fintype.card Y : ℝ) - shannonEntropy R ≤
      ((1 + Real.log (Fintype.card Y : ℝ)) / Real.log 2) *
        ∑ y, |R.pmf y - (1 : ℝ) / (Fintype.card Y : ℝ)| := by
  let n : ℝ := Fintype.card Y
  have hn : 1 ≤ n := by
    change (1 : ℝ) ≤ (Fintype.card Y : ℝ)
    exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos : 0 < Fintype.card Y))
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpmf (y : Y) : R.pmf y ≤ 1 := by
    rw [← R.sum_one]
    exact Finset.single_le_sum (fun y _ => R.nonneg y) (Finset.mem_univ y)
  have hterm (y : Y) : -negPLogP (R.pmf y) = R.pmf y * Real.log (R.pmf y) / Real.log 2 := by
    rcases (R.nonneg y).eq_or_lt with h | h
    · simp [← h, negPLogP]
    · rw [negPLogP, ite_eq_right h.not_ge]
      unfold log2
      ring
  have hexpand : (∑ y, R.pmf y * (Real.log n + Real.log (R.pmf y))) / Real.log 2 =
      log2 n - shannonEntropy R := by
    unfold log2 shannonEntropy
    simp_rw [mul_add, Finset.sum_add_distrib]
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    simp_rw [hterm]
    rw [← Finset.sum_div, add_div, ← Finset.sum_mul (f := R.pmf), R.sum_one, one_mul]
  rw [← hexpand]
  refine (div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun y _ => uniformDeficit_term_le hn (R.nonneg y) (hpmf y)) hlog.le).trans_eq ?_
  rw [← Finset.mul_sum]
  ring

/-- Restore the discarded input mass after applying a prefix hash. Its
contribution to the full entropy deficit is deterministic for that source
and does not enter the random-kernel test. -/
theorem entropy_deficit_le_truncated_hash {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y]
    (P : ProbDist X) (f : X → Y) (q : X → ℝ) (hq : ∀ x, q x ≤ P.pmf x) :
    let d := ∑ x, q x
    let n := (Fintype.card Y : ℝ)
    log2 n - shannonEntropy (P.map f) ≤ (1 + Real.log n) / Real.log 2 *
      ((∑ y, |hashMass f q y - d / n|) + 2 * (1 - d)) := by
  classical
  let d := ∑ x, q x
  let n : ℝ := Fintype.card Y
  let R := P.map f
  have hn : 0 < n := by
    change (0 : ℝ) < (Fintype.card Y : ℝ)
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card Y)
  have hn₁ : 1 ≤ n := by
    change (1 : ℝ) ≤ (Fintype.card Y : ℝ)
    exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos : 0 < Fintype.card Y))
  have hd : d ≤ 1 := (Finset.sum_le_sum fun x _ => hq x).trans_eq P.sum_one
  have hqle (y : Y) : hashMass f q y ≤ R.pmf y := by
    change (∑ x, if f x = y then q x else 0) ≤ ∑ x, if f x = y then P.pmf x else 0
    exact Finset.sum_le_sum fun x _ => by by_cases h : f x = y <;> simp [h, hq x]
  have hsum : (∑ y, hashMass f q y) = d := by
    unfold hashMass
    rw [Finset.sum_comm]
    simp [d]
  have hpoint (y : Y) : |R.pmf y - 1 / n| ≤ |hashMass f q y - d / n| +
      ((R.pmf y - hashMass f q y) + (1 - d) / n) := by
    calc
      _ = |(hashMass f q y - d / n) + ((R.pmf y - hashMass f q y) - (1 - d) / n)| := by
        congr 1
        ring
      _ ≤ |hashMass f q y - d / n| + |(R.pmf y - hashMass f q y) - (1 - d) / n| :=
        abs_add_le _ _
      _ ≤ _ := by
        apply add_le_add_right
        exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (sub_nonneg.mpr (hqle y)),
          abs_of_nonneg (div_nonneg (sub_nonneg.mpr hd) hn.le)])
  have hrestore : (∑ y, |R.pmf y - 1 / n|) ≤
      (∑ y, |hashMass f q y - d / n|) + 2 * (1 - d) := by
    refine (Finset.sum_le_sum fun y _ => hpoint y).trans_eq ?_
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, hsum, R.sum_one,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change _ + (1 - d + n * ((1 - d) / n)) = _
    rw [← mul_div_assoc, mul_comm n (1 - d), mul_div_cancel_right₀ _ hn.ne']
    ring
  exact (entropy_deficit_le_uniform_l1 R).trans (mul_le_mul_of_nonneg_left hrestore
    (div_nonneg (by linarith [Real.log_nonneg hn₁]) (Real.log_pos (by norm_num)).le))

run_cmd do
  for decl in [``entropy_deficit_le_uniform_l1, ``entropy_deficit_le_truncated_hash] do
    let extra := (← Lean.collectAxioms decl).filter
      fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.PolarCodeScalingExponent
