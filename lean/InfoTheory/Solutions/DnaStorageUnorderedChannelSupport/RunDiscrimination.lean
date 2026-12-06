import InfoTheory.Solutions.DnaStorageUnorderedChannelSupport.MonochromaticDeletion

/-!
# Discriminating the two alternating-run symbols

The statistic is the difference of the independent surviving run lengths.
The gap between its means is controlled directly through the binomial
variance, including the tie event.
-/

open scoped BigOperators

namespace InfoTheory.Solutions.DnaStorageUnorderedChannel

-- Binomial moment recurrence as in the trace-reconstruction development.
-- The finite row here only needs the binomial theorem and Pascal identities.
private theorem runLengthMass_mul_index (n i : ℕ) (p : ℝ) :
    runLengthMass (n + 1) p (i + 1) * ((i : ℝ) + 1) =
      ((n : ℝ) + 1) * p * runLengthMass n p i := by
  have h : ((n : ℝ) + 1) * (n.choose i : ℝ) =
      ((n + 1).choose (i + 1) : ℝ) * ((i : ℝ) + 1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n i
  unfold runLengthMass
  rw [Nat.add_sub_add_right, pow_succ]
  linear_combination -(p ^ i * p * (1 - p) ^ (n - i)) * h

private theorem runLengthMass_index_sum (n : ℕ) (p : ℝ) (F : ℕ → ℝ) :
    (∑ k ∈ Finset.range (n + 2), runLengthMass (n + 1) p k * (k : ℝ) * F k) =
      ((n : ℝ) + 1) * p *
        ∑ k ∈ Finset.range (n + 1), runLengthMass n p k * F (k + 1) := by
  rw [show n + 2 = (n + 1) + 1 by omega, Finset.sum_range_succ']
  simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero, Nat.cast_add, Nat.cast_one]
  simp_rw [runLengthMass_mul_index]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

private theorem runLengthMass_mean (n : ℕ) (p : ℝ) :
    ∑ k ∈ Finset.range (n + 1), runLengthMass n p k * (k : ℝ) = (n : ℝ) * p := by
  cases n with
  | zero => simp
  | succ n =>
    simpa only [mul_one, sum_runLengthMass, Nat.cast_add, Nat.cast_one] using
      runLengthMass_index_sum n p (fun _ => 1)

private theorem runLengthMass_second_moment (n : ℕ) (p : ℝ) :
    ∑ k ∈ Finset.range (n + 1), runLengthMass n p k * (k : ℝ) ^ 2 =
      (n : ℝ) * ((n : ℝ) - 1) * p ^ 2 + (n : ℝ) * p := by
  cases n with
  | zero => simp
  | succ n =>
    have h := runLengthMass_index_sum n p (fun k => k)
    simp only [Nat.cast_add, Nat.cast_one] at h ⊢
    simp_rw [mul_add, mul_one, Finset.sum_add_distrib, runLengthMass_mean,
      sum_runLengthMass] at h
    calc
      _ = ∑ k ∈ Finset.range (n + 2), runLengthMass (n + 1) p k * (k : ℝ) * (k : ℝ) := by
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ = _ := by rw [h]; ring

private theorem runLengthMass_variance (n : ℕ) (p : ℝ) :
    (∑ k ∈ Finset.range (n + 1), runLengthMass n p k * ((k : ℝ) - (n : ℝ) * p) ^ 2) =
      (n : ℝ) * p * (1 - p) := by
  calc
    _ = (∑ k ∈ Finset.range (n + 1), runLengthMass n p k * (k : ℝ) ^ 2) -
        2 * (n : ℝ) * p * (∑ k ∈ Finset.range (n + 1), runLengthMass n p k * (k : ℝ)) +
        ((n : ℝ) * p) ^ 2 * (∑ k ∈ Finset.range (n + 1), runLengthMass n p k) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = _ := by rw [runLengthMass_second_moment, runLengthMass_mean, sum_runLengthMass]; ring

private theorem survivingRun_centered (n : ℕ) (p : ℝ) (hp : p ∈ Set.Icc 0 1) :
    (∑ i, (survivingRun n p hp).pmf i * ((i.val : ℝ) - n * p)) = 0 := by
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, (survivingRun n p hp).sum_one, one_mul]
  have h : (∑ i, (survivingRun n p hp).pmf i * (i.val : ℝ)) = n * p := by
    change (∑ i : Fin (n + 1), runLengthMass n p i.val * (i.val : ℝ)) = n * p
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => runLengthMass n p i * (i : ℝ))]
    exact runLengthMass_mean n p
  rw [h, sub_self]

private theorem survivingRun_variance (n : ℕ) (p : ℝ) (hp : p ∈ Set.Icc 0 1) :
    (∑ i, (survivingRun n p hp).pmf i * ((i.val : ℝ) - n * p) ^ 2) = n * p * (1 - p) := by
  change (∑ i : Fin (n + 1), runLengthMass n p i.val * ((i.val : ℝ) - n * p) ^ 2) =
    n * p * (1 - p)
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => runLengthMass n p i * ((i : ℝ) - n * p) ^ 2)]
  exact runLengthMass_variance n p

private theorem survivingRun_difference_variance (n m : ℕ) (p : ℝ) (hp : p ∈ Set.Icc 0 1) :
    let P := survivingRun n p hp
    let Q := survivingRun m p hp
    (∑ i, ∑ j, P.pmf i * Q.pmf j *
      (((i.val : ℝ) - j.val) - ((n : ℝ) - m) * p) ^ 2) =
      ((n : ℝ) + m) * p * (1 - p) := by
  dsimp only
  let P := survivingRun n p hp
  let Q := survivingRun m p hp
  let a (i : Fin (n + 1)) := (i.val : ℝ) - n * p
  let b (j : Fin (m + 1)) := (j.val : ℝ) - m * p
  have hpoint (i : Fin (n + 1)) (j : Fin (m + 1)) :
      P.pmf i * Q.pmf j * (((i.val : ℝ) - j.val) - ((n : ℝ) - m) * p) ^ 2 =
        (P.pmf i * a i ^ 2) * Q.pmf j -
        (2 * (P.pmf i * a i)) * (Q.pmf j * b j) +
        P.pmf i * (Q.pmf j * b j ^ 2) := by
    dsimp [a, b]
    ring
  have ha : ∑ i, P.pmf i * a i ^ 2 = n * p * (1 - p) := survivingRun_variance n p hp
  have hb : ∑ j, Q.pmf j * b j ^ 2 = m * p * (1 - p) := survivingRun_variance m p hp
  have hbc : ∑ j, Q.pmf j * b j = 0 := survivingRun_centered m p hp
  change (∑ i, ∑ j, P.pmf i * Q.pmf j *
    (((i.val : ℝ) - j.val) - ((n : ℝ) - m) * p) ^ 2) = _
  simp only [hpoint, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Q.sum_one, hb, hbc, mul_zero, sub_zero, mul_one, ← Finset.sum_mul (f := P.pmf), P.sum_one, ha]
  ring

/-- The probability that the (4k)-run's surviving length fails to exceed
the (k)-run's surviving length, with ties included. -/
theorem alternatingRun_discrimination_le (k : ℕ) (hk : 0 < k)
    (p : ℝ) (hp : p ∈ Set.Icc 0 1) (hp₀ : 0 < p) :
    (∑ i : Fin (4 * k + 1), ∑ j : Fin (k + 1),
      if i.val ≤ j.val then (survivingRun (4 * k) p hp).pmf i * (survivingRun k p hp).pmf j else 0) ≤
      5 / (9 * (k : ℝ) * p) := by
  let P := survivingRun (4 * k) p hp
  let Q := survivingRun k p hp
  let gap := 3 * (k : ℝ) * p
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hgap : 0 < gap := by dsimp [gap]; positivity
  have hpoint (i : Fin (4 * k + 1)) (j : Fin (k + 1)) :
      (if i.val ≤ j.val then P.pmf i * Q.pmf j else 0) ≤
        (P.pmf i * Q.pmf j * (((i.val : ℝ) - j.val) - gap) ^ 2) / gap ^ 2 := by
    have hw : 0 ≤ P.pmf i * Q.pmf j := mul_nonneg (P.nonneg _) (Q.nonneg _)
    split_ifs with hij
    · have hle : (i.val : ℝ) ≤ j.val := by exact_mod_cast hij
      have hd : gap ≤ gap - ((i.val : ℝ) - j.val) := by linarith
      have hsq := pow_le_pow_left₀ hgap.le hd 2
      apply (le_div_iff₀ (sq_pos_of_pos hgap)).mpr
      simpa only [show (((i.val : ℝ) - j.val) - gap) ^ 2 =
        (gap - ((i.val : ℝ) - j.val)) ^ 2 by ring] using mul_le_mul_of_nonneg_left hsq hw
    · exact div_nonneg (mul_nonneg hw (sq_nonneg _)) (sq_nonneg _)
  have hvariance := survivingRun_difference_variance (4 * k) k p hp
  have hvariance' : (∑ i : Fin (4 * k + 1), ∑ j : Fin (k + 1), P.pmf i * Q.pmf j *
        (((i.val : ℝ) - j.val) - gap) ^ 2) = 5 * (k : ℝ) * p * (1 - p) := by
    have he : ((((4 * k : ℕ) : ℝ)) - (k : ℝ)) * p = gap := by
      dsimp [gap]
      push_cast
      ring
    rw [he] at hvariance
    convert hvariance using 1
    push_cast
    ring
  calc
    _ ≤ ∑ i : Fin (4 * k + 1), ∑ j : Fin (k + 1),
        (P.pmf i * Q.pmf j * (((i.val : ℝ) - j.val) - gap) ^ 2) / gap ^ 2 := by
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpoint i j
    _ = (5 * (k : ℝ) * p * (1 - p)) / gap ^ 2 := by
      simp_rw [← Finset.sum_div]
      rw [hvariance']
    _ = 5 * (1 - p) / (9 * (k : ℝ) * p) := by
      dsimp [gap]
      field_simp
      ring
    _ ≤ _ := div_le_div_of_nonneg_right (by nlinarith) (by positivity)

run_cmd do
  for decl in [``alternatingRun_discrimination_le] do
    let extra := (← Lean.collectAxioms decl).filter
      fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.DnaStorageUnorderedChannel
