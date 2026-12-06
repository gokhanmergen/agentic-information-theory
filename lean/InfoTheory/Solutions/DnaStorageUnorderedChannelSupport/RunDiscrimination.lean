import InfoTheory.Solutions.DnaStorageUnorderedChannelSupport.AlternatingRuns
import InfoTheory.Solutions.TraceReconstructionWorstCaseSupport.Upstream

/-!
# Discriminating the two alternating-run symbols

The statistic is the difference of the independent surviving run lengths.
The gap between its means is controlled directly through the binomial
variance, including the tie event.
-/

open scoped BigOperators

namespace InfoTheory.Solutions.DnaStorageUnorderedChannel

open OAI.TraceReconstruction (binomialMass binomialMass_nonneg sum_binomialMass
  binomialMass_mean binomialMass_variance)

/-- A surviving run length under independent retention with probability `p`. -/
noncomputable def survivingRun (n : ℕ) (p : ℝ) (hp : p ∈ Set.Icc 0 1) : ProbDist (Fin (n + 1)) where
  pmf i := binomialMass n p i.val
  nonneg i := binomialMass_nonneg n i.val hp
  sum_one := by
    rw [Fin.sum_univ_eq_sum_range]
    exact sum_binomialMass n p

theorem survivingRun_zero (n : ℕ) (p : ℝ) (hp : p ∈ Set.Icc 0 1) :
    (survivingRun n p hp).pmf 0 = (1 - p) ^ n := by
  simp [survivingRun, binomialMass]

private theorem survivingRun_centered (n : ℕ) (p : ℝ) (hp : p ∈ Set.Icc 0 1) :
    (∑ i, (survivingRun n p hp).pmf i * ((i.val : ℝ) - n * p)) = 0 := by
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, (survivingRun n p hp).sum_one, one_mul]
  have h : (∑ i, (survivingRun n p hp).pmf i * (i.val : ℝ)) = n * p := by
    change (∑ i : Fin (n + 1), binomialMass n p i.val * (i.val : ℝ)) = n * p
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => binomialMass n p i * (i : ℝ))]
    exact binomialMass_mean n p
  rw [h, sub_self]

private theorem survivingRun_variance (n : ℕ) (p : ℝ) (hp : p ∈ Set.Icc 0 1) :
    (∑ i, (survivingRun n p hp).pmf i * ((i.val : ℝ) - n * p) ^ 2) = n * p * (1 - p) := by
  change (∑ i : Fin (n + 1), binomialMass n p i.val * ((i.val : ℝ) - n * p) ^ 2) =
    n * p * (1 - p)
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => binomialMass n p i * ((i : ℝ) - n * p) ^ 2)]
  exact binomialMass_variance n p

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
  for decl in [``survivingRun, ``survivingRun_zero, ``alternatingRun_discrimination_le] do
    let extra := (← Lean.collectAxioms decl).filter
      fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.DnaStorageUnorderedChannel
