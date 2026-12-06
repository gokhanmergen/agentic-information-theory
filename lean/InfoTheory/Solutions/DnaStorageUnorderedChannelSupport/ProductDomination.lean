import InfoTheory.Solutions.DnaStorageUnorderedChannelSupport.FiniteConcentration

/-!
# Likelihood restriction on tagged product rows

This is a finite-sum form of the restriction used before concatenating the
prefix blocks and when retaining tags on the suffix blocks.
-/

open scoped BigOperators

namespace InfoTheory.Solutions.DnaStorageUnorderedChannel

variable {ι : Type*} [Fintype ι]

private noncomputable def logLikelihood {Y : Type*} [Fintype Y] (P Q : ProbDist Y) (y : Y) : ℝ :=
  Real.log (P.pmf y / Q.pmf y)

private noncomputable def meanLogLikelihood {Y : Type*} [Fintype Y] (P Q : ProbDist Y) : ℝ :=
  ∑ y, P.pmf y * logLikelihood P Q y

/-- Product row restriction. The threshold is the sum of the means plus fixed
slack, with an explicit exponential upper bound on the discarded mass. -/
theorem product_restriction_of_logLikelihood {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Y : ι → Type*} [∀ i, Fintype (Y i)] (P Q : ∀ i, ProbDist (Y i))
    (hQ : ∀ i y, 0 < (Q i).pmf y) {B t c : ℝ} (s : ℝ)
    (ht : 0 ≤ t) (htB : t * B ≤ 1)
    (hbound : ∀ i y,
      |Real.log ((P i).pmf y / (Q i).pmf y) -
        ∑ z, (P i).pmf z * Real.log ((P i).pmf z / (Q i).pmf z)| ≤ B)
    (hc : ∑ i, ∑ z, (P i).pmf z * Real.log ((P i).pmf z / (Q i).pmf z) ≤ c) :
    ∃ G : (∀ i, Y i) → ℝ,
      (∀ y, 0 ≤ G y ∧ G y ≤ ∏ i, (P i).pmf (y i)) ∧
      (∀ y, G y ≤ Real.exp (c + s) * ∏ i, (Q i).pmf (y i)) ∧
      (∑ y, ((∏ i, (P i).pmf (y i)) - G y)) ≤
        Real.exp ((Fintype.card ι : ℝ) * (t * B) ^ 2 - t * s) := by
  classical
  let f : ∀ i, Y i → ℝ := fun i y => logLikelihood (P i) (Q i) y - meanLogLikelihood (P i) (Q i)
  let G : (∀ i, Y i) → ℝ := fun y =>
    if ∑ i, f i (y i) < s then ∏ i, (P i).pmf (y i) else 0
  have hmean (i : ι) : (∑ y, (P i).pmf y * f i y) = 0 := by
    dsimp [f]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, (P i).sum_one, one_mul]
    exact sub_self _
  refine ⟨G, ?_, ?_, ?_⟩
  · intro y
    have hp : 0 ≤ ∏ i, (P i).pmf (y i) := Finset.prod_nonneg fun i _ => (P i).nonneg _
    dsimp only [G]
    split_ifs <;> simp [hp]
  · intro y
    dsimp only [G]
    split_ifs with hy
    · by_cases hp : ∀ i, 0 < (P i).pmf (y i)
      · have hell (i : ι) :
            (P i).pmf (y i) = Real.exp (logLikelihood (P i) (Q i) (y i)) * (Q i).pmf (y i) := by
          rw [logLikelihood, Real.exp_log (div_pos (hp i) (hQ i _)),
            div_mul_cancel₀ _ (ne_of_gt (hQ i _))]
        have hsum : (∑ i, logLikelihood (P i) (Q i) (y i)) ≤ c + s := by
          simp only [f, Finset.sum_sub_distrib] at hy
          change (∑ i, meanLogLikelihood (P i) (Q i)) ≤ c at hc
          linarith
        rw [show (∏ i, (P i).pmf (y i)) =
            (∏ i, Real.exp (logLikelihood (P i) (Q i) (y i))) * ∏ i, (Q i).pmf (y i) by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun i _ => hell i, ← Real.exp_sum]
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hsum)
          (Finset.prod_nonneg fun i _ => (Q i).nonneg _)
      · push Not at hp
        obtain ⟨i, hi⟩ := hp
        have hz : (P i).pmf (y i) = 0 := le_antisymm hi ((P i).nonneg _)
        rw [Finset.prod_eq_zero (Finset.mem_univ i) hz]
        exact mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun j _ => (Q j).nonneg _)
    · exact mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun j _ => (Q j).nonneg _)
  · have hmass (y : ∀ i, Y i) :
        (∏ i, (P i).pmf (y i)) - G y =
          if s ≤ ∑ i, f i (y i) then ∏ i, (P i).pmf (y i) else 0 := by
      by_cases h : ∑ i, f i (y i) < s
      · simp [G, h, not_le_of_gt h]
      · simp [G, h, le_of_not_gt h]
    simp_rw [hmass]
    exact finite_product_chernoff P f s ht htB hbound hmean

/-- Choosing a fixed tilt for slack proportional to the normalization yields
an exponential discarded-mass bound, including products with zero coordinates. -/
theorem product_restriction_exp_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Y : ι → Type*} [∀ i, Fintype (Y i)] (P Q : ∀ i, ProbDist (Y i))
    (hQ : ∀ i y, 0 < (Q i).pmf y) {B c n ξ : ℝ}
    (hB : 0 < B) (hn : (Fintype.card ι : ℝ) ≤ n) (hξ : 0 < ξ)
    (hbound : ∀ i y,
      |Real.log ((P i).pmf y / (Q i).pmf y) -
        ∑ z, (P i).pmf z * Real.log ((P i).pmf z / (Q i).pmf z)| ≤ B)
    (hc : ∑ i, ∑ z, (P i).pmf z * Real.log ((P i).pmf z / (Q i).pmf z) ≤ c) :
    let t := min B⁻¹ (ξ / (2 * B ^ 2))
    ∃ G : (∀ i, Y i) → ℝ,
      (∀ y, 0 ≤ G y ∧ G y ≤ ∏ i, (P i).pmf (y i)) ∧
      (∀ y, G y ≤ Real.exp (c + ξ * n) * ∏ i, (Q i).pmf (y i)) ∧
      (∑ y, ((∏ i, (P i).pmf (y i)) - G y)) ≤ Real.exp (-(t * ξ / 2) * n) := by
  dsimp only
  let t := min B⁻¹ (ξ / (2 * B ^ 2))
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have htB : t * B ≤ 1 := by
    calc
      _ ≤ B⁻¹ * B := mul_le_mul_of_nonneg_right (min_le_left _ _) hB.le
      _ = 1 := inv_mul_cancel₀ hB.ne'
  obtain ⟨G, hG, hdom, hmass⟩ :=
    product_restriction_of_logLikelihood P Q hQ (ξ * n) ht htB hbound hc
  refine ⟨G, hG, hdom, hmass.trans (Real.exp_le_exp.mpr ?_)⟩
  have htn : t * B ^ 2 ≤ ξ / 2 := by
    have hh : t ≤ ξ / (2 * B ^ 2) := min_le_right _ _
    have hp : 0 < 2 * B ^ 2 := by positivity
    have hs := (le_div_iff₀ hp).mp hh
    nlinarith
  have hsq := mul_le_mul_of_nonneg_left htn ht
  have hn0 : 0 ≤ n := (Nat.cast_nonneg _).trans hn
  have hmult := mul_le_mul_of_nonneg_right hsq hn0
  have hbnd := mul_le_mul_of_nonneg_right hn (sq_nonneg (t * B))
  nlinarith

run_cmd do
  for decl in [``product_restriction_of_logLikelihood, ``product_restriction_exp_bound] do
    let extra := (← Lean.collectAxioms decl).filter
      fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.DnaStorageUnorderedChannel
