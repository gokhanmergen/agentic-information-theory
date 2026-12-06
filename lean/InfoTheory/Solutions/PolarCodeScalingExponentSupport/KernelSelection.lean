import InfoTheory.Solutions.PolarCodeScalingExponentSupport.PrefixHash

/-! A joint finite test budget for selecting one shared kernel. -/

open scoped BigOperators

namespace InfoTheory.Solutions.PolarCodeScalingExponent

variable {K T : Type*} [Fintype K] [Fintype T]

/-- If the sum of mean-to-threshold ratios is smaller than one, a single
sample in the support passes every finite nonnegative test. -/
theorem exists_kernel_passing_finite_tests (P : ProbDist K) (cost : T → K → ℝ)
    (threshold : T → ℝ) (hcost : ∀ t k, 0 ≤ cost t k) (hthreshold : ∀ t, 0 < threshold t)
    (hbudget : (∑ t, (∑ k, P.pmf k * cost t k) / threshold t) < 1) :
    ∃ k, 0 < P.pmf k ∧ ∀ t, cost t k ≤ threshold t := by
  classical
  let r (k : K) := ∑ t, cost t k / threshold t
  have hmean : (∑ k, P.pmf k * r k) < 1 := by
    unfold r
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [← mul_div_assoc, ← Finset.sum_div]
    exact hbudget
  by_contra! h
  have hk (k : K) : P.pmf k ≤ P.pmf k * r k := by
    rcases (P.nonneg k).eq_or_lt with hzero | hpos
    · simp [← hzero]
    · obtain ⟨t, ht⟩ := h k hpos
      have hr : 1 ≤ r k := by
        exact ((one_lt_div (hthreshold t)).mpr ht).le.trans
          (Finset.single_le_sum (f := fun t => cost t k / threshold t)
            (fun t _ => div_nonneg (hcost t k) (hthreshold t).le) (Finset.mem_univ t))
      simpa using mul_le_mul_of_nonneg_left hr hpos.le
  have hle := Finset.sum_le_sum (s := (Finset.univ : Finset K)) fun k _ => hk k
  rw [P.sum_one] at hle
  exact (not_lt_of_ge hle) hmean

run_cmd do
  let decl := ``exists_kernel_passing_finite_tests
  let extra := (← Lean.collectAxioms decl).filter
    fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.PolarCodeScalingExponent
