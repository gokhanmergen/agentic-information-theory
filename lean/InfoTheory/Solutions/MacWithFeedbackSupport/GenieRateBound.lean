import InfoTheory.Solutions.MacWithFeedbackSupport.GenieCertificate

open scoped BigOperators

namespace InfoTheory.Solutions.MacWithFeedbackSupport

open Set

private theorem genie_binaryEntropy_continuous : Continuous binaryEntropy := by
  have hpos : Continuous (fun p : ℝ => -p * log2 p) := by
    refine (Real.continuous_mul_log.neg.div_const (Real.log 2)).congr fun p => ?_
    change -(p * Real.log p) / Real.log 2 = -p * log2 p
    unfold log2
    ring
  have hc : Continuous negPLogP := by
    change Continuous (fun p : ℝ => if p ≤ 0 then (0 : ℝ) else -p * log2 p)
    exact Continuous.if_le continuous_const hpos continuous_id continuous_const (by simp)
  exact hc.add (hc.comp (continuous_const.sub continuous_id))

private theorem genie_objective_continuous (d h w₁ w₂ : ℝ) :
    Continuous (fun q : ℝ × ℝ => selectorObjective d h w₁ w₂ q.1 q.2) := by
  have hH (g : ℝ × ℝ → ℝ) (hg : Continuous g) : Continuous (fun x => binaryEntropy (g x)) :=
    genie_binaryEntropy_continuous.comp hg
  unfold selectorObjective privateTerm
  fun_prop (disch := first | apply hH; fun_prop)

/-- Compactness makes the strict certificate uniform in both Bernoulli parameters. -/
theorem genie_uniform_integrand_cap :
    ∃ B < (316 / 1000 : ℝ), ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
      selectorObjective (22847 / 200000) (1954 / 100000) 0 (75199 / 100000) a b ≤ B := by
  let f := fun q : ℝ × ℝ =>
    selectorObjective (22847 / 200000) (1954 / 100000) 0 (75199 / 100000) q.1 q.2
  let I := Icc (0 : ℝ) 1
  have hc : IsCompact (I ×ˢ I) := isCompact_Icc.prod isCompact_Icc
  have hn : (I ×ˢ I).Nonempty :=
    ⟨(0, 0), ⟨left_mem_Icc.mpr zero_le_one, left_mem_Icc.mpr zero_le_one⟩⟩
  have hf : Continuous f := genie_objective_continuous _ _ _ _
  obtain ⟨q, hq, hmax⟩ := hc.exists_isMaxOn hn hf.continuousOn
  have hq₁ : q.1 ∈ I := hq.1
  have hq₂ : q.2 ∈ I := hq.2
  refine ⟨f q, ?_, fun a ha b hb => ?_⟩
  · exact genie_integrand_lt hq₁ hq₂
  · change f (a,b) ≤ f q
    exact isMaxOn_iff.mp hmax (a,b) ⟨ha,hb⟩

private theorem expected_genie_integrand_lt {T : Type*} [Fintype T]
    (p : ProbDist T) (a b : T → ℝ) (ha : ∀ t, a t ∈ Icc 0 1) (hb : ∀ t, b t ∈ Icc 0 1) :
    ∑ t, p.pmf t * selectorObjective (22847 / 200000) (1954 / 100000) 0 (75199 / 100000)
      (a t) (b t) < 316 / 1000 := by
  classical
  have hC : (316 / 1000 : ℝ) = ∑ t, p.pmf t * (316 / 1000) := by
    rw [← Finset.sum_mul, p.sum_one, one_mul]
  rw [hC]
  obtain ⟨t, ht⟩ : ∃ t, 0 < p.pmf t := by
    by_contra! h
    have hzero : ∑ t, p.pmf t = 0 := Finset.sum_eq_zero fun t _ => (le_antisymm (h t) (p.nonneg t))
    rw [p.sum_one] at hzero
    norm_num at hzero
  exact Finset.sum_lt_sum
    (fun t _ => mul_le_mul_of_nonneg_left (genie_integrand_lt (ha t) (hb t)).le (p.nonneg t))
    ⟨t, Finset.mem_univ _, mul_lt_mul_of_pos_left (genie_integrand_lt (ha t) (hb t)) ht⟩

/-- Consequence of giving the transcript of the first input to the first user's
information bound, with the pointwise selector certificate averaged over the transcript. -/
theorem genie_one_direction {T : Type*} [Fintype T]
    (p : ProbDist T) (a b : T → ℝ) (ha : ∀ t, a t ∈ Icc 0 1) (hb : ∀ t, b t ∈ Icc 0 1)
    {r₁ r₂ : ℝ}
    (h₁ : r₁ ≤ ∑ t, p.pmf t * binaryEntropy (a t))
    (h₂ : r₂ ≤ ∑ t, p.pmf t * privateTerm (b t) (a t))
    (h₁₂ : r₁ + r₂ ≤ ∑ t, p.pmf t * (1 - a t - b t + 2 * a t * b t)) :
    (1954 / 100000) * r₁ + (75199 / 100000) * r₂ + (22847 / 200000) * (r₁ + r₂) < 316 / 1000 := by
  apply lt_of_le_of_lt _ (expected_genie_integrand_lt p a b ha hb)
  calc
    _ ≤ (1954 / 100000 : ℝ) * (∑ t, p.pmf t * binaryEntropy (a t)) +
        (75199 / 100000) * (∑ t, p.pmf t * privateTerm (b t) (a t)) +
        (22847 / 200000) * (∑ t, p.pmf t * (1 - a t - b t + 2 * a t * b t)) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₁ (by norm_num))
        (mul_le_mul_of_nonneg_left h₂ (by norm_num))) (mul_le_mul_of_nonneg_left h₁₂ (by norm_num))
    _ = _ := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun t _ => by unfold selectorObjective; ring

/-- Combining the two genie transcripts gives the strict sum-rate cap without
assuming any symmetry of the individual strategy law. -/
theorem genie_sum_bound {T S : Type*} [Fintype T] [Fintype S]
    (p : ProbDist T) (q : ProbDist S) (a b : T → ℝ) (c d : S → ℝ)
    (ha : ∀ t, a t ∈ Icc 0 1) (hb : ∀ t, b t ∈ Icc 0 1)
    (hc : ∀ s, c s ∈ Icc 0 1) (hd : ∀ s, d s ∈ Icc 0 1) {r₁ r₂ : ℝ}
    (h₁ : r₁ ≤ ∑ t, p.pmf t * binaryEntropy (a t))
    (h₂ : r₂ ≤ ∑ t, p.pmf t * privateTerm (b t) (a t))
    (h₁₂ : r₁ + r₂ ≤ ∑ t, p.pmf t * (1 - a t - b t + 2 * a t * b t))
    (h₂' : r₂ ≤ ∑ s, q.pmf s * binaryEntropy (c s))
    (h₁' : r₁ ≤ ∑ s, q.pmf s * privateTerm (d s) (c s))
    (h₁₂' : r₂ + r₁ ≤ ∑ s, q.pmf s * (1 - c s - d s + 2 * c s * d s)) :
    r₁ + r₂ < 632 / 1000 := by
  linarith only [genie_one_direction p a b ha hb h₁ h₂ h₁₂,
    genie_one_direction q c d hc hd h₂' h₁' h₁₂']

end InfoTheory.Solutions.MacWithFeedbackSupport

open Lean Elab Command in
run_cmd do
  let decl := ``InfoTheory.Solutions.MacWithFeedbackSupport.genie_sum_bound
  for ax in ← collectAxioms decl do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError m!"{decl} depends on non-standard axiom {ax}"
