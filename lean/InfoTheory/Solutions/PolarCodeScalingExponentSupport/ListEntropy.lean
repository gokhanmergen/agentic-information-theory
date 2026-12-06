import InfoTheory.Bridge.ChannelCoding
import InfoTheory.Bridge.MrsGerber
import InfoTheory.Solutions.PolarCodeScalingExponentSupport.PrefixHash

/-! Right-prefix entropy from listed decoding on the noise and label law. -/

open scoped BigOperators

namespace InfoTheory.Solutions.PolarCodeScalingExponent
open Bridge

open Classical in
/-- The conditional entropy of a word given its label and hash is bounded
by the mass outside the list plus the mass colliding *within* the list.
The list decoder is used only for this entropy estimate. -/
theorem residual_entropy_le_of_list {X L Y : Type*} [Fintype X] [Fintype L] [Fintype Y]
    [Nonempty X] (P : ProbDist (X × L)) (f : L → X → Y) (S : L → Finset X)
    {e : ℝ} (he : e ≤ 1 / 2)
    (hbudget : (∑ l, ((∑ x, if x ∉ S l then P.pmf (x, l) else 0) +
      listedHashConflict (f l) (fun x => P.pmf (x, l)) (S l))) ≤ e) :
    condEntropy (P.map (fun z => (z.1, (z.2, f z.2 z.1)))) ≤
      binaryEntropy e + e * log2 (Fintype.card X : ℝ) := by
  let map (z : X × L) := (z.1, (z.2, f z.2 z.1))
  let g (ly : L × Y) : X :=
    if h : ∃ x ∈ S ly.1, f ly.1 x = ly.2 then h.choose else Classical.arbitrary X
  let loss (z : X × L) : ℝ := if g (map z).2 ≠ (map z).1 then 1 else 0
  have herr : estErrorProb (P.map map) g = ∑ z, P.pmf z * loss z := by
    have h := sum_pmf_mul_comp P map (fun ab => if g ab.2 ≠ ab.1 then (1 : ℝ) else 0)
    calc
      _ = ∑ z, (P.map map).pmf z * (if g z.2 ≠ z.1 then (1 : ℝ) else 0) := by
        unfold estErrorProb
        exact Finset.sum_congr rfl fun z _ => by by_cases hz : g z.2 ≠ z.1 <;> simp [hz]
      _ = _ := h.symm
  have hsuccess (x : X) (l : L) (hx : x ∈ S l)
      (hno : ¬ ∃ x' ∈ S l, x' ≠ x ∧ f l x = f l x') : g (l, f l x) = x := by
    unfold g
    have hex : ∃ v ∈ S l, f l v = f l x := ⟨x, hx, rfl⟩
    rw [dite_eq_left hex]
    by_contra hne
    exact hno ⟨hex.choose, hex.choose_spec.1, hne, hex.choose_spec.2.symm⟩
  have hpoint (x : X) (l : L) : P.pmf (x, l) * loss (x, l) ≤
      (if x ∉ S l then P.pmf (x, l) else 0) +
      (if x ∈ S l then (if ∃ x' ∈ S l, x' ≠ x ∧ f l x = f l x' then P.pmf (x, l) else 0) else 0) := by
    by_cases hx : x ∈ S l
    · by_cases hc : ∃ x' ∈ S l, x' ≠ x ∧ f l x = f l x'
      · simp only [hx, hc, not_true_eq_false, ite_false, ite_true, zero_add, loss]
        split_ifs <;> simp [P.nonneg]
      · simp [hx, hc, loss, map, hsuccess x l hx hc]
    · simp only [hx, not_false_eq_true, ite_true, ite_false, add_zero, loss]
      split_ifs <;> simp [P.nonneg]
  have herror : estErrorProb (P.map map) g ≤ e := by
    rw [herr, Fintype.sum_prod_type, Finset.sum_comm]
    refine (Finset.sum_le_sum fun l _ => (Finset.sum_le_sum fun x _ => hpoint x l).trans_eq ?_).trans hbudget
    rw [Finset.sum_add_distrib]
    congr 1
    rw [listedHashConflict, ← Finset.sum_filter]
    simp
  have he₀ := (estErrorProb_nonneg (P.map map) g).trans herror
  have hcard : (1 : ℝ) ≤ (Fintype.card X : ℝ) := by
    exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos : 0 < Fintype.card X))
  have hlog : 0 ≤ log2 (Fintype.card X : ℝ) :=
    div_nonneg (Real.log_nonneg hcard) (Real.log_pos (by norm_num)).le
  exact (fano_inequality_card (P.map map) g).trans
    (add_le_add (binaryEntropy_strictMonoOn.monotoneOn
      ⟨estErrorProb_nonneg _ _, herror.trans he⟩ ⟨he₀, he⟩ herror)
      (mul_le_mul_of_nonneg_right herror hlog))

run_cmd do
  let decl := ``residual_entropy_le_of_list
  let extra := (← Lean.collectAxioms decl).filter
    fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.PolarCodeScalingExponent
