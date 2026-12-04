import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

open scoped BigOperators

namespace InfoTheory.PaperProofs.PrimitiveBscRelay

private noncomputable def positiveColumns {U : Type*} [Fintype U]
    (w : U → ℝ) : Finset U := by
  classical
  exact Finset.univ.filter fun u => 0 < w u

private lemma mem_positiveColumns {U : Type*} [Fintype U] {w : U → ℝ} {u : U} :
    u ∈ positiveColumns w ↔ 0 < w u := by
  classical
  simp [positiveColumns]

/-- A nonnegative linear combination can retain one additional scalar
coordinate while making its objective no larger. Each initially used
column has a positive entry in the nonnegative coordinates. -/
theorem sparse_auxiliary_weights {U Z : Type*} [Fintype U] [Fintype Z]
    (A : U → Z → ℝ) (cost objective w : U → ℝ)
    (hn : ∀ u z, 0 ≤ A u z) (hw : ∀ u, 0 ≤ w u)
    (huse : ∀ u, 0 < w u → ∃ z, 0 < A u z) :
    ∃ b : U → ℝ, (∀ u, 0 ≤ b u) ∧
      (∀ z, ∑ u, b u * A u z = ∑ u, w u * A u z) ∧
      (∑ u, b u * cost u) = (∑ u, w u * cost u) ∧
      (∑ u, b u * objective u) ≤ (∑ u, w u * objective u) ∧
      (Finset.univ.filter fun u => 0 < b u).card ≤ Fintype.card Z + 1 := by
  classical
  let F (b : U → ℝ) : Prop :=
    (∀ u, 0 ≤ b u) ∧ (∀ u, 0 < b u → 0 < w u) ∧
    (∀ z, ∑ u, b u * A u z = ∑ u, w u * A u z) ∧
    (∑ u, b u * cost u) = (∑ u, w u * cost u) ∧
    (∑ u, b u * objective u) ≤ (∑ u, w u * objective u)
  have hex : ∃ n : ℕ, ∃ b, F b ∧ (positiveColumns b).card = n :=
    ⟨_, w, ⟨hw, fun _ h => h, fun _ => rfl, rfl, le_rfl⟩, rfl⟩
  obtain ⟨b, hb, hbcard⟩ := Nat.find_spec hex
  refine ⟨b, hb.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2, ?_⟩
  change (positiveColumns b).card ≤ Fintype.card Z + 1
  by_contra! hlarge
  let S := positiveColumns b
  let col (u : S) (i : Option Z) := i.elim (cost u) (A u)
  have hnli : ¬ LinearIndependent ℝ col := by
    intro hli
    have hh := hli.fintype_card_le_finrank
    rw [Fintype.card_coe, Module.finrank_fintype_fun_eq_card, Fintype.card_option] at hh
    exact (not_le_of_gt hlarge) hh
  obtain ⟨v, hv, i, hi⟩ := Fintype.not_linearIndependent_iff.mp hnli
  let sgn : ℝ := if (∑ u : S, v u * objective u) ≤ 0 then 1 else -1
  let d (u : S) : ℝ := sgn * v u
  have hsgn : sgn ≠ 0 := by unfold sgn; split <;> norm_num
  have hdne : d i ≠ 0 := mul_ne_zero hsgn hi
  have hrow (j : Option Z) : ∑ u : S, d u * col u j = 0 := by
    have he := congrArg (fun z : Option Z → ℝ => z j) hv
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at he
    simp_rw [d, mul_assoc, ← Finset.mul_sum, he, mul_zero]
  have hobjS : ∑ u : S, d u * objective u ≤ 0 := by
    simp_rw [d, mul_assoc, ← Finset.mul_sum]
    unfold sgn
    split <;> linarith
  have hneg : ∃ u : S, d u < 0 := by
    by_contra! hh
    obtain ⟨z, hz⟩ := huse i (hb.2.1 i (mem_positiveColumns.mp i.property))
    have hp : 0 < d i * A i z := mul_pos (lt_of_le_of_ne (hh i) (Ne.symm hdne)) hz
    have hs : d i * A i z ≤ ∑ u : S, d u * A u z :=
      Finset.single_le_sum (fun u _ => mul_nonneg (hh u) (hn u z)) (Finset.mem_univ i)
    exact (hp.trans_le hs).ne' (hrow (some z))
  let T : Finset S := Finset.univ.filter fun u => d u < 0
  have hT : T.Nonempty := by
    obtain ⟨u, hu⟩ := hneg
    exact ⟨u, by simp [T, hu]⟩
  obtain ⟨u₀, hu₀, hmin⟩ := T.exists_min_image (fun u => b u / (-d u)) hT
  let t : ℝ := b u₀ / (-d u₀)
  have hu₀neg : d u₀ < 0 := (Finset.mem_filter.mp hu₀).2
  have ht : 0 < t := div_pos (mem_positiveColumns.mp u₀.property) (neg_pos.mpr hu₀neg)
  let e (u : U) : ℝ := if h : u ∈ S then d ⟨u,h⟩ else 0
  let c (u : U) : ℝ := b u + t * e u
  have hnon (u : U) : 0 ≤ c u := by
    by_cases hu : u ∈ S
    · let a : S := ⟨u,hu⟩
      change 0 ≤ b u + t * (if h : u ∈ S then d ⟨u,h⟩ else 0)
      rw [dite_eq_left hu]
      change 0 ≤ b u + t * d a
      by_cases ha : d a < 0
      · have hat : a ∈ T := by simp [T, ha]
        have hm := (le_div_iff₀ (neg_pos.mpr ha)).mp (hmin a hat)
        change t * (-d a) ≤ b u at hm
        linarith only [hm]
      · exact add_nonneg (hb.1 u) (mul_nonneg ht.le (le_of_not_gt ha))
    · simpa [c,e,hu] using hb.1 u
  have hc_zero : c u₀ = 0 := by
    change b u₀ + t * (if h : (u₀ : U) ∈ S then d ⟨u₀,h⟩ else 0) = 0
    rw [dite_eq_left u₀.property]
    change b u₀ + b u₀ / (-d u₀) * d u₀ = 0
    field_simp [hu₀neg.ne]
    ring
  have hsupp : positiveColumns c ⊆ S := by
    intro u hu
    by_contra hbad
    have hnol : ¬ 0 < b u := fun hh => hbad (mem_positiveColumns.mpr hh)
    have hbu : b u = 0 := le_antisymm (le_of_not_gt hnol) (hb.1 u)
    simp [mem_positiveColumns, c,e,hbad,hbu] at hu
  have hext (F : U → ℝ) : ∑ u, e u * F u = ∑ u : S, d u * F u := by
    calc
      _ = ∑ u ∈ S, e u * F u :=
        (Finset.sum_subset (Finset.subset_univ S) fun u _ hu => by simp [e,hu]).symm
      _ = _ := by
        rw [← Finset.sum_attach S]
        exact Finset.sum_congr rfl fun u _ => by simp [e,u.property]
  have hlinear (F : U → ℝ) : ∑ u, c u * F u =
      (∑ u, b u * F u) + t * (∑ u : S, d u * F u) := by
    simp_rw [c, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, hext]
  have hc : F c := by
    refine ⟨hnon, ?_, ?_, ?_, ?_⟩
    · intro u hu
      exact hb.2.1 u (mem_positiveColumns.mp (hsupp (mem_positiveColumns.mpr hu)))
    · intro z
      rw [hlinear]
      have hz : ∑ u : S, d u * A u z = 0 := hrow (some z)
      rw [hz, mul_zero, add_zero]
      exact hb.2.2.1 z
    · rw [hlinear]
      have hz : ∑ u : S, d u * cost u = 0 := hrow none
      rw [hz, mul_zero, add_zero]
      exact hb.2.2.2.1
    · rw [hlinear]
      have hh := mul_nonpos_of_nonneg_of_nonpos ht.le hobjS
      linarith only [hb.2.2.2.2, hh]
  have hlt : (positiveColumns c).card < S.card := by
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hsupp, ?_⟩
    intro he
    have hmem : (u₀ : U) ∈ positiveColumns c := by rw [he]; exact u₀.property
    have hh := mem_positiveColumns.mp hmem
    linarith only [hc_zero,hh]
  have hmin' := Nat.find_min' hex ⟨c, hc, rfl⟩
  exact (not_le_of_gt (show (positiveColumns c).card < Nat.find hex by
    rw [← hbcard]; exact hlt)) hmin'

end InfoTheory.PaperProofs.PrimitiveBscRelay
