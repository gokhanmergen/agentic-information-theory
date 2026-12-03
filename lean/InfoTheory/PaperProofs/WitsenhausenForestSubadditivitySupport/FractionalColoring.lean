import InfoTheory.PaperProofs.WitsenhausenForestSubadditivitySupport.GraphProducts
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open InfoTheory
open scoped Classical BigOperators

namespace InfoTheory.PaperProofs.WitsenhausenForestSubadditivity

variable {V : Type*} [Fintype V]

/-- Total cost of an indexed fractional cover. -/
noncomputable def FractionalCover.cost {G : SimpleGraph V} {n : ℕ}
    (C : FractionalCover G n) : ℝ := ∑ i, C.weight i

theorem FractionalCover.one_le_cost {G : SimpleGraph V} {n : ℕ}
    (C : FractionalCover G n) (v : V) : 1 ≤ C.cost :=
  (C.covers v).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun i _ _ => C.nonneg i))

/-- The independent color classes of a proper coloring with unit weights. -/
noncomputable def FractionalCover.ofColoring {G : SimpleGraph V} {m : ℕ}
    (c : V → Fin m) (hc : ∀ x y, G.Adj x y → c x ≠ c y) : FractionalCover G m where
  sets i := Finset.univ.filter fun v => c v = i
  indep i x hx y hy h := hc x y h
    ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
  weight _ := 1
  nonneg _ := zero_le_one
  covers v := by
    have hmem : c v ∈ Finset.univ.filter (fun i => v ∈ Finset.univ.filter (fun x => c x = i)) := by simp
    exact Finset.single_le_sum (fun _ _ => zero_le_one) hmem

private theorem costs_nonempty (G : SimpleGraph V) :
    {r : ℝ | ∃ (n : ℕ) (C : FractionalCover G n), r = C.cost}.Nonempty := by
  let c := Fintype.equivFin V
  exact ⟨_, _, FractionalCover.ofColoring c (fun x y h he => G.ne_of_adj h (c.injective he)), rfl⟩

theorem fractionalChromatic_le_cost {G : SimpleGraph V} {n : ℕ}
    (C : FractionalCover G n) : fractionalChromatic G ≤ C.cost :=
  csInf_le ⟨0, by rintro _ ⟨_, D, rfl⟩; exact Finset.sum_nonneg fun i _ => D.nonneg i⟩
    ⟨n, C, rfl⟩

theorem le_fractionalChromatic_of_forall_cost {G : SimpleGraph V} {a : ℝ}
    (h : ∀ n (C : FractionalCover G n), a ≤ C.cost) : a ≤ fractionalChromatic G :=
  le_csInf (costs_nonempty G) (by rintro _ ⟨_, C, rfl⟩; exact h _ C)

theorem exists_fractionalCover_cost_lt {G : SimpleGraph V} {r : ℝ}
    (hr : fractionalChromatic G < r) :
    ∃ (n : ℕ) (C : FractionalCover G n), C.cost < r := by
  obtain ⟨_, ⟨n, C, rfl⟩, h⟩ := exists_lt_of_csInf_lt (costs_nonempty G) hr
  exact ⟨n, C, h⟩

theorem one_le_fractionalChromatic [Nonempty V] (G : SimpleGraph V) :
    1 ≤ fractionalChromatic G :=
  le_fractionalChromatic_of_forall_cost fun _ C => C.one_le_cost (Classical.choice ‹Nonempty V›)

/-- Reindex a finite weighted family of independent sets as a fractional cover. -/
noncomputable def FractionalCover.ofIndexed {G : SimpleGraph V} {J : Type*} [Fintype J]
    (S : J → Finset V) (hI : ∀ j, IsIndepSet G (S j)) (w : J → ℝ)
    (hn : ∀ j, 0 ≤ w j) (hw : ∀ v, 1 ≤ ∑ j with v ∈ S j, w j) :
    FractionalCover G (Fintype.card J) where
  sets i := S ((Fintype.equivFin J).symm i)
  indep i := hI ((Fintype.equivFin J).symm i)
  weight i := w ((Fintype.equivFin J).symm i)
  nonneg i := hn ((Fintype.equivFin J).symm i)
  covers v := by
    simp only [Finset.sum_filter]
    rw [Equiv.sum_comp ((Fintype.equivFin J).symm)
      (fun j => if v ∈ S j then w j else 0)]
    simpa only [Finset.sum_filter] using hw v

theorem FractionalCover.cost_ofIndexed {G : SimpleGraph V} {J : Type*} [Fintype J]
    (S : J → Finset V) (hI : ∀ j, IsIndepSet G (S j)) (w : J → ℝ)
    (hn : ∀ j, 0 ≤ w j) (hw : ∀ v, 1 ≤ ∑ j with v ∈ S j, w j) :
    (FractionalCover.ofIndexed S hI w hn hw).cost = ∑ j, w j :=
  Equiv.sum_comp ((Fintype.equivFin J).symm) w

private theorem best_cover_step [Nonempty V] {G : SimpleGraph V} {n : ℕ}
    (C : FractionalCover G n) (U : Finset V) :
    ∃ i, (↑(U \ C.sets i).card : ℝ) ≤ (U.card : ℝ) * (1 - C.cost⁻¹) := by
  classical
  have hcost := C.one_le_cost (Classical.choice ‹Nonempty V›)
  have hpos : 0 < C.cost := zero_lt_one.trans_le hcost
  have hn : 0 < n := by
    by_contra! h
    have : n = 0 := by omega
    subst n
    simp [FractionalCover.cost] at hpos
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ
    (fun j : Fin n => (C.sets j ∩ U).card)
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn))
  have hsum : (U.card : ℝ) ≤ C.cost * ↑(C.sets i ∩ U).card := calc
    (U.card : ℝ) = ∑ _v ∈ U, (1 : ℝ) := by simp
    _ ≤ ∑ v ∈ U, ∑ j with v ∈ C.sets j, C.weight j :=
      Finset.sum_le_sum fun v _ => C.covers v
    _ = ∑ j, (C.sets j ∩ U).card * C.weight j := by
      simp only [Finset.sum_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      have hfilter : U.filter (fun v => v ∈ C.sets j) = C.sets j ∩ U := by
        ext v
        simp [and_comm]
      rw [← Finset.sum_filter, hfilter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ j, (C.sets i ∩ U).card * C.weight j := by
      refine Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right ?_ (C.nonneg j)
      exact_mod_cast hi j hj
    _ = _ := by rw [← Finset.mul_sum, FractionalCover.cost, mul_comm]
  refine ⟨i, ?_⟩
  have hd : (U.card : ℝ) / C.cost ≤ ↑(C.sets i ∩ U).card := by
    apply (div_le_iff₀ hpos).mpr
    rwa [mul_comm]
  have hs := Finset.card_sdiff_add_card_inter U (C.sets i)
  have hs' : (↑(U \ C.sets i).card : ℝ) + ↑(C.sets i ∩ U).card = U.card := by
    simpa [Finset.inter_comm] using (show ((U \ C.sets i).card : ℝ) + (U ∩ C.sets i).card =
      U.card by exact_mod_cast hs)
  rw [mul_sub, mul_one, ← div_eq_mul_inv]
  linarith

private theorem partial_coloring_cover [Nonempty V] {G : SimpleGraph V} {n : ℕ}
    (C : FractionalCover G n) (k : ℕ) :
    ∃ (pick : Fin k → Fin n) (U : Finset V),
      (∀ v, v ∉ U → ∃ j, v ∈ C.sets (pick j)) ∧
      (U.card : ℝ) ≤ (Fintype.card V : ℝ) * (1 - C.cost⁻¹)^k := by
  classical
  have hcost := C.one_le_cost (Classical.choice ‹Nonempty V›)
  have hbase : 0 ≤ 1 - C.cost⁻¹ :=
    sub_nonneg.mpr (inv_le_one_of_one_le₀ hcost)
  induction k with
  | zero => exact ⟨Fin.elim0, Finset.univ, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨pick, U, hu, hbound⟩ := ih
    obtain ⟨i, hi⟩ := best_cover_step C U
    refine ⟨Fin.snoc pick i, U \ C.sets i, ?_, ?_⟩
    · intro v hv
      by_cases h : v ∈ U
      · refine ⟨Fin.last k, ?_⟩
        by_contra hn
        exact hv (Finset.mem_sdiff.mpr ⟨h, by simpa using hn⟩)
      · obtain ⟨j, hj⟩ := hu v h
        exact ⟨j.castSucc, by simpa using hj⟩
    · rw [pow_succ, ← mul_assoc]
      exact hi.trans (mul_le_mul_of_nonneg_right hbound hbase)

/-- Deterministic logarithmic rounding of an indexed fractional cover. -/
theorem FractionalCover.exists_coloring [Nonempty V] {G : SimpleGraph V} {n : ℕ}
    (C : FractionalCover G n) :
    let m := ⌈C.cost * (1 + Real.log (Fintype.card V : ℝ))⌉₊
    0 < m ∧ ∃ c : V → Fin m, ∀ x y, G.Adj x y → c x ≠ c y := by
  classical
  let N : ℝ := Fintype.card V
  have hN : 1 ≤ N := by
    change (1 : ℝ) ≤ (Fintype.card V : ℝ)
    exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos : 0 < Fintype.card V))
  have hlog : 0 ≤ Real.log N := Real.log_nonneg hN
  have hcost := C.one_le_cost (Classical.choice ‹Nonempty V›)
  have hp : 0 < C.cost := zero_lt_one.trans_le hcost
  let m := ⌈C.cost * (1 + Real.log N)⌉₊
  have hm : 0 < m := Nat.ceil_pos.mpr (by positivity)
  obtain ⟨pick, U, hU, hu⟩ := partial_coloring_cover C m
  have hbase : 0 ≤ 1 - C.cost⁻¹ :=
    sub_nonneg.mpr (inv_le_one_of_one_le₀ hcost)
  have hbasexp : 1 - C.cost⁻¹ ≤ Real.exp (-C.cost⁻¹) := by
    simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-C.cost⁻¹)
  have hround : 1 + Real.log N ≤ (m : ℝ) / C.cost := by
    rw [le_div_iff₀ hp, mul_comm]
    exact Nat.le_ceil _
  have hu' : (U.card : ℝ) < 1 := calc
    (U.card : ℝ) ≤ N * (1 - C.cost⁻¹)^m := hu
    _ ≤ N * Real.exp (-C.cost⁻¹)^m :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hbase hbasexp m) (by positivity)
    _ = N * Real.exp (-((m : ℝ) / C.cost)) := by
      rw [← Real.exp_nat_mul]
      congr 2
      ring
    _ ≤ N * Real.exp (-(1 + Real.log N)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hround)) (by positivity)
    _ = Real.exp (-1) := by
      conv_lhs =>
        arg 1
        rw [← Real.exp_log (show 0 < N from zero_lt_one.trans_le hN)]
      rw [← Real.exp_add]
      congr 1
      ring
    _ < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hzero : U.card = 0 := Nat.lt_one_iff.mp (by exact_mod_cast hu')
  rw [Finset.card_eq_zero.mp hzero] at hU
  have hall v := hU v (Finset.notMem_empty v)
  choose c hc using hall
  exact ⟨hm, c, fun x y hxy he => C.indep _ x (hc x) y (he.symm ▸ hc y) hxy⟩

end InfoTheory.PaperProofs.WitsenhausenForestSubadditivity
