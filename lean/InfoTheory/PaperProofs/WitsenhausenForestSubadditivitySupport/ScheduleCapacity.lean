import InfoTheory.PaperProofs.WitsenhausenForestSubadditivitySupport.ForestRealization
import InfoTheory.PaperProofs.WitsenhausenForestSubadditivitySupport.GraphProducts
import InfoTheory.PaperProofs.WitsenhausenForestSubadditivitySupport.Hyperforest

open InfoTheory InfoTheory.Known
open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.WitsenhausenForestSubadditivity

variable {L R V W : Type*} [Fintype L] [Fintype R]

private noncomputable def fiberEquiv {α : Type*} (E : Finset α) (P : α → Prop) :
    {a : E // P a.val} ≃ Fin (E.filter P).card := by
  classical
  let e : {a : E // P a.val} ≃ (E.filter P : Finset α) := {
    toFun a := ⟨a.val.val, Finset.mem_filter.mpr ⟨a.val.prop, a.prop⟩⟩
    invFun a := ⟨⟨a.val, (Finset.mem_filter.mp a.prop).1⟩, (Finset.mem_filter.mp a.prop).2⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  exact e.trans ((Fintype.equivFin _).trans (finCongr (Fintype.card_coe _)))

private noncomputable def leftFiberEquiv (E : Finset (L × R)) (i : L) :
    {a : E // a.val.1 = i} ≃ Fin (leftDegree E i) := fiberEquiv E (fun a => a.1 = i)

private noncomputable def rightFiberEquiv (E : Finset (L × R)) (j : R) :
    {a : E // a.val.2 = j} ≃ Fin (rightDegree E j) := fiberEquiv E (fun a => a.2 = j)

private theorem independent_block_witness {G : SimpleGraph V} {m : ℕ} {I : Finset (Fin m → V)}
    (hI : IsIndepSet (strongPower G m) I) {x y : Fin m → V} (hx : x ∈ I) (hy : y ∈ I)
    (hxy : x ≠ y) : ∃ k, x k ≠ y k ∧ ¬ G.Adj (x k) (y k) := by
  by_contra h
  push Not at h
  exact hI x hx y hy ⟨hxy, fun i => or_iff_not_imp_left.mpr (h i)⟩

/-- For every bipartite forest schedule, the product of the maximum independent-set
sizes of its blocks embeds as an independent set of the OR product power. -/
theorem forest_schedule_independence [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (E : Finset (L × R))
    (hE : (bipartiteGraph E).IsAcyclic) :
    (∏ i, indepNumber (strongPower G (leftDegree E i))) *
      (∏ j, indepNumber (strongPower H (rightDegree E j))) ≤
      indepNumber (strongPower (orProd G H) E.card) := by
  classical
  choose I hI hIc using fun i : L =>
    exists_indepSet_card_eq_indepNumber (strongPower G (leftDegree E i))
  choose J hJ hJc using fun j : R =>
    exists_indepSet_card_eq_indepNumber (strongPower H (rightDegree E j))
  let T := (∀ i, I i) × (∀ j, J j)
  let edgeIndex : E ≃ Fin E.card := (Fintype.equivFin E).trans (finCongr (Fintype.card_coe _))
  let edgeAt := edgeIndex.symm
  let code (t : T) (e : E) : V × W :=
    ((t.1 e.val.1).val (leftFiberEquiv E e.val.1 ⟨e, rfl⟩),
     (t.2 e.val.2).val (rightFiberEquiv E e.val.2 ⟨e, rfl⟩))
  let enc (t : T) (k : Fin E.card) := code t (edgeAt k)
  have hInjective : Function.Injective enc := by
    intro a b hab
    have hcode (e : E) : code a e = code b e := by
      have h := congrFun hab (edgeIndex e)
      simpa [enc, edgeAt] using h
    apply Prod.ext
    · funext i
      apply Subtype.ext
      funext k
      obtain ⟨⟨e, he⟩, rfl⟩ := (leftFiberEquiv E i).surjective k
      cases he
      exact congrArg Prod.fst (hcode e)
    · funext j
      apply Subtype.ext
      funext k
      obtain ⟨⟨e, he⟩, rfl⟩ := (rightFiberEquiv E j).surjective k
      cases he
      exact congrArg Prod.snd (hcode e)
  have hSeparated (a b : T) : ¬ (strongPower (orProd G H) E.card).Adj (enc a) (enc b) := by
    intro hab
    have hCoord (e : E) : code a e ≠ code b e →
        G.Adj (code a e).1 (code b e).1 ∨ H.Adj (code a e).2 (code b e).2 := by
      intro h
      have h' := hab.2 (edgeIndex e)
      simpa only [enc, edgeAt, Equiv.symm_apply_apply, orProd] using h'.resolve_left
        (show enc a (edgeIndex e) ≠ enc b (edgeIndex e) by
          simpa [enc, edgeAt] using h)
    let Active (e : E) := code a e ≠ code b e
    let P : Set (L ⊕ R) := {x | Sum.elim
      (fun i => ∃ e : E, e.val.1 = i ∧ Active e)
      (fun j => ∃ e : E, e.val.2 = j ∧ Active e) x}
    have hleft (i : L) (hi : Sum.inl i ∈ P) :
        ∃ e : E, e.val.1 = i ∧ Active e ∧ ¬ G.Adj (code a e).1 (code b e).1 := by
      by_cases h : (a.1 i).val = (b.1 i).val
      · obtain ⟨e, he, hactive⟩ := hi
        refine ⟨e, he, hactive, ?_⟩
        cases he
        have hEq : (code a e).1 = (code b e).1 := congrFun h _
        exact fun hc => G.irrefl (by rwa [hEq] at hc)
      · obtain ⟨k, hne, hn⟩ := independent_block_witness (hI i) (a.1 i).prop (b.1 i).prop h
        obtain ⟨⟨e, he⟩, rfl⟩ := (leftFiberEquiv E i).surjective k
        refine ⟨e, he, ?_, ?_⟩
        · cases he
          exact fun hEq => hne (congrArg Prod.fst hEq)
        · cases he
          exact hn
    have hright (j : R) (hj : Sum.inr j ∈ P) :
        ∃ e : E, e.val.2 = j ∧ Active e ∧ ¬ H.Adj (code a e).2 (code b e).2 := by
      by_cases h : (a.2 j).val = (b.2 j).val
      · obtain ⟨e, he, hactive⟩ := hj
        refine ⟨e, he, hactive, ?_⟩
        cases he
        have hEq : (code a e).2 = (code b e).2 := congrFun h _
        exact fun hc => H.irrefl (by rwa [hEq] at hc)
      · obtain ⟨k, hne, hn⟩ := independent_block_witness (hJ j) (a.2 j).prop (b.2 j).prop h
        obtain ⟨⟨e, he⟩, rfl⟩ := (rightFiberEquiv E j).surjective k
        refine ⟨e, he, ?_, ?_⟩
        · cases he
          exact fun hEq => hne (congrArg Prod.snd hEq)
        · cases he
          exact hn
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hab.1
    let e := edgeAt k
    have he : Active e := hk
    have : Nonempty E := ⟨e⟩
    choose! f hf using hleft
    choose! g hg using hright
    let N : L ⊕ R → L ⊕ R := Sum.elim (fun i => .inr (f i).val.2) (fun j => .inl (g j).val.1)
    have hnleft (i : L) (hi : Sum.inl i ∈ P) : N (.inl i) ∈ P := ⟨f i, rfl, (hf i hi).2.1⟩
    have hnright (j : R) (hj : Sum.inr j ∈ P) : N (.inr j) ∈ P := ⟨g j, rfl, (hg j hj).2.1⟩
    refine not_isAcyclic_of_nxt (bipartiteGraph E) P (Set.toFinite P)
      ⟨.inl e.val.1, e, rfl, he⟩ N ?_ ?_ ?_ hE
    · rintro (i | j) hx
      · exact hnleft i hx
      · exact hnright j hx
    · rintro (i | j) hx
      · change (i, (f i).val.2) ∈ E
        rw [show (i, (f i).val.2) = (f i).val from Prod.ext (hf i hx).1.symm rfl]
        exact (f i).prop
      · change ((g j).val.1, j) ∈ E
        rw [show ((g j).val.1, j) = (g j).val from Prod.ext rfl (hg j hx).1.symm]
        exact (g j).prop
    · rintro (i | j) hx hh
      · let j := (f i).val.2
        have hj : Sum.inr j ∈ P := hnleft i hx
        have hEq : f i = g j := by
          apply Subtype.ext
          exact Prod.ext ((hf i hx).1.trans (Sum.inl_injective hh).symm) (hg j hj).1.symm
        have hNG := (hf i hx).2.2
        have hNH : ¬ H.Adj (code a (f i)).2 (code b (f i)).2 := hEq ▸ (hg j hj).2.2
        exact (hCoord _ (hf i hx).2.1).elim hNG hNH
      · let i := (g j).val.1
        have hi : Sum.inl i ∈ P := hnright j hx
        have hEq : g j = f i := by
          apply Subtype.ext
          exact Prod.ext (hf i hi).1.symm ((hg j hx).1.trans (Sum.inr_injective hh).symm)
        have hNH := (hg j hx).2.2
        have hNG : ¬ G.Adj (code a (g j)).1 (code b (g j)).1 := hEq ▸ (hf i hi).2.2
        exact (hCoord _ (hg j hx).2.1).elim hNG hNH
  let S := Finset.univ.map ⟨enc, hInjective⟩
  have hS : IsIndepSet (strongPower (orProd G H) E.card) S := by
    intro x hx y hy
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp hy
    exact hSeparated a b
  have hcard : S.card = (∏ i, indepNumber (strongPower G (leftDegree E i))) *
      (∏ j, indepNumber (strongPower H (rightDegree E j))) := by
    simp [S, T, Fintype.card_prod, Fintype.card_pi, hIc, hJc]
  rw [← hcard]
  exact card_le_indepNumber hS

/-- Finite Euler schedule for the capacity part of Theorem 2, including all positive
integer profiles satisfying the Euler budget. -/
theorem euler_schedule_independence [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) {p q K : ℕ} (d : Fin p → ℕ) (e : Fin q → ℕ)
    (hdpos : ∀ i, 0 < d i) (hepos : ∀ j, 0 < e j)
    (hd : ∑ i, d i = K) (he : ∑ j, e j = K) (hbudget : K + 1 ≤ p + q) :
    (∏ i, indepNumber (strongPower G (d i))) * (∏ j, indepNumber (strongPower H (e j))) ≤
      indepNumber (strongPower (orProd G H) K) := by
  obtain ⟨E, hcard, hE, hl, hr⟩ := lemma2_bipartite_forest d e hdpos hepos hd he hbudget
  have h := forest_schedule_independence G H E hE
  rw [show leftDegree E = d from funext hl, show rightDegree E = e from funext hr, hcard] at h
  exact h

end InfoTheory.PaperProofs.WitsenhausenForestSubadditivity
