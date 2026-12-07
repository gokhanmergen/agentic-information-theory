import InfoTheory.PaperProofs.TrifferentFourierLPSupport.Rank
import Mathlib.Data.Fin.Tuple.Basic

open Finset
open scoped BigOperators

namespace InfoTheory.PaperProofs.TrifferentFourierLP

/-- The subsets indexing the line prefixes of the repeated-difference construction. -/
def linePrefixes (w : ℕ) : Finset (Finset (Fin w)) :=
  univ.powersetCard ((w - 1) / 2)

private def prefixWord {w : ℕ} (A : Finset (Fin w)) (i : Fin w) : ZMod 3 :=
  if i ∈ A then 1 else 0

private lemma prefix_difference_surjective {w : ℕ} {A B : linePrefixes w}
    (h : A ≠ B) (hw : 0 < w) :
    Function.Surjective (fun i => prefixWord B.val i - prefixWord A.val i) := by
  classical
  have hcA := (mem_powersetCard.mp A.property).2
  have hcB := (mem_powersetCard.mp B.property).2
  have hnAB : ¬ A.val ⊆ B.val := fun hsub => h (Subtype.ext (eq_of_subset_of_card_le hsub
    (by rw [hcA, hcB])))
  have hnBA : ¬ B.val ⊆ A.val := fun hsub => h (Subtype.ext (eq_of_subset_of_card_le hsub
    (by rw [hcA, hcB])).symm)
  obtain ⟨i, hiA, hiB⟩ := not_subset.mp hnAB
  obtain ⟨j, hjB, hjA⟩ := not_subset.mp hnBA
  have hcard := card_union_le (s := A.val) (t := B.val)
  have hne : A.val ∪ B.val ≠ univ := by
    intro he
    rw [he, card_univ, Fintype.card_fin, hcA, hcB] at hcard
    omega
  have hnot : ¬ (univ : Finset (Fin w)) ⊆ A.val ∪ B.val := fun hh => hne (eq_univ_of_forall
    fun i => hh (mem_univ i))
  obtain ⟨k, _, hk⟩ := not_subset.mp hnot
  rw [mem_union, not_or] at hk
  intro c
  have hcases : ∀ c : ZMod 3, c = 0 ∨ c = 1 ∨ c = -1 := by decide
  rcases hcases c with rfl | rfl | rfl
  · exact ⟨k, by simp [prefixWord, hk.1, hk.2]⟩
  · exact ⟨j, by simp [prefixWord, hjA, hjB]⟩
  · exact ⟨i, by simp [prefixWord, hiA, hiB]⟩

/-- The common difference of the parallel lines in the explicit construction. -/
def constructionDirection (w m : ℕ) : Word (w + m) :=
  Fin.append (fun _ : Fin w => 1) (fun _ : Fin m => 0)

private lemma trifferent_of_separates {n : ℕ} {C : Finset (Word n)}
    (h : ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, x ≠ y → y ≠ z → x ≠ z →
      ∃ i, x i ≠ y i ∧ y i ≠ z i ∧ x i ≠ z i) : Trifferent C := by
  intro x hx y hy z hz hxy hyz hxz
  obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
  obtain ⟨b, hb, rfl⟩ := mem_map.mp hy
  obtain ⟨c, hc, rfl⟩ := mem_map.mp hz
  obtain ⟨i, hi, hj, hk⟩ := h a ha b hb c hc (fun e => hxy (congrArg _ e))
    (fun e => hyz (congrArg _ e)) (fun e => hxz (congrArg _ e))
  exact ⟨i, (ZMod.finEquiv 3).symm.injective.ne hi,
    (ZMod.finEquiv 3).symm.injective.ne hj,
    (ZMod.finEquiv 3).symm.injective.ne hk⟩

/-- A trifferent suffix code indexed by the low-weight subsets produces
`3 * choose w ((w - 1) / 2)` repeated differences of weight `w`. -/
theorem repeated_card_construction {w m : ℕ} (hw : 0 < w) (tag : linePrefixes w ↪ Word m)
    (htag : Trifferent ((univ : Finset (linePrefixes w)).map tag)) :
    ∃ C : Finset (Word (w + m)), Trifferent C ∧ weight (constructionDirection w m) = w ∧
      (repeated C (constructionDirection w m)).card = 3 * w.choose ((w - 1) / 2) := by
  classical
  let A := linePrefixes w
  let word (p : A × ZMod 3) : Word (w + m) :=
    Fin.append (fun i => prefixWord p.1.val i + p.2) (tag p.1)
  let i₀ : Fin w := ⟨0, hw⟩
  have hinj : Function.Injective word := by
    intro a b h
    have hs : a.1 = b.1 := tag.injective (funext fun i => by
      simpa [word] using congrFun h (Fin.natAdd w i))
    have hshift : a.2 = b.2 := by
      have hi := congrFun h (Fin.castAdd m i₀)
      simpa [word, hs] using hi
    exact Prod.ext hs hshift
  let C := (univ : Finset (A × ZMod 3)).map ⟨word, hinj⟩
  have htwo (a b c : A × ZMod 3) (hab : a.1 = b.1) (hbc : b.1 ≠ c.1) (hab' : a ≠ b) :
      ∃ i, word a i ≠ word b i ∧ word b i ≠ word c i ∧ word a i ≠ word c i := by
    have hs : a.2 ≠ b.2 := fun e => hab' (Prod.ext hab e)
    have hc : ∃ d : ZMod 3, d ≠ a.2 ∧ d ≠ b.2 :=
      (show ∀ x y : ZMod 3, x ≠ y → ∃ d, d ≠ x ∧ d ≠ y by decide) _ _ hs
    obtain ⟨d, hda, hdb⟩ := hc
    obtain ⟨i, hi⟩ := prefix_difference_surjective (fun e => hbc (hab.symm.trans e)) hw (d - c.2)
    refine ⟨Fin.castAdd m i, ?_⟩
    have he : prefixWord c.1.val i + c.2 = prefixWord a.1.val i + d := by
      linear_combination hi
    simp [word, ← hab, hs, he, hda.symm, hdb.symm]
  refine ⟨C, trifferent_of_separates ?_, ?_, ?_⟩
  · intro x hx y hy z hz hxy hyz hxz
    obtain ⟨a, _, rfl⟩ := mem_map.mp hx
    obtain ⟨b, _, rfl⟩ := mem_map.mp hy
    obtain ⟨c, _, rfl⟩ := mem_map.mp hz
    change word a ≠ word b at hxy
    change word b ≠ word c at hyz
    change word a ≠ word c at hxz
    change ∃ i, word a i ≠ word b i ∧ word b i ≠ word c i ∧ word a i ≠ word c i
    by_cases hab : a.1 = b.1
    · by_cases hbc : b.1 = c.1
      · refine ⟨Fin.castAdd m i₀, ?_⟩
        have hd {u v : A × ZMod 3} (h : u.1 = v.1) (h' : word u ≠ word v) : u.2 ≠ v.2 :=
          fun e => h' (congrArg word (Prod.ext h e))
        simp [word, ← hab, ← hbc, hd hab hxy, hd hbc hyz, hd (hab.trans hbc) hxz]
      · exact htwo a b c hab hbc (fun e => hxy (congrArg word e))
    · by_cases hbc : b.1 = c.1
      · obtain ⟨i, hi, hj, hk⟩ := htwo b c a hbc (fun h => hab (h.symm.trans hbc.symm))
          (fun e => hyz (congrArg word e))
        exact ⟨i, hk.symm, hi, hj.symm⟩
      · by_cases hac : a.1 = c.1
        · obtain ⟨i, hi, hj, hk⟩ := htwo a c b hac (fun h => hbc h.symm) (fun e => hxz (congrArg word e))
          exact ⟨i, hk, hj.symm, hi⟩
        · obtain ⟨i, hi, hj, hk⟩ := separates htag (mem_map_of_mem _ (mem_univ a.1))
            (mem_map_of_mem _ (mem_univ b.1)) (mem_map_of_mem _ (mem_univ c.1))
            (tag.injective.ne hab) (tag.injective.ne hbc) (tag.injective.ne hac)
          exact ⟨Fin.natAdd w i, by simpa [word] using ⟨hi, hj, hk⟩⟩
  · have he : wordSupport (constructionDirection w m) =
        (univ : Finset (Fin w)).map (Fin.castAddEmb m) := by
      ext i
      refine Fin.addCases ?_ ?_ i
      · intro j
        constructor
        · intro _
          exact mem_map_of_mem _ (mem_univ j)
        · intro _
          refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          change constructionDirection w m (Fin.castAdd m j) ≠ 0
          simpa [constructionDirection] using (one_ne_zero : (1 : ZMod 3) ≠ 0)
      · intro j
        constructor
        · intro h
          have h' := (mem_filter.mp h).2
          simp [constructionDirection] at h'
        · intro h
          obtain ⟨u, _, hu⟩ := mem_map.mp h
          have h' := congrArg Fin.val hu
          change u.val = w + j.val at h'
          omega
    rw [weight, he, card_map, card_univ, Fintype.card_fin]
  · have he : repeated C (constructionDirection w m) = C := by
      apply Subset.antisymm (filter_subset _ _)
      intro x hx
      obtain ⟨a, _, rfl⟩ := mem_map.mp hx
      refine mem_filter.mpr ⟨mem_map_of_mem _ (mem_univ a), ?_⟩
      have h : word a + constructionDirection w m = word (a.1, a.2 + 1) := by
        ext i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
          simp [word, constructionDirection, Pi.add_apply, add_assoc]
      change word a + constructionDirection w m ∈ C
      rw [h]
      exact mem_map_of_mem ⟨word, hinj⟩ (mem_univ (a.1, a.2 + 1))
    rw [he]
    have hc : C.card = (univ : Finset (A × ZMod 3)).card := card_map _
    rw [hc, card_univ, Fintype.card_prod, ZMod.card, Fintype.card_coe]
    simp [A, linePrefixes, mul_comm]

/-- A completely explicit suffix is obtained by using an ordered pair of
prefixes for each suffix coordinate. A smaller trifferent suffix can be used
in `repeated_card_construction`. -/
theorem repeated_card_construction_exists {w : ℕ} (hw : 0 < w) :
    ∃ m, ∃ C : Finset (Word (w + m)), Trifferent C ∧ weight (constructionDirection w m) = w ∧
      (repeated C (constructionDirection w m)).card = 3 * w.choose ((w - 1) / 2) := by
  classical
  let A := linePrefixes w
  let m := Fintype.card (A × A)
  let e : (A × A) ≃ Fin m := Fintype.equivFin _
  let tag (a : A) (i : Fin m) : ZMod 3 :=
    if a = (e.symm i).1 then 0 else if a = (e.symm i).2 then 1 else 2
  have ht : Function.Injective tag := by
    intro a b he
    by_contra h
    have hs := congrFun he (e (a, b))
    have hba : b ≠ a := fun e => h e.symm
    simp [tag, hba] at hs
  let f : A ↪ Word m := ⟨tag, ht⟩
  have hf : Trifferent ((univ : Finset A).map f) := by
    apply trifferent_of_separates
    intro x hx y hy z hz hxy hyz hxz
    obtain ⟨a, _, rfl⟩ := mem_map.mp hx
    obtain ⟨b, _, rfl⟩ := mem_map.mp hy
    obtain ⟨c, _, rfl⟩ := mem_map.mp hz
    have hba : b ≠ a := fun h => hxy (congrArg f h.symm)
    have hca : c ≠ a := fun h => hxz (congrArg f h.symm)
    have hcb : c ≠ b := fun h => hyz (congrArg f h.symm)
    refine ⟨e (a,b), ?_⟩
    change tag a _ ≠ tag b _ ∧ tag b _ ≠ tag c _ ∧ tag a _ ≠ tag c _
    simpa [tag, hba, hca, hcb] using
      (show (0 : ZMod 3) ≠ 1 ∧ (1 : ZMod 3) ≠ 2 ∧ (0 : ZMod 3) ≠ 2 by decide)
  exact ⟨m, repeated_card_construction hw f hf⟩

/-- Translate an affine parent to its direction subspace without changing the
code size or the frozen trifference condition. -/
theorem translate_to_linear_parent {n : ℕ} {C : Finset (Word n)}
    (hC : Trifferent C) (a : Word n) (V : Submodule (ZMod 3) (Word n))
    (hV : ∀ x ∈ C, x - a ∈ V) :
    ∃ D : Finset (Word n), D.card = C.card ∧ Trifferent D ∧ ∀ x ∈ D, x ∈ V := by
  let e := (Equiv.addRight (-a)).toEmbedding
  let D := C.map e
  have hf (x : Word n) : e x = x - a := by change x + -a = x - a; rw [sub_eq_add_neg]
  refine ⟨D, card_map e, trifferent_of_separates ?_, ?_⟩
  · intro x hx y hy z hz hxy hyz hxz
    obtain ⟨p, hp, rfl⟩ := mem_map.mp hx
    obtain ⟨q, hq, rfl⟩ := mem_map.mp hy
    obtain ⟨r, hr, rfl⟩ := mem_map.mp hz
    obtain ⟨i, hi, hj, hk⟩ := separates hC hp hq hr
      (fun h => hxy (congrArg e h)) (fun h => hyz (congrArg e h)) (fun h => hxz (congrArg e h))
    exact ⟨i, by simpa [hf, Pi.sub_apply] using And.intro hi (And.intro hj hk)⟩
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := mem_map.mp hx
    rw [hf]
    exact hV p hp

end InfoTheory.PaperProofs.TrifferentFourierLP
