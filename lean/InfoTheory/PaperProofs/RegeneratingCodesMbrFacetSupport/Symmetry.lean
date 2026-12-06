import InfoTheory.Problems.RegeneratingCodesExactRepair
import Mathlib.Logic.Equiv.Fintype

open Finset
open scoped BigOperators

namespace InfoTheory.PaperProofs.RegeneratingCodesMbrFacet

/-- The rank axioms used below apply even when two labelled variables coincide. -/
structure Rank (V : Type) [DecidableEq V] where
  value : Finset V → ℝ
  empty : value ∅ = 0
  mono : Monotone value
  submod : ∀ A B, value (A ∪ B) + value (A ∩ B) ≤ value A + value B

namespace Rank

variable {V U : Type} [DecidableEq V] [DecidableEq U]

instance : CoeFun (Rank V) (fun _ => Finset V → ℝ) := ⟨Rank.value⟩

def cond (h : Rank V) (A C : Finset V) : ℝ := h (A ∪ C) - h C

def Determines (h : Rank V) (C A : Finset V) : Prop := h.cond A C = 0

theorem cond_mono (h : Rank V) {A C D : Finset V} (hCD : C ⊆ D) :
    h.cond A D ≤ h.cond A C := by
  have hs := h.submod (A ∪ C) D
  have hi := h.mono (show C ⊆ (A ∪ C) ∩ D from
    fun x hx => mem_inter.mpr ⟨mem_union_right _ hx, hCD hx⟩)
  have hu : (A ∪ C) ∪ D = A ∪ D := by
    rw [union_assoc, union_eq_right.mpr hCD]
  rw [hu] at hs
  unfold cond
  linarith

theorem cond_nonneg (h : Rank V) (A C : Finset V) : 0 ≤ h.cond A C :=
  sub_nonneg.mpr (h.mono (subset_union_right))

theorem determines_of_subset (h : Rank V) {A C : Finset V} (hs : A ⊆ C) :
    h.Determines C A := by
  simp [Determines, cond, union_eq_right.mpr hs]

theorem Determines.union_right {h : Rank V} {A B C : Finset V}
    (ha : h.Determines C A) (hb : h.Determines C B) : h.Determines C (A ∪ B) := by
  have hh := h.cond_mono (A := A) (C := C) (D := B ∪ C) subset_union_right
  have hn := h.cond_nonneg A (B ∪ C)
  simp only [Determines, cond, union_assoc] at *
  linarith

theorem Determines.mono_left {h : Rank V} {A C D : Finset V}
    (ha : h.Determines C A) (hs : C ⊆ D) : h.Determines D A :=
  le_antisymm ((h.cond_mono hs).trans_eq ha) (h.cond_nonneg _ _)

theorem Determines.mono_right {h : Rank V} {A B C : Finset V}
    (ha : h.Determines C A) (hs : B ⊆ A) : h.Determines C B := by
  have hh := h.mono (show B ∪ C ⊆ A ∪ C from union_subset_union hs (Subset.rfl))
  have hn := h.cond_nonneg B C
  unfold Determines cond at *
  linarith

theorem Determines.cond_le {h : Rank V} {A C D : Finset V}
    (hd : h.Determines C D) : h.cond A C ≤ h.cond A D := by
  have hu := (hd.mono_left (D := A ∪ C) subset_union_right)
  have hm := h.cond_mono (A := A) (C := D) (D := D ∪ C) subset_union_left
  unfold Determines cond at *
  rw [← union_assoc, union_comm A D, union_assoc] at hm
  rw [union_comm A D]
  linarith

theorem Determines.trans {h : Rank V} {A C D : Finset V}
    (hd : h.Determines C D) (ha : h.Determines D A) : h.Determines C A :=
  le_antisymm (hd.cond_le.trans_eq ha) (h.cond_nonneg _ _)

theorem Determines.biUnion {ι : Type} {h : Rank V} {C : Finset V}
    {s : Finset ι} {f : ι → Finset V}
    (hf : ∀ i ∈ s, h.Determines C (f i)) : h.Determines C (s.biUnion f) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Determines, cond]
  | @insert i s hi ih =>
    rw [biUnion_insert]
    exact (hf i (mem_insert_self _ _)).union_right
      (ih fun j hj => hf j (mem_insert_of_mem hj))

theorem determines_of_singletons {h : Rank V} {A C : Finset V}
    (ha : ∀ x ∈ A, h.Determines C {x}) : h.Determines C A := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [Determines, cond]
  | @insert x A hx ih =>
    have he : insert x A = {x} ∪ A := by simp
    rw [he]
    exact (ha x (mem_insert_self _ _)).union_right
      (ih fun i hi => ha i (mem_insert_of_mem hi))

theorem cond_union_le (h : Rank V) (A B C : Finset V) :
    h.cond (A ∪ B) C ≤ h.cond A C + h.cond B C := by
  have hh := h.cond_mono (A := A) (C := C) (D := B ∪ C) subset_union_right
  simp only [cond, union_assoc] at *
  linarith

theorem cond_biUnion_le {ι : Type} (h : Rank V) (s : Finset ι) (f : ι → Finset V)
    (C : Finset V) : h.cond (s.biUnion f) C ≤ ∑ i ∈ s, h.cond (f i) C := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cond]
  | @insert i s hi ih =>
    rw [biUnion_insert, sum_insert hi]
    exact (h.cond_union_le _ _ _).trans (add_le_add_right ih _)

def pull (h : Rank V) (f : U → V) : Rank U where
  value A := h (A.image f)
  empty := by simpa using h.empty
  mono := fun _ _ hs => h.mono (image_subset_image hs)
  submod A B := by
    have hi := h.mono (image_inter_subset f A B)
    have hs := h.submod (A.image f) (B.image f)
    rw [image_union]
    linarith

end Rank

/-- Storage and ordered helper-message labels on the same node set. -/
abbrev Label (ι : Type) := ι ⊕ (ι × ι)

def storage {ι : Type} [DecidableEq ι] (A : Finset ι) : Finset (Label ι) :=
  A.image Sum.inl

def fan {ι : Type} [DecidableEq ι] (i : ι) (A : Finset ι) : Finset (Label ι) :=
  A.image (fun j => Sum.inr (i, j))

def incoming {ι : Type} [DecidableEq ι] (j : ι) (A : Finset ι) : Finset (Label ι) :=
  A.image (fun i => Sum.inr (i, j))

def relabel {ι : Type} (p : Equiv.Perm ι) : Label ι → Label ι :=
  Sum.map p (Prod.map p p)

structure RepairRank (d k : ℕ) (α β : ℝ) where
  rank : Rank (Label (Fin (d + 1)))
  store_le : ∀ i, rank {Sum.inl i} ≤ α
  help_le : ∀ i j, i ≠ j → rank {Sum.inr (i, j)} ≤ β
  help : ∀ i j, i ≠ j → rank.Determines {Sum.inl i} {Sum.inr (i, j)}
  repair : ∀ j, rank.Determines (incoming j (univ.erase j)) {Sum.inl j}
  file_upper : ∀ A, rank A ≤ 1
  recover : ∀ A : Finset (Fin (d + 1)), A.card = k → rank (storage A) = 1

def RepairRank.Symmetric {d k : ℕ} {α β : ℝ} (R : RepairRank d k α β) : Prop :=
  ∀ (p : Equiv.Perm (Fin (d + 1))) A, R.rank (A.image (relabel p)) = R.rank A

private theorem storage_image {ι : Type} [DecidableEq ι] (p : Equiv.Perm ι)
    (A : Finset ι) : (storage A).image (relabel p) = storage (A.image p) := by
  simp [storage, image_image, relabel, Function.comp_def]

private theorem incoming_image {ι : Type} [DecidableEq ι] (p : Equiv.Perm ι)
    (j : ι) (A : Finset ι) :
    (incoming j A).image (relabel p) = incoming (p j) (A.image p) := by
  simp [incoming, image_image, relabel, Function.comp_def]

theorem fan_image {ι : Type} [DecidableEq ι] (p : Equiv.Perm ι)
    (i : ι) (A : Finset ι) :
    (fan i A).image (relabel p) = fan (p i) (A.image p) := by
  simp [fan, image_image, relabel, Function.comp_def]

private theorem erase_univ_image {ι : Type} [DecidableEq ι] [Fintype ι]
    (p : Equiv.Perm ι) (j : ι) : (univ.erase j).image p = univ.erase (p j) := by
  ext x
  simp only [mem_image, mem_erase, mem_univ, and_true]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact fun he => hi (p.injective he)
  · intro hx
    exact ⟨p.symm x, fun he => hx (by rw [← he, p.apply_symm_apply]), p.apply_symm_apply x⟩

noncomputable def averageRank {d : ℕ} (h : Rank (Label (Fin (d + 1)))) :
    Rank (Label (Fin (d + 1))) where
  value A := (∑ p : Equiv.Perm (Fin (d + 1)), h (A.image (relabel p))) /
    Fintype.card (Equiv.Perm (Fin (d + 1)))
  empty := by simp [h.empty]
  mono _ _ hs := div_le_div_of_nonneg_right (sum_le_sum fun _ _ =>
    h.mono (image_subset_image hs)) (by positivity)
  submod A B := by
    rw [← add_div, ← add_div, ← sum_add_distrib, ← sum_add_distrib]
    exact div_le_div_of_nonneg_right (sum_le_sum fun p _ =>
      (h.pull (relabel p)).submod A B) (by positivity)

theorem averageRank_invariant {d : ℕ} (h : Rank (Label (Fin (d + 1))))
    (p : Equiv.Perm (Fin (d + 1))) (A : Finset (Label (Fin (d + 1)))) :
    averageRank h (A.image (relabel p)) = averageRank h A := by
  classical
  change (∑ q : Equiv.Perm (Fin (d + 1)), h ((A.image (relabel p)).image (relabel q))) /
    _ = (∑ q : Equiv.Perm (Fin (d + 1)), h (A.image (relabel q))) / _
  congr 1
  refine Fintype.sum_bijective (fun q : Equiv.Perm (Fin (d + 1)) => p.trans q) ?_ _ _ ?_
  · exact ⟨fun q r he => by apply Equiv.ext; intro i; simpa using congrArg (fun e : Equiv.Perm _ => e (p.symm i)) he,
      fun q => ⟨p.symm.trans q, by ext i; simp⟩⟩
  · intro q
    rw [image_image]
    congr 2
    funext v
    cases v <;> rfl

private theorem average_le {d : ℕ} (h : Rank (Label (Fin (d + 1))))
    {A : Finset (Label (Fin (d + 1)))} {b : ℝ}
    (hb : ∀ p : Equiv.Perm (Fin (d + 1)), h (A.image (relabel p)) ≤ b) :
    averageRank h A ≤ b := by
  have hc : 0 < (Fintype.card (Equiv.Perm (Fin (d + 1))) : ℝ) := by positivity
  change _ / _ ≤ _
  apply (div_le_iff₀ hc).2
  simpa [mul_comm] using sum_le_sum (s := univ) (fun p _ => hb p)

private theorem average_determines {d : ℕ} (h : Rank (Label (Fin (d + 1))))
    {A C : Finset (Label (Fin (d + 1)))}
    (hd : ∀ p : Equiv.Perm (Fin (d + 1)),
      h.Determines (C.image (relabel p)) (A.image (relabel p))) :
    (averageRank h).Determines C A := by
  apply sub_eq_zero.mpr
  change (∑ p : Equiv.Perm (Fin (d + 1)), h ((A ∪ C).image (relabel p))) / _ =
    (∑ p : Equiv.Perm (Fin (d + 1)), h (C.image (relabel p))) / _
  congr 1
  apply sum_congr rfl
  intro p _
  rw [image_union]
  exact sub_eq_zero.mp (hd p)

noncomputable def RepairRank.average {d k : ℕ} {α β : ℝ} (R : RepairRank d k α β) :
    RepairRank d k α β where
  rank := averageRank R.rank
  store_le i := average_le _ (fun p => by simpa [relabel] using R.store_le (p i))
  help_le i j hij := average_le _ (fun p => by
    simpa [relabel] using R.help_le (p i) (p j) (p.injective.ne hij))
  help i j hij := average_determines _ (fun p => by
    simpa [relabel] using R.help (p i) (p j) (p.injective.ne hij))
  repair j := average_determines _ (fun p => by
    rw [incoming_image, erase_univ_image]
    simpa [relabel] using R.repair (p j))
  file_upper A := average_le _ (fun _ => R.file_upper _)
  recover A hA := by
    change (∑ p : Equiv.Perm (Fin (d + 1)), R.rank ((storage A).image (relabel p))) / _ = 1
    rw [sum_congr rfl (g := fun _ => (1 : ℝ)) (fun p _ => by
      rw [storage_image]
      exact R.recover _ ((card_image_of_injective _ p.injective).trans hA))]
    simp

theorem RepairRank.average_symmetric {d k : ℕ} {α β : ℝ} (R : RepairRank d k α β) :
    R.average.Symmetric := averageRank_invariant R.rank

open InfoTheory.Problems.RegeneratingCodesExactRepair in
theorem exists_symmetric_repairRank {n k d : ℕ} {α β : ℝ}
    (hdn : d < n) (h : InShannonRepairOuterBound n k d α β) :
    ∃ R : RepairRank d k α β, R.Symmetric := by
  classical
  obtain ⟨_, _, N, h, node, msg, ⟨h0, hm, hs⟩, hfile, hnode, hmsg, hdet, hrep, hrec⟩ := h
  let embed : Fin (d + 1) → Fin n := Fin.castLE (by omega)
  have he : Function.Injective embed := Fin.castLE_injective _
  let helpers (j : Fin (d + 1)) := (univ.erase j).image embed
  have hhelpers (j : Fin (d + 1)) : (helpers j).card = d := by
    simp [helpers, card_image_of_injective _ he, card_erase_of_mem (mem_univ j)]
  have hj (j : Fin (d + 1)) : embed j ∉ helpers j := by
    simp [helpers, mem_image, he.eq_iff]
  have hi (i j : Fin (d + 1)) (hne : i ≠ j) : embed i ∈ helpers j :=
    mem_image.mpr ⟨i, mem_erase.mpr ⟨hne, mem_univ i⟩, rfl⟩
  let label : Label (Fin (d + 1)) → Fin N :=
    Sum.elim (node ∘ embed) (fun ij =>
      if ij.1 = ij.2 then node (embed ij.1) else msg (embed ij.2) (helpers ij.2) (embed ij.1))
  let rank := (Rank.mk h h0 hm hs).pull label
  have hstored (A : Finset (Fin (d + 1))) :
      rank (storage A) = h ((A.image embed).image node) := by
    change h ((A.image Sum.inl).image label) = _
    rw [image_image, image_image]
    rfl
  let R : RepairRank d k α β :=
    { rank := rank
      store_le := fun i => by simpa [rank, Rank.pull, label] using hnode (embed i)
      help_le := fun i j hne => by
        simpa [rank, Rank.pull, label, hne] using
          hmsg (embed j) (helpers j) (embed i) (hj j) (hhelpers j) (hi i j hne)
      help := fun i j hne => by
        apply sub_eq_zero.mpr
        simpa [rank, Rank.pull, label, hne, Finset.pair_comm] using
          hdet (embed j) (helpers j) (embed i) (hj j) (hhelpers j) (hi i j hne)
      repair := fun j => by
        apply sub_eq_zero.mpr
        change h (({Sum.inl j} ∪ incoming j (univ.erase j)).image label) =
          h ((incoming j (univ.erase j)).image label)
        have hh : (incoming j (univ.erase j)).image label =
            (helpers j).image (msg (embed j) (helpers j)) := by
          simp only [incoming, helpers, image_image]
          apply image_congr
          intro i hi
          simp [Function.comp_def, label, helpers, (mem_erase.mp hi).1]
        rw [image_union, hh]
        simpa [label] using hrep (embed j) (helpers j) (hj j) (hhelpers j)
      file_upper := fun A => by
        change h (A.image label) ≤ 1
        let H := Rank.mk h h0 hm hs
        let C := univ.image node
        have hd : H.Determines C (A.image label) := by
          apply Rank.determines_of_singletons
          intro x hx
          obtain ⟨v, _, rfl⟩ := mem_image.mp hx
          have hn (i : Fin n) : ({node i} : Finset (Fin N)) ⊆ C :=
            singleton_subset_iff.mpr (mem_image.mpr ⟨i, mem_univ _, rfl⟩)
          cases v with
          | inl i => exact H.determines_of_subset (hn (embed i))
          | inr ij =>
            by_cases hij : ij.1 = ij.2
            · simpa [label, hij] using H.determines_of_subset (hn (embed ij.1))
            · simp only [label, Sum.elim_inr, ite_eq_right hij]
              apply Rank.Determines.mono_left _ (hn (embed ij.1))
              apply sub_eq_zero.mpr
              simpa [H, union_comm] using hdet (embed ij.2) (helpers ij.2) (embed ij.1)
                (hj _) (hhelpers _) (hi _ _ hij)
        have hAC := hm _ _ (subset_union_left : A.image label ⊆ A.image label ∪ C)
        have hEq : h (A.image label ∪ C) = h C := sub_eq_zero.mp hd
        rwa [hEq, hfile] at hAC
      recover := fun A ha => by
        rw [hstored]
        apply le_antisymm
        · rw [← hfile]
          exact hm _ _ (image_subset_image (subset_univ _))
        · exact hrec _ ((card_image_of_injective _ he).trans ha) }
  exact ⟨R.average, R.average_symmetric⟩

end InfoTheory.PaperProofs.RegeneratingCodesMbrFacet
