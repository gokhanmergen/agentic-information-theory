import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

namespace InfoTheory.Solutions.QuantumLdpcRateDistanceSupport

open scoped Classical

variable {ι A : Type*} [Fintype ι] [AddCommGroup A]

/-- The blocks where a vector is nonzero. -/
noncomputable def blockSupport (v : ι → A) : Finset ι := by
  classical
  exact Finset.univ.filter fun i => v i ≠ 0

@[simp] theorem mem_blockSupport {v : ι → A} {i : ι} :
    i ∈ blockSupport v ↔ v i ≠ 0 := by
  classical
  simp [blockSupport]

/-- If all normalizers of block weight below `d` are stabilizers, the
normalizers supported in `J` have at most as many vectors in each restriction
fiber as there are low-weight stabilizers, provided fewer than `d` blocks of
`J` are outside the restriction set `I`. -/
theorem supportedNormalizers_card_le [DecidableEq ι] [Fintype A]
    (normalizer stabilizer : AddSubgroup (ι → A))
    (J I : Finset ι) (d : ℕ) (hI : (J \ I).card < d)
    (hshort : ∀ u ∈ normalizer, (blockSupport u).card < d → u ∈ stabilizer) :
    (Finset.univ.filter fun u => u ∈ normalizer ∧ blockSupport u ⊆ J).card ≤
      Fintype.card A ^ I.card *
        (Finset.univ.filter fun u => u ∈ stabilizer ∧ (blockSupport u).card < d).card := by
  classical
  let C : Finset (ι → A) :=
    Finset.univ.filter fun u => u ∈ normalizer ∧ blockSupport u ⊆ J
  let L : Finset (ι → A) :=
    Finset.univ.filter fun u => u ∈ stabilizer ∧ (blockSupport u).card < d
  let restrict (u : ι → A) : I → A := fun i => u i
  change C.card ≤ Fintype.card A ^ I.card * L.card
  have hcount (y : I → A) : (C.filter fun u => restrict u = y).card ≤ L.card := by
    by_cases hne : (C.filter fun u => restrict u = y).Nonempty
    · obtain ⟨r, hr⟩ := hne
      have hr' : (r ∈ normalizer ∧ blockSupport r ⊆ J) ∧ restrict r = y := by
        simpa [C] using hr
      refine Finset.card_le_card_of_injOn (fun u => u - r) ?_ ?_
      · intro u hu
        have hu' : (u ∈ normalizer ∧ blockSupport u ⊆ J) ∧ restrict u = y := by
          simpa [C] using hu
        have hdifference : u - r ∈ normalizer := normalizer.sub_mem hu'.1.1 hr'.1.1
        have hsupport : blockSupport (u - r) ⊆ J \ I := by
          intro i hi
          have hne : (u - r) i ≠ 0 := mem_blockSupport.mp hi
          change u i - r i ≠ 0 at hne
          refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
          · by_contra hin
            have hu_zero : u i = 0 :=
              not_not.mp fun h => hin (hu'.1.2 (mem_blockSupport.mpr h))
            have hr_zero : r i = 0 :=
              not_not.mp fun h => hin (hr'.1.2 (mem_blockSupport.mpr h))
            exact hne (by simp [hu_zero, hr_zero])
          · intro hin
            have hsame : u i = r i := congrFun (hu'.2.trans hr'.2.symm) ⟨i, hin⟩
            exact hne (sub_eq_zero.mpr hsame)
        have hw := (Finset.card_le_card hsupport).trans_lt hI
        simpa [L] using And.intro (hshort (u - r) hdifference hw) hw
      · intro u _ v _ huv
        simpa only [sub_add_cancel] using congrArg (fun a : ι → A => a + r) huv
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp
  calc
    C.card = ∑ y : I → A, (C.filter fun u => restrict u = y).card :=
      Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _
    _ ≤ ∑ _y : I → A, L.card := Finset.sum_le_sum fun y _ => hcount y
    _ = Fintype.card A ^ I.card * L.card := by
      rw [Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul,
        Fintype.card_fun, Fintype.card_coe]

/-- The exact-support count used when dividing by the size of a block orbit. -/
theorem exactSupportNormalizers_card_le [DecidableEq ι] [Fintype A]
    (normalizer stabilizer : AddSubgroup (ι → A))
    (J : Finset ι) (d : ℕ) (hd : 0 < d)
    (hshort : ∀ u ∈ normalizer, (blockSupport u).card < d → u ∈ stabilizer) :
    (Finset.univ.filter fun u => u ∈ normalizer ∧ blockSupport u = J).card ≤
      Fintype.card A ^ (J.card + 1 - d) *
        (Finset.univ.filter fun u => u ∈ stabilizer ∧ (blockSupport u).card < d).card := by
  classical
  obtain ⟨I, hIJ, hI⟩ :=
    Finset.exists_subset_card_eq (by omega : J.card + 1 - d ≤ J.card)
  have hleft : (J \ I).card < d := by
    rw [Finset.card_sdiff_of_subset hIJ, hI]
    omega
  have hsupported := supportedNormalizers_card_le normalizer stabilizer J I d hleft hshort
  rw [hI] at hsupported
  apply le_trans _ hsupported
  apply Finset.card_le_card
  intro u hu
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
  exact ⟨hu.1, hu.2.subset⟩

end InfoTheory.Solutions.QuantumLdpcRateDistanceSupport
