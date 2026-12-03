import InfoTheory.Solutions.QuantumLdpcRateDistanceSupport.Shortening
import Mathlib.FieldTheory.Finite.Basic

namespace InfoTheory.Solutions.QuantumLdpcRateDistanceSupport

open scoped Classical

variable {ι K : Type*} [Fintype ι] [Field K]

/-- Multiplication of each block by a nonzero field scalar. -/
def scaleBlocks (a : ι → Kˣ) (v : ι → K) : ι → K :=
  fun i => (a i : K) * v i

@[simp] theorem blockSupport_scaleBlocks (a : ι → Kˣ) (v : ι → K) :
    blockSupport (scaleBlocks a v) = blockSupport v := by
  ext i
  simp [scaleBlocks, Units.ne_zero]

variable [Fintype K]

open Finset in
/-- The fiber over a word of the same support is a product of one copy of the unit group
for every zero block. This formula includes the all-zero vector. -/
theorem card_scaleBlocks_preimage (targets : Finset (ι → K)) (v : ι → K) :
    (univ.filter fun a : ι → Kˣ => scaleBlocks a v ∈ targets).card =
      (targets.filter fun u => blockSupport u = blockSupport v).card *
        (Fintype.card K - 1) ^ (Fintype.card ι - (blockSupport v).card) := by
  classical
  let J := blockSupport v
  let source := univ.filter fun a : ι → Kˣ => scaleBlocks a v ∈ targets
  let dest := targets.filter fun u => blockSupport u = J
  let f (a : source) : dest × (↥(Jᶜ) → Kˣ) :=
    (⟨scaleBlocks a.val v, by
      refine mem_filter.mpr ⟨(mem_filter.mp a.property).2, ?_⟩
      exact blockSupport_scaleBlocks _ _⟩, fun i => a.val i.val)
  have hf : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ J
    · have hv : v i ≠ 0 := mem_blockSupport.mp hi
      have hval := congrFun (congrArg (fun p : dest × (↥(Jᶜ) → Kˣ) => p.1.val) h) i
      exact Units.ext (mul_right_cancel₀ hv hval)
    · have hic : i ∈ Jᶜ := mem_compl.mpr hi
      exact congrFun (congrArg Prod.snd h) ⟨i, hic⟩
  have hs : Function.Surjective f := by
    rintro ⟨u, a⟩
    have hu : blockSupport u.val = J := (mem_filter.mp u.property).2
    let b : ι → Kˣ := fun i =>
      if hi : i ∈ J then
        Units.mk0 (u.val i / v i)
          (div_ne_zero (mem_blockSupport.mp (hu ▸ hi)) (mem_blockSupport.mp hi))
      else a ⟨i, mem_compl.mpr hi⟩
    have hbu : scaleBlocks b v = u.val := by
      funext i
      by_cases hi : i ∈ J
      · have hv : v i ≠ 0 := mem_blockSupport.mp hi
        simp [b, scaleBlocks, hi, div_mul_cancel₀ _ hv]
      · have hv : v i = 0 := by
          by_contra h; exact hi (mem_blockSupport.mpr h)
        have hz : u.val i = 0 := by
          by_contra h; exact hi (hu ▸ mem_blockSupport.mpr h)
        simp [scaleBlocks, hv, hz]
    have hb : b ∈ source := by
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [hbu]
      exact (mem_filter.mp u.property).1
    refine ⟨⟨b, hb⟩, Prod.ext (Subtype.ext hbu) ?_⟩
    funext i
    have hi : i.val ∉ J := mem_compl.mp i.property
    simp [f, b, hi]
  have hc := Fintype.card_congr (Equiv.ofBijective f ⟨hf, hs⟩)
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, Fintype.card_coe,
    Fintype.card_coe, Finset.card_compl, Fintype.card_units] at hc
  exact hc


/-- The sum of collision counts for a finite collection of test vectors. -/
noncomputable def scalarExclusionCount (tests targets : Finset (ι → K)) : ℕ :=
  ∑ v ∈ tests, (targets.filter fun u => blockSupport u = blockSupport v).card *
    (Fintype.card K - 1) ^ (Fintype.card ι - (blockSupport v).card)

private noncomputable def badScalings (tests targets : Finset (ι → K)) :
    Finset (ι → Kˣ) :=
  tests.biUnion fun v => Finset.univ.filter fun a => scaleBlocks a v ∈ targets

private theorem card_badScalings_le (tests targets : Finset (ι → K)) :
    (badScalings tests targets).card ≤ scalarExclusionCount tests targets := by
  classical
  calc
    (badScalings tests targets).card ≤
        ∑ v ∈ tests, (Finset.univ.filter fun a => scaleBlocks a v ∈ targets).card :=
      Finset.card_biUnion_le
    _ = scalarExclusionCount tests targets := by
      simp only [scalarExclusionCount, card_scaleBlocks_preimage]

/-- A direct count produces reciprocal block scalars that avoid both bad target sets.
The two sector maps use the same scalars; no independence of the sectors is needed. -/
theorem exists_reciprocal_scalars_avoiding
    (testsX testsZ targetsX targetsZ : Finset (ι → K))
    (h : scalarExclusionCount testsX targetsX + scalarExclusionCount testsZ targetsZ <
      (Fintype.card K - 1) ^ Fintype.card ι) :
    ∃ a : ι → Kˣ, (∀ v ∈ testsX, scaleBlocks a v ∉ targetsX) ∧
      (∀ v ∈ testsZ, scaleBlocks (fun i => (a i)⁻¹) v ∉ targetsZ) := by
  classical
  let inv : (ι → Kˣ) ≃ (ι → Kˣ) := (MulEquiv.inv (ι → Kˣ)).toEquiv
  let badX := badScalings testsX targetsX
  let badZ := (badScalings testsZ targetsZ).map inv.toEmbedding
  have hcard : (badX ∪ badZ).card < (Finset.univ : Finset (ι → Kˣ)).card := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_units]
    refine (Finset.card_union_le _ _).trans_lt ?_
    rw [show badZ.card = (badScalings testsZ targetsZ).card from Finset.card_map _]
    exact (Nat.add_le_add (card_badScalings_le _ _) (card_badScalings_le _ _)).trans_lt h
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  refine ⟨a, ?_, ?_⟩
  · intro v hv hbad
    exact ha (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hbad⟩⟩))
  · intro v hv hbad
    apply ha
    apply Finset.mem_union_right
    apply Finset.mem_map.mpr
    refine ⟨fun i => (a i)⁻¹, Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hbad⟩⟩, ?_⟩
    change (fun i => ((a i)⁻¹)⁻¹) = a
    simp

end InfoTheory.Solutions.QuantumLdpcRateDistanceSupport

#print axioms InfoTheory.Solutions.QuantumLdpcRateDistanceSupport.card_scaleBlocks_preimage
#print axioms InfoTheory.Solutions.QuantumLdpcRateDistanceSupport.exists_reciprocal_scalars_avoiding
