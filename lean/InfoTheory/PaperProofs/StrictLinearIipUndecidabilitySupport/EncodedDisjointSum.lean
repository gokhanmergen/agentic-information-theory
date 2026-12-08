import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.IntegerCompiler
import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.Disjoint
import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.Decisions

/-! The computed bit-mask disjoint sum realizes the entropy restriction formula. -/

namespace InfoTheory.PaperProofs.StrictLinearIipUndecidability

open InfoTheory.Problems.LinearInformationInequalityDecidability
open scoped BigOperators

private theorem arity_joinCodes (c d : IneqCode) : (joinCodes c d).arity = c.arity + d.arity := by
  unfold joinCodes compileTerms IneqCode.table IneqCode.arity
  omega

private def leftBlock (c d : IneqCode) : Fin c.arity ↪ Fin (joinCodes c d).arity where
  toFun i := ⟨i.1, by rw [arity_joinCodes]; exact i.2.trans_le (Nat.le_add_right _ _)⟩
  inj' _ _ he := Fin.ext (congrArg (fun z : Fin (joinCodes c d).arity => z.val) he)

private def rightBlock (c d : IneqCode) : Fin d.arity ↪ Fin (joinCodes c d).arity where
  toFun i := ⟨c.arity + i.1, by rw [arity_joinCodes]; exact Nat.add_lt_add_left i.2 _⟩
  inj' _ _ he := Fin.ext (Nat.add_left_cancel (congrArg Fin.val he))

private theorem maskSubset_leftBlock (c d : IneqCode) {m : ℕ} (hm : m < 2 ^ c.arity) :
    (maskSubset c.arity m).map (leftBlock c d) = maskSubset (joinCodes c d).arity m := by
  ext z
  simp only [Finset.mem_map, maskSubset, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact hi
  · intro hz
    have hl : z.1 < c.arity := by
      by_contra! hn
      have hmul : 2 ^ c.arity ≤ 2 ^ z.1 := Nat.pow_le_pow_right (by decide) hn
      have hfalse := Nat.testBit_lt_two_pow (hm.trans_le hmul)
      simp [hfalse] at hz
    exact ⟨⟨z.1, hl⟩, hz, Fin.ext rfl⟩

private theorem maskSubset_rightBlock (c d : IneqCode) (m : ℕ) :
    (maskSubset d.arity m).map (rightBlock c d) =
      maskSubset (joinCodes c d).arity (2 ^ c.arity * m) := by
  ext z
  simp only [Finset.mem_map, maskSubset, Finset.mem_filter, Finset.mem_univ, true_and,
    Nat.testBit_two_pow_mul, Bool.and_eq_true, decide_eq_true_eq, ge_iff_le]
  constructor
  · rintro ⟨i, hi, rfl⟩
    change c.arity ≤ c.arity + i.1 ∧ m.testBit (c.arity + i.1 - c.arity) = true
    simpa using hi
  · rintro ⟨hz, hm⟩
    have hi : z.1 - c.arity < d.arity := by
      have hsize := z.2.trans_le (le_of_eq (arity_joinCodes c d))
      omega
    exact ⟨⟨z.1 - c.arity, hi⟩, hm, Fin.ext (Nat.add_sub_of_le hz)⟩

private theorem sum_termsOf {A : Type*} [AddCommMonoid A] (c : IneqCode) (f : IntegerTerm → A) :
    ((termsOf c).map f).sum = ∑ m : Fin (2 ^ c.arity), f (m.1, c.atMask m.1) := by
  have h : (List.finRange (2 ^ c.arity)).map Fin.val = List.range (2 ^ c.arity) := by
    apply List.ext_getElem
    · simp
    · simp
  rw [termsOf, ← h, List.map_map, List.map_map, ← List.ofFn_eq_map, List.sum_ofFn]
  rfl

/-- Summands evaluate on the corresponding coordinate restrictions. -/
theorem evaluate_joinCodes (c d : IneqCode) (h : Vector (joinCodes c d).arity) :
    (joinCodes c d).evaluate h =
      c.evaluate (restrictVector (leftBlock c d) h) +
      d.evaluate (restrictVector (rightBlock c d) h) := by
  have hb : 2 ^ (joinCodes c d).arity = 2 ^ c.arity * 2 ^ d.arity := by
    rw [arity_joinCodes, pow_add]
  unfold joinCodes at ⊢
  rw [evaluate_compileTerms]
  · simp only [List.map_append, List.sum_append, List.map_map]
    rw [sum_termsOf, sum_termsOf]
    unfold IneqCode.evaluate restrictVector
    congr 1
    · apply Finset.sum_congr rfl
      intro m _
      rw [maskSubset_leftBlock c d m.2]
      rfl
    · apply Finset.sum_congr rfl
      intro m _
      rw [maskSubset_rightBlock c d]
      rfl
  · intro t ht
    rw [List.mem_append] at ht
    rcases ht with hl | hr
    · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hl
      change m < 2 ^ (joinCodes c d).arity
      refine (List.mem_range.mp hm).trans_le ?_
      rw [hb]
      exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ht
      change 2 ^ c.arity * m < 2 ^ (joinCodes c d).arity
      rw [hb]
      exact Nat.mul_lt_mul_of_pos_left (List.mem_range.mp hm) (Nat.two_pow_pos _)

private def blockSize (c d : IneqCode) : Bool → ℕ
  | false => c.arity
  | true => d.arity

private noncomputable def blockCoeffs (c d : IneqCode) : (i : Bool) → Vector (blockSize c d i)
  | false => c.vector
  | true => d.vector

private def fromBlock (c d : IneqCode) : (Σ i, Fin (blockSize c d i)) → Fin (joinCodes c d).arity
  | ⟨false, i⟩ => leftBlock c d i
  | ⟨true, i⟩ => rightBlock c d i

private theorem fromBlock_bijective (c d : IneqCode) : Function.Bijective (fromBlock c d) := by
  constructor
  · rintro ⟨i, x⟩ ⟨j, y⟩ h
    cases i <;> cases j
    · exact congrArg (Sigma.mk false) ((leftBlock c d).injective h)
    · have he : x.1 = c.arity + y.1 := congrArg Fin.val h
      have hx : x.1 < c.arity := x.2
      omega
    · have he : c.arity + x.1 = y.1 := congrArg Fin.val h
      have hy : y.1 < c.arity := y.2
      omega
    · exact congrArg (Sigma.mk true) ((rightBlock c d).injective h)
  · intro z
    by_cases hz : z.1 < c.arity
    · exact ⟨⟨false, ⟨z.1, hz⟩⟩, Fin.ext rfl⟩
    · have hi : z.1 - c.arity < d.arity := by
        have hsize := z.2.trans_le (le_of_eq (arity_joinCodes c d))
        omega
      exact ⟨⟨true, ⟨z.1 - c.arity, hi⟩⟩, Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_gt hz))⟩

private noncomputable def partition (c d : IneqCode) :
    Fin (joinCodes c d).arity ≃ Σ i, Fin (blockSize c d i) :=
  (Equiv.ofBijective _ (fromBlock_bijective c d)).symm

private theorem leftBlock_partition (c d : IneqCode) :
    block (partition c d) false = leftBlock c d := by
  ext i
  rfl

private theorem rightBlock_partition (c d : IneqCode) :
    block (partition c d) true = rightBlock c d := by
  ext i
  rfl

private theorem vector_joinCodes (c d : IneqCode) :
    (joinCodes c d).vector = disjointCoeffs (partition c d) (blockCoeffs c d) := by
  classical
  ext S
  let point : Vector (joinCodes c d).arity := fun T => if T = S then 1 else 0
  have hpair (v : Vector (joinCodes c d).arity) : pairing v point = v S := by
    simp [pairing, point, mul_ite]
  rw [← hpair (joinCodes c d).vector, ← hpair (disjointCoeffs (partition c d) (blockCoeffs c d)),
    IneqCode.pairing_vector, evaluate_joinCodes, pairing_disjointCoeffs]
  simp [leftBlock_partition, rightBlock_partition, blockCoeffs, add_comm]
  exact congrArg₂ (· + ·) (c.pairing_vector _).symm (d.pairing_vector _).symm

theorem joinCodes_shannon {c d : IneqCode} (hc : IsShannonCode c) (hd : IsShannonCode d) :
    IsShannonCode (joinCodes c d) := by
  unfold IsShannonCode
  rw [vector_joinCodes]
  apply disjointCoeffs_shannon
  intro i
  cases i
  · exact hc
  · exact hd

theorem joinCodes_strict {c d : IneqCode} (hc : IsShannonCode c) (hd : IsShannonCode d) :
    SIIP (joinCodes c d) ↔ SIIP c ∧ SIIP d := by
  simp only [SIIP_iff_interior, vector_joinCodes]
  rw [interior_disjointCoeffs (Nat.succ_pos _) (fun i => by cases i <;> exact Nat.succ_pos _)]
  · constructor
    · exact fun h => ⟨h false, h true⟩
    · intro h i
      cases i
      · exact h.1
      · exact h.2
  · intro i
    cases i
    · exact shannonDual_subset_dual _ hc
    · exact shannonDual_subset_dual _ hd

end InfoTheory.PaperProofs.StrictLinearIipUndecidability

run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for theoremName in [
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.evaluate_joinCodes,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.joinCodes_shannon,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.joinCodes_strict] do
    for axiomName in ← Lean.collectAxioms theoremName do
      unless allowed.contains axiomName do
        throwError "Non-standard axiom {axiomName} in {theoremName}"
