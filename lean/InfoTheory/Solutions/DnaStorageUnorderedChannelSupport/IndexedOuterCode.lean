import InfoTheory.Solutions.DnaStorageUnorderedChannelSupport.IndexedDecoding
import InfoTheory.Known.Coding

/-!
# Finite outer coding for indexed strand decisions

A distance-(4t+1) outer code corrects (t) inner decoding errors after
index collisions and missing strands are resolved.
-/

open scoped BigOperators

namespace InfoTheory.Solutions.DnaStorageUnorderedChannel

/-- A Gilbert–Varshamov outer code, restricted to exactly (K) messages. -/
theorem exists_indexedOuterCode {M q K t : ℕ} (hK : 0 < K)
    (hsize : K * (∑ j ∈ Finset.range (4 * t + 1), M.choose j * (q - 1) ^ j) ≤ q ^ M) :
    ∃ (enc : Fin K → Fin M → Fin q) (dec : (Fin M → Fin q) → Fin K),
      ∀ k z, hammingDistVec (enc k) z ≤ 2 * t → dec z = k := by
  classical
  let d := 4 * t + 1
  let V := ∑ j ∈ Finset.range d, M.choose j * (q - 1) ^ j
  have hV : 0 < V := by
    have h := Finset.single_le_sum (s := Finset.range d)
      (f := fun j => M.choose j * (q - 1) ^ j) (a := 0)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (show 0 < d by dsimp [d]; omega))
    have : 1 ≤ V := by simpa [V] using h
    omega
  have hgv : q ^ M ≤ maxCodeSize q M d * V :=
    Known.gilbert_varshamov_bound (show 1 ≤ d by dsimp [d]; omega)
  have hK' : K ≤ maxCodeSize q M d := le_of_not_gt fun hk =>
    (Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_right hk hV)) (hsize.trans hgv)
  obtain ⟨C, hC, hc⟩ := Known.le_maxCodeSize_iff.mp hK'
  let e : C ≃ Fin K := Fintype.equivFinOfCardEq (by simpa using hc)
  let enc (k : Fin K) : Fin M → Fin q := e.symm k
  have h_unique (z : Fin M → Fin q) (k k' : Fin K)
      (hz : hammingDistVec (enc k) z ≤ 2 * t)
      (hz' : hammingDistVec (enc k') z ≤ 2 * t) : k = k' := by
    by_contra hk
    have hne : enc k ≠ enc k' := fun he => hk (e.symm.injective (Subtype.ext he))
    have hsep := hC _ (e.symm k).2 _ (e.symm k').2 hne
    have htri := Bridge.hammingDistVec_triangle (enc k) z (enc k')
    rw [Bridge.hammingDistVec_comm z (enc k')] at htri
    change 4 * t + 1 ≤ hammingDistVec (enc k) (enc k') at hsep
    omega
  let dec (z : Fin M → Fin q) : Fin K :=
    if h : ∃ k, hammingDistVec (enc k) z ≤ 2 * t then Classical.choose h else ⟨0, hK⟩
  refine ⟨enc, dec, fun k z hz => ?_⟩
  have hex : ∃ j, hammingDistVec (enc j) z ≤ 2 * t := ⟨k, hz⟩
  rw [show dec z = Classical.choose hex from dite_eq_left hex]
  exact h_unique z _ _ (Classical.choose_spec hex) hz

/-- The outer decoder sees an invariant payload tuple and succeeds whenever
at most (t) inner decoder outputs are wrong. -/
theorem exists_permutationInvariant_indexedDecoder {M q K t : ℕ} (hK : 0 < K)
    (hq : 0 < q)
    (hsize : K * (∑ j ∈ Finset.range (4 * t + 1), M.choose j * (q - 1) ^ j) ≤ q ^ M) :
    ∃ (enc : Fin K → Fin M → Fin q) (dec : (Fin M → Fin M × Fin q) → Fin K),
      (∀ σ : Fin M ≃ Fin M, ∀ u, dec (fun j => u (σ j)) = dec u) ∧
      ∀ k u, (Finset.univ.filter (fun j => u j ≠ (j, enc k j))).card ≤ t → dec u = k := by
  classical
  let fallback : Fin q := ⟨0, hq⟩
  obtain ⟨enc, dec, hdec⟩ := exists_indexedOuterCode hK hsize
  refine ⟨enc, fun u => dec (indexedPayload fallback u), ?_, ?_⟩
  · intro σ u
    exact congrArg dec (indexedPayload_reindex fallback u σ)
  · intro k u h
    apply hdec
    rw [Bridge.hammingDistVec_comm]
    exact (indexedPayload_error_count fallback (enc k) u).trans (Nat.mul_le_mul_left 2 h)

run_cmd do
  for decl in [``exists_indexedOuterCode, ``exists_permutationInvariant_indexedDecoder] do
    let extra := (← Lean.collectAxioms decl).filter
      fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.DnaStorageUnorderedChannel
