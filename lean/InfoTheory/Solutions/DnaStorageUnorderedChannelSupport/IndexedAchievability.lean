import InfoTheory.Solutions.DnaStorageUnorderedChannelSupport.IndexedOuterCode
import InfoTheory.Solutions.DnaStorageUnorderedChannelSupport.TaggedSplit

/-!
# From a finite indexed inner code to a frozen-channel code

The expected number of wrong inner decisions is at most the strand count
times the maximal inner error. The outer code needs no independence
assumption beyond the frozen strand law's marginals.
-/

open scoped BigOperators

namespace InfoTheory.Solutions.DnaStorageUnorderedChannel

private theorem weighted_coordinate_sum {Y : Type*} [Fintype Y] {M : ℕ}
    (P : Fin M → ProbDist Y) (j : Fin M) (f : Y → ℝ) :
    (∑ y : Fin M → Y, (∏ i, (P i).pmf (y i)) * f (y j)) =
      ∑ z, (P j).pmf z * f z := by
  classical
  let r (i : Fin M) (z : Y) := if i = j then (P i).pmf z * f z else (P i).pmf z
  have hpoint (y : Fin M → Y) :
      (∏ i, (P i).pmf (y i)) * f (y j) = ∏ i, r i (y i) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun i => (P i).pmf (y i)) (Finset.mem_univ j),
      ← Finset.mul_prod_erase Finset.univ (fun i => r i (y i)) (Finset.mem_univ j)]
    have hrest : (∏ i ∈ Finset.univ.erase j, r i (y i)) =
        ∏ i ∈ Finset.univ.erase j, (P i).pmf (y i) :=
      Finset.prod_congr rfl fun i hi => by simp [r, (Finset.mem_erase.mp hi).1]
    rw [hrest]
    simp only [r, ite_true]
    ring
  simp_rw [hpoint]
  rw [← Fintype.prod_sum r, ← Finset.mul_prod_erase Finset.univ (fun i => ∑ z, r i z)
    (Finset.mem_univ j)]
  have hone : (∏ i ∈ Finset.univ.erase j, ∑ z, r i z) = 1 :=
    Finset.prod_eq_one fun i hi => by simp [r, (Finset.mem_erase.mp hi).1, (P i).sum_one]
  rw [hone, mul_one]
  simp [r]

/-- Finite indexed achievability with the exact permutation constraint
and the exact deletion probability of the frozen model. -/
theorem exists_indexedDeletionCode {d : ℝ} (hd₀ : 0 ≤ d) (hd₁ : d ≤ 1)
    {M L q K t : ℕ} (hK : 0 < K) (hq : 0 < q)
    (hsize : K * (∑ j ∈ Finset.range (4 * t + 1), M.choose j * (q - 1) ^ j) ≤ q ^ M)
    (innerEnc : Fin M × Fin q → Fin L → Bool) (innerDec : Trace L → Fin M × Fin q)
    {ε : ℝ} (hin : ∀ a, (∑ z : Trace L, if innerDec z ≠ a then
      deletionProb d (List.ofFn (innerEnc a)) (traceList z) else 0) ≤ ε) :
    ∃ (enc : Fin K → Fin M → Fin L → Bool) (dec : (Fin M → Trace L) → Fin K),
      (∀ σ : Equiv.Perm (Fin M), ∀ y, dec (y ∘ σ) = dec y) ∧
      (∀ k, (∑ y : Fin M → Trace L, if dec y ≠ k then
        ∏ j, deletionProb d (List.ofFn (enc k j)) (traceList (y j)) else 0)
          ≤ (M : ℝ) * ε / ((t : ℝ) + 1)) := by
  classical
  obtain ⟨outer, decOuter, hperm, hdec⟩ := exists_permutationInvariant_indexedDecoder hK hq hsize
  let enc (k : Fin K) (j : Fin M) := innerEnc (j, outer k j)
  let dec (y : Fin M → Trace L) := decOuter (innerDec ∘ y)
  refine ⟨enc, dec, fun σ y => hperm σ (innerDec ∘ y), fun k => ?_⟩
  let W := deletionDMC d hd₀ hd₁ L
  let P (j : Fin M) : ProbDist (Trace L) := ⟨W.trans (enc k j), W.nonneg _, W.sum_one _⟩
  let f (j : Fin M) (z : Trace L) : ℝ := if innerDec z ≠ (j, outer k j) then 1 else 0
  let w (y : Fin M → Trace L) := ∏ j, (P j).pmf (y j)
  let nbad (y : Fin M → Trace L) :=
    (Finset.univ.filter (fun j => innerDec (y j) ≠ (j, outer k j))).card
  have hf (y) : (nbad y : ℝ) = ∑ j, f j (y j) := by
    simp only [nbad, f, ← Finset.sum_filter]
    simp
  have hb (y) : (if dec y ≠ k then w y else 0) ≤
      w y * (∑ j, f j (y j)) / ((t : ℝ) + 1) := by
    have hden : 0 < (t : ℝ) + 1 := by positivity
    have hw : 0 ≤ w y := Finset.prod_nonneg fun j _ => (P j).nonneg _
    rw [← hf]
    split_ifs with hy
    · have ht : t < nbad y := lt_of_not_ge (fun ht => hy (hdec k (innerDec ∘ y) ht))
      have ht' : (t : ℝ) + 1 ≤ nbad y := by exact_mod_cast ht
      exact (le_div_iff₀ hden).2 (mul_le_mul_of_nonneg_left ht' hw)
    · positivity
  change (∑ y, if dec y ≠ k then w y else 0) ≤ _
  calc
    _ ≤ ∑ y, w y * (∑ j, f j (y j)) / ((t : ℝ) + 1) :=
      Finset.sum_le_sum fun y _ => hb y
    _ = (∑ j, ∑ z, (P j).pmf z * f j z) / ((t : ℝ) + 1) := by
      rw [← Finset.sum_div]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      congr 1
      exact Finset.sum_congr rfl fun j _ => weighted_coordinate_sum P j (f j)
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      have hsingle (j : Fin M) : (∑ z, (P j).pmf z * f j z) ≤ ε := by
        simpa [f, mul_ite, P, W, enc, deletionDMC, traceList] using hin (j, outer k j)
      exact (Finset.sum_le_sum fun j _ => hsingle j).trans_eq (by simp)

run_cmd do
  let decl := ``exists_indexedDeletionCode
  let extra := (← Lean.collectAxioms decl).filter
    fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.DnaStorageUnorderedChannel
