import InfoTheory.Bridge.ContinuityAndShearer
import InfoTheory.Known.EntropyRegion

/-! Zhang–Yeung for four blocks of any finite entropy vector. -/

namespace InfoTheory.PaperProofs.StrictLinearIipUndecidability

open InfoTheory.Bridge InfoTheory.Known
open ProbDist

/-- The union of a selection of four labelled blocks. -/
def blockUnion {n : ℕ} (blocks : Fin 4 → Finset (Fin n))
    (S : Finset (Fin 4)) : Finset (Fin n) :=
  S.biUnion blocks

/-- The Zhang–Yeung linear form on `(A,B,C,D)`. -/
noncomputable def zhangYeung {n : ℕ} (h : Finset (Fin n) → ℝ)
    (A B C D : Finset (Fin n)) : ℝ :=
  let I (X Y : Finset (Fin n)) := h X + h Y - h (X ∪ Y)
  let cI (X Y Z : Finset (Fin n)) := h (X ∪ Z) + h (Y ∪ Z) - h (X ∪ Y ∪ Z) - h Z
  I A B + I A (C ∪ D) + 3 * cI C D A + cI C D B - 2 * I C D

private theorem grouped_subsetEntropy {n k : ℕ} (P : ProbDist (Fin n → Fin k))
    (blocks : Fin 4 → Finset (Fin n)) (S : Finset (Fin 4)) :
    subsetEntropy (P.map fun (x : Fin n → Fin k) (j : Fin 4) (i : blocks j) => x i)
        S = subsetEntropyVec P (blockUnion blocks S) := by
  classical
  unfold subsetEntropy subsetEntropyVec
  rw [map_comp_eq]
  symm
  apply MapEntropy.entropy_map_eq_of_ker
  intro x y
  constructor
  · intro heq
    funext i
    obtain ⟨j, hj, hij⟩ := Finset.mem_biUnion.mp i.property
    exact congrFun (congrFun heq ⟨j, hj⟩) ⟨i, hij⟩
  · intro heq
    funext j i
    exact congrFun heq ⟨i, Finset.mem_biUnion.mpr ⟨j, j.property, i.property⟩⟩

/-- Zhang–Yeung on four specified blocks of any entropic vector. -/
theorem zhangYeung_entropic_blocks {n : ℕ} {h : Finset (Fin n) → ℝ}
    (hh : IsEntropicVector n h) (blocks : Fin 4 → Finset (Fin n)) :
    0 ≤ zhangYeung h (blocks 0) (blocks 1) (blocks 2) (blocks 3) := by
  obtain ⟨k, P, hP⟩ := hh
  have hzy := zhang_yeung_subsetEntropy
    (P.map fun (x : Fin n → Fin k) (j : Fin 4) (i : blocks j) => x i)
  dsimp only at hzy
  simp only [grouped_subsetEntropy, ← hP, blockUnion, Finset.union_biUnion,
    Finset.biUnion_insert, Finset.singleton_biUnion] at hzy
  dsimp only [zhangYeung]
  linarith only [hzy]

/-- Zhang–Yeung on four specified blocks extends to the frozen almost-entropic cone. -/
theorem zhangYeung_almostEntropic_blocks {n : ℕ} {h : Finset (Fin n) → ℝ}
    (hh : InAlmostEntropicCone n h) (blocks : Fin 4 → Finset (Fin n)) :
    0 ≤ zhangYeung h (blocks 0) (blocks 1) (blocks 2) (blocks 3) := by
  have hmem : h ∈ closure {g : Finset (Fin n) → ℝ | IsEntropicVector n g} := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨g, hg, hd⟩ := hh ε hε
    refine ⟨g, hg, ?_⟩
    exact (dist_pi_lt_iff hε).2 fun S => by simpa [Real.dist_eq] using hd S
  let f : (Finset (Fin n) → ℝ) → ℝ :=
    fun g => zhangYeung g (blocks 0) (blocks 1) (blocks 2) (blocks 3)
  have hf : Continuous f := by
    unfold f zhangYeung
    dsimp only
    fun_prop
  have hclosed : IsClosed {g | 0 ≤ f g} := isClosed_le continuous_const hf
  exact closure_minimal (fun g hg => zhangYeung_entropic_blocks hg blocks) hclosed hmem

end InfoTheory.PaperProofs.StrictLinearIipUndecidability

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``InfoTheory.PaperProofs.StrictLinearIipUndecidability.zhangYeung_entropic_blocks,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.zhangYeung_almostEntropic_blocks] do
    for dependency in ← collectAxioms name do
      unless allowed.contains dependency do
        throwError "{name} depends on nonstandard axiom {dependency}"
