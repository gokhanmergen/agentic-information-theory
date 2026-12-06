import InfoTheory.Solutions.DnaStorageUnorderedChannelSupport.ConverseAssembly
import InfoTheory.Solutions.DnaStorageUnorderedChannelSupport.TaggedSplit
import Mathlib.Data.Fintype.Perm

/-!
# Tagged outputs preserve shuffled decoding success

The prefix and suffix are split at a fixed input position. Concatenating each
tagged pair recovers the frozen deletion observation.
-/

open scoped BigOperators

namespace InfoTheory.Solutions.DnaStorageUnorderedChannel

open Problems.DnaStorageUnorderedChannel

/-- The output pair at each strand is indexed by its original input position. -/
noncomputable def taggedRow (d : ℝ) {M n m : ℕ}
    (x : Fin M → Fin (n + m) → Bool) (z : Fin M → Trace n × Trace m) : ℝ :=
  ∏ i, deletionProb d (List.ofFn fun j => x i (Fin.castAdd m j)) (traceList (z i).1) *
       deletionProb d (List.ofFn fun j => x i (Fin.natAdd n j)) (traceList (z i).2)

/-- Pushforward of the simultaneously tagged split at each of the (M) positions. -/
theorem taggedRow_pushforward (d : ℝ) {M n m : ℕ} (x : Fin M → Fin (n + m) → Bool)
    (y : Fin M → Trace (n + m)) :
    (∑ z : Fin M → Trace n × Trace m, if (fun i => appendTrace (z i)) = y then
      taggedRow d x z else 0) =
        ∏ i, deletionProb d (List.ofFn (x i)) (traceList (y i)) := by
  classical
  let r (i : Fin M) (w : Trace n × Trace m) :=
    deletionProb d (List.ofFn fun j => x i (Fin.castAdd m j)) (traceList w.1) *
      deletionProb d (List.ofFn fun j => x i (Fin.natAdd n j)) (traceList w.2)
  have hsplit (i : Fin M) :
      (∑ w : Trace n × Trace m, if appendTrace w = y i then r i w else 0) =
      deletionProb d (List.ofFn (x i)) (traceList (y i)) := by
    dsimp only [r]
    rw [deletionProb_taggedSplit d _ _ (by simp) (by simp)]
    congr 1
    exact (List.ofFn_add (f := x i)).symm
  have hfact (z : Fin M → Trace n × Trace m) :
      (if (fun i => appendTrace (z i)) = y then taggedRow d x z else 0) =
        ∏ i, if appendTrace (z i) = y i then r i (z i) else 0 := by
    by_cases hz : (fun i => appendTrace (z i)) = y
    · rw [ite_eq_left hz]
      exact Finset.prod_congr rfl fun i _ => (ite_eq_left (congrFun hz i)).symm
    · obtain ⟨i, hi⟩ : ∃ i, appendTrace (z i) ≠ y i := by simpa [funext_iff] using hz
      rw [ite_eq_right hz, Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)]
  simp_rw [hfact]
  rw [← Fintype.prod_sum (fun i (w : Trace n × Trace m) => if appendTrace w = y i then r i w else 0)]
  exact Finset.prod_congr rfl fun i _ => hsplit i

/-- A decoder applied to concatenated tagged traces has the same average success. -/
theorem shuffledSuccess_eq_tagged (d : ℝ) {M n m K : ℕ}
    (enc : Fin K → Fin M → Fin (n + m) → Bool) (dec : (Fin M → Trace (n + m)) → Fin K) :
    shuffledSuccess d enc dec =
      (K : ℝ)⁻¹ * ∑ msg : Fin K, ∑ z : Fin M → Trace n × Trace m,
        if dec (fun i => appendTrace (z i)) = msg then taggedRow d (enc msg) z else 0 := by
  classical
  unfold shuffledSuccess
  congr 1
  refine Finset.sum_congr rfl fun msg _ => ?_
  change (∑ y : Fin M → Trace (n + m), if dec y = msg then
    ∏ i, deletionProb d (List.ofFn (enc msg i)) (traceList (y i)) else 0) = _
  simp_rw [← taggedRow_pushforward d (enc msg)]
  simp_rw [Finset.ite_sum_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  rw [Finset.sum_eq_single (fun i => appendTrace (z i))]
  · simp
  · intro y _ hy
    by_cases h : dec y = msg <;> simp [h, Ne.symm hy]
  · simp

/-- A uniformly permuted pair of tagged rows is an equivalent observation
for every permutation-invariant decoder. -/
theorem shuffledSuccess_eq_permutedTagged (d : ℝ) {M n m K : ℕ}
    (enc : Fin K → Fin M → Fin (n + m) → Bool) (dec : (Fin M → Trace (n + m)) → Fin K)
    (hdec : ∀ (σ : Equiv.Perm (Fin M)) y, dec (y ∘ σ) = dec y) :
    shuffledSuccess d enc dec =
      (K : ℝ)⁻¹ * ∑ msg : Fin K, ∑ z : Fin M → Trace n × Trace m,
        if dec (fun i => appendTrace (z i)) = msg then
          (Nat.factorial M : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin M), taggedRow d (enc msg) (z ∘ σ)
        else 0 := by
  classical
  rw [shuffledSuccess_eq_tagged]
  congr 1
  refine Finset.sum_congr rfl fun msg _ => ?_
  let g (z : Fin M → Trace n × Trace m) :=
    if dec (fun i => appendTrace (z i)) = msg then taggedRow d (enc msg) z else 0
  let e (σ : Equiv.Perm (Fin M)) :=
    (Equiv.piCongrLeft (fun _ : Fin M => Trace n × Trace m) σ).symm
  have hcomp (σ : Equiv.Perm (Fin M)) (z : Fin M → Trace n × Trace m) :
      g (e σ z) = if dec (fun i => appendTrace (z i)) = msg then
        taggedRow d (enc msg) (z ∘ σ) else 0 := by
    change (if dec (fun i => appendTrace (z (σ i))) = msg then
      taggedRow d (enc msg) (z ∘ σ) else 0) = _
    rw [show dec (fun i => appendTrace (z (σ i))) = dec (fun i => appendTrace (z i)) from
      hdec σ (fun i => appendTrace (z i))]
  have hfactor (z : Fin M → Trace n × Trace m) :
      (if dec (fun i => appendTrace (z i)) = msg then
          (Nat.factorial M : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin M), taggedRow d (enc msg) (z ∘ σ)
        else 0) = (Nat.factorial M : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin M), g (e σ z) := by
    simp_rw [hcomp]
    by_cases h : dec (fun i => appendTrace (z i)) = msg <;> simp [h]
  simp_rw [hfactor, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [fun σ => (e σ).sum_comp g]
  have hf : (Nat.factorial M : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos M).ne'
  simp [Fintype.card_perm, hf, g]

run_cmd do
  for decl in [``taggedRow, ``taggedRow_pushforward, ``shuffledSuccess_eq_tagged,
      ``shuffledSuccess_eq_permutedTagged] do
    let extra := (← Lean.collectAxioms decl).filter
      fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.DnaStorageUnorderedChannel
