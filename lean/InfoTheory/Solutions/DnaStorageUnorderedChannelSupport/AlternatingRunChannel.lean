import InfoTheory.Solutions.DnaStorageUnorderedChannelSupport.MonochromaticDeletion
import InfoTheory.Solutions.DnaStorageUnorderedChannelSupport.BlockConcatenation
import InfoTheory.Known.Operational

/-!
# Frozen deletion rows for the two alternating run symbols
-/

open scoped BigOperators

namespace InfoTheory.Solutions.DnaStorageUnorderedChannel

open Bridge

private theorem map_product {A B C E : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype E]
    (P : ProbDist A) (Q : ProbDist B) (f : A → C) (g : B → E) :
    (P.prod Q).map (Prod.map f g) = (P.map f).prod (Q.map g) := by
  classical
  unfold ProbDist.map ProbDist.prod
  congr 1
  funext z
  obtain ⟨c, e⟩ := z
  dsimp only [Prod.map]
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases h₁ : f a = c <;> by_cases h₂ : g b = e <;> simp [h₁, h₂]

def firstRun (k : ℕ) (x : Bool) : ℕ := if x then 4 * k else k
def secondRun (k : ℕ) (x : Bool) : ℕ := if x then k else 4 * k

theorem runSizes_add (k : ℕ) (x : Bool) : firstRun k x + secondRun k x = 5 * k := by
  cases x <;> simp [firstRun, secondRun] <;> omega

theorem firstRun_le (k : ℕ) (x : Bool) : firstRun k x ≤ 4 * k := by
  cases x <;> simp [firstRun] <;> omega

theorem secondRun_le (k : ℕ) (x : Bool) : secondRun k x ≤ 4 * k := by
  cases x <;> simp [secondRun] <;> omega

theorem le_firstRun (k : ℕ) (x : Bool) : k ≤ firstRun k x := by
  cases x <;> simp [firstRun] <;> omega

theorem le_secondRun (k : ℕ) (x : Bool) : k ≤ secondRun k x := by
  cases x <;> simp [secondRun] <;> omega

abbrev RunLength (k : ℕ) := Fin (4 * k + 1)
abbrev RunPair (k : ℕ) := RunLength k × RunLength k

/-- Promote the two length alphabets into a fixed pair alphabet. -/
def packRunLengths (k : ℕ) (x : Bool)
    (z : Fin (firstRun k x + 1) × Fin (secondRun k x + 1)) : RunPair k :=
  (Fin.castLE (Nat.succ_le_succ (firstRun_le k x)) z.1,
    Fin.castLE (Nat.succ_le_succ (secondRun_le k x)) z.2)

noncomputable def runPairRow (k : ℕ) (x : Bool) (d : ℝ) (hd : 1 - d ∈ Set.Icc 0 1) :
    ProbDist (RunPair k) :=
  ((survivingRun (firstRun k x) (1 - d) hd).prod
    (survivingRun (secondRun k x) (1 - d) hd)).map (packRunLengths k x)

noncomputable def runPairDMC (k : ℕ) (d : ℝ) (hd : 1 - d ∈ Set.Icc 0 1) :
    DMC Bool (RunPair k) where
  trans x := (runPairRow k x d hd).pmf
  nonneg x := (runPairRow k x d hd).nonneg
  sum_one x := (runPairRow k x d hd).sum_one

def alternatingRunInput (k : ℕ) (x : Bool) : Fin (5 * k) → Bool :=
  fun i => i.val ≥ firstRun k x

theorem alternatingRunInput_list (k : ℕ) (x : Bool) :
    List.ofFn (alternatingRunInput k x) =
      List.replicate (firstRun k x) false ++ List.replicate (secondRun k x) true := by
  apply List.ext_getElem
  · simp [runSizes_add]
  · intro i hi hi'
    rw [List.getElem_ofFn]
    by_cases h : i < firstRun k x
    · rw [List.getElem_append_left (by simpa using h), List.getElem_replicate]
      simp [alternatingRunInput, Nat.not_le.mpr h]
    · rw [List.getElem_append_right (by simpa using Nat.le_of_not_gt h), List.getElem_replicate]
      simp [alternatingRunInput, Nat.le_of_not_gt h]

def runPairTrace (k : ℕ) (z : RunPair k) : Trace (5 * k) :=
  if h : z.1.val + z.2.val ≤ 5 * k then
    packTrace (List.replicate z.1.val false ++ List.replicate z.2.val true) (by simpa using h)
  else packTrace [] (by simp)

theorem runPairTrace_list {k : ℕ} (z : RunPair k) (hz : z.1.val + z.2.val ≤ 5 * k) :
    traceList (runPairTrace k z) = List.replicate z.1.val false ++ List.replicate z.2.val true := by
  simp [runPairTrace, hz]

theorem runPairRow_support {k : ℕ} {x : Bool} {d : ℝ} {hd : 1 - d ∈ Set.Icc 0 1}
    {z : RunPair k} (hz : (runPairRow k x d hd).pmf z ≠ 0) :
    z.1.val + z.2.val ≤ 5 * k := by
  classical
  by_contra! h
  apply hz
  unfold runPairRow ProbDist.map
  refine Finset.sum_eq_zero fun w _ => ?_
  have hw : (packRunLengths k x w).1.val + (packRunLengths k x w).2.val ≤ 5 * k := by
    have h₁ := Nat.le_of_lt_succ w.1.isLt
    have h₂ := Nat.le_of_lt_succ w.2.isLt
    simpa only [packRunLengths, Fin.val_castLE, runSizes_add] using Nat.add_le_add h₁ h₂
  have hn : packRunLengths k x w ≠ z := fun he => not_lt_of_ge (he ▸ hw) h
  simp [hn]

theorem runPairRow_trace (k : ℕ) (x : Bool) (d : ℝ) (hd : 1 - d ∈ Set.Icc 0 1)
    (y : Trace (5 * k)) :
    ((runPairRow k x d hd).map (runPairTrace k)).pmf y =
      deletionProb d (List.ofFn (alternatingRunInput k x)) (traceList y) := by
  classical
  let n := firstRun k x
  let m := secondRun k x
  let P := survivingRun n (1 - d) hd
  let Q := survivingRun m (1 - d) hd
  let hnm : n + m = 5 * k := runSizes_add k x
  let e : Trace (n + m) ≃ Trace (5 * k) := {
    toFun z := packTrace (traceList z) ((traceList_length_le z).trans hnm.le)
    invFun z := packTrace (traceList z) ((traceList_length_le z).trans hnm.symm.le)
    left_inv z := traceList_injective (by simp)
    right_inv z := traceList_injective (by simp)
  }
  have he (z : Trace (n + m)) : traceList (e z) = traceList z :=
    traceList_packTrace (traceList z) ((traceList_length_le z).trans hnm.le)
  let g : Fin (n + 1) × Fin (m + 1) → Trace n × Trace m :=
    Prod.map (monoTrace false) (monoTrace true)
  have hcomp : runPairTrace k ∘ packRunLengths k x = e ∘ appendTrace ∘ g := by
    funext z
    apply traceList_injective
    have hz : (packRunLengths k x z).1.val + (packRunLengths k x z).2.val ≤ 5 * k := by
      exact hnm ▸ Nat.add_le_add (Nat.le_of_lt_succ z.1.isLt) (Nat.le_of_lt_succ z.2.isLt)
    change traceList (runPairTrace k (packRunLengths k x z)) = traceList (e (appendTrace (g z)))
    rw [runPairTrace_list _ hz, he, traceList_appendTrace]
    simp only [g, Prod.map, traceList_monoTrace, packRunLengths, Fin.val_castLE]
  have hmaps :
      (runPairRow k x d hd).map (runPairTrace k) =
        (((P.map (monoTrace false)).prod (Q.map (monoTrace true))).map appendTrace).map e := by
    unfold runPairRow
    rw [map_comp_eq, hcomp, ← map_comp_eq, ← map_comp_eq]
    rw [map_product P Q]
  rw [hmaps, alternatingRunInput_list]
  let S := ((P.map (monoTrace false)).prod (Q.map (monoTrace true))).map appendTrace
  change (S.map e).pmf y = _
  have hmap : (S.map e).pmf y = S.pmf (e.symm y) := by
    simp only [ProbDist.map]
    rw [Finset.sum_eq_single (e.symm y)]
    · simp
    · intro a _ ha
      have hn : e a ≠ y := fun h => ha (e.injective (h.trans (e.apply_symm_apply y).symm))
      simp [hn]
    · simp
  have htrace : traceList (e.symm y) = traceList y := by
    rw [← he, e.apply_symm_apply]
  rw [hmap]
  rw [← htrace]
  calc
    _ = ∑ z : Trace n × Trace m,
        if appendTrace z = e.symm y then
          deletionProb d (List.replicate n false) (traceList z.1) *
            deletionProb d (List.replicate m true) (traceList z.2) else 0 := by
      simp only [S, ProbDist.map, ProbDist.prod]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hz : appendTrace z = e.symm y
      · simp only [hz, ite_true]
        have hp := survivingRun_map_monoTrace d hd false n z.1
        have hq := survivingRun_map_monoTrace d hd true m z.2
        simp only [ProbDist.map] at hp hq
        rw [hp, hq]
      · simp [hz]
    _ = _ := deletionProb_taggedSplit _ _ _ (by simp) (by simp) _

run_cmd do
  for decl in [``alternatingRunInput_list, ``runPairRow_support, ``runPairRow_trace] do
    let extra := (← Lean.collectAxioms decl).filter
      fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.DnaStorageUnorderedChannel
