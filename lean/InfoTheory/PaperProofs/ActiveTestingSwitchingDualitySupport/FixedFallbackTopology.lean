module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.TourAchievement
public import Lean.Util.CollectAxioms

@[expose] public section

open Set
open scoped BigOperators

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

variable {H A : Type*} [Fintype H] [Fintype A]

/-- The sampling-only covering LP for a single true hypothesis, with one row
for each distinct rival. -/
def fixedFallbackFeasible (D : A → H → H → ℝ) (i : H) (x : A → ℝ) : Prop :=
  DwellFeasible (fun a (j : {j // j ≠ i}) => D a i j.val) x

/-- Separate attainment of the paper's fixed-cost optimal sample allocations. -/
theorem exists_fixedFallback_minimizers (D : A → H → H → ℝ) (s : A → ℝ)
    (hD : ∀ a i j, 0 ≤ D a i j) (hs : ∀ a, 0 < s a)
    (hsep : ∀ i j, i ≠ j → ∃ a, 0 < D a i j) :
    ∃ x : H → A → ℝ, ∀ i, fixedFallbackFeasible D i (x i) ∧
      IsMinOn (sampleObjective s) {y | fixedFallbackFeasible D i y} (x i) := by
  classical
  have hopt (i : H) : ∃ x, fixedFallbackFeasible D i x ∧
      IsMinOn (sampleObjective s) {y | fixedFallbackFeasible D i y} x := by
    let total (j : {j // j ≠ i}) := ∑ a, D a i j.val
    have htotal (j : {j // j ≠ i}) : 0 < total j := by
      obtain ⟨a, ha⟩ := hsep i j.val j.property.symm
      exact ha.trans_le (Finset.single_le_sum (fun b _ => hD b i j.val) (Finset.mem_univ a))
    let T := ∑ j, (total j)⁻¹
    have hT : 0 ≤ T := Finset.sum_nonneg fun j _ => inv_nonneg.mpr (htotal j).le
    have hfeas : fixedFallbackFeasible D i (fun _ => T) := by
      refine ⟨fun _ => hT, fun j => ?_⟩
      change 1 ≤ ∑ a, D a i j.val * T
      rw [← Finset.sum_mul]
      change 1 ≤ total j * T
      calc
        1 = total j * (total j)⁻¹ := (mul_inv_cancel₀ (htotal j).ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun k _ => inv_nonneg.mpr (htotal k).le) (Finset.mem_univ j))
          (htotal j).le
    exact dwell_minimum _ _ hs hfeas
  choose x hx using hopt
  exact ⟨x, hx⟩

private abbrev FallbackNode (H A : Type*) := Option (A ⊕ (H × A))

private def nodeEquiv : FallbackNode H A ≃ Fin (Fintype.card (FallbackNode H A)) := by
  classical
  let e := Fintype.equivFin (FallbackNode H A)
  haveI : NeZero (Fintype.card (FallbackNode H A)) :=
    ⟨Fintype.card_ne_zero⟩
  exact e.trans (Equiv.swap (e none) 0)

private def nodeEncode (x : FallbackNode H A) : ℕ := (nodeEquiv x).val

private theorem nodeEncode_root : nodeEncode (none : FallbackNode H A) = 0 := by
  classical
  simp [nodeEncode, nodeEquiv]

private theorem nodeEncode_injective : Function.Injective (nodeEncode (H := H) (A := A)) :=
  fun _ _ h => nodeEquiv.injective (Fin.ext h)

private def nodeDecode (u : ℕ) : FallbackNode H A :=
  if hu : u < Fintype.card (FallbackNode H A) then nodeEquiv.symm ⟨u, hu⟩ else none

private theorem nodeDecode_encode (x : FallbackNode H A) : nodeDecode (nodeEncode x) = x := by
  unfold nodeDecode nodeEncode
  rw [dite_eq_left (nodeEquiv x).isLt]
  exact nodeEquiv.symm_apply_apply x

private def consensusNodes (H A : Type*) [Fintype H] [Fintype A] : List ℕ :=
  nodeEncode (none : FallbackNode H A) ::
    ((Finset.univ : Finset A).toList.map (fun a => nodeEncode (some (.inl a) : FallbackNode H A)))

private def verifyNodes (i : H) : List ℕ :=
  (Finset.univ : Finset A).toList.map (fun a => nodeEncode (some (.inr (i,a)) : FallbackNode H A))

private def fallbackAction (a₀ : A) (u : ℕ) : A :=
  match nodeDecode (H := H) (A := A) u with
  | none => a₀
  | some (.inl a) | some (.inr (_, a)) => a

private def fallbackDwell (x : H → A → ℝ) (u : ℕ) : ℝ :=
  match nodeDecode (H := H) (A := A) u with
  | some (.inr (i,a)) => x i a
  | _ => 0

private theorem takeWhile_append_of_mem {u : ℕ} {xs : List ℕ} (hu : u ∈ xs) (ys : List ℕ) :
    (xs ++ ys).takeWhile (· ≠ u) = xs.takeWhile (· ≠ u) := by
  induction xs with
  | nil => simp at hu
  | cons a xs ih =>
    by_cases ha : a = u
    · subst a
      simp
    · have hm : u ∈ xs := (List.mem_cons.mp hu).resolve_left (Ne.symm ha)
      simpa [ha] using congrArg (List.cons a) (ih hm)

private theorem observable_same_route (test : ℕ → Prop) (l : List ℕ) :
    ObservableBranch test l l := by
  induction l with
  | nil => trivial
  | cons a l ih => exact ⟨rfl, Or.inr ih⟩

private theorem observable_common_prefix (test : ℕ → Prop) {xs : List ℕ} {u : ℕ}
    (hu : u ∈ xs) (ht : test u) (ys zs : List ℕ) :
    ObservableBranch test (xs ++ ys) (xs ++ zs) := by
  induction xs with
  | nil => simp at hu
  | cons a xs ih =>
    obtain rfl | hm := List.mem_cons.mp hu
    · exact ⟨rfl, Or.inl ht⟩
    · exact ⟨rfl, Or.inr (ih hm)⟩

private theorem verifyNodes_mem {i : H} {u : ℕ} (hu : u ∈ verifyNodes (A := A) i) :
    ∃ a : A, nodeEncode (some (.inr (i,a)) : FallbackNode H A) = u := by
  obtain ⟨a, _, ha⟩ := List.mem_map.mp hu
  exact ⟨a, ha⟩

private theorem consensus_verify_disjoint (i : H) {u : ℕ}
    (hx : u ∈ consensusNodes H A) (hy : u ∈ verifyNodes (A := A) i) : False := by
  obtain ⟨a, rfl⟩ := verifyNodes_mem hy
  obtain he | hx := List.mem_cons.mp hx
  · have he' := nodeEncode_injective he
    cases he'
  · obtain ⟨b, _, hb⟩ := List.mem_map.mp hx
    have hb' := nodeEncode_injective hb
    cases hb'

private def fixedFallbackTopology (a₀ : A) : TreeTopology H A a₀ where
  action := fallbackAction (H := H) a₀
  path i := consensusNodes H A ++ verifyNodes i
  root i := by simp [consensusNodes, nodeEncode_root]
  initial := by
    rw [← nodeEncode_root (H := H) (A := A)]
    simp [fallbackAction, nodeDecode_encode]
  simple i := by
    have h₀ : (consensusNodes H A).Nodup := by
      classical
      refine List.nodup_cons.mpr ⟨?_, Finset.nodup_toList _ |>.map ?_⟩
      · intro h
        obtain ⟨a, _, ha⟩ := List.mem_map.mp h
        have ha' := nodeEncode_injective ha
        cases ha'
      · intro a b h
        have hab := nodeEncode_injective h
        simpa using hab
    have h₁ : (verifyNodes (A := A) i).Nodup := by
      classical
      apply List.Nodup.map _ (Finset.nodup_toList _)
      intro a b h
      have hab := nodeEncode_injective h
      simpa using hab
    rw [List.nodup_append]
    refine ⟨h₀, h₁, fun u hu v hv huv => ?_⟩
    subst v
    exact consensus_verify_disjoint i hu hv
  ancestry i j u hi hj := by
    obtain hi | hi := List.mem_append.mp hi
    · rw [takeWhile_append_of_mem hi, takeWhile_append_of_mem hi]
    · obtain hj | hj := List.mem_append.mp hj
      · exact (consensus_verify_disjoint i hj hi).elim
      · obtain ⟨a, ha⟩ := verifyNodes_mem hi
        obtain ⟨b, hb⟩ := verifyNodes_mem hj
        have hab := nodeEncode_injective (ha.trans hb.symm)
        have hij : i = j := by simpa using congrArg Prod.fst (Sum.inr.inj (Option.some.inj hab))
        subst j
        rfl
  leaf i j hij :=
    hij.eq_of_length (by simp [consensusNodes, verifyNodes])

private theorem fixedFallback_path_sum (a₀ : A) (x : H → A → ℝ) (i : H) (f : A → ℝ) :
    ((((fixedFallbackTopology a₀).path i).map fun u =>
      f ((fixedFallbackTopology (H := H) a₀).action u) * fallbackDwell x u).sum) =
        sampleObjective f (x i) := by
  classical
  change (((consensusNodes H A ++ verifyNodes i).map fun u =>
    f (fallbackAction (H := H) a₀ u) * fallbackDwell x u).sum) = _
  simp only [List.map_append, List.sum_append]
  have h₀ : ((consensusNodes H A).map fun u =>
      f (fallbackAction (H := H) a₀ u) * fallbackDwell x u).sum = 0 := by
    simp [consensusNodes, List.map_map, Function.comp_def, fallbackDwell, nodeDecode_encode,
      List.sum_replicate]
  rw [h₀, zero_add]
  simp only [verifyNodes, List.map_map, Function.comp_def, fallbackDwell, fallbackAction,
    nodeDecode_encode, sampleObjective]
  rw [← List.sum_toFinset _ (Finset.nodup_toList _)]
  simp

/-- A common all-action probe followed by one distinct LP-verification route per
hypothesis. Shared probe nodes have zero nominal dwell and are sampled by the
positive integer probe budget of the operational controller. -/
theorem exists_fixedFallback_tree (D : A → H → H → ℝ) (a₀ : A) (x : H → A → ℝ)
    (hx : ∀ i, fixedFallbackFeasible D i (x i))
    (hsep : ∀ i j, i ≠ j → ∃ a, 0 < D a i j) :
    ∃ t : AdaptiveTree D a₀, ∀ i f,
      (((t.topology.path i).map fun u => f (t.topology.action u) * t.dwell u).sum) =
        sampleObjective f (x i) := by
  classical
  let top : TreeTopology H A a₀ := fixedFallbackTopology a₀
  refine ⟨{ topology := top
            dwell := fallbackDwell x
            nonnegative := fun u => ?_
            observable := fun i j => ?_
            feasible := fun i j hij => ?_ }, fun i f => fixedFallback_path_sum a₀ x i f⟩
  · unfold fallbackDwell
    split
    · exact (hx _).1 _
    · exact le_rfl
  · by_cases hij : i = j
    · subst j
      exact observable_same_route _ _
    · obtain ⟨a, ha⟩ := hsep i j hij
      let u := nodeEncode (some (.inl a) : FallbackNode H A)
      have hu : u ∈ consensusNodes H A := List.mem_cons_of_mem _
        (List.mem_map.mpr ⟨a, Finset.mem_toList.mpr (Finset.mem_univ a), rfl⟩)
      have ht : 0 < D (top.action u) i j := by
        simpa [top, fixedFallbackTopology, u, fallbackAction, nodeDecode_encode] using ha
      exact observable_common_prefix _ hu ht (verifyNodes i) (verifyNodes j)
  · have h := (hx i).2 ⟨j, hij.symm⟩
    simp only [dose] at h
    change 1 ≤ ((top.path i).map fun u => fallbackDwell x u * D (top.action u) i j).sum
    simp_rw [mul_comm (fallbackDwell x _)]
    rw [fixedFallback_path_sum a₀ x i (fun a => D a i j)]
    exact h

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

open Lean in
run_cmd do
  for result in #[
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.exists_fixedFallback_minimizers,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.exists_fixedFallback_tree] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
