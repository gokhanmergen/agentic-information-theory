module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.BellmanTree
public import Mathlib.Data.Nat.Pairing

@[expose] public section

open Function

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

private theorem observableBranch_map {f : ℕ → ℕ} {T U : ℕ → Prop}
    (h : ∀ u, T u → U (f u)) {p q : List ℕ} :
    ObservableBranch T p q → ObservableBranch U (p.map f) (q.map f) := by
  induction p generalizing q with
  | nil =>
    cases q <;> simp [ObservableBranch]
  | cons u p ih =>
    cases q with
    | nil => simp [ObservableBranch]
    | cons v q =>
      rintro ⟨rfl, hT | hT⟩
      · exact ⟨rfl, Or.inl (h u hT)⟩
      · exact ⟨rfl, Or.inr (ih hT)⟩

variable {H I A Q : Type*} [Fintype Q] {hyp : I → H} {D : A → H → H → ℝ}
  {g : I → H → ℝ} {a b : A}

/-- Attach a zero-dwell probe at the new action and a disjoint subtree
for each observational class there. Feasibility still includes all
ambient rivals. This is the tree used in the two Bellman inequalities. -/
theorem requiredTree_glue (classOf : I → Q) (τ : ℝ) (hτ : 0 ≤ τ)
    (hsep : ∀ i j, classOf i ≠ classOf j → 0 < D b (hyp i) (hyp j))
    (sub : ∀ q, RequiredTree (fun i : {i // classOf i = q} => hyp i.val) D b
      (fun i j => max (g i.val j - τ*D a (hyp i.val) j) 0))
    (s : A → ℝ) (c : A → A → ℝ) (κ : ℝ) (haa : c a a = 0) :
    ∃ t : RequiredTree hyp D a g, ∀ i,
      t.cost s c κ i = s a*τ + κ*c a b + (sub (classOf i)).cost s c κ ⟨i,rfl⟩ := by
  classical
  let enc (q : Q) (u : ℕ) := Nat.pair (Fintype.equivFin Q q).val u + 2
  have henc {q q' : Q} {u u' : ℕ} (h : enc q u = enc q' u') : q = q' ∧ u = u' := by
    have hh := Nat.pair_eq_pair.mp (Nat.add_right_cancel h)
    exact ⟨(Fintype.equivFin Q).injective (Fin.ext hh.1), hh.2⟩
  have hInj : Injective (fun p : Q × ℕ => enc p.1 p.2) := fun _ _ h =>
    Prod.ext (henc h).1 (henc h).2
  have h0 (q : Q) (u : ℕ) : enc q u ≠ 0 := by dsimp [enc]; omega
  have h1 (q : Q) (u : ℕ) : enc q u ≠ 1 := by dsimp [enc]; omega
  let act (u : ℕ) := if u = 0 then a else if u = 1 then b else
    match partialInv (fun p : Q × ℕ => enc p.1 p.2) u with
    | some (q,v) => (sub q).topology.action v
    | none => a
  let dwell (u : ℕ) := if u = 0 then τ else
    match partialInv (fun p : Q × ℕ => enc p.1 p.2) u with
    | some (q,v) => (sub q).dwell v
    | none => 0
  have ha0 : act 0 = a := by simp [act]
  have ha1 : act 1 = b := by simp [act]
  have hd0 : dwell 0 = τ := by simp [dwell]
  have hd1 : dwell 1 = 0 := by
    have hn : ¬∃ p : Q × ℕ, enc p.1 p.2 = 1 := fun ⟨p,h⟩ => h1 p.1 p.2 h
    unfold dwell
    rw [ite_eq_right (by decide : (1:ℕ) ≠ 0)]
    unfold partialInv
    rw [dite_eq_right hn]
  have hAct q u : act (enc q u) = (sub q).topology.action u := by
    unfold act
    rw [ite_eq_right (h0 q u), ite_eq_right (h1 q u), partialInv_left hInj (q,u)]
  have hDwell q u : dwell (enc q u) = (sub q).dwell u := by
    unfold dwell
    rw [ite_eq_right (h0 q u), partialInv_left hInj (q,u)]
  let tail (i : I) := ((sub (classOf i)).topology.path ⟨i,rfl⟩).map (enc (classOf i))
  let path (i : I) := 0 :: 1 :: tail i
  have htail (i : I) {q : Q} (hi : classOf i = q) :
      tail i = ((sub q).topology.path ⟨i,hi⟩).map (enc q) := by subst q; rfl
  have hhead (i : I) : (tail i).head? = some (enc (classOf i) 0) := by
    simp [tail, (sub (classOf i)).topology.root]
  let top : TreeTopology I A a := {
    action := act
    path := path
    root := by intro i; rfl
    initial := ha0
    simple := by
      intro i
      have hmap := (sub (classOf i)).topology.simple ⟨i,rfl⟩
      simp only [path, List.nodup_cons, List.mem_cons, Nat.zero_ne_one, false_or]
      refine ⟨?_, ?_, List.Nodup.map (fun _ _ h => (henc h).2) hmap⟩
      all_goals
        rintro hx
        obtain ⟨u, _, hu⟩ := List.mem_map.mp hx
        first | exact h0 _ _ hu | exact h1 _ _ hu
    ancestry := by
      intro i j u hi hj
      rcases eq_or_ne u 0 with rfl | hu0
      · simp [path]
      rcases eq_or_ne u 1 with rfl | hu1
      · simp [path]
      have hi' : u ∈ tail i := by simpa [path, hu0, hu1] using hi
      have hj' : u ∈ tail j := by simpa [path, hu0, hu1] using hj
      obtain ⟨v_i, hvi, rfl⟩ := List.mem_map.mp hi'
      obtain ⟨v_j, hvj, hv⟩ := List.mem_map.mp hj'
      obtain ⟨hclass, huv⟩ := henc hv
      subst v_j
      have hjraw : v_i ∈ (sub (classOf i)).topology.path ⟨j,hclass⟩ := by
        rw [htail j hclass] at hj'
        obtain ⟨v, hv', he⟩ := List.mem_map.mp hj'
        rwa [(henc he).2] at hv'
      have hh := (sub (classOf i)).topology.ancestry ⟨i,rfl⟩ ⟨j,hclass⟩ v_i hvi hjraw
      simp only [path, List.takeWhile_cons]
      rw [htail i rfl, htail j hclass, List.takeWhile_map, List.takeWhile_map]
      have hf : (fun v => decide (enc (classOf i) v ≠ enc (classOf i) v_i)) =
          (fun v => decide (v ≠ v_i)) := by
        funext v
        simp only [decide_eq_decide]
        exact not_congr ⟨fun h => (henc h).2, congrArg _⟩
      simp only [Function.comp_def]
      rw [hf, hh]
    leaf := by
      intro i j h
      change 0 :: 1 :: tail i <+: 0 :: 1 :: tail j at h
      have htailP := (List.prefix_cons_inj 1).mp ((List.prefix_cons_inj 0).mp h)
      have hne : tail i ≠ [] := by
        intro e
        have hh := hhead i
        simp [e] at hh
      have hH := htailP.head hne
      have hh : (tail i).head? = (tail j).head? := by
        rw [List.head?_eq_some_head hne, List.head?_eq_some_head (htailP.ne_nil hne), hH]
      rw [hhead i, hhead j, Option.some.injEq] at hh
      have hq := (henc hh).1.symm
      rw [htail i rfl, htail j hq] at htailP
      have hraw := (List.prefix_map_iff_of_injective (fun _ _ h => (henc h).2)).mp htailP
      have heq := (sub (classOf i)).topology.leaf ⟨i,rfl⟩ ⟨j,hq⟩ hraw
      simp only [path, htail i rfl, htail j hq, heq] }
  let t : RequiredTree hyp D a g := {
    topology := top
    dwell := dwell
    nonnegative := by
      intro u
      unfold dwell
      split
      · exact hτ
      · split
        · exact (sub _).nonnegative _
        · exact le_rfl
    observable := by
      intro i j
      change ObservableBranch (fun u => 0 < D (act u) (hyp i) (hyp j)) (path i) (path j)
      change 0 = 0 ∧ (_ ∨ (1 = 1 ∧ (_ ∨ ObservableBranch _ (tail i) (tail j))))
      refine ⟨rfl, Or.inr ⟨rfl, ?_⟩⟩
      by_cases h : classOf j = classOf i
      · right
        rw [htail i rfl, htail j h]
        refine observableBranch_map ?_ ((sub (classOf i)).observable ⟨i,rfl⟩ ⟨j,h⟩)
        intro u hu
        simpa only [hAct, Subtype.coe_mk] using hu
      · left
        simpa only [ha1] using hsep i j (Ne.symm h)
    feasible := by
      intro i j hij
      change g i j ≤ ((path i).map (fun u => dwell u * D (act u) (hyp i) j)).sum
      simp only [path, List.map_cons, List.sum_cons, hd0, hd1, ha0, ha1, zero_mul, zero_add,
        htail i rfl, List.map_map, Function.comp_def, hDwell, hAct]
      have hsub := (sub (classOf i)).feasible ⟨i,rfl⟩ j hij
      dsimp at hsub
      linarith only [(le_max_left (g i j - τ*D a (hyp i) j) 0).trans hsub] }
  refine ⟨t, fun i => ?_⟩
  simp only [t, RequiredTree.cost, top, path, List.map_cons, List.sum_cons, hd0, hd1,
    ha0, ha1, mul_zero, zero_add, htail i rfl, List.map_map, Function.comp_def,
    hDwell, hAct, directedSwitchCost, haa, zero_add]
  ring

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
