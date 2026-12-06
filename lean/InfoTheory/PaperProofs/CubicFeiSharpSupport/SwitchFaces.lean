import InfoTheory.PaperProofs.CubicFeiSharpSupport.Accounting
import InfoTheory.PaperProofs.CubicFeiSharpSupport.SmallSpectrum

open InfoTheory
open scoped BigOperators

namespace InfoTheory.PaperProofs.CubicFeiSharp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def faceInput (F : Cube ι → Bit) (C : Component F)
    (y : Cube (HighOutsideLow F)) (x : Cube (Members F C)) : Cube ι :=
  merge (fun i => influence F i = 1/4)
    (merge (fun i => label F i = C) x 0) (highInput F y)

lemma faceInput_flip (F : Cube ι → Bit) (C : Component F) (y : Cube (HighOutsideLow F))
    (x : Cube (Members F C)) (v : Members F C) :
    faceInput F C y (flip x v) = flip (faceInput F C y x) v.val.val := by
  unfold faceInput
  rw [merge_flip_left,merge_flip_left]

lemma derivative_face (F : Cube ι → Bit) (C : Component F) (y : Cube (HighOutsideLow F))
    (x : Cube (Members F C)) (v : Members F C) :
    derivative (facePhase F C y) v x = derivative F v.val.val (faceInput F C y x) := by
  change F (faceInput F C y (flip x v)) + F (faceInput F C y x) = _
  rw [faceInput_flip]
  rfl

lemma mixed_face (F : Cube ι → Bit) (C : Component F) (y : Cube (HighOutsideLow F))
    (x : Cube (Members F C)) (v w : Members F C) :
    mixed (facePhase F C y) v w x = mixed F v.val.val w.val.val (faceInput F C y x) := by
  change derivative (facePhase F C y) v (flip x w) + derivative (facePhase F C y) v x = _
  rw [derivative_face,derivative_face,faceInput_flip]
  rfl

lemma third_face (F : Cube ι → Bit) (C : Component F) (y : Cube (HighOutsideLow F))
    (x : Cube (Members F C)) (v w z : Members F C) :
    third (facePhase F C y) v w z x = third F v.val.val w.val.val z.val.val (faceInput F C y x) := by
  change mixed (facePhase F C y) v w (flip x z) + mixed (facePhase F C y) v w x = _
  rw [mixed_face,mixed_face,faceInput_flip]
  rfl

lemma nonempty_members (F : Cube ι → Bit) (C : Component F) : Nonempty (Members F C) := by
  obtain ⟨i,rfl⟩ := C.exists_rep
  exact ⟨⟨i,rfl⟩⟩

lemma edge_of_card_members_ge_two {F : Cube ι → Bit} {C : Component F}
    (h : 2 ≤ Fintype.card (Members F C)) :
    ∃ v w : Low F, label F v = C ∧ (lowGraph F).Adj v w := by
  obtain ⟨v,w,hn⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card (Members F C))
  have he : v.val ≠ w.val := fun h => hn (Subtype.ext h)
  have hr := SimpleGraph.ConnectedComponent.exact (v.property.trans w.property.symm)
  obtain ⟨z,hz⟩ := adjacency_of_reachable_ne hr he
  exact ⟨v.val,z,v.property,hz⟩

lemma all_pairs_adj_of_card_two {F : Cube ι → Bit} {C : Component F}
    (h : Fintype.card (Members F C) = 2) {v w : Members F C} (hn : v ≠ w) :
    (lowGraph F).Adj v.val w.val := by
  have hne : v.val ≠ w.val := fun h => hn (Subtype.ext h)
  have hr := SimpleGraph.ConnectedComponent.exact (v.property.trans w.property.symm)
  obtain ⟨z,hz⟩ := adjacency_of_reachable_ne hr hne
  let z' : Members F C := ⟨z,(label_eq_of_mixed_ne_zero hz.2).symm.trans v.property⟩
  have hn' : v ≠ z' := fun h => hz.1 (congrArg Subtype.val h)
  have he : z' = w := by
    by_contra hn''
    have hCard : ({v,w,z'} : Finset (Members F C)).card ≤ Fintype.card (Members F C) :=
      Finset.card_le_univ _
    simp [h,hn,hn',Ne.symm hn''] at hCard
  have hVal := congrArg Subtype.val he
  change z = w.val at hVal
  exact hVal ▸ hz

/-- A switch that ignores all coordinates outside the high set is balanced
on the high-input cube used for the conditional spectra. -/
lemma density_on_high {F M : Cube ι → Bit}
    (hM : ∀ i, ¬(3/8 ≤ influence F i) → derivative M i = 0) (C : Component F) :
    density (fun y => M (faceInput F C y 0)) = density M := by
  let p : ι → Prop := fun i => influence F i = 1/4
  let q : OutsideLow F → Prop := fun i => 3/8 ≤ influence F i.val
  have hDep (x : Cube (Low F)) (y : Cube (HighOutsideLow F)) (z : Cube (Right q)) :
      M (merge p x (merge q y z)) = M (faceInput F C y 0) := by
    apply eq_of_eqOn_of_flip_invariant M (fun i => 3/8 ≤ influence F i)
    · exact fun i hi => (derivative_zero_iff_invariant M i).mp (hM i hi)
    · intro i hi
      have hn : ¬p i := fun h => by change influence F i = 1/4 at h; linarith only [h,hi]
      rw [faceInput,merge_at_right _ _ _ hn,merge_at_right _ _ _ hn]
      change merge q y z ⟨i,hn⟩ = merge q y 0 ⟨i,hn⟩
      rw [merge_at_left q _ _ (i := ⟨i,hn⟩) hi,merge_at_left q _ _ (i := ⟨i,hn⟩) hi]
  unfold density
  conv_rhs => rw [avg_split p,avg_split q]
  rw [avg_comm (X := Cube (Right q)) (Y := Cube (HighOutsideLow F))]
  simp_rw [hDep,avg_const]

theorem switched_faces {F : Cube ι → Bit} (hF : DegreeLE 3 F)
    {C : Component F} (hC : NoInternalCubic F C)
    (hSize : 2 ≤ Fintype.card (Members F C)) :
    ∃ m : Cube (HighOutsideLow F) → Bit, density m = 1/2 ∧
      (∀ y, m y = 0 → ∃ b : Bit, facePhase F C y = fun _ => b) ∧
      (∀ y, m y = 1 → Fintype.card (Members F C) = 2 →
        ∀ t : Cube (Members F C), weight (facePhase F C y) t = 1/4) ∧
      (∀ y, Fintype.card (Members F C) = 3 → spectralEntropy (facePhase F C y) ≤ 2) := by
  obtain ⟨v,w,hv,he⟩ := edge_of_card_members_ge_two hSize
  obtain ⟨M,_,hBal,hM,hEdge,hSupport⟩ := exists_component_switch hF hC hv he
  let m := fun y => M (faceInput F C y 0)
  have hMface (y : Cube (HighOutsideLow F)) (x : Cube (Members F C)) :
      M (faceInput F C y x) = m y := by
    apply eq_of_eqOn_of_flip_invariant M (fun i => 3/8 ≤ influence F i)
    · exact fun i hi => (derivative_zero_iff_invariant M i).mp (hM i hi)
    · intro i hi
      have hn : influence F i ≠ 1/4 := fun h => by linarith only [h,hi]
      dsimp only [faceInput,m]
      rw [merge_at_right (fun j => influence F j = 1/4) _ _ hn,
        merge_at_right (fun j => influence F j = 1/4) _ _ hn]
  refine ⟨m,(density_on_high hM C).trans hBal,?_,?_,?_⟩
  · intro y hy
    refine ⟨facePhase F C y 0, funext fun x => ?_⟩
    apply eq_of_eqOn_of_flip_invariant (facePhase F C y) (fun _ => False)
    · intro i _
      apply (derivative_zero_iff_invariant _ _).mp
      funext x'
      rw [derivative_face,Pi.zero_apply]
      rcases bit_cases (derivative F i.val.val (faceInput F C y x')) with h | h
      · exact h
      · have hh := hSupport i.val i.property _ h
        rw [hMface,hy] at hh
        exact (zero_ne_one hh).elim
    · exact fun _ h => h.elim
  · intro y hy hcard t
    apply two_bit_weight _ hcard _ t
    intro i j hij
    rw [mixed_face]
    change mixed F i.val.val j.val.val (faceInput F C y 0) = 1
    rw [hEdge i.val j.val i.property (all_pairs_adj_of_card_two hcard hij),hMface,hy]
  · intro y hc
    apply three_bit_entropy_le _ hc
    intro i j k _ _ _
    rw [third_face]
    change third F i.val.val j.val.val k.val.val (faceInput F C y 0) = 0
    rw [hC i.val j.val k.val i.property j.property k.property]
    rfl

end InfoTheory.PaperProofs.CubicFeiSharp
