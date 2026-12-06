import InfoTheory.PaperProofs.CubicFeiSharpSupport.Deficit
import InfoTheory.PaperProofs.CubicFeiSharpSupport.TripleProducts

open InfoTheory
open scoped BigOperators

namespace InfoTheory.PaperProofs.CubicFeiSharp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private abbrev projectFace (F : Cube ι → Bit) (C : Component F) (x : Cube ι) :
    Cube (Members F C) := fun i => x i.val.val

private lemma project_face_flip_in {F : Cube ι → Bit} (C : Component F) (x : Cube ι)
    (v : Members F C) :
    projectFace F C (flip x v.val.val) = flip (projectFace F C x) v := by
  funext w
  by_cases h : w=v
  · subst w
    simp [projectFace,flip_apply_self]
  · have hn : w.val.val ≠ v.val.val := fun h' => h (Subtype.ext (Subtype.ext h'))
    rw [flip_apply_of_ne _ h]
    exact flip_apply_of_ne x hn

private lemma project_face_flip_out {F : Cube ι → Bit} (C : Component F) (x : Cube ι)
    {v : ι} (h : ∀ w : Members F C, v ≠ w.val.val) :
    projectFace F C (flip x v) = projectFace F C x := by
  funext w
  exact flip_apply_of_ne x (Ne.symm (h w))

private lemma face_derivative_eq {F : Cube ι → Bit} (hF : DegreeLE 3 F)
    (hH : IsEmpty (HighOutsideLow F)) (v : Low F) (x : Cube ι) :
    derivative (facePhase F (label F v) 0) ⟨v,rfl⟩ (projectFace F (label F v) x) =
      derivative F v x := by
  rw [derivative_face]
  apply eq_of_eqOn_of_flip_invariant (derivative F v)
    (fun i => ∃ h : influence F i = 1/4, label F ⟨i,h⟩ = label F v)
  · intro i h
    apply (derivative_zero_iff_invariant _ _).mp
    change mixed F v i = 0
    rcases influence_gap hF i with hi | hi | hi
    · have hz := zero_influence_derivative hi
      change derivative (derivative F v.val) i = 0
      rw [derivative_comm F v.val i,hz]
      rfl
    · by_contra he
      exact h ⟨hi,(label_eq_of_mixed_ne_zero (i := v) (j := ⟨i,hi⟩) he).symm⟩
    · have hn : influence F i ≠ 1/4 := fun he => by linarith only [he,hi]
      exact (hH.false ⟨⟨i,hn⟩,hi⟩).elim
  · intro i hi
    obtain ⟨hi,hl⟩ := hi
    unfold faceInput
    rw [merge_at_left (fun j => influence F j = 1/4) _ _ hi,
      merge_at_left (fun j : Low F => label F j = label F v) _ _ (i := ⟨i,hi⟩) hl]

open scoped Classical in
private lemma phase_sum_reconstruction {F : Cube ι → Bit} (hF : DegreeLE 3 F)
    (hH : IsEmpty (HighOutsideLow F)) :
    ∃ b : Bit, ∀ x, F x = b + ∑ C : Component F, facePhase F C 0 (projectFace F C x) := by
  classical
  let G (x : Cube ι) := ∑ C : Component F, facePhase F C 0 (projectFace F C x)
  have hDeriv (i : ι) : derivative F i = derivative G i := by
    funext x
    rcases influence_gap hF i with hi | hi | hi
    · have hz := zero_influence_derivative hi
      rw [hz]
      apply Eq.symm
      suffices derivative G i = 0 by rw [this]
      apply (derivative_zero_iff_invariant _ _).mpr
      intro z
      apply Finset.sum_congr rfl
      intro C _
      rw [project_face_flip_out C z (fun w hh => by
        have hEq := w.val.property
        rw [← hh,hi] at hEq
        norm_num at hEq)]
    · let v : Low F := ⟨i,hi⟩
      have hTerm : derivative G i x = derivative F i x := by
        unfold derivative G
        rw [← Finset.sum_add_distrib,Finset.sum_eq_single (label F v)]
        · change facePhase F (label F v) 0 (projectFace F (label F v) (flip x v.val)) +
              facePhase F (label F v) 0 (projectFace F (label F v) x) = _
          rw [project_face_flip_in (label F v) x (⟨v,rfl⟩ : Members F (label F v))]
          exact face_derivative_eq hF hH v x
        · intro C _ hc
          rw [project_face_flip_out C x (fun w he => by
            apply hc
            have hV : v = w.val := Subtype.ext he
            exact w.property.symm.trans (congrArg (label F) hV).symm),bit_add_self]
        · simp
      exact hTerm.symm
    · have hn : influence F i ≠ 1/4 := fun h => by linarith only [h,hi]
      exact (hH.false ⟨⟨i,hn⟩,hi⟩).elim
  let R : Cube ι → Bit := fun x => F x+G x
  have hR (i : ι) : derivative R i = 0 := by
    dsimp only [R]
    rw [derivative_add,hDeriv]
    exact funext fun _ => bit_add_self _
  refine ⟨R 0,fun x => ?_⟩
  have hx : R x = R 0 :=
    eq_of_eqOn_of_flip_invariant R (fun _ => False)
      (fun i _ => (derivative_zero_iff_invariant _ _).mp (hR i)) x 0 (fun _ h => h.elim)
  calc
    F x = (F x+G x)+G x := by rw [add_assoc,bit_add_self,add_zero]
    _ = _ := congrArg (fun b => b+G x) hx

private lemma rigidity_from_components {F : Cube ι → Bit} (hF : DegreeLE 3 F)
    (hH : IsEmpty (HighOutsideLow F)) (hC : ∀ C : Component F, GoodComponent F C) :
    IsTripleProduct F := by
  classical
  obtain ⟨b,hSum⟩ := phase_sum_reconstruction hF hH
  have he (C : Component F) : ∃ b : Bit, ∃ x₀ : Cube (Members F C),
      facePhase F C 0 = fun x => b+pointPhase x₀ x :=
    (cubic_component_spectrum hF (hC C).2).2.2.2 (hC C).1 0
  choose c a ha using he
  let r := Fintype.card (Component F)
  let e : Fin r ≃ Component F := (Fintype.equivFin _).symm
  let f (j : Fin r) : Fin 3 ≃ Members F (e j) := (Fintype.equivFinOfCardEq (hC (e j)).1).symm
  let p (v : Fin r × Fin 3) : ι := (f v.1 v.2).val.val
  have hp : Function.Injective p := by
    intro v w hv
    have hv' : (f v.1 v.2).val = (f w.1 w.2).val := Subtype.ext hv
    have hlabel : e v.1 = e w.1 := (f v.1 v.2).property.symm.trans
      ((congrArg (label F) hv').trans (f w.1 w.2).property)
    have h₁ := e.injective hlabel
    obtain ⟨v₁,v₂⟩ := v
    obtain ⟨w₁,w₂⟩ := w
    change v₁=w₁ at h₁
    subst w₁
    exact Prod.ext rfl ((f v₁).injective (Subtype.ext hv'))
  refine ⟨r,⟨p,hp⟩,b+∑ C, c C,fun j k => a (e j) (f j k),?_⟩
  intro x
  have hPoint (j : Fin r) :
      pointPhase (a (e j)) (projectFace F (e j) x) =
        pointPhase (fun k => a (e j) (f j k)) (fun k => x (p (j,k))) := by
    unfold pointPhase
    have hEq : projectFace F (e j) x = a (e j) ↔
        (fun k => x (p (j,k))) = (fun k => a (e j) (f j k)) := by
      constructor
      · intro hh
        funext k
        exact congrFun hh (f j k)
      · intro hh
        funext v
        obtain ⟨k,rfl⟩ := (f j).surjective v
        exact congrFun hh k
    simp only [hEq]
  have hPoints : (∑ C : Component F, pointPhase (a C) (projectFace F C x)) =
      ∑ j : Fin r, pointPhase (fun k => a (e j) (f j k)) (fun k => x (p (j,k))) :=
    (e.sum_comp (fun C => pointPhase (a C) (projectFace F C x))).symm.trans
      (Finset.sum_congr rfl (fun j _ => hPoint j))
  rw [hSum]
  simp_rw [ha,Finset.sum_add_distrib,← add_assoc]
  exact congrArg (fun v : Bit => b + (∑ C, c C) + v) hPoints

/-- Equality over the degree-at-most-three class is exactly a signed
product of point phases on disjoint triples. -/
theorem spectral_equality_iff {F : Cube ι → Bit} (hF : DegreeLE 3 F) :
    spectralEntropy F = sharpConstant*(∑ i, influence F i) ↔ IsTripleProduct F := by
  constructor
  · intro he
    have h := spectral_deficit hF
    rw [he,sub_self] at h
    have hHigh (i : HighOutsideLow F) : 0 ≤ influence F i.val.val := by
      linarith only [i.property]
    have hSum : 0 ≤ ∑ i : HighOutsideLow F, influence F i.val.val :=
      Finset.sum_nonneg fun i _ => hHigh i
    have hBad : 0 ≤ (badCount F : ℝ) := Nat.cast_nonneg _
    have hBad0 : badCount F = 0 := by
      exact_mod_cast (show (badCount F : ℝ) = 0 by linarith only [h,hBad,hSum])
    have hSum0 : (∑ i : HighOutsideLow F, influence F i.val.val) = 0 := by
      linarith only [h,hBad,hSum]
    have hEmpty : IsEmpty (HighOutsideLow F) := ⟨fun i => by
      have hh := Finset.single_le_sum (f := fun i : HighOutsideLow F => influence F i.val.val)
        (fun j _ => hHigh j) (Finset.mem_univ i)
      rw [hSum0] at hh
      linarith only [hh,i.property]⟩
    apply rigidity_from_components hF hEmpty
    intro C
    classical
    by_contra hn
    have hh := Finset.single_le_sum
      (f := fun C : Component F => if GoodComponent F C then 0 else Fintype.card (Members F C))
      (fun C _ => Nat.zero_le _) (Finset.mem_univ C)
    change _ ≤ badCount F at hh
    rw [if_neg hn,hBad0] at hh
    have hp := @Fintype.card_pos _ _ (nonempty_members F C)
    omega
  · exact tripleProduct_exact

end InfoTheory.PaperProofs.CubicFeiSharp
