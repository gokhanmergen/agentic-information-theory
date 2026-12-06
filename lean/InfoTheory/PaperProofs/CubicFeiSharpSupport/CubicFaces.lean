import InfoTheory.PaperProofs.CubicFeiSharpSupport.CubicComponent
import InfoTheory.PaperProofs.CubicFeiSharpSupport.SwitchFaces
import InfoTheory.PaperProofs.CubicFeiSharpSupport.AffineFourier
import InfoTheory.PaperProofs.CubicFeiSharpSupport.Witness

open InfoTheory
open scoped BigOperators

namespace InfoTheory.PaperProofs.CubicFeiSharp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma spectrum_add_bit (F : Cube ι → Bit) (b : Bit) :
    spectrum (fun x => b+F x) = spectrum F := by
  apply probDist_eq_of_pmf
  exact weight_translate_output F b

private noncomputable def faceContribution (F : Cube ι → Bit) (C : Component F)
    (x : Cube (Members F C)) : Cube ι :=
  merge (fun i => influence F i = 1/4)
    (merge (fun i => label F i = C) x 0) 0

private lemma faceInput_translate (F : Cube ι → Bit) (C : Component F)
    (y : Cube (HighOutsideLow F)) (x : Cube (Members F C)) :
    faceInput F C y x = faceInput F C y 0 + faceContribution F C x := by
  unfold faceInput faceContribution
  rw [← merge_add,add_zero,← merge_add,zero_add,zero_add]

private lemma dot_faceContribution (F : Cube ι → Bit) (C : Component F)
    (t : Cube ι) (x : Cube (Members F C)) :
    dot t (faceContribution F C x) = ∑ v : Members F C, t v.val.val * x v := by
  classical
  let p : ι → Prop := fun i => influence F i = 1/4
  let q : Low F → Prop := fun i => label F i = C
  have he : t = merge p ((splitCube p t).1) ((splitCube p t).2) :=
    ((splitCube p).symm_apply_apply t).symm
  conv_lhs => rw [he]
  rw [faceContribution,dot_merge]
  simp only [dot_zero_right,add_zero]
  have hLow : (splitCube p t).1 = merge q
      (splitCube q (splitCube p t).1).1 (splitCube q (splitCube p t).1).2 :=
    ((splitCube q).symm_apply_apply _).symm
  rw [hLow,dot_merge,dot_zero_right,add_zero]
  rfl

lemma dot_bitUnit_left (i : ι) (x : Cube ι) : dot (bitUnit i) x = x i := by
  rw [dot_comm,dot_bitUnit]

private lemma coordinateTriple_as_affine (i j k : ι) (a b c : Cube ι) (α β γ : Bit)
    (x : Cube ι) :
    coordinateTriple i j k a b c α β γ x =
      (affine α (bitUnit i+a) x,affine β (bitUnit j+b) x,affine γ (bitUnit k+c) x) := by
  apply Prod.ext
  · simp only [coordinateTriple,affine,dot_add_left,dot_bitUnit_left]
    ac_rfl
  · apply Prod.ext <;> simp only [coordinateTriple,affine,dot_add_left,dot_bitUnit_left] <;> ac_rfl

/-- Every face of a component with an internal cubic has the spectrum of a
three-bit point phase. Its affine shift is immaterial to the squared law. -/
theorem cubic_component_spectrum {F : Cube ι → Bit} (hF : DegreeLE 3 F)
    {C : Component F} (hC : ¬ NoInternalCubic F C) :
    3 ≤ Fintype.card (Members F C) ∧
      (∀ y : Cube (HighOutsideLow F),
        spectralEntropy (facePhase F C y) = 3*quarterCost) ∧
      shannonEntropy (faceMixture F C) = 3*quarterCost ∧
      (Fintype.card (Members F C) = 3 →
        ∀ y : Cube (HighOutsideLow F), ∃ b : Bit, ∃ x₀ : Cube (Members F C),
          facePhase F C y = fun x => b + pointPhase x₀ x) := by
  classical
  unfold NoInternalCubic at hC
  push Not at hC
  obtain ⟨i,j,k,hi,hj,hk,hne⟩ := hC
  have hT : third F i j k = fun _ => 1 := by
    obtain ⟨b,hb⟩ := third_derivative_const hF i j k
    rcases bit_cases b with h | h
    · exact (hne (by change derivative (derivative (derivative F i.val) j.val) k.val = 0
                     rw [hb,h]; rfl)).elim
    · simpa [h] using hb
  have hij : i ≠ j := by
    intro h
    subst j
    exact hne (by change derivative (derivative (derivative F i.val) i.val) k.val = 0
                  rw [derivative_self]; rfl)
  have hik : i ≠ k := by
    intro h
    subst k
    apply hne
    change derivative (derivative (derivative F i.val) j.val) i.val = 0
    rw [derivative_comm (derivative F i.val) j.val i.val,derivative_self]
    rfl
  have hjk : j ≠ k := by
    intro h
    subst k
    apply hne
    exact derivative_self (derivative F i.val) j.val
  obtain ⟨a,b,c,α,β,γ,R,hI,hJ,hK,hForm,hLabel,hR,_⟩ :=
    cubic_component_form hF hij hik hjk hT
  let p : Fin 3 → Members F C := ![⟨i,hi⟩,⟨j,hj⟩,⟨k,hk⟩]
  let d := pivotRows i.val j.val k.val a b c
  let row (u : Fin 3) (v : Members F C) : Bit :=
    ![(d v.val.val).1,(d v.val.val).2.1,(d v.val.val).2.2] u
  have hp (u v : Fin 3) : row u (p v) = if u=v then 1 else 0 := by
    fin_cases u <;> fin_cases v <;> simp [row,p,d,hI,hJ,hK]
  have hInjP : Function.Injective p := by
    intro u v h
    have he := congrArg (row u) h
    by_contra hne
    rw [hp,hp,if_pos rfl,if_neg hne] at he
    exact one_ne_zero he
  have hD := dual_injective_of_pivots p hp
  let q (x : Cube ι) := coordinateTriple i.val j.val k.val a b c α β γ x
  let offset (y : Cube (HighOutsideLow F)) : Cube (Fin 3) :=
    ![(q (faceInput F C y 0)).1,(q (faceInput F C y 0)).2.1,(q (faceInput F C y 0)).2.2]
  have hAffine (y : Cube (HighOutsideLow F)) (x : Cube (Members F C)) :
      ![(q (faceInput F C y x)).1,(q (faceInput F C y x)).2.1,(q (faceInput F C y x)).2.2] =
        affinePull row (offset y) x := by
    funext u
    have he (t : Cube ι) (δ : Bit) : affine δ t (faceInput F C y x) =
        affine δ t (faceInput F C y 0) + ∑ v : Members F C, t v.val.val * x v := by
      rw [faceInput_translate F C y x]
      unfold affine
      rw [dot_add_right,dot_faceContribution,add_assoc]
    fin_cases u <;> simp only [q,coordinateTriple_as_affine,Fin.zero_eta,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,affinePull,offset,
      dot,row,d,pivotRows,Pi.add_apply] <;> apply he
  have hRface (y : Cube (HighOutsideLow F)) (x : Cube (Members F C)) :
      R (faceInput F C y x) = R (faceInput F C y 0) := by
    let G := R ∘ faceInput F C y
    apply eq_of_eqOn_of_flip_invariant G (fun _ => False)
    · intro v _ z
      change R (faceInput F C y (flip z v)) = R (faceInput F C y z)
      rw [faceInput_flip]
      exact (derivative_zero_iff_invariant R v.val.val).mp
        (hR v.val (v.property.trans hi.symm)) _
    · exact fun _ h => h.elim
  have hPhase (y : Cube (HighOutsideLow F)) :
      facePhase F C y = fun x => R (faceInput F C y 0) +
        andThree (affinePull row (offset y) x) := by
    funext x
    change F (faceInput F C y x) = _
    rw [hForm,hRface,add_comm]
    rw [← hAffine]
    simp [andThree,monomial,Fin.prod_univ_succ,Fin.prod_univ_zero,tripleProduct,q,mul_assoc]
  have hLaw (y : Cube (HighOutsideLow F)) :
      spectrum (facePhase F C y) = (spectrum andThree).map (dual row) := by
    rw [hPhase,spectrum_add_bit]
    exact weight_affinePull_of_injective andThree hD (offset y)
  have hEnt : spectralEntropy andThree = 3*quarterCost := by
    rw [andThree_pointPhase]
    exact pointPhase_three_entropy _
  have hEntLaw (y : Cube (HighOutsideLow F)) :
      spectralEntropy (facePhase F C y) = 3*quarterCost := by
    unfold spectralEntropy
    rw [hLaw,entropy_map_injective andThree hD,hEnt]
  have hMix : faceMixture F C = (spectrum andThree).map (dual row) := by
    unfold faceMixture
    simp_rw [hLaw]
    apply probDist_eq_of_pmf
    intro t
    rw [averageDist_pmf,avg_const]
  refine ⟨by simpa using Fintype.card_le_of_injective p hInjP,hEntLaw,
    by rw [hMix,entropy_map_injective andThree hD,hEnt],?_⟩
  intro hCard y
  have hSurj : Function.Surjective p :=
    (Fintype.bijective_iff_injective_and_card p).mpr ⟨hInjP,by simpa using hCard.symm⟩ |>.2
  let e := Equiv.ofBijective p ⟨hInjP,hSurj⟩
  have hCoordinate (x : Cube (Members F C)) (u : Fin 3) :
      affinePull row (offset y) x u = offset y u + x (p u) := by
    unfold affinePull dot
    congr 1
    rw [← e.sum_comp]
    change (∑ v : Fin 3, row u (p v) * x (p v)) = x (p u)
    simp [hp,ite_mul]
  refine ⟨R (faceInput F C y 0),fun v => 1 + offset y (e.symm v),?_⟩
  rw [hPhase,andThree_pointPhase]
  funext x
  congr 1
  unfold pointPhase
  congr 1
  apply propext
  constructor
  · intro h
    funext v
    obtain ⟨u,rfl⟩ := hSurj v
    have he := congrFun h u
    rw [hCoordinate] at he
    change x (p u) = 1 + offset y (e.symm (e u))
    rw [e.symm_apply_apply]
    rw [add_comm] at he
    calc
      x (p u) = x (p u) + (offset y u + offset y u) := by rw [bit_add_self,add_zero]
      _ = 1 + offset y u := by rw [← add_assoc,he]
  · intro h
    funext u
    rw [hCoordinate,congrFun h (p u)]
    change offset y u + (1 + offset y (e.symm (e u))) = 1
    rw [e.symm_apply_apply,add_left_comm,bit_add_self,add_zero]

end InfoTheory.PaperProofs.CubicFeiSharp
