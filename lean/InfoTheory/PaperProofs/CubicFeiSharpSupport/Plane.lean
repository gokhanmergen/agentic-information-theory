import InfoTheory.PaperProofs.CubicFeiSharpSupport.Interactions

open scoped BigOperators
open Finset

namespace InfoTheory.PaperProofs.CubicFeiSharp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def twoBitProduct (z : Bit × Bit) : Bit := z.1*z.2

def shiftedDifference (u z : Bit × Bit) : Bit := twoBitProduct (z+u)+twoBitProduct z

lemma shiftedDifference_support (u z : Bit × Bit) (hu : u ≠ 0) (hz : twoBitProduct z = 1) :
    shiftedDifference u z = 1 := by
  have h : ∀ u z : Bit × Bit, u ≠ 0 → twoBitProduct z = 1 → shiftedDifference u z = 1 := by decide
  exact h u z hu hz

lemma shiftedDifference_nonconstant {u : Bit × Bit} (h : u ≠ 0) :
    ∃ z₀ z₁ : Bit × Bit, shiftedDifference u z₀ = 0 ∧ shiftedDifference u z₁ = 1 := by
  have H : ∀ u : Bit × Bit, u ≠ 0 →
      ∃ z₀ z₁ : Bit × Bit, shiftedDifference u z₀ = 0 ∧ shiftedDifference u z₁ = 1 := by decide
  exact H u h

lemma shiftedDifference_second_nonzero (u v z : Bit × Bit)
    (hu : u ≠ 0) (hv : v ≠ 0) (h : u ≠ v) :
    shiftedDifference u (z+v) + shiftedDifference u z = 1 := by
  have H : ∀ u v z : Bit × Bit, u ≠ 0 → v ≠ 0 → u ≠ v →
      shiftedDifference u (z+v) + shiftedDifference u z = 1 := by decide
  exact H u v z hu hv h

lemma shiftedDifference_of_zero (z : Bit × Bit) : shiftedDifference 0 z = 0 := by
  simp [shiftedDifference, bit_add_self]

structure AffinePlane (ι : Type*) [Fintype ι] where
  c : Bit
  d : Bit
  a : Cube ι
  b : Cube ι
  onto : Function.Surjective (fun x => (affine c a x,affine d b x))

def AffinePlane.val (P : AffinePlane ι) (x : Cube ι) : Bit × Bit :=
  (affine P.c P.a x, affine P.d P.b x)

def AffinePlane.shift (P : AffinePlane ι) (i : ι) : Bit × Bit := (P.a i,P.b i)

lemma AffinePlane.val_flip (P : AffinePlane ι) (x : Cube ι) (i : ι) :
    P.val (flip x i) = P.val x + P.shift i := by
  simp [AffinePlane.val,AffinePlane.shift,affine,flip,dot_add_right,add_assoc]

lemma AffinePlane.derivative_product (P : AffinePlane ι) (i : ι) :
    derivative (twoBitProduct ∘ P.val) i = fun x => shiftedDifference (P.shift i) (P.val x) := by
  funext x
  simp [derivative,AffinePlane.val_flip,shiftedDifference]

lemma dot_smul_right (a x : Cube ι) (b : Bit) : dot a (b • x) = b * dot a x := by
  unfold dot
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change a i*(b*x i) = b*(a i*x i)
  ring

theorem exists_affinePlane {F : Cube ι → Bit} (hQ : DegreeLE 2 F) (hm : density F = 1/4) :
    ∃ P : AffinePlane ι, F = twoBitProduct ∘ P.val := by
  obtain ⟨i,j,hij,c,d,a,b,hai,haj,hbi,hbj,hF⟩ := quadratic_quarter_structure hQ hm
  let a' := a+bitUnit i
  let b' := b+bitUnit j
  have a_i : a' i = 1 := by simp [a',bitUnit,hai]
  have a_j : a' j = 0 := by simp [a',bitUnit,haj,Pi.single_eq_of_ne hij.symm]
  have b_i : b' i = 0 := by simp [b',bitUnit,hbi,Pi.single_eq_of_ne hij]
  have b_j : b' j = 1 := by simp [b',bitUnit,hbj]
  have ho : Function.Surjective (fun x => (affine c a' x,affine d b' x)) := by
    intro z
    refine ⟨(z.1+c) • bitUnit i+(z.2+d) • bitUnit j,?_⟩
    apply Prod.ext
    · simpa [affine,dot_add_right,dot_smul_right,a_i,a_j] using
        (show c+(z.1+c)=z.1 by rw [add_left_comm,bit_add_self,add_zero])
    · simpa [affine,dot_add_right,dot_smul_right,b_i,b_j] using
        (show d+(z.2+d)=z.2 by rw [add_left_comm,bit_add_self,add_zero])
  refine ⟨⟨c,d,a',b',ho⟩,?_⟩
  funext x
  simpa [twoBitProduct,AffinePlane.val,Function.comp_def,a',b',affine,dot_add_left,
    add_comm,add_left_comm,add_assoc] using hF x

lemma low_derivative_plane {F : Cube ι → Bit} (hF : DegreeLE 3 F) (i : Low F) :
    ∃ P : AffinePlane ι, derivative F i = twoBitProduct ∘ P.val := by
  apply exists_affinePlane (degree_derivative hF i)
  exact (influence_eq_density F i).symm.trans i.property

lemma AffinePlane.nonzero_shift_iff (P : AffinePlane ι) (j : ι) :
    derivative (twoBitProduct ∘ P.val) j ≠ 0 ↔ P.shift j ≠ 0 := by
  rw [P.derivative_product]
  constructor
  · intro h hz
    apply h
    funext x
    simp [hz,shiftedDifference_of_zero]
  · intro h he
    obtain ⟨z₀,z₁,_,hz₁⟩ := shiftedDifference_nonconstant h
    obtain ⟨x,hx⟩ := P.onto z₁
    change P.val x = z₁ at hx
    have hv := congrFun he x
    simp [hx,hz₁] at hv

lemma AffinePlane.first_difference_nonconstant (P : AffinePlane ι) (j : ι)
    (h : derivative (twoBitProduct ∘ P.val) j ≠ 0) :
    ∃ x y, derivative (twoBitProduct ∘ P.val) j x = 0 ∧
      derivative (twoBitProduct ∘ P.val) j y = 1 := by
  obtain ⟨z₀,z₁,h₀,h₁⟩ := shiftedDifference_nonconstant ((P.nonzero_shift_iff j).mp h)
  obtain ⟨x,hx⟩ := P.onto z₀
  obtain ⟨y,hy⟩ := P.onto z₁
  change P.val x = z₀ at hx
  change P.val y = z₁ at hy
  refine ⟨x,y,?_,?_⟩ <;> simp [P.derivative_product,hx,hy,h₀,h₁]

lemma AffinePlane.difference_of_two_shifts (P : AffinePlane ι) (j k : ι)
    (hj : P.shift j ≠ 0) (hk : P.shift k ≠ 0) (hjk : P.shift j ≠ P.shift k) :
    derivative (derivative (twoBitProduct ∘ P.val) j) k = fun _ => 1 := by
  rw [P.derivative_product]
  funext x
  rw [derivative,P.val_flip]
  exact shiftedDifference_second_nonzero _ _ _ hj hk hjk

end InfoTheory.PaperProofs.CubicFeiSharp
