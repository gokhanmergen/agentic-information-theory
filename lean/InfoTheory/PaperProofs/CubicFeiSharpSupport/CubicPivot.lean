import InfoTheory.PaperProofs.CubicFeiSharpSupport.Plane

open Finset
open scoped BigOperators

namespace InfoTheory.PaperProofs.CubicFeiSharp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma reset_extra_of_derivative_zero {G : Cube ι → Bit} (s : Finset ι) {i : ι}
    (h : derivative G i = 0) (x : Cube ι) :
    G (reset s x) = G (reset (insert i s) x) := by
  have he : reset {i} (reset s x) = reset (insert i s) x := by rw [reset_union]; simp
  rw [reconstruct_one G i (reset s x),h,Pi.zero_apply,mul_zero,add_zero,he]

lemma reset_extra_middle {F : Cube ι → Bit} (i j k : ι) (x : Cube ι) :
    derivative (derivative F i) k (reset {j,k} x) =
      derivative (derivative F i) k (reset {i,j,k} x) := by
  apply reset_extra_of_derivative_zero
  rw [derivative_comm (derivative F i) k i,derivative_self]
  funext x
  simp [derivative]

lemma triple_derivative_perm_middle (F : Cube ι → Bit) (i j k : ι) :
    derivative (derivative (derivative F i) j) k =
      derivative (derivative (derivative F j) i) k := by rw [derivative_comm F i j]

lemma triple_derivative_perm_outer (F : Cube ι → Bit) (i j k : ι) :
    derivative (derivative (derivative F i) j) k =
      derivative (derivative (derivative F i) k) j := derivative_comm (derivative F i) _ _

/-- Each cubic pivot triple whose coordinates have influence one quarter
splits off a product of three shifted coordinate bits. -/
theorem cubic_pivot_factor {F : Cube ι → Bit} (hF : DegreeLE 3 F)
    {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hI : influence F i = 1/4) (hJ : influence F j = 1/4) (hK : influence F k = 1/4)
    (hTriple : derivative (derivative (derivative F i) j) k = fun _ => 1) :
    ∃ A B C R : Cube ι → Bit, DegreeLE 1 A ∧ DegreeLE 1 B ∧ DegreeLE 1 C ∧
      (∀ x, A (reset {i,j,k} x) = A x) ∧ (∀ x, B (reset {i,j,k} x) = B x) ∧
      (∀ x, C (reset {i,j,k} x) = C x) ∧
      derivative R i = 0 ∧ derivative R j = 0 ∧ derivative R k = 0 ∧
      ∀ x, F x = (x i+A x)*(x j+B x)*(x k+C x)+R x := by
  let A := fun x => derivative (derivative F j) k (reset {i,j,k} x)
  let B := fun x => derivative (derivative F i) k (reset {i,j,k} x)
  let C := fun x => derivative (derivative F i) j (reset {i,j,k} x)
  let G := fun x : Cube ι => (x i+A x)*(x j+B x)*(x k+C x)
  let R := fun x => F x+G x
  have hAr (x : Cube ι) : A (reset {i,j,k} x) = A x := by simp [A,reset_union]
  have hBr (x : Cube ι) : B (reset {i,j,k} x) = B x := by simp [B,reset_union]
  have hCr (x : Cube ι) : C (reset {i,j,k} x) = C x := by simp [C,reset_union]
  have hShift (P : Cube ι → Bit) (hP : ∀ x, P (reset {i,j,k} x) = P x)
      {l : ι} (hl : l ∈ ({i,j,k} : Finset ι)) (x : Cube ι) : P (flip x l) = P x := by
    rw [← hP (flip x l),reset_after_flip hl,hP]
  have hFi (x : Cube ι) : derivative F i x = (x j+B x)*(x k+C x) := by
    have h := quadratic_quarter_at_pair (degree_derivative hF i) hjk hTriple
      ((influence_eq_density F i).symm.trans hI) x
    rw [reset_extra_middle] at h
    have h' := reset_extra_middle (F := F) i k j x
    rw [show ({k,j} : Finset ι) = {j,k} by ext l; simp [or_comm]] at h'
    rw [h'] at h
    exact h
  have hFj (x : Cube ι) : derivative F j x = (x i+A x)*(x k+C x) := by
    have hTriple' := (triple_derivative_perm_middle F i j k).symm.trans hTriple
    have h := quadratic_quarter_at_pair (degree_derivative hF j) hik hTriple'
      ((influence_eq_density F j).symm.trans hJ) x
    rw [reset_extra_middle] at h
    have h' := reset_extra_middle (F := F) j k i x
    rw [show ({k,i} : Finset ι) = {i,k} by ext l; simp [or_comm]] at h'
    rw [h',show ({j,i,k} : Finset ι) = {i,j,k} by ext l; simp [or_assoc,or_comm,or_left_comm],
      derivative_comm F j i] at h
    exact h
  have hFk (x : Cube ι) : derivative F k x = (x i+A x)*(x j+B x) := by
    have hTriple' := (triple_derivative_perm_outer F i j k).symm.trans hTriple
    have hTriple'' := (triple_derivative_perm_middle F i k j).symm.trans hTriple'
    have h := quadratic_quarter_at_pair (degree_derivative hF k) hij hTriple''
      ((influence_eq_density F k).symm.trans hK) x
    rw [reset_extra_middle] at h
    have h' := reset_extra_middle (F := F) k j i x
    rw [show ({j,i} : Finset ι) = {i,j} by ext l; simp [or_comm]] at h'
    rw [h',show ({k,i,j} : Finset ι) = {i,j,k} by ext l; simp [or_assoc,or_comm,or_left_comm],
      derivative_comm F k j,derivative_comm F k i] at h
    exact h
  have hGi (x : Cube ι) : derivative G i x = (x j+B x)*(x k+C x) := by
    unfold derivative G
    simp only [hShift A hAr (by simp : i ∈ ({i,j,k}:Finset ι)),
      hShift B hBr (by simp : i ∈ ({i,j,k}:Finset ι)),
      hShift C hCr (by simp : i ∈ ({i,j,k}:Finset ι)),
      flip_apply_self, flip_apply_of_ne _ hij.symm,flip_apply_of_ne _ hik.symm]
    have hh := bit_add_self ((x i+A x)*(x j+B x)*(x k+C x))
    linear_combination hh
  have hGj (x : Cube ι) : derivative G j x = (x i+A x)*(x k+C x) := by
    unfold derivative G
    simp only [hShift A hAr (by simp : j ∈ ({i,j,k}:Finset ι)),
      hShift B hBr (by simp : j ∈ ({i,j,k}:Finset ι)),
      hShift C hCr (by simp : j ∈ ({i,j,k}:Finset ι)),
      flip_apply_self, flip_apply_of_ne _ hij,flip_apply_of_ne _ hjk.symm]
    have hh := bit_add_self ((x i+A x)*(x j+B x)*(x k+C x))
    linear_combination hh
  have hGk (x : Cube ι) : derivative G k x = (x i+A x)*(x j+B x) := by
    unfold derivative G
    simp only [hShift A hAr (by simp : k ∈ ({i,j,k}:Finset ι)),
      hShift B hBr (by simp : k ∈ ({i,j,k}:Finset ι)),
      hShift C hCr (by simp : k ∈ ({i,j,k}:Finset ι)),
      flip_apply_self, flip_apply_of_ne _ hik,flip_apply_of_ne _ hjk]
    have hh := bit_add_self ((x i+A x)*(x j+B x)*(x k+C x))
    linear_combination hh
  have hR (l : ι) (h : derivative F l = derivative G l) : derivative R l = 0 := by
    rw [show R = fun x => F x+G x from rfl,derivative_add,h]
    exact funext fun x => bit_add_self _
  refine ⟨A,B,C,R,degree_reset (degree_derivative (degree_derivative hF j) k) _,
    degree_reset (degree_derivative (degree_derivative hF i) k) _,
    degree_reset (degree_derivative (degree_derivative hF i) j) _,
    hAr,hBr,hCr,hR i (funext fun x => (hFi x).trans (hGi x).symm),
    hR j (funext fun x => (hFj x).trans (hGj x).symm),
    hR k (funext fun x => (hFk x).trans (hGk x).symm),?_⟩
  intro x
  change F x = G x + (F x+G x)
  rw [add_left_comm,bit_add_self,add_zero]

end InfoTheory.PaperProofs.CubicFeiSharp
