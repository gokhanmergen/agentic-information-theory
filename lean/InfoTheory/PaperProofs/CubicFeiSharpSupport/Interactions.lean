import InfoTheory.PaperProofs.CubicFeiSharpSupport.Quadratic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

open scoped BigOperators
open Finset

namespace InfoTheory.PaperProofs.CubicFeiSharp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma derivative_add (F G : Cube ι → Bit) (i : ι) :
    derivative (fun x => F x+G x) i = derivative F i + derivative G i := by
  funext x
  simp only [derivative,Pi.add_apply]
  abel

lemma derivative_comm (F : Cube ι → Bit) (i j : ι) :
    derivative (derivative F i) j = derivative (derivative F j) i := by
  funext x
  simp only [derivative,flip]
  rw [add_right_comm x (bitUnit j) (bitUnit i)]
  abel

lemma derivative_self (F : Cube ι → Bit) (i : ι) : derivative (derivative F i) i = 0 := by
  funext x
  simp only [derivative,flip,add_assoc,cube_add_self,add_zero,Pi.zero_apply]
  rw [show F x + (F (x + bitUnit i) + (F (x + bitUnit i)+F x)) =
    (F x+F x)+(F (x+bitUnit i)+F (x+bitUnit i)) by abel,bit_add_self,bit_add_self,add_zero]

lemma third_derivative_const {F : Cube ι → Bit} (h : DegreeLE 3 F) (i j k : ι) :
    ∃ b, derivative (derivative (derivative F i) j) k = fun _ => b :=
  degree_zero_constant (degree_derivative (degree_derivative (degree_derivative h i) j) k)

lemma subsetInput_insert {s : Finset ι} {i : ι} (hi : i ∉ s) :
    subsetInput (insert i s) = subsetInput s+bitUnit i := by
  funext j
  by_cases hji : j=i
  · subst j
    simp [subsetInput,bitUnit,hi]
  · simp [subsetInput,hji,bitUnit,Pi.single_eq_of_ne hji]

lemma reach_by_flips (x y : Cube ι) :
    x + subsetInput (Finset.univ.filter fun i => x i ≠ y i) = y := by
  classical
  funext i
  change x i + subsetInput (Finset.univ.filter fun i => x i ≠ y i) i = y i
  simp only [subsetInput,Finset.mem_filter,Finset.mem_univ,true_and]
  rcases bit_cases (x i) with hx | hx <;> rcases bit_cases (y i) with hy | hy <;>
    simp [hx,hy,show (1:Bit)+1=0 by decide]

/-- Invariance under each flip outside the retained coordinates implies
dependence on just those coordinates. -/
lemma eq_of_eqOn_of_flip_invariant (F : Cube ι → Bit) (p : ι → Prop)
    (hF : ∀ i, ¬p i → ∀ x, F (flip x i) = F x)
    (x y : Cube ι) (hxy : ∀ i, p i → x i = y i) : F x = F y := by
  classical
  have hs (s : Finset ι) (h : ∀ i ∈ s, ¬p i) : F (x+subsetInput s) = F x := by
    induction s using Finset.induction_on with
    | empty =>
      have he : (subsetInput (∅ : Finset ι) : Cube ι) = 0 := by funext i; simp [subsetInput]
      simp [he]
    | insert i s hi ih =>
      rw [subsetInput_insert hi,← add_assoc]
      change F (flip (x+subsetInput s) i) = _
      exact (hF i (h i (mem_insert_self _ _)) _).trans
        (ih fun j hj => h j (mem_insert_of_mem hj))
  rw [← reach_by_flips x y]
  exact (hs (Finset.univ.filter fun i => x i ≠ y i) (fun i hi h => by
    have hi' : x i ≠ y i := (mem_filter.mp hi).2
    exact hi' (hxy i h))).symm

abbrev Low (F : Cube ι → Bit) := {i : ι // influence F i = 1/4}

abbrev High (F : Cube ι → Bit) := {i : ι // 3/8 ≤ influence F i}

theorem influence_gap {F : Cube ι → Bit} (hF : DegreeLE 3 F) (i : ι) :
    influence F i = 0 ∨ influence F i = 1/4 ∨ 3/8 ≤ influence F i := by
  rw [influence_eq_density]
  exact quadratic_influence_gap (degree_derivative hF i)

lemma zero_influence_derivative {F : Cube ι → Bit} {i : ι} (h : influence F i = 0) :
    derivative F i = 0 := (density_eq_zero_iff (derivative F i)).mp ((influence_eq_density F i).symm.trans h)

def lowGraph (F : Cube ι → Bit) : SimpleGraph (Low F) where
  Adj i j := i ≠ j ∧ derivative (derivative F i) j ≠ 0
  symm := ⟨fun i j h => ⟨h.1.symm,derivative_comm F i j ▸ h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

end InfoTheory.PaperProofs.CubicFeiSharp
