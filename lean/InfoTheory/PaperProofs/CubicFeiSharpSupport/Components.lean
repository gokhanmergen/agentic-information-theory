import InfoTheory.PaperProofs.CubicFeiSharpSupport.Plane
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite

open scoped BigOperators

namespace InfoTheory.PaperProofs.CubicFeiSharp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev Component (F : Cube ι → Bit) := (lowGraph F).ConnectedComponent

abbrev label (F : Cube ι → Bit) := (lowGraph F).connectedComponentMk

abbrev Members (F : Cube ι → Bit) (C : Component F) := {i : Low F // label F i = C}

abbrev mixed (F : Cube ι → Bit) (i j : ι) := derivative (derivative F i) j

abbrev third (F : Cube ι → Bit) (i j k : ι) := derivative (mixed F i j) k

def NoInternalCubic (F : Cube ι → Bit) (C : Component F) : Prop :=
  ∀ i j k : Low F, label F i = C → label F j = C → label F k = C →
    third F i j k = 0

lemma label_eq_of_mixed_ne_zero {F : Cube ι → Bit} {i j : Low F} (h : mixed F i j ≠ 0) :
    label F i = label F j := by
  by_cases hij : i=j
  · rw [hij]
  · exact SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
      (G := lowGraph F) (v := i) (w := j) ⟨hij,h⟩

lemma incident_mixed_eq {F : Cube ι → Bit} (hF : DegreeLE 3 F) {C : Component F}
    (hC : NoInternalCubic F C) {i j k : Low F} (hi : label F i = C)
    (hij : (lowGraph F).Adj i j) (hik : (lowGraph F).Adj i k) :
    mixed F i j = mixed F i k := by
  obtain ⟨P,hP⟩ := low_derivative_plane hF i
  have h₁ : derivative (twoBitProduct ∘ P.val) j ≠ 0 := hP ▸ hij.2
  have h₂ : derivative (twoBitProduct ∘ P.val) k ≠ 0 := hP ▸ hik.2
  have hj := (label_eq_of_mixed_ne_zero hij.2).symm.trans hi
  have hk := (label_eq_of_mixed_ne_zero hik.2).symm.trans hi
  have hShift : P.shift j = P.shift k := by
    by_contra h
    have h' := P.difference_of_two_shifts j k ((P.nonzero_shift_iff j).mp h₁)
      ((P.nonzero_shift_iff k).mp h₂) h
    have hz := hC i j k hi hj hk
    change derivative (derivative (derivative F i) j) k = 0 at hz
    rw [hP,h'] at hz
    exact one_ne_zero (congrFun hz 0)
  change derivative (derivative F i) j = derivative (derivative F i) k
  rw [hP,P.derivative_product,P.derivative_product,hShift]

lemma adjacency_of_reachable_ne {F : Cube ι → Bit} {i j : Low F}
    (h : (lowGraph F).Reachable i j) (hne : i ≠ j) :
    ∃ k, (lowGraph F).Adj i k := by
  obtain ⟨w⟩ := h
  cases w with
  | nil => exact (hne rfl).elim
  | cons hu _ => exact ⟨_,hu⟩

lemma component_has_neighbors {F : Cube ι → Bit} {C : Component F}
    {i j : Low F} (hi : label F i = C) (hij : (lowGraph F).Adj i j)
    (v : Low F) (hv : label F v = C) : ∃ w, (lowGraph F).Adj v w := by
  by_cases h : v=i
  · subst v
    exact ⟨j,hij⟩
  · exact adjacency_of_reachable_ne
      (SimpleGraph.ConnectedComponent.exact (hv.trans hi.symm)) h

/-- In a component without an internal cubic every edge uses the same
nonconstant affine switch. It depends only on high-influence coordinates. -/
theorem exists_component_switch {F : Cube ι → Bit} (hF : DegreeLE 3 F)
    {C : Component F} (hC : NoInternalCubic F C)
    {i j : Low F} (hi : label F i = C) (hij : (lowGraph F).Adj i j) :
    ∃ M : Cube ι → Bit, DegreeLE 1 M ∧ density M = 1/2 ∧
      (∀ k, ¬(3/8 ≤ influence F k) → derivative M k = 0) ∧
      (∀ v w : Low F, label F v = C → (lowGraph F).Adj v w → mixed F v w = M) ∧
      ∀ v : Low F, label F v = C → ∀ x, derivative F v x = 1 → M x = 1 := by
  classical
  let M := mixed F i j
  let N (v : Low F) := if h : ∃ w, (lowGraph F).Adj v w then mixed F v h.choose else 0
  have hN (v w : Low F) (hv : label F v = C) (hadj : (lowGraph F).Adj v w) :
      N v = mixed F v w := by
    have h : ∃ w, (lowGraph F).Adj v w := ⟨w,hadj⟩
    simp only [N,dite_eq_left h]
    exact incident_mixed_eq hF hC hv h.choose_spec hadj
  have hEdge (v w : Low F) (hv : label F v = C) (hadj : (lowGraph F).Adj v w) :
      N v = N w := by
    have hw := (label_eq_of_mixed_ne_zero hadj.2).symm.trans hv
    rw [hN v w hv hadj,hN w v hw hadj.symm]
    exact derivative_comm F v w
  have hWalk {v w : Low F} (path : (lowGraph F).Walk v w) (hv : label F v = C) :
      N v = N w := by
    induction path with
    | nil => rfl
    | @cons v w _ h path ih =>
      exact (hEdge v w hv h).trans (ih ((label_eq_of_mixed_ne_zero h.2).symm.trans hv))
  have hCommon (v w : Low F) (hv : label F v = C) (hadj : (lowGraph F).Adj v w) :
      mixed F v w = M := by
    obtain ⟨path⟩ := SimpleGraph.ConnectedComponent.exact (hv.trans hi.symm)
    exact (hN v w hv hadj).symm.trans ((hWalk path hv).trans (hN i j hi hij))
  have hM : DegreeLE 1 M := degree_derivative (degree_derivative hF i) j
  obtain ⟨Plane,hPlane⟩ := low_derivative_plane hF i
  have hm : derivative (twoBitProduct ∘ Plane.val) j ≠ 0 := hPlane ▸ hij.2
  obtain ⟨x₀,x₁,h₀,h₁⟩ := Plane.first_difference_nonconstant j hm
  have hBal : density M = 1/2 := by
    obtain ⟨c,t,hc⟩ := degree_one_affine hM
    rw [hc]
    apply density_affine_of_ne_zero
    intro ht
    have hx₀ : M x₀ = 0 := by change derivative (derivative F i) j x₀ = 0; rw [hPlane]; exact h₀
    have hx₁ : M x₁ = 1 := by change derivative (derivative F i) j x₁ = 1; rw [hPlane]; exact h₁
    simp [hc,ht,affine] at hx₀ hx₁
    exact zero_ne_one (hx₀.symm.trans hx₁)
  refine ⟨M,hM,hBal,?_,hCommon,?_⟩
  · intro k hk
    rcases influence_gap hF k with hz | h | h
    · have hkz := zero_influence_derivative hz
      unfold M
      rw [derivative_comm (derivative F i) j k,derivative_comm F i k,hkz]
      rfl
    · let l : Low F := ⟨k,h⟩
      by_cases hl : label F l = C
      · exact hC i j l hi ((label_eq_of_mixed_ne_zero hij.2).symm.trans hi) hl
      · have hNo : mixed F i k = 0 := by
          by_contra hne
          exact hl ((label_eq_of_mixed_ne_zero (i := i) (j := l) hne).symm.trans hi)
        unfold M
        rw [derivative_comm (derivative F i) j k]
        change derivative (mixed F i k) j = 0
        rw [hNo]
        rfl
    · exact (hk h).elim
  · intro v hv x hx
    obtain ⟨w,hw⟩ := component_has_neighbors hi hij v hv
    obtain ⟨P,hP⟩ := low_derivative_plane hF v
    have h : derivative (twoBitProduct ∘ P.val) w ≠ 0 := hP ▸ hw.2
    have hS := shiftedDifference_support (P.shift w) (P.val x) ((P.nonzero_shift_iff w).mp h)
      (by simpa [hP,Function.comp_def] using hx)
    rw [← hCommon v w hv hw]
    change derivative (derivative F v) w x = 1
    rw [hP,P.derivative_product]
    exact hS

end InfoTheory.PaperProofs.CubicFeiSharp
