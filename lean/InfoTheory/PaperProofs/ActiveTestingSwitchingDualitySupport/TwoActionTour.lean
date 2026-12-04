module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.CoreTourOptima
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.TwoActionCycle

@[expose] public section

open Filter Set
open scoped Topology

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

/-- Every Hamiltonian tour on a two-vertex core uses each of the two
directed edges exactly once. -/
theorem minimumHamiltonianWeight_two_actions {A : Type*} [Fintype A] (w : A → A → ℝ)
    (h : 0 < Fintype.card A) (a b : A) (hab : a ≠ b) (hAll : ({a,b} : Set A) = Set.univ) :
    minimumHamiltonianWeight w h = w a b+w b a := by
  classical
  have hc : Fintype.card A = 2 := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_eq_two_iff.mpr ⟨a,b,hab,hAll⟩
  obtain ⟨v,hv⟩ := exists_minimumHamiltonianWeight w h
  rw [← hv]
  let action := cyclicTourAction h v
  have hDiff : action 0 ≠ action 1 := by
    intro he
    have hh := v.injective he
    have h01 := congrArg Fin.val hh
    change 0 % Fintype.card A = 1 % Fintype.card A at h01
    simp [hc] at h01
  have hCycle : action 2 = action 0 := by
    have he := cyclicTourAction_periodic h v 0
    change action (0+Fintype.card A) = action 0 at he
    simpa only [hc,Nat.zero_add] using he
  change (∑ n ∈ Finset.range (Fintype.card A), w (action n) (action (n+1))) = _
  rw [hc,Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,hCycle]
  have hAB (x : A) : x = a ∨ x = b := by
    have hx : x ∈ ({a,b} : Set A) := hAll.symm ▸ Set.mem_univ x
    simpa using hx
  rcases hAB (action 0) with h0 | h0 <;> rcases hAB (action 1) with h1 | h1
  · exact (hDiff (h0.trans h1.symm)).elim
  · rw [h0,h1]
  · rw [h0,h1,add_comm]
  · exact (hDiff (h0.trans h1.symm)).elim

/-- The two graph coefficients match when the core has two vertices. -/
theorem two_action_switching_coefficients {A : Type*} [Fintype A] (w : A → A → ℝ)
    (h : 0 < Fintype.card A) (a b : A) (hab : a ≠ b) (hAll : ({a,b} : Set A) = Set.univ) :
    ((Fintype.card A:ℝ)-1)/(Fintype.card A:ℝ)*minimumHamiltonianWeight w h/Real.log 2 =
      minimumCycleMean w/Real.log 2 := by
  have hc : Fintype.card A = 2 := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_eq_two_iff.mpr ⟨a,b,hab,hAll⟩
  rw [minimumHamiltonianWeight_two_actions w h a b hab hAll,minimumCycleMean_two_actions w a b hab hAll,hc]
  norm_num
  ring

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
