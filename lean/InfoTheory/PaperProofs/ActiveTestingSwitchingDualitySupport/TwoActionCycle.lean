module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.DirectedCycleCosts
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.SwitchingAsymptotic
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

open Filter Set
open scoped Topology

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

/-- On the actual two-action core the least directed cycle mean is
half of the sum of the two directed transition prices. -/
theorem minimumCycleMean_two_actions {A : Type*} [Fintype A] (w : A → A → ℝ)
    (a b : A) (hab : a ≠ b) (hAll : ({a,b} : Set A) = Set.univ) :
    minimumCycleMean w = (w a b+w b a)/2 := by
  classical
  have hCard : Fintype.card A = 2 := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_eq_two_iff.mpr ⟨a,b,hab,hAll⟩
  have hPair (x : A) : x = a ∨ x = b := by
    have h : x ∈ ({a,b} : Set A) := hAll.symm ▸ Set.mem_univ x
    simpa using h
  have hMean (c : SimpleDirectedCycle A) : c.mean w = (w a b+w b a)/2 := by
    obtain ⟨u,p,hp,hs⟩ := c
    have hlen := hs.length_le_card
    rw [hCard] at hlen
    have hl : p.length = 1 := by
      have hpos := List.length_pos_iff.mpr hp
      simp only [List.length_cons] at hlen
      omega
    obtain ⟨v,rfl⟩ := List.length_eq_one_iff.mp hl
    have huv : u ≠ v := by simpa using hs
    rcases hPair u with rfl | rfl <;> rcases hPair v with rfl | rfl
    · exact (huv rfl).elim
    · norm_num [SimpleDirectedCycle.mean,SimpleDirectedCycle.weight,directedSwitchCost]
    · norm_num [SimpleDirectedCycle.mean,SimpleDirectedCycle.weight,directedSwitchCost,add_comm]
    · exact (huv rfl).elim
  let c : SimpleDirectedCycle A := ⟨a,[b],by simp, by simpa using hab⟩
  have he : Set.range (SimpleDirectedCycle.mean w) = {(w a b+w b a)/2} := by
    ext x
    constructor
    · rintro ⟨d,rfl⟩
      exact hMean d
    · intro hx
      exact ⟨c,(hMean c).trans hx.symm⟩
  simp [minimumCycleMean,he]

/-- The two-action specialization of matching graph bounds gives
the manuscript's exact coefficient with the directed edge weights. -/
theorem switching_limit_of_two_action_bounds {A : Type*} [Fintype A] (w : A → A → ℝ)
    (a b : A) (hab : a ≠ b) (hAll : ({a,b} : Set A) = Set.univ)
    (excess : ℝ → ℝ) (lowerErr upperErr : ℝ)
    (hLower : ∀ᶠ α : ℝ in 𝓝[>] (0:ℝ),
      (minimumCycleMean w/Real.log 2)*switchingScale α - lowerErr*Real.log (switchingScale α) ≤ excess α)
    (hUpper : ∀ᶠ α : ℝ in 𝓝[>] (0:ℝ),
      excess α ≤ ((w a b+w b a)/(2*Real.log 2))*switchingScale α+upperErr) :
    Tendsto (fun α => excess α/switchingScale α) (𝓝[>] (0:ℝ))
      (𝓝 ((w a b+w b a)/(2*Real.log 2))) := by
  rw [minimumCycleMean_two_actions w a b hab hAll,div_div] at hLower
  exact switching_limit_of_matched_bounds _ _ _ _ hLower hUpper

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
