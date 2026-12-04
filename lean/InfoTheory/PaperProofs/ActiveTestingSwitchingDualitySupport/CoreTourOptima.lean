module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.GraphPeeling
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.PhaseATourCost
public import Mathlib.Data.Finset.Sort

@[expose] public section

open Set

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

variable {A : Type*} [DecidableEq A] [Fintype A]

/-- The removal rank also orders the vertices peeled from a nonempty
core. An outgoing edge points to a strictly earlier removal stage. -/
theorem exists_removed_peeling_order (edge : A → A → Prop) (S : Finset A) :
    ∃ rank : (S \ peelingCore edge S : Finset A) → ℕ,
      ∀ a b, edge a.val b.val → rank b < rank a := by
  classical
  let T := S \ peelingCore edge S
  have hExists (a : T) : ∃ n, a.val ∉ peelingStage edge S n :=
    ⟨S.card, (Finset.mem_sdiff.mp a.property).2⟩
  let rank (a : T) := Nat.find (hExists a)
  have hDrop (a : T) : a.val ∉ peelingStage edge S (rank a) := Nat.find_spec (hExists a)
  have hAlive (a : T) (n : ℕ) (hn : n < rank a) : a.val ∈ peelingStage edge S n :=
    not_not.mp (Nat.find_min (hExists a) hn)
  refine ⟨rank, fun a b he => ?_⟩
  by_contra! hn
  have hpos : 0 < rank a := by
    by_contra! h
    have hz : rank a = 0 := by omega
    exact hDrop a (hz.symm ▸ (Finset.mem_sdiff.mp a.property).1)
  let n := rank a-1
  have h₁ : n < rank a := by dsimp [n]; omega
  have h₂ : n < rank b := h₁.trans_le hn
  have ht : a.val ∈ peelingStage edge S (n+1) :=
    mem_peelSinks.mpr ⟨hAlive a n h₁,b.val,hAlive b n h₂,he⟩
  have hh : n+1 = rank a := by dsimp [n]; omega
  exact hDrop a (hh ▸ ht)


/-- The least directed Hamiltonian tour weight uses every core vertex
once, then closes the tour. Weight is independent of the starting
position in the cyclic order. -/
def directedHamiltonianWeight (w : A → A → ℝ) (h : 0 < Fintype.card A)
    (v : Fin (Fintype.card A) ≃ A) : ℝ :=
  ∑ n ∈ Finset.range (Fintype.card A),
    w (cyclicTourAction h v n) (cyclicTourAction h v (n+1))

def minimumHamiltonianWeight (w : A → A → ℝ) (h : 0 < Fintype.card A) : ℝ :=
  sInf (range (directedHamiltonianWeight w h))

theorem exists_minimumHamiltonianWeight (w : A → A → ℝ) (h : 0 < Fintype.card A) :
    ∃ v : Fin (Fintype.card A) ≃ A, directedHamiltonianWeight w h v = minimumHamiltonianWeight w h := by
  classical
  have hNonempty : (range (directedHamiltonianWeight w h)).Nonempty :=
    ⟨_, ⟨(Fintype.equivFin A).symm,rfl⟩⟩
  have hFinite : (range (directedHamiltonianWeight w h)).Finite := Set.finite_range _
  let f := directedHamiltonianWeight w h
  have hN : (@Finset.univ (Fin (Fintype.card A) ≃ A) _).Nonempty :=
    ⟨(Fintype.equivFin A).symm, Finset.mem_univ _⟩
  obtain ⟨v,_,hv⟩ := Finset.exists_mem_eq_inf' hN f
  have hMin (u : Fin (Fintype.card A) ≃ A) : f v ≤ f u := by
    rw [← hv]
    exact Finset.inf'_le f (Finset.mem_univ u)
  refine ⟨v,le_antisymm ?_ ?_⟩
  · exact le_csInf hNonempty (fun _ ⟨u,hu⟩ => hu ▸ hMin u)
  · exact csInf_le hFinite.bddBelow ⟨v,rfl⟩

theorem minimumCycleMean_positive (w : A → A → ℝ) (hCard : 2 ≤ Fintype.card A)
    (h₀ : ∀ a b, 0 ≤ w a b) (hPos : ∀ a b, a ≠ b → 0 < w a b) :
    0 < minimumCycleMean w := by
  classical
  let a := (Fintype.equivFin A).symm ⟨0,by omega⟩
  let b := (Fintype.equivFin A).symm ⟨1,by omega⟩
  have hab : a ≠ b := by
    intro h
    exact (by decide : (0:ℕ) ≠ 1) (congrArg Fin.val ((Fintype.equivFin A).symm.injective h))
  let c : SimpleDirectedCycle A := ⟨a,[b],by simp,by simp [hab]⟩
  let W : Finset ℝ := (Finset.univ.filter (fun p : A × A => p.1 ≠ p.2)).image
    (fun p => w p.1 p.2)
  have hWMem (a b : A) (h : a ≠ b) : w a b ∈ W :=
    Finset.mem_image.mpr ⟨(a,b),Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩
  have hWN : W.Nonempty := ⟨w a b,hWMem a b hab⟩
  let m := W.min' hWN
  have hMin : 0 < m := by
    obtain ⟨p,hp,he⟩ := Finset.mem_image.mp (W.min'_mem hWN)
    change _ = m at he
    rw [← he]
    exact hPos p.1 p.2 (Finset.mem_filter.mp hp).2
  have hA : 0 < (Fintype.card A : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card A)
  refine (div_pos hMin hA).trans_le (le_csInf ⟨c.mean w,⟨c,rfl⟩⟩ ?_)
  rintro y ⟨d,rfl⟩
  have hLen : d.remaining.length+1 ≤ Fintype.card A := by
    simpa using d.simple.length_le_card
  have hCost : m ≤ d.weight w := by
    obtain ⟨x,xs,hxs⟩ := List.exists_cons_of_ne_nil d.nonempty
    have hd : d.first ≠ x := by
      have hn := (List.nodup_cons.mp d.simple).1
      rw [hxs] at hn
      exact fun he => hn (he ▸ List.mem_cons_self ..)
    have hw : m ≤ w d.first x := W.min'_le _ (hWMem _ _ hd)
    have hNonneg (p : List A) (start : A) : 0 ≤ directedSwitchCost w start p := by
      induction p generalizing start with
      | nil => simp [directedSwitchCost]
      | cons h t ih => exact add_nonneg (h₀ _ _) (ih _)
    unfold SimpleDirectedCycle.weight
    rw [hxs,List.cons_append,directedSwitchCost]
    exact hw.trans (le_add_of_nonneg_right (hNonneg _ _))
  unfold SimpleDirectedCycle.mean
  have hd : 0 < ((d.remaining.length:ℝ)+1) := by positivity
  refine (div_le_div_of_nonneg_left hMin.le hd (by exact_mod_cast hLen)).trans ?_
  exact div_le_div_of_nonneg_right hCost hd.le

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
