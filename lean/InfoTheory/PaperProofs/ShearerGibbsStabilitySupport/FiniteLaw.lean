import InfoTheory.Bridge.WynerZiv
import InfoTheory.Known.Operational

/-! Finite pushforward and conditional-law identities for the Gibbs sweep. -/

open scoped BigOperators
open InfoTheory.Bridge InfoTheory.Known.Operational

namespace InfoTheory.PaperProofs.ShearerGibbsStability

variable {S T V : Type*} [Fintype S] [Fintype T] [Fintype V]

theorem map_equiv_pmf (P : ProbDist S) (e : S ≃ V) (v : V) :
    (P.map e).pmf v = P.pmf (e.symm v) := by
  classical
  unfold ProbDist.map
  dsimp only
  rw [Finset.sum_eq_single (e.symm v)]
  · simp
  · intro x _ hx
    have : e x ≠ v := fun h => hx (e.eq_symm_apply.mpr h)
    simp [this]
  · simp

theorem map_congr_on_mass (P : ProbDist S) (f g : S → T)
    (h : ∀ s, P.pmf s ≠ 0 → f s = g s) : P.map f = P.map g := by
  classical
  unfold ProbDist.map
  congr
  funext t
  apply Finset.sum_congr rfl
  intro s _
  by_cases hs : P.pmf s = 0
  · simp [hs]
  · rw [h s hs]

theorem entropy_map_recover (P : ProbDist S) (f : S → T) (g : T → S)
    (h : ∀ s, P.pmf s ≠ 0 → g (f s) = s) : shannonEntropy (P.map f) = shannonEntropy P := by
  have hmap : (P.map f).map g = P := by
    simp only [map_comp_eq, Function.comp_def]
    rw [map_congr_on_mass P _ id h]
    classical
    unfold ProbDist.map
    congr
    funext s
    simp
  apply le_antisymm (shannonEntropy_map_le f P)
  have hh := shannonEntropy_map_le g (P.map f)
  rwa [hmap] at hh

theorem cond_of_joint (P : ProbDist (S × T)) :
    (condChannelOfJoint P).joint P.fst = P := by
  unfold DMC.joint
  congr
  funext ⟨s, t⟩
  exact condChannelOfJoint_mul P s t

theorem joint_precomp_map (P : ProbDist S) (f : S → T) (K : DMC T V) :
    ((dmcPrecomp K f).joint P).map (fun sv => (f sv.1, sv.2)) = K.joint (P.map f) := by
  classical
  unfold ProbDist.map DMC.joint
  congr
  funext ⟨t, v⟩
  rw [Fintype.sum_prod_type]
  simp only [Prod.mk.injEq, dmcPrecomp]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hs : f s = t
  · simp [hs]
  · simp [hs]

theorem joint_map_ignore (P : ProbDist S) (K : DMC S T) (f : S → V) :
    (K.joint P).map (fun st => f st.1) = P.map f := by
  change (K.joint P).map (f ∘ Prod.fst) = P.map f
  rw [← map_comp_eq, map_fst_eq_fst, dmc_joint_fst]

theorem conditional_entropy_coarsen (P : ProbDist S) (f : S → T) (g : S → V)
    {W : Type*} [Fintype W] (h : V → W) :
    condEntropy (P.map fun s => (f s, g s)) ≤
      condEntropy (P.map fun s => (f s, h (g s))) := by
  simpa only [map_comp_eq, Function.comp_def, Prod.map, id_eq] using
    condEntropy_le_map_right (P.map fun s => (f s, g s)) h

end InfoTheory.PaperProofs.ShearerGibbsStability
