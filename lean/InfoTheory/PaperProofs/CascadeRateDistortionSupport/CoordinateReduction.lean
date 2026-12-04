import InfoTheory.PaperProofs.CascadeRateDistortionSupport.CoordinateLaws

/-!
# Coordinate witnesses for the stochastic cascade outer region

At coordinate i the auxiliary is the block auxiliary together with every
side-information coordinate except i. The unused source coordinates can
be supplied only inside the first Markov argument, where the iid product
law makes them conditionally irrelevant.
-/

open scoped BigOperators
open InfoTheory.Bridge

namespace InfoTheory.PaperProofs.CascadeRateDistortion

variable {S X Y U Z : Type*} [Fintype S] [Fintype X] [Fintype Y] [Fintype U] [Fintype Z]
variable {n : ℕ}

def cascadeCoordinateAux {S Y U : Type*} {n : ℕ}
    (y : S → Fin n → Y) (u : S → U) (i : Fin n) :
    S → U × (CascadeOther i → Y) := fun s => (u s, fun j => y s j)

private def cascadeLocalContextEquiv {Y U : Type*} {n : ℕ} (i : Fin n) :
    U × (Fin n → Y) ≃ (U × (CascadeOther i → Y)) × Y where
  toFun q := ((q.1,fun j => q.2 j),q.2 i)
  invFun q := (q.1.1,(cascadeSplitCoordinate i).symm (q.2,q.1.2))
  left_inv q := by
    apply Prod.ext
    · rfl
    · exact (cascadeSplitCoordinate i).symm_apply_apply q.2
  right_inv q := by
    have hh := (cascadeSplitCoordinate (A := Y) i).apply_symm_apply (q.2,q.1.2)
    apply Prod.ext
    · exact congrArg (fun z : Y × (CascadeOther i → Y) => (q.1.1,z.2)) hh
    · exact congrArg (fun z : Y × (CascadeOther i → Y) => z.1) hh

/-- Exact one-coordinate source marginal for an arbitrary extension of
the iid law. -/
theorem cascade_coordinate_marginal (P : ProbDist (X × Y)) (Q : ProbDist S)
    (x : S → Fin n → X) (y : S → Fin n → Y)
    (hQ : Q.map (fun s j => (x s j,y s j)) = iidDist P n) (i : Fin n) :
    Q.map (fun s => (x s i,y s i)) = P := by
  rw [← cascade_iid_coord P i, ← hQ, map_comp_eq]
  rfl

/-- The first Markov condition for a coordinate witness. -/
theorem cascade_coordinate_first_markov (P : ProbDist (X × Y)) (Q : ProbDist S)
    (x : S → Fin n → X) (y : S → Fin n → Y) (u : S → U)
    (hQ : Q.map (fun s j => (x s j,y s j)) = iidDist P n)
    (hM : cascadeConditionalInformation Q u y x = 0) (i : Fin n) :
    cascadeConditionalInformation Q (cascadeCoordinateAux y u i)
      (fun s => y s i) (fun s => x s i) = 0 := by
  let yi : S → Y := fun s => y s i
  let xi : S → X := fun s => x s i
  let yr : S → CascadeOther i → Y := fun s j => y s j
  have hBase : cascadeConditionalEntropy Q yi xi =
      cascadeConditionalEntropy Q yi (fun s => (x s,yr s)) := by
    have hleft := cascadeConditionalEntropy_map_source Q (fun s => (x s i,y s i)) Prod.snd Prod.fst
    rw [cascade_coordinate_marginal P Q x y hQ i, cascadeConditionalEntropy_eq] at hleft
    have hright := cascadeConditionalEntropy_map_source Q (fun s j => (x s j,y s j))
      (fun w => (w i).2) (fun w => ((fun j => (w j).1), (fun j : CascadeOther i => (w j).2)))
    rw [hQ, cascade_iid_condEntropy_coordinate] at hright
    exact hleft.symm.trans hright
  let e : (Fin n → Y) ≃ (CascadeOther i → Y) × Y :=
    (cascadeSplitCoordinate i).trans (Equiv.prodComm Y (CascadeOther i → Y))
  have hsplit := cascadeConditionalInformation_right_reorder Q u y x e
  have hfun : e ∘ y = fun s => (yr s,yi s) := by
    funext s
    rfl
  rw [hfun, hM, cascadeConditionalInformation_pair_chain] at hsplit
  have hSub : cascadeConditionalInformation Q u yi (fun s => (yr s,x s)) = 0 := by
    have h1 := cascadeConditionalInformation_nonneg Q u yr x
    have h2 := cascadeConditionalInformation_nonneg Q u yi (fun s => (yr s,x s))
    linarith
  rw [cascadeConditionalInformation_swap] at hSub
  have hR := cascadeConditionalInformation_condition_reorder Q yi u
    (fun s => (yr s,x s)) (Equiv.prodComm (CascadeOther i → Y) (Fin n → X))
  have hZero :
      cascadeConditionalEntropy Q yi (fun s => (x s,yr s)) =
        cascadeConditionalEntropy Q yi (fun s => (u s,x s,yr s)) := by
    have h := hR.trans hSub
    exact sub_eq_zero.mp h
  have hSmall : cascadeConditionalEntropy Q yi (fun s => ((u s,yr s),xi s)) ≥
      cascadeConditionalEntropy Q yi (fun s => (u s,x s,yr s)) :=
    cascadeConditionalEntropy_coarsen Q yi (fun s => (u s,x s,yr s))
      (fun z => ((z.1,z.2.2),z.2.1 i))
  rw [cascadeConditionalInformation_swap]
  change cascadeConditionalEntropy Q yi xi -
    cascadeConditionalEntropy Q yi (fun s => ((u s,yr s),xi s)) = 0
  have hnn := cascadeConditionalInformation_nonneg Q yi (cascadeCoordinateAux y u i) xi
  change 0 ≤ cascadeConditionalEntropy Q yi xi -
    cascadeConditionalEntropy Q yi (fun s => ((u s,yr s),xi s)) at hnn
  linarith only [hBase, hZero, hSmall, hnn]

/-- The second Markov condition for a coordinate witness. -/
theorem cascade_coordinate_second_markov (Q : ProbDist S)
    (x : S → Fin n → X) (y : S → Fin n → Y) (u : S → U) (z : S → Fin n → Z)
    (hM : cascadeConditionalInformation Q x z (fun s => (u s,y s)) = 0) (i : Fin n) :
    cascadeConditionalInformation Q (fun s => x s i) (fun s => z s i)
      (fun s => (cascadeCoordinateAux y u i s,y s i)) = 0 := by
  rw [show (fun s => (cascadeCoordinateAux y u i s,y s i)) =
      (cascadeLocalContextEquiv i) ∘ (fun s => (u s,y s)) from rfl,
    cascadeConditionalInformation_condition_reorder]
  have hle := cascadeConditionalInformation_processing Q x z
    (fun s => (u s,y s)) (fun w => w i) (fun w => w i)
  have hnn := cascadeConditionalInformation_nonneg Q (fun s => x s i) (fun s => z s i)
    (fun s => (u s,y s))
  exact le_antisymm (hle.trans hM.le) hnn

/-- The sum of the coordinate first rates is bounded by the block first rate. -/
theorem cascade_coordinate_first_rate (P : ProbDist (X × Y)) (Q : ProbDist S)
    (x : S → Fin n → X) (y : S → Fin n → Y) (u : S → U)
    (hQ : Q.map (fun s j => (x s j,y s j)) = iidDist P n) :
    (∑ i, cascadeConditionalInformation Q (fun s => x s i) (cascadeCoordinateAux y u i)
      (fun s => y s i)) ≤ cascadeConditionalInformation Q x u y := by
  have hBlock : cascadeConditionalEntropy Q x y = (n : ℝ) * condEntropy P := by
    have h := cascadeConditionalEntropy_map_source Q (fun s j => (x s j,y s j))
      (fun w j => (w j).1) (fun w j => (w j).2)
    rw [hQ, cascade_iid_condEntropy] at h
    exact h.symm
  have hEach (i : Fin n) : cascadeConditionalEntropy Q (fun s => x s i) (fun s => y s i) =
      condEntropy P := by
    rw [cascadeConditionalEntropy_eq, cascade_coordinate_marginal P Q x y hQ]
  unfold cascadeConditionalInformation
  simp_rw [hEach]
  have hLocal (i : Fin n) :
      cascadeConditionalEntropy Q (fun s => x s i) (fun s => (cascadeCoordinateAux y u i s,y s i)) =
        cascadeConditionalEntropy Q (fun s => x s i) (fun s => (u s,y s)) :=
    cascadeConditionalEntropy_condition_reorder Q (fun s => x s i) (fun s => (u s,y s))
      (cascadeLocalContextEquiv i)
  simp_rw [hLocal]
  rw [Finset.sum_sub_distrib, hBlock]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hSub := cascadeConditionalEntropy_pi_le Q x (fun s => (u s,y s))
  linarith

/-- The sum of coordinate second rates is bounded by the block second rate. -/
theorem cascade_coordinate_second_rate (P : ProbDist (X × Y)) (Q : ProbDist S)
    (x : S → Fin n → X) (y : S → Fin n → Y) (z : S → Fin n → Z)
    (hQ : Q.map (fun s j => (x s j,y s j)) = iidDist P n) :
    (∑ i, cascadeInformation Q (fun s => (x s i,y s i)) (fun s => z s i)) ≤
      cascadeInformation Q (fun s => (x s,y s)) z := by
  let b : S → Fin n → X × Y := fun s i => (x s i,y s i)
  have hBlock : cascadeEntropy Q b = (n : ℝ) * shannonEntropy P := by
    unfold cascadeEntropy
    rw [hQ]
    change shannonEntropy (piProdDist (fun _ : Fin n => P)) = _
    rw [shannonEntropy_piProdDist]
    simp
  have hEach (i : Fin n) : cascadeEntropy Q (fun s => b s i) = shannonEntropy P := by
    unfold cascadeEntropy
    exact congrArg shannonEntropy (cascade_coordinate_marginal P Q x y hQ i)
  have hSum :
      (∑ i, cascadeInformation Q (fun s => b s i) (fun s => z s i)) ≤ cascadeInformation Q b z := by
    unfold cascadeInformation
    simp_rw [hEach]
    rw [Finset.sum_sub_distrib, hBlock]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hSub := cascadeConditionalEntropy_pi_le Q b z
    have hMono (i : Fin n) := cascadeConditionalEntropy_coarsen Q (fun s => b s i) z (fun w => w i)
    have hSum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hMono i)
    exact sub_le_sub_left (hSub.trans hSum) _
  have hEq := cascadeInformation_variable_reorder Q b z (zipEquiv X Y n).symm
  exact hSum.trans hEq.symm.le

end InfoTheory.PaperProofs.CascadeRateDistortion
