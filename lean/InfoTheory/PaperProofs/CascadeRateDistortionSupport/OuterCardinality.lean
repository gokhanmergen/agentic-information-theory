import InfoTheory.PaperProofs.CascadeRateDistortionSupport.AffineCardinality
import InfoTheory.PaperProofs.CascadeRateDistortionSupport.OuterAtomStatistics
import InfoTheory.Problems.CascadeRateDistortionSideInfo

/-!
# The exact auxiliary cardinality bound

When Y has at least two values, the fixed Y-given-X channel supplies a
second affine relation besides normalization. One chooses a positive
entry and another side-information value in the same row. This permits
two joint coordinates to be discarded before applying Carathéodory.
When Y has one value, the reconstruction itself is an auxiliary.
-/

open scoped BigOperators
open InfoTheory.Bridge InfoTheory.Known InfoTheory.Problems.CascadeRateDistortionSideInfo

namespace InfoTheory.PaperProofs.CascadeRateDistortion

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

private theorem cascadeOuterFactorLaw_reduce [Nonempty X] [Nonempty Z] [Nontrivial Y]
    {U : Type*} [Fintype U] (K : DMC X Y) (p : ProbDist U)
    (a : U → ProbDist X) (b : U → Y → ProbDist Z) :
    ∃ (k : ℕ), k ≤ Fintype.card (X × Y × Z) ∧
      ∃ (q : ProbDist (Fin k)) (a' : Fin k → ProbDist X) (b' : Fin k → Y → ProbDist Z),
        let Q := cascadeOuterFactorLaw K p a b
        let Q' := cascadeOuterFactorLaw K q a' b'
        Q'.map (fun t => (t.1,t.2.1,t.2.2.2)) = Q.map (fun t => (t.1,t.2.1,t.2.2.2)) ∧
        cascadeConditionalEntropy Q' Prod.fst (fun t => (t.2.2.1,t.2.1)) =
          cascadeConditionalEntropy Q Prod.fst (fun t => (t.2.2.1,t.2.1)) := by
  classical
  let x₀ : X := Classical.choice ‹Nonempty X›
  let z₀ : Z := Classical.choice ‹Nonempty Z›
  obtain ⟨y₀,hy₀⟩ : ∃ y, 0 < K.trans x₀ y := by
    by_contra! h
    have hzero (y : Y) : K.trans x₀ y = 0 := le_antisymm (h y) (K.nonneg _ _)
    have hsum := K.sum_one x₀
    simp [hzero] at hsum
  obtain ⟨y₁, hy₁⟩ := exists_ne y₀
  let K₀ : X × Y × Z → ℝ := cascadeFiberFunctional K x₀ y₀ y₁
  let j₀ : X × Y × Z := (x₀,y₀,z₀)
  let j₁ : X × Y × Z := (x₀,y₁,z₀)
  have hj : j₀ ≠ j₁ := fun h => hy₁ (congrArg (fun t => t.2.1) h).symm
  have hcoef : K₀ j₀ ≠ K₀ j₁ := by
    simp [K₀,j₀,j₁,cascadeFiberFunctional,Ne.symm hy₁]
    linarith [K.nonneg x₀ y₁]
  let T := ProbDist X × (Y → ProbDist Z)
  let L : T → ProbDist (X × Y × Z) := fun t => cascadeOuterAtom K t.1 t.2
  let ent : T → ℝ := fun t => condEntropy ((L t).map (fun v => (v.1,v.2.1)))
  obtain ⟨k,hk,q,t',hz,he⟩ := cascade_affine_cardinality p (fun i => (a i,b i))
    (fun t => (L t).pmf) ent hj K₀ hcoef (fun t => (L t).sum_one)
    (fun t => cascadeOuterAtom_fiber_relation K t.1 t.2 x₀ y₀ y₁ hy₁.symm)
  refine ⟨k,hk,q,(fun i => (t' i).1),(fun i => (t' i).2),?_ , ?_⟩
  · apply cascade_probDist_ext
    intro t
    rw [cascadeOuterFactorLaw_xyz, cascadeOuterFactorLaw_xyz]
    exact hz t
  · rw [cascadeOuterFactorLaw_condEntropy, cascadeOuterFactorLaw_condEntropy]
    exact he

/-- The same outer law can be witnessed with auxiliary size at most
the product of the source, side-information, and reproduction alphabet sizes. -/
theorem cascade_outer_cardinality [Nonempty X] [Nonempty Y] [Nonempty Z]
    (P : ProbDist (X × Y)) (d : Distortion X Z) (D : ℝ) {R : ℝ × ℝ}
    (h : R ∈ cascadeOuterBound P d D) :
    ∃ (k : ℕ), 0 < k ∧ k ≤ Fintype.card X * Fintype.card Y * Fintype.card Z ∧
      ∃ Q : ProbDist (X × Y × Fin k × Z),
        Q.map (fun t => (t.1,t.2.1)) = P ∧
        condMutualInfo (Q.map (fun t => (t.2.2.1,t.2.1,t.1))) = 0 ∧
        condMutualInfo (Q.map (fun t => (t.1,t.2.2.2,(t.2.2.1,t.2.1)))) = 0 ∧
        (∑ t, Q.pmf t * d.dist t.1 t.2.2.2) ≤ D ∧
        condMutualInfo (Q.map (fun t => (t.1,t.2.2.1,t.2.1))) ≤ R.1 ∧
        mutualInfo (Q.map (fun t => ((t.1,t.2.1),t.2.2.2))) ≤ R.2 := by
  classical
  obtain ⟨_,_,k,Q,hk,hP,hM₁,hM₂,hD,hR₁,hR₂⟩ := h
  by_cases hY : Subsingleton Y
  · let y₀ := Classical.choice ‹Nonempty Y›
    let e := Fintype.equivFin Z
    let Q' := Q.map (fun t => (t.1,t.2.1,e t.2.2.2,t.2.2.2))
    have hkz : 0 < Fintype.card Z := Fintype.card_pos
    have hprod : Fintype.card Z ≤ Fintype.card X * Fintype.card Y * Fintype.card Z := by
      have hx : 0 < Fintype.card X := Fintype.card_pos
      have hy : 0 < Fintype.card Y := Fintype.card_pos
      exact Nat.le_mul_of_pos_left _ (Nat.mul_pos hx hy)
    refine ⟨Fintype.card Z,hkz,hprod,Q',?_,?_,?_,?_,?_,?_⟩
    · unfold Q'
      rw [map_comp_eq]
      exact hP
    · unfold Q'
      rw [map_comp_eq, ← cascadeConditionalInformation_eq]
      change cascadeConditionalInformation Q (fun t => e t.2.2.2) (fun t => t.2.1) Prod.fst = 0
      rw [show (fun t : X × Y × Fin k × Z => t.2.1) = (fun _ => y₀) ∘ Prod.fst from
        funext (fun t => hY.allEq t.2.1 y₀)]
      exact cascadeConditionalInformation_determined_right _ _ _ _
    · unfold Q'
      rw [map_comp_eq, ← cascadeConditionalInformation_eq]
      have hm := cascadeConditionalInformation_determined_right Q Prod.fst
        (fun t => (e t.2.2.2,t.2.1)) (fun t => e.symm t.1)
      simpa only [Function.comp_def, e.symm_apply_apply] using hm
    · change cascadeExpectation Q' (fun t => d.dist t.1 t.2.2.2) ≤ D
      unfold Q'
      rw [cascadeExpectation_map]
      exact hD
    · unfold Q'
      rw [map_comp_eq, ← cascadeConditionalInformation_eq]
      change cascadeConditionalInformation Q Prod.fst (e ∘ fun t => t.2.2.2) (fun t => t.2.1) ≤ _
      rw [cascadeConditionalInformation_right_reorder]
      let x : (X × Y × Fin k × Z) → X := Prod.fst
      let y : (X × Y × Fin k × Z) → Y := fun t => t.2.1
      let u : (X × Y × Fin k × Z) → Fin k := fun t => t.2.2.1
      let z : (X × Y × Fin k × Z) → Z := fun t => t.2.2.2
      have hp := cascadeConditionalInformation_processing Q x (fun t => (u t,z t)) y id Prod.snd
      rw [cascadeConditionalInformation_pair_chain] at hp
      have h₂ : cascadeConditionalInformation Q x z (fun t => (u t,y t)) = 0 := by
        rwa [cascadeConditionalInformation_eq]
      rw [h₂, add_zero, cascadeConditionalInformation_eq Q x u y] at hp
      exact hp.trans hR₁
    · unfold Q'
      rw [map_comp_eq]
      exact hR₂
  · letI : Nontrivial Y := not_subsingleton_iff_nontrivial.mp hY
    obtain ⟨p,a,b,hfac⟩ := cascade_outer_factorization P Q hP hM₁ hM₂
    have hF : Q = cascadeOuterFactorLaw (condChannelOfJoint P) p a b := by
      apply cascade_probDist_ext
      rintro ⟨x,y,i,z⟩
      exact hfac x y i z
    obtain ⟨k',hk',q,a',b',hXYZ,hEnt⟩ :=
      cascadeOuterFactorLaw_reduce (condChannelOfJoint P) p a b
    let Q' := cascadeOuterFactorLaw (condChannelOfJoint P) q a' b'
    have hp' : 0 < k' := by
      by_contra h
      have hh : k' = 0 := Nat.eq_zero_of_not_pos h
      subst k'
      simpa using q.sum_one
    rw [← hF] at hXYZ hEnt
    have hXY : Q'.map (fun t => (t.1,t.2.1)) = P := by
      have hproj := congrArg (fun M : ProbDist (X × Y × Z) => M.map (fun t => (t.1,t.2.1))) hXYZ
      have hEq : Q'.map (fun t => (t.1,t.2.1)) = Q.map (fun t => (t.1,t.2.1)) := by
        simpa only [map_comp_eq, Function.comp_def] using hproj
      exact hEq.trans hP
    have hmk := cascadeOuterFactorLaw_markov (condChannelOfJoint P) q a' b'
    refine ⟨k',hp',by simpa [Fintype.card_prod, mul_assoc] using hk',Q',hXY,
      hmk.1,hmk.2,?_,?_,?_⟩
    · change cascadeExpectation Q' (fun t => d.dist t.1 t.2.2.2) ≤ D
      have hD' := congrArg (fun dist => cascadeExpectation dist (fun t : X × Y × Z => d.dist t.1 t.2.2)) hXYZ
      rw [cascadeExpectation_map, cascadeExpectation_map] at hD'
      exact hD'.le.trans hD
    · rw [← cascadeConditionalInformation_eq]
      unfold cascadeConditionalInformation
      rw [hEnt, cascadeConditionalEntropy_eq _ _ _, hXY]
      have h0 : cascadeConditionalEntropy Q Prod.fst (fun t => t.2.1) = condEntropy P := by
        rw [cascadeConditionalEntropy_eq, hP]
      rw [← h0]
      change cascadeConditionalInformation Q Prod.fst (fun t => t.2.2.1) (fun t => t.2.1) ≤ _
      rw [cascadeConditionalInformation_eq]
      exact hR₁
    · have hZ := congrArg (fun Q : ProbDist (X × Y × Z) =>
        Q.map (fun t => ((t.1,t.2.1),t.2.2))) hXYZ
      have hh : (Q'.map fun t => ((t.1,t.2.1),t.2.2.2)) =
          Q.map (fun t => ((t.1,t.2.1),t.2.2.2)) := by
        simpa only [map_comp_eq, Function.comp_def] using hZ
      rw [hh]
      exact hR₂

end InfoTheory.PaperProofs.CascadeRateDistortion
