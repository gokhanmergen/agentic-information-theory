import InfoTheory.PaperProofs.CascadeRateDistortionSupport.OuterCardinality
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Closedness of the finite-alphabet outer region

After the cardinality bound, one fixed finite simplex suffices. At every
point of the simplex, the marginal laws, entropies and distortion depend
continuously on the simplex coordinates. Projection over the compact
simplex preserves closedness.
-/

open scoped BigOperators
open Set InfoTheory.Bridge InfoTheory.Known InfoTheory.Problems.CascadeRateDistortionSideInfo

namespace InfoTheory.PaperProofs.CascadeRateDistortion

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

private def cascadeSimplexLaw {A : Type*} [Fintype A] (p : stdSimplex ℝ A) : ProbDist A :=
  ⟨p.1,p.2.1,p.2.2⟩

private theorem cascade_continuous_negPLogP : Continuous negPLogP := by
  have h : negPLogP = fun p => Real.negMulLog (max p 0) / Real.log 2 := by
    funext p
    rcases le_or_gt p 0 with hp | hp
    · simp [negPLogP,hp,max_eq_right hp]
    · rw [max_eq_left hp.le, negPLogP_eq_negMulLog hp.le]
  rw [h]
  exact (Real.continuous_negMulLog.comp (continuous_id.max continuous_const)).div_const _

private theorem cascade_continuous_marginal {A B : Type*} [Fintype A] [Fintype B]
    (f : A → B) :
    Continuous (fun p : stdSimplex ℝ A => ((cascadeSimplexLaw p).map f).pmf) := by
  classical
  apply continuous_pi
  intro b
  change Continuous (fun p : stdSimplex ℝ A => ∑ a, if f a = b then p.val a else 0)
  apply continuous_finsetSum
  intro a _
  by_cases h : f a = b
  · simp only [h,↓reduceIte]
    exact (continuous_apply a).comp continuous_subtype_val
  · simp only [h,↓reduceIte]
    exact continuous_const

private theorem cascade_continuous_entropy {A B : Type*} [Fintype A] [Fintype B]
    (f : A → B) :
    Continuous (fun p : stdSimplex ℝ A => shannonEntropy ((cascadeSimplexLaw p).map f)) := by
  unfold shannonEntropy
  apply continuous_finsetSum
  intro b _
  exact cascade_continuous_negPLogP.comp
    ((continuous_apply b).comp (cascade_continuous_marginal f))

private theorem cascade_continuous_cmi {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C]
    [Fintype D] (f : A → B × C × D) :
    Continuous (fun p : stdSimplex ℝ A => condMutualInfo ((cascadeSimplexLaw p).map f)) := by
  unfold condMutualInfo
  simp only [map_comp_eq]
  exact (((cascade_continuous_entropy _).add (cascade_continuous_entropy _)).sub
    (cascade_continuous_entropy _)).sub (cascade_continuous_entropy _)

private theorem cascade_continuous_mi {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (f : A → B × C) :
    Continuous (fun p : stdSimplex ℝ A => mutualInfo ((cascadeSimplexLaw p).map f)) := by
  unfold mutualInfo
  simp only [← InfoTheory.Known.Operational.map_fst_eq_fst,
    ← InfoTheory.Known.Operational.map_snd_eq_snd, map_comp_eq]
  exact ((cascade_continuous_entropy _).add (cascade_continuous_entropy _)).sub
    (cascade_continuous_entropy _)

private theorem cascade_continuous_distortion {A : Type*} [Fintype A] (d : A → ℝ) :
    Continuous (fun p : stdSimplex ℝ A => cascadeExpectation (cascadeSimplexLaw p) d) := by
  unfold cascadeExpectation
  apply continuous_finsetSum
  intro a _
  exact ((continuous_apply a).comp continuous_subtype_val).mul continuous_const

private theorem cascade_outer_pad (P : ProbDist (X × Y)) (d : Distortion X Z)
    {k N : ℕ} (hkN : k ≤ N) (Q : ProbDist (X × Y × Fin k × Z)) (D R₁ R₂ : ℝ)
    (hP : Q.map (fun t => (t.1,t.2.1)) = P)
    (h₁ : condMutualInfo (Q.map (fun t => (t.2.2.1,t.2.1,t.1))) = 0)
    (h₂ : condMutualInfo (Q.map (fun t => (t.1,t.2.2.2,(t.2.2.1,t.2.1)))) = 0)
    (hD : (∑ t, Q.pmf t * d.dist t.1 t.2.2.2) ≤ D)
    (hR₁ : condMutualInfo (Q.map (fun t => (t.1,t.2.2.1,t.2.1))) ≤ R₁)
    (hR₂ : mutualInfo (Q.map (fun t => ((t.1,t.2.1),t.2.2.2))) ≤ R₂) :
    ∃ Q' : ProbDist (X × Y × Fin N × Z),
      Q'.map (fun t => (t.1,t.2.1)) = P ∧
      condMutualInfo (Q'.map (fun t => (t.2.2.1,t.2.1,t.1))) = 0 ∧
      condMutualInfo (Q'.map (fun t => (t.1,t.2.2.2,(t.2.2.1,t.2.1)))) = 0 ∧
      (∑ t, Q'.pmf t * d.dist t.1 t.2.2.2) ≤ D ∧
      condMutualInfo (Q'.map (fun t => (t.1,t.2.2.1,t.2.1))) ≤ R₁ ∧
      mutualInfo (Q'.map (fun t => ((t.1,t.2.1),t.2.2.2))) ≤ R₂ := by
  let e : Fin k → Fin N := Fin.castLE hkN
  have he : Function.Injective e := Fin.castLE_injective hkN
  let Q' := Q.map (fun t => (t.1,t.2.1,e t.2.2.1,t.2.2.2))
  refine ⟨Q',?_,?_,?_,?_,?_,?_⟩
  · unfold Q'; rw [map_comp_eq]; exact hP
  · unfold Q'; rw [map_comp_eq, ← cascadeConditionalInformation_eq]
    change cascadeConditionalInformation Q (e ∘ fun t => t.2.2.1) (fun t => t.2.1) Prod.fst = 0
    rw [cascadeConditionalInformation_swap, cascadeConditionalInformation_right_embed _ _ _ _ _ he,
      ← cascadeConditionalInformation_swap, cascadeConditionalInformation_eq]
    exact h₁
  · unfold Q'; rw [map_comp_eq, ← cascadeConditionalInformation_eq]
    change cascadeConditionalInformation Q Prod.fst (fun t => t.2.2.2)
      ((Prod.map e (id : Y → Y)) ∘ fun t => (t.2.2.1,t.2.1)) = 0
    have hp : Function.Injective (Prod.map e (id : Y → Y)) := fun _ _ h =>
      Prod.ext (he (congrArg (fun z : Fin N × Y => z.1) h))
        (congrArg (fun z : Fin N × Y => z.2) h)
    rw [cascadeConditionalInformation_condition_embed _ _ _ _ _ hp, cascadeConditionalInformation_eq]
    exact h₂
  · change cascadeExpectation Q' (fun t => d.dist t.1 t.2.2.2) ≤ D
    unfold Q'; rw [cascadeExpectation_map]; exact hD
  · unfold Q'; rw [map_comp_eq, ← cascadeConditionalInformation_eq]
    change cascadeConditionalInformation Q Prod.fst (e ∘ fun t => t.2.2.1) (fun t => t.2.1) ≤ R₁
    rw [cascadeConditionalInformation_right_embed _ _ _ _ _ he, cascadeConditionalInformation_eq]
    exact hR₁
  · unfold Q'; rw [map_comp_eq]; exact hR₂

set_option maxHeartbeats 1000000 in
/-- The feasible triples of first rate, second rate and distortion form a closed set. -/
theorem cascade_outer_closed [Nonempty X] [Nonempty Y] [Nonempty Z]
    (P : ProbDist (X × Y)) (d : Distortion X Z) :
    IsClosed {t : ℝ × ℝ × ℝ | (t.1,t.2.1) ∈ cascadeOuterBound P d t.2.2} := by
  let N := Fintype.card X * Fintype.card Y * Fintype.card Z
  let W := X × Y × Fin N × Z
  let S := stdSimplex ℝ W
  let Φ : Set (S × (ℝ × ℝ × ℝ)) := {t |
    let Q := cascadeSimplexLaw t.1
    (Q.map (fun x => (x.1,x.2.1))).pmf = P.pmf ∧
    condMutualInfo (Q.map (fun x => (x.2.2.1,x.2.1,x.1))) = 0 ∧
    condMutualInfo (Q.map (fun x => (x.1,x.2.2.2,(x.2.2.1,x.2.1)))) = 0 ∧
    cascadeExpectation Q (fun x => d.dist x.1 x.2.2.2) ≤ t.2.2.2 ∧
    condMutualInfo (Q.map (fun x => (x.1,x.2.2.1,x.2.1))) ≤ t.2.1 ∧
    mutualInfo (Q.map (fun x => ((x.1,x.2.1),x.2.2.2))) ≤ t.2.2.1 ∧
    0 ≤ t.2.1 ∧ 0 ≤ t.2.2.1}
  have hclosed : IsClosed Φ := by
    have h₁ : IsClosed {t : S × (ℝ × ℝ × ℝ) |
        ((cascadeSimplexLaw t.1).map (fun x => (x.1,x.2.1))).pmf = P.pmf} :=
      isClosed_eq ((cascade_continuous_marginal _).comp continuous_fst) continuous_const
    have h₂ : IsClosed {t : S × (ℝ × ℝ × ℝ) |
        condMutualInfo ((cascadeSimplexLaw t.1).map (fun x => (x.2.2.1,x.2.1,x.1))) = 0} :=
      isClosed_eq ((cascade_continuous_cmi _).comp continuous_fst) continuous_const
    have h₃ : IsClosed {t : S × (ℝ × ℝ × ℝ) |
        condMutualInfo ((cascadeSimplexLaw t.1).map (fun x => (x.1,x.2.2.2,(x.2.2.1,x.2.1)))) = 0} :=
      isClosed_eq ((cascade_continuous_cmi _).comp continuous_fst) continuous_const
    have h₄ : IsClosed {t : S × (ℝ × ℝ × ℝ) |
        cascadeExpectation (cascadeSimplexLaw t.1) (fun x => d.dist x.1 x.2.2.2) ≤ t.2.2.2} :=
      isClosed_le ((cascade_continuous_distortion _).comp continuous_fst) (by fun_prop)
    have h₅ : IsClosed {t : S × (ℝ × ℝ × ℝ) |
        condMutualInfo ((cascadeSimplexLaw t.1).map (fun x => (x.1,x.2.2.1,x.2.1))) ≤ t.2.1} :=
      isClosed_le ((cascade_continuous_cmi _).comp continuous_fst) (by fun_prop)
    have h₆ : IsClosed {t : S × (ℝ × ℝ × ℝ) |
        mutualInfo ((cascadeSimplexLaw t.1).map (fun x => ((x.1,x.2.1),x.2.2.2))) ≤ t.2.2.1} :=
      isClosed_le ((cascade_continuous_mi _).comp continuous_fst) (by fun_prop)
    have h₇ : IsClosed {t : S × (ℝ × ℝ × ℝ) | 0 ≤ t.2.1} :=
      isClosed_le continuous_const (by fun_prop)
    have h₈ : IsClosed {t : S × (ℝ × ℝ × ℝ) | 0 ≤ t.2.2.1} :=
      isClosed_le continuous_const (by fun_prop)
    exact h₁.inter (h₂.inter (h₃.inter (h₄.inter (h₅.inter (h₆.inter (h₇.inter h₈))))))
  have hProj : IsClosed (Prod.snd '' Φ) := isClosedMap_snd_of_compactSpace Φ hclosed
  convert hProj using 1
  ext t
  constructor
  · intro ht
    have hR₁ := ht.1
    have hR₂ := ht.2.1
    obtain ⟨k,_,hk,Q,hP,h₁,h₂,hD,hR₁',hR₂'⟩ :=
      cascade_outer_cardinality P d t.2.2 (R := (t.1,t.2.1)) ht
    obtain ⟨Q',hP',h₁',h₂',hD',hR₁'',hR₂''⟩ :=
      cascade_outer_pad P d hk Q t.2.2 t.1 t.2.1 hP h₁ h₂ hD hR₁' hR₂'
    let q : S := ⟨Q'.pmf,Q'.nonneg,Q'.sum_one⟩
    exact ⟨(q,t),⟨congrArg ProbDist.pmf hP',h₁',h₂',hD',hR₁'',hR₂'',hR₁,hR₂⟩,rfl⟩
  · rintro ⟨⟨q,t⟩,ht,rfl⟩
    obtain ⟨hP,h₁,h₂,hD,hR₁',hR₂',hR₁,hR₂⟩ := ht
    have hN : 0 < N := by
      dsimp [N]
      exact Nat.mul_pos (Nat.mul_pos Fintype.card_pos Fintype.card_pos) Fintype.card_pos
    exact ⟨hR₁,hR₂,N,cascadeSimplexLaw q,hN,cascade_probDist_ext (congrFun hP),
      h₁,h₂,hD,hR₁',hR₂'⟩

end InfoTheory.PaperProofs.CascadeRateDistortion
