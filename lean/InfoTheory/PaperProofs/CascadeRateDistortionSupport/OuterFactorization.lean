import InfoTheory.PaperProofs.CascadeRateDistortionSupport.FiniteInformation
import InfoTheory.Bridge.WynerZiv

/-!
# Factorization of the two outer-region Markov constraints

Each joint law in the outer region is a mixture over the auxiliary.
Every component is a prior on X followed by the fixed Y-given-X channel
and a component-specific reconstruction channel given Y.
-/

open scoped BigOperators
open InfoTheory.Bridge InfoTheory.Known.Operational

namespace InfoTheory.PaperProofs.CascadeRateDistortion

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]

theorem cascade_pmf_map_equiv (P : ProbDist A) (e : A ≃ B) (b : B) :
    (P.map e).pmf b = P.pmf (e.symm b) := by
  classical
  simp only [ProbDist.map]
  rw [Finset.sum_eq_single (e.symm b)]
  · simp
  · intro a _ ha
    exact if_neg fun he => ha (e.injective (he.trans (e.apply_symm_apply b).symm))
  · exact fun h => (h (Finset.mem_univ _)).elim

theorem cascade_pmf_le_map (P : ProbDist A) (f : A → B) (a : A) :
    P.pmf a ≤ (P.map f).pmf (f a) := by
  classical
  simp only [ProbDist.map]
  refine le_trans ?_ (Finset.single_le_sum (fun a' _ => ?_) (Finset.mem_univ a))
  · simp
  · split_ifs
    · exact P.nonneg a'
    · rfl

/-- Conditional independence factors the law using the actual first-given-third
conditional channel, including zero-mass conditioning values. -/
theorem cascade_conditional_factorization (Q : ProbDist (A × B × C))
    (h : condMutualInfo Q = 0) (a : A) (b : B) (c : C) :
    Q.pmf (a,b,c) = (Q.map (fun t => (t.2.1,t.2.2))).pmf (b,c) *
      (condChannelOfJoint (Q.map (fun t => (t.2.2,t.1)))).trans c a := by
  classical
  let P := Q.map fun t => (t.2.2,t.1)
  let Qac := Q.map fun t => (t.1,t.2.2)
  let Qbc := Q.map fun t => (t.2.1,t.2.2)
  let Qc := Q.map fun t => t.2.2
  have hf : P.fst = Qc := by
    rw [← map_fst_eq_fst, show P = Q.map (fun t => (t.2.2,t.1)) from rfl, map_comp_eq]
    rfl
  have hs : Qbc.snd = Qc := by
    rw [← map_snd_eq_snd, show Qbc = Q.map (fun t => (t.2.1,t.2.2)) from rfl, map_comp_eq]
    rfl
  have hac : Qac.pmf (a,c) = P.pmf (c,a) := by
    have hswap : Qac = P.map Prod.swap := by
      unfold Qac P
      rw [map_comp_eq]
      rfl
    rw [hswap]
    exact cascade_pmf_map_equiv P (Equiv.prodComm C A) (a,c)
  have hpmf := congrArg (fun P : ProbDist (A × B × C) => P.pmf (a,b,c))
    ((condMutualInfo_eq_zero_iff Q).mp h)
  change Q.pmf (a,b,c) = (if Qc.pmf c = 0 then 0
      else Qac.pmf (a,c) * Qbc.pmf (b,c) / Qc.pmf c) at hpmf
  change Q.pmf (a,b,c) = Qbc.pmf (b,c) * (condChannelOfJoint P).trans c a
  by_cases hc : Qc.pmf c = 0
  · have hq : Qbc.pmf (b,c) = 0 := by
      have hle := cascade_pmf_le_map Qbc Prod.snd (b,c)
      rw [map_snd_eq_snd, hs, hc] at hle
      exact le_antisymm hle (Qbc.nonneg _)
    simp [hpmf, hc, hq]
  · have hk := condChannelOfJoint_mul P c a
    rw [hf] at hk
    rw [hpmf, if_neg hc, hac, ← hk]
    field_simp
    <;> ring

variable {X Y U Z : Type*} [Fintype X] [Fintype Y] [Fintype U] [Fintype Z]

/-- PMF row of a finite conditional channel. -/
def cascadeChannelRow (K : DMC A B) (a : A) : ProbDist B :=
  ⟨K.trans a, K.nonneg a, K.sum_one a⟩

set_option maxHeartbeats 600000 in
/-- Factorization of an actual outer witness into an auxiliary weight, a
conditional prior, the fixed source channel and a reconstruction channel. -/
theorem cascade_outer_factorization (P : ProbDist (X × Y)) (Q : ProbDist (X × Y × U × Z))
    (hP : Q.map (fun t => (t.1,t.2.1)) = P)
    (h₁ : condMutualInfo (Q.map (fun t => (t.2.2.1,t.2.1,t.1))) = 0)
    (h₂ : condMutualInfo (Q.map (fun t => (t.1,t.2.2.2,(t.2.2.1,t.2.1)))) = 0) :
    ∃ (w : ProbDist U) (a : U → ProbDist X) (b : U → Y → ProbDist Z),
      ∀ x y i z, Q.pmf (x,y,i,z) =
        w.pmf i * (a i).pmf x * (condChannelOfJoint P).trans x y * (b i y).pmf z := by
  classical
  let Q1 := Q.map (fun t => (t.2.1,t.2.2.1,t.1))
  let Q2 := Q.map (fun t => (t.2.2.2,t.1,(t.2.2.1,t.2.1)))
  have hQ1 : condMutualInfo Q1 = 0 := by
    rw [← cascadeConditionalInformation_eq, cascadeConditionalInformation_swap,
      cascadeConditionalInformation_eq]
    exact h₁
  have hQ2 : condMutualInfo Q2 = 0 := by
    rw [← cascadeConditionalInformation_eq, cascadeConditionalInformation_swap,
      cascadeConditionalInformation_eq]
    exact h₂
  let W := Q.map (fun t => (t.2.2.1,t.1))
  let K := Q.map (fun t => ((t.2.2.1,t.2.1),t.2.2.2))
  refine ⟨W.fst, cascadeChannelRow (condChannelOfJoint W),
    fun i y => cascadeChannelRow (condChannelOfJoint K) (i,y), ?_⟩
  intro x y i z
  let e₂ : (X × Y × U × Z) ≃ Z × X × U × Y :=
    ⟨fun t => (t.2.2.2,t.1,t.2.2.1,t.2.1),
      fun t => (t.2.1,t.2.2.2,t.2.2.1,t.1), fun _ => rfl, fun _ => rfl⟩
  have hfac₂ := cascade_conditional_factorization Q2 hQ2 z x (i,y)
  have hQ2pmf : Q2.pmf (z,x,i,y) = Q.pmf (x,y,i,z) :=
    cascade_pmf_map_equiv Q e₂ (z,x,i,y)
  let e₁ : (Y × U × X) ≃ X × U × Y :=
    ⟨fun t => (t.2.2,t.2.1,t.1), fun t => (t.2.2,t.2.1,t.1), fun _ => rfl, fun _ => rfl⟩
  have hQ2x : Q2.map (fun t => (t.2.1,t.2.2)) = Q1.map e₁ := by
    unfold Q1 Q2
    rw [map_comp_eq, map_comp_eq]
    rfl
  have hQ2z : Q2.map (fun t => (t.2.2,t.1)) = K := by
    unfold Q2 K
    rw [map_comp_eq]
    rfl
  rw [hQ2pmf, hQ2x, hQ2z, cascade_pmf_map_equiv Q1 e₁] at hfac₂
  change Q.pmf (x,y,i,z) = Q1.pmf (y,i,x) * (condChannelOfJoint K).trans (i,y) z at hfac₂
  have hfac₁ := cascade_conditional_factorization Q1 hQ1 y i x
  have hQ1u : Q1.map (fun t => (t.2.1,t.2.2)) = W := by
    unfold Q1 W
    rw [map_comp_eq]
    rfl
  have hQ1y : Q1.map (fun t => (t.2.2,t.1)) = P := by
    unfold Q1
    rw [map_comp_eq]
    exact hP
  rw [hQ1u, hQ1y] at hfac₁
  rw [hfac₂, hfac₁, ← condChannelOfJoint_mul W]
  rfl

/-- A common conditional row induces a conditional independence. -/
theorem cascade_conditional_indep_of_factorization (Q : ProbDist (A × B × C))
    (K : DMC C A) (G : B → C → ℝ)
    (h : ∀ a b c, Q.pmf (a,b,c) = G b c * K.trans c a) :
    condMutualInfo Q = 0 := by
  classical
  apply (condMutualInfo_eq_zero_iff Q).2
  apply cascade_probDist_ext
  rintro ⟨a,b,c⟩
  let Qac := Q.map fun t => (t.1,t.2.2)
  let Qbc := Q.map fun t => (t.2.1,t.2.2)
  let Qc := Q.map fun t => t.2.2
  have hbc (b : B) (c : C) : Qbc.pmf (b,c) = G b c := by
    rw [show Qbc = Q.map Prod.snd from rfl, map_snd_eq_snd]
    change (∑ a, Q.pmf (a,b,c)) = G b c
    simp_rw [h, ← Finset.mul_sum, K.sum_one, mul_one]
  have hz : Qc = Qbc.snd := by
    rw [← map_snd_eq_snd, show Qbc = Q.map (fun t => (t.2.1,t.2.2)) from rfl, map_comp_eq]
    rfl
  have hzpmf : Qc.pmf c = ∑ b, G b c := by
    rw [hz]
    change (∑ b, Qbc.pmf (b,c)) = _
    simp only [hbc]
  let e : (A × B × C) ≃ B × A × C :=
    ⟨fun t => (t.2.1,t.1,t.2.2), fun t => (t.2.1,t.1,t.2.2), fun _ => rfl, fun _ => rfl⟩
  have hac : Qac.pmf (a,c) = Qc.pmf c * K.trans c a := by
    have hQac : Qac = (Q.map e).snd := by
      rw [← map_snd_eq_snd, map_comp_eq]
      rfl
    rw [hQac, hzpmf]
    change (∑ b, (Q.map e).pmf (b,a,c)) = _
    simp_rw [cascade_pmf_map_equiv Q e]
    change (∑ b, Q.pmf (a,b,c)) = _
    simp_rw [h, Finset.sum_mul]
  change Q.pmf (a,b,c) = if Qc.pmf c = 0 then 0
    else Qac.pmf (a,c) * Qbc.pmf (b,c) / Qc.pmf c
  by_cases hc : Qc.pmf c = 0
  · have hG : G b c = 0 := by
      have hle := cascade_pmf_le_map Qbc Prod.snd (b,c)
      rw [map_snd_eq_snd, ← hz, hc] at hle
      rw [← hbc]
      exact le_antisymm hle (Qbc.nonneg _)
    simp [hc, h, hG]
  · rw [if_neg hc, hac, hbc, h]
    field_simp

/-- A single auxiliary component, with the fixed source channel retained
and an arbitrary reconstruction channel. -/
def cascadeOuterAtom (K : DMC X Y) (a : ProbDist X) (b : Y → ProbDist Z) : ProbDist (X × Y × Z) where
  pmf t := a.pmf t.1 * K.trans t.1 t.2.1 * (b t.2.1).pmf t.2.2
  nonneg _ := mul_nonneg (mul_nonneg (a.nonneg _) (K.nonneg _ _)) ((b _).nonneg _)
  sum_one := by
    simp [Fintype.sum_prod_type, ← Finset.mul_sum, (b _).sum_one, K.sum_one, a.sum_one]

/-- A factorized law with the auxiliary in the third coordinate. -/
def cascadeOuterFactorLaw (K : DMC X Y) (w : ProbDist U)
    (a : U → ProbDist X) (b : U → Y → ProbDist Z) : ProbDist (X × Y × U × Z) where
  pmf t := w.pmf t.2.2.1 * (a t.2.2.1).pmf t.1 * K.trans t.1 t.2.1 * (b t.2.2.1 t.2.1).pmf t.2.2.2
  nonneg _ := mul_nonneg (mul_nonneg (mul_nonneg (w.nonneg _) ((a _).nonneg _))
    (K.nonneg _ _)) ((b _ _).nonneg _)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, ← Finset.mul_sum, (b _ _).sum_one, mul_one]
    have hdist (x : X) (y : Y) :
        (∑ i, w.pmf i * (a i).pmf x * K.trans x y) =
          (∑ i, w.pmf i * (a i).pmf x) * K.trans x y := (Finset.sum_mul ..).symm
    simp_rw [hdist, ← Finset.mul_sum, K.sum_one, mul_one]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, (a _).sum_one, mul_one]
    exact w.sum_one

private theorem cascade_pmf_drop_fourth {D : Type*} [Fintype D] (P : ProbDist (A × B × C × D))
    (a : A) (b : B) (c : C) :
    (P.map (fun z => (z.1,z.2.1,z.2.2.1))).pmf (a,b,c) = ∑ d : D, P.pmf (a,b,c,d) := by
  let e : (A × B × C × D) ≃ (A × B × C) × D :=
    ⟨fun z => ((z.1,z.2.1,z.2.2.1),z.2.2.2),
      fun z => (z.1.1,z.1.2.1,z.1.2.2,z.2), fun _ => rfl, fun _ => rfl⟩
  have heq : P.map (fun z => (z.1,z.2.1,z.2.2.1)) = (P.map e).fst := by
    rw [← map_fst_eq_fst, map_comp_eq]
    rfl
  rw [heq]
  change (∑ d, (P.map e).pmf ((a,b,c),d)) = _
  simp only [cascade_pmf_map_equiv P e]
  rfl

/-- A factorized law satisfies exactly the two outer-region Markov constraints. -/
theorem cascadeOuterFactorLaw_markov (K : DMC X Y) (w : ProbDist U)
    (a : U → ProbDist X) (b : U → Y → ProbDist Z) :
    let F := cascadeOuterFactorLaw K w a b
    condMutualInfo (F.map (fun t => (t.2.2.1,t.2.1,t.1))) = 0 ∧
    condMutualInfo (F.map (fun t => (t.1,t.2.2.2,(t.2.2.1,t.2.1)))) = 0 := by
  let F := cascadeOuterFactorLaw K w a b
  let F₁ := F.map (fun t => (t.2.1,t.2.2.1,t.1))
  let F₂ := F.map (fun t => (t.2.2.2,t.1,(t.2.2.1,t.2.1)))
  have a₁ : condMutualInfo F₁ = 0 := by
    apply cascade_conditional_indep_of_factorization F₁ K (fun i x => w.pmf i * (a i).pmf x)
    intro y i x
    let e : X × Y × U ≃ Y × U × X :=
      ⟨fun t => (t.2.1,t.2.2,t.1), fun t => (t.2.2,t.1,t.2.1), fun _ => rfl, fun _ => rfl⟩
    have heq : F₁ = (F.map (fun t => (t.1,t.2.1,t.2.2.1))).map e := by
      unfold F₁
      rw [map_comp_eq]
      rfl
    rw [heq, cascade_pmf_map_equiv _ e]
    change (F.map (fun t => (t.1,t.2.1,t.2.2.1))).pmf (x,y,i) = _
    rw [cascade_pmf_drop_fourth]
    change (∑ z, w.pmf i * (a i).pmf x * K.trans x y * (b i y).pmf z) = _
    rw [← Finset.mul_sum, (b i y).sum_one, mul_one]
  have a₂ : condMutualInfo F₂ = 0 := by
    let J : DMC (U × Y) Z := ⟨fun t z => (b t.1 t.2).pmf z,
      fun t => (b t.1 t.2).nonneg, fun t => (b t.1 t.2).sum_one⟩
    apply cascade_conditional_indep_of_factorization F₂ J
      (fun x t => w.pmf t.1 * (a t.1).pmf x * K.trans x t.2)
    rintro z x ⟨i,y⟩
    let e : X × Y × U × Z ≃ Z × X × (U × Y) :=
      ⟨fun t => (t.2.2.2,t.1,t.2.2.1,t.2.1),
        fun t => (t.2.1,t.2.2.2,t.2.2.1,t.1), fun _ => rfl, fun _ => rfl⟩
    change (F.map e).pmf (z,x,i,y) = _
    rw [cascade_pmf_map_equiv F e]
    rfl
  constructor
  · rw [← cascadeConditionalInformation_eq, cascadeConditionalInformation_swap,
      cascadeConditionalInformation_eq]
    exact a₁
  · rw [← cascadeConditionalInformation_eq, cascadeConditionalInformation_swap,
      cascadeConditionalInformation_eq]
    exact a₂

end InfoTheory.PaperProofs.CascadeRateDistortion
