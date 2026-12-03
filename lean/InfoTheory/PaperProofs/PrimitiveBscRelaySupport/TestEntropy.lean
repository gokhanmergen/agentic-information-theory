import InfoTheory.Solutions.PrimitiveRelayChannelBscSupport.CfUpperBound

/-! Finite entropy identities for a relay description sampled from a test channel. -/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge
open InfoTheory.Problems.PrimitiveRelayChannelBsc
open InfoTheory.Solutions.PrimitiveRelayChannelBscSupport

namespace InfoTheory.PaperProofs.PrimitiveBscRelay

set_option maxHeartbeats 600000

section
variable {α β γ δ ε : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [Fintype ε]

def testAt (Q : DMC β γ) (z : α → β) : DMC α γ where
  trans a u := Q.trans (z a) u
  nonneg a u := Q.nonneg (z a) u
  sum_one a := Q.sum_one (z a)

/-- Projecting the conditioning variable commutes with the test channel when the
projection retains the observation from which the auxiliary is sampled. -/
lemma test_joint_map (P : ProbDist α) (Q : DMC β γ) (f : α → δ) (z : δ → β) :
    ((testAt Q (z ∘ f)).joint P).map (fun t => (f t.1, t.2)) =
      (testAt Q z).joint (P.map f) := by
  classical
  refine probDist_ext ?_
  intro d
  rcases d with ⟨a, u⟩
  simp only [DMC.joint, ProbDist.map, testAt, Function.comp_apply, Fintype.sum_prod_type,
    Prod.mk.injEq, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro x _
  by_cases hx : f x = a
  · simp [hx]
  · simp [hx]

/-- Conditioning a test channel's output on its own input and any further variable
gives the expected entropy of the corresponding test-channel row. -/
lemma test_entropy (P : ProbDist α) (Q : DMC β γ) (z : α → β) (f : α → δ) :
    let J := (testAt Q z).joint P
    shannonEntropy (J.map (fun t => (t.2, z t.1, f t.1))) -
      shannonEntropy (P.map (fun a => (z a, f a))) =
    ∑ a, P.pmf a * shannonEntropy (dmcRow Q (z a)) := by
  let L := P.map (fun a => (z a, f a))
  let J := (testAt Q z).joint P
  let e : γ × β × δ ≃ (β × δ) × γ := {
    toFun t := ((t.2.1, t.2.2), t.1)
    invFun t := (t.2, t.1.1, t.1.2)
    left_inv _ := rfl
    right_inv _ := rfl }
  dsimp only
  rw [← shannonEntropy_map_equiv e, map_comp_eq]
  change shannonEntropy (J.map (fun t => ((z t.1, f t.1), t.2))) - shannonEntropy L = _
  have hm := test_joint_map P Q (fun a => (z a, f a)) Prod.fst
  change J.map (fun t => ((z t.1, f t.1), t.2)) = (testAt Q (α := β × δ) Prod.fst).joint L at hm
  rw [hm, dmc_joint_shannonEntropy]
  rw [add_sub_cancel_left]
  have hrow (b : β × δ) : dmcRow (testAt Q Prod.fst) b = dmcRow Q b.1 := rfl
  simp_rw [hrow]
  exact InfoTheory.Known.MarkovSource.sum_map_mul _ P (fun b : β × δ => shannonEntropy (dmcRow Q b.1))

lemma H_map_relabel (P : ProbDist α) (f : α → δ) (e : δ ≃ ε) :
    shannonEntropy (P.map (e ∘ f)) = shannonEntropy (P.map f) := by
  rw [← map_comp_eq, shannonEntropy_map_equiv]

end

/-- A single-letter CF test channel's rate gain and pipe rate satisfy exactly the
conditional chain rule used in the minimum in the manuscript. -/
lemma cf_rates_decomp {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {kU : ℕ} (Px : ProbDist Bool) (Q : DMC Bool (Fin kU)) :
    let J := cfJoint p hp0 hp1 Px Q
    let rate := mutualInfo (J.map (fun t => (t.1, (t.2.1.1, t.2.2))))
    let side := mutualInfo (J.map (fun t => (t.1, t.2.1.1)))
    let gain := condMutualInfo (J.map (fun t => (t.2.2, t.1, t.2.1.1)))
    let cost := condMutualInfo (J.map (fun t => (t.2.2, t.2.1.2, t.2.1.1)))
    let penalty := condMutualInfo (J.map (fun t => (t.2.2, t.2.1.2, (t.1, t.2.1.1))))
    rate = side + gain ∧ cost = gain + penalty := by
  classical
  let P := (bscRelayBroadcast p p hp0 hp1 hp0 hp1).joint Px
  let J := cfJoint p hp0 hp1 Px Q
  let T := testAt Q (fun t : Bool × (Bool × Bool) => t.2.2)
  let R := T.joint P
  let e : ((Bool × (Bool × Bool)) × Fin kU) ≃ (Bool × (Bool × Bool) × Fin kU) :=
    Equiv.prodAssoc _ _ _
  have hJ : J = R.map e := by
    refine probDist_ext ?_
    intro t
    rcases t with ⟨x, yz, u⟩
    simp only [ProbDist.map]
    rw [Finset.sum_eq_single ((x, yz), u)]
    · rw [ite_eq_left (show e ((x, yz), u) = (x, yz, u) from rfl)]
      rfl
    · intro a _ hne
      have hneq : e a ≠ (x, yz, u) := fun h => hne (e.injective h)
      simp [hneq]
    · simp
  have hFst : R.map Prod.fst = P := by
    refine probDist_ext ?_
    intro a
    simp only [ProbDist.map, Fintype.sum_prod_type, R, DMC.joint]
    simp_rw [Finset.sum_ite_irrel, ← Finset.mul_sum, T.sum_one, mul_one]
    rcases a with ⟨x,y,z⟩
    cases x <;> cases y <;> cases z <;> simp
  have hproj {E : Type} [Fintype E] (f : Bool × (Bool × Bool) → E) :
      J.map (fun t => f (t.1, t.2.1)) = P.map f := by
    rw [hJ, map_comp_eq]
    change R.map (f ∘ Prod.fst) = P.map f
    rw [← map_comp_eq, hFst]
  have hY := test_entropy P Q (fun t => t.2.2) (fun t => t.2.1)
  have hXY := test_entropy P Q (fun t => t.2.2) (fun t => (t.1, t.2.1))
  dsimp only at hY hXY
  have hY' : shannonEntropy (J.map (fun t => (t.2.2, t.2.1.2, t.2.1.1))) -
      shannonEntropy (J.map (fun t => (t.2.1.2, t.2.1.1))) =
        ∑ a, P.pmf a * shannonEntropy (dmcRow Q a.2.2) := by
    rw [hproj (fun a => (a.2.2, a.2.1)), hJ, map_comp_eq]
    exact hY
  have hXY' : shannonEntropy (J.map (fun t => (t.2.2, t.2.1.2, (t.1, t.2.1.1)))) -
      shannonEntropy (J.map (fun t => (t.2.1.2, (t.1, t.2.1.1)))) =
        ∑ a, P.pmf a * shannonEntropy (dmcRow Q a.2.2) := by
    rw [hproj (fun a => (a.2.2, (a.1, a.2.1))), hJ, map_comp_eq]
    exact hXY
  change _ ∧ _
  have hg := H_map_relabel J (fun t => (t.2.2, t.1, t.2.1.1))
    ({ toFun := fun t => (t.2.1, t.2.2, t.1)
       invFun := fun t => (t.2.2, t.1, t.2.1)
       left_inv := fun _ => rfl
       right_inv := fun _ => rfl } : Fin kU × Bool × Bool ≃ Bool × Bool × Fin kU)
  have hu := H_map_relabel J (fun t => (t.2.2, t.2.1.1)) (Equiv.prodComm (Fin kU) Bool)
  change shannonEntropy (J.map (fun t => (t.1, t.2.1.1, t.2.2))) =
      shannonEntropy (J.map (fun t => (t.2.2, t.1, t.2.1.1))) at hg
  change shannonEntropy (J.map (fun t => (t.2.1.1, t.2.2))) =
      shannonEntropy (J.map (fun t => (t.2.2, t.2.1.1))) at hu
  constructor
  · unfold mutualInfo condMutualInfo
    simp only [map_fst_eq, map_snd_eq, map_comp_eq, Function.comp_def]
    linarith only [hg, hu]
  · unfold condMutualInfo
    simp only [map_comp_eq, Function.comp_def]
    linarith only [hY', hXY']

end InfoTheory.PaperProofs.PrimitiveBscRelay
