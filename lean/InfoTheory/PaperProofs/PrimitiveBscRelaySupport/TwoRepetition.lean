import InfoTheory.PaperProofs.PrimitiveBscRelaySupport.TestEntropy
import InfoTheory.Known.Certificates.BroadcastChannelThreeReceivers
import InfoTheory.PaperProofs.PrimitiveBscRelaySupport.RareEventEnsemble
import InfoTheory.PaperProofs.PrimitiveBscRelaySupport.RateCeiling
import InfoTheory.Known.Certificates.MacWithFeedback
import InfoTheory.Known.Certificates.RelayChannel
import InfoTheory.Known.Certificates.GrayWynerLossy

/-! Exact information quantities of the two-repetition tie-breaking relay. -/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Known InfoTheory.Known.Operational
open InfoTheory.Known.Certificates.PrimitiveRelayChannelBsc (log2_card_bool)
open InfoTheory.Known.Certificates.BroadcastChannelThreeReceivers (condMutualInfo_swap)
open InfoTheory.Known.Certificates.MacWithFeedback (pmf_map_of_injective)
open InfoTheory.Known.Certificates.RelayChannel (condMutualInfo_map_injective)
open InfoTheory.Known.Certificates.GrayWynerLossy (condMutualInfo_map_mid_injective)
open InfoTheory.Problems.PrimitiveRelayChannelBsc
open InfoTheory.Solutions.PrimitiveRelayChannelBscSupport

namespace InfoTheory.PaperProofs.PrimitiveBscRelay

set_option maxHeartbeats 4000000
set_option maxRecDepth 2000

/-- Equal relay observations are forwarded. A disagreement is resolved by a fair coin. -/
noncomputable def twoRepetitionTest : DMC (Bool × Bool) Bool where
  trans z j := if z.1 = z.2 then (if j = z.1 then 1 else 0) else 1/2
  nonneg := by
    rintro ⟨a, b⟩ j
    cases a <;> cases b <;> cases j <;> norm_num
  sum_one := by
    rintro ⟨a, b⟩
    cases a <;> cases b <;> norm_num [Fintype.sum_bool]

private def repeatedObservations {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    DMC Bool (Bool × Bool) where
  trans x y := (bsc p hp0 hp1).trans x y.1 * (bsc p hp0 hp1).trans x y.2
  nonneg x y := mul_nonneg ((bsc p hp0 hp1).nonneg x y.1) ((bsc p hp0 hp1).nonneg x y.2)
  sum_one x := by
    simp only [Fintype.sum_prod_type, ← Finset.mul_sum, DMC.sum_one, mul_one]

private def repeatedBroadcast {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    DMC Bool ((Bool × Bool) × (Bool × Bool)) where
  trans x y := (repeatedObservations hp0 hp1).trans x y.1 *
    (repeatedObservations hp0 hp1).trans x y.2
  nonneg x y := mul_nonneg ((repeatedObservations hp0 hp1).nonneg x y.1)
    ((repeatedObservations hp0 hp1).nonneg x y.2)
  sum_one x := by
    rw [Fintype.sum_prod_type (f := fun y => (repeatedObservations hp0 hp1).trans x y.1 *
      (repeatedObservations hp0 hp1).trans x y.2)]
    simp only [← Finset.mul_sum, DMC.sum_one, mul_one]

/-- The uniform bit, its two destination and two relay observations, and the tie-break bit. -/
noncomputable def twoRepetitionJoint {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ProbDist ((Bool × (Bool × Bool) × (Bool × Bool)) × Bool) :=
  (testAt twoRepetitionTest (fun t : Bool × (Bool × Bool) × (Bool × Bool) => t.2.2)).joint
    ((repeatedBroadcast hp0 hp1).joint ProbDist.uniform)

private noncomputable def threeObs {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ProbDist (Bool × (Bool × Bool) × Bool) :=
  let W : DMC Bool ((Bool × Bool) × Bool) := {
    trans x y := (repeatedObservations hp0 hp1).trans x y.1 * (bsc p hp0 hp1).trans x y.2
    nonneg x y := mul_nonneg ((repeatedObservations hp0 hp1).nonneg x y.1)
      ((bsc p hp0 hp1).nonneg x y.2)
    sum_one x := by
      rw [Fintype.sum_prod_type (f := fun y => (repeatedObservations hp0 hp1).trans x y.1 *
        (bsc p hp0 hp1).trans x y.2)]
      simp only [← Finset.mul_sum, DMC.sum_one, mul_one] }
  W.joint ProbDist.uniform

private lemma threeObs_pmf {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x a b j : Bool) :
    (threeObs hp0 hp1).pmf (x, (a, b), j) =
    (1/2) * ((bsc p hp0 hp1).trans x a * (bsc p hp0 hp1).trans x b *
      (bsc p hp0 hp1).trans x j) := by
  simp [threeObs, repeatedObservations, DMC.joint, ProbDist.uniform]

private lemma twoRepetition_map {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (twoRepetitionJoint hp0 hp1).map (fun t => (t.1.1, t.1.2.1, t.2)) =
      threeObs hp0 hp1 := by
  classical
  apply probDist_ext
  rintro ⟨x, ⟨a, b⟩, j⟩
  rw [threeObs_pmf]
  cases x <;> cases a <;> cases b <;> cases j <;>
    simp [twoRepetitionJoint, repeatedBroadcast, repeatedObservations, twoRepetitionTest,
      ProbDist.map, DMC.joint, ProbDist.uniform, testAt, Fintype.sum_prod_type, Fintype.sum_bool,
      bsc] <;> ring

private lemma entropy_of_posteriors {α : Type} [Fintype α] (P : ProbDist (Bool × α))
    (q : α → ℝ) (hq0 : ∀ a, 0 ≤ q a) (hq1 : ∀ a, q a ≤ 1)
    (ht : ∀ a, P.pmf (true, a) = P.snd.pmf a * q a) :
    shannonEntropy P - shannonEntropy P.snd =
      ∑ a, P.snd.pmf a * binaryEntropy (q a) := by
  apply shannonEntropy_bool_pair_sub P q hq0 hq1 ht
  intro a
  have hs : P.snd.pmf a = P.pmf (true, a) + P.pmf (false, a) := by
    simp [ProbDist.snd, Fintype.sum_bool]
  linarith only [hs, ht a, mul_sub (P.snd.pmf a) 1 (q a), mul_one (P.snd.pmf a)]

private lemma threeObs_rate {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1/2) :
    let w := p^3 + (1-p)^3
    mutualInfo (threeObs hp0.le (by linarith)) =
      1 - w * binaryEntropy (p^3 / w) - 3*p*(1-p)*binaryEntropy p := by
  classical
  dsimp only
  have hp : p ≤ 1 := by linarith
  let P := threeObs hp0.le hp
  let w := p^3 + (1-p)^3
  let r := p^3 / w
  have hw : 0 < w := add_pos_of_pos_of_nonneg (pow_pos hp0 _) (pow_nonneg (by linarith) _)
  have hr0 : 0 ≤ r := div_nonneg (pow_nonneg hp0.le _) hw.le
  have hr1 : r ≤ 1 := (div_le_one hw).mpr
    (le_add_of_nonneg_right (pow_nonneg (by linarith) _))
  let q (t : (Bool × Bool) × Bool) : ℝ :=
    if t.1.1 = t.1.2 ∧ t.1.2 = t.2 then (if t.2 then 1-r else r)
    else if (t.1.1 && t.1.2) || (t.1.1 && t.2) || (t.1.2 && t.2) then 1-p else p
  have ht (t : (Bool × Bool) × Bool) : P.pmf (true, t) = P.snd.pmf t * q t := by
    rcases t with ⟨⟨a,b⟩,j⟩
    cases a <;> cases b <;> cases j <;>
      simp only [P, ProbDist.snd, Fintype.sum_bool, threeObs_pmf, bsc, q] <;>
      norm_num <;> (try dsimp [r,w]) <;> field_simp [show p^3+(1-p)^3 ≠ 0 from hw.ne'] <;> ring
  have h := entropy_of_posteriors P q
    (fun t => by dsimp [q]; split_ifs <;> linarith)
    (fun t => by dsimp [q]; split_ifs <;> linarith) ht
  have hs : shannonEntropy P - shannonEntropy P.snd =
      w * binaryEntropy r + 3*p*(1-p)*binaryEntropy p := by
    rw [h]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, q]
    norm_num
    simp only [P, ProbDist.snd, Fintype.sum_bool, threeObs_pmf, bsc]
    norm_num
    rw [← binaryEntropy_symm r, ← binaryEntropy_symm p]
    dsimp [w]
    ring
  have hf : shannonEntropy P.fst = 1 := by
    change shannonEntropy ((DMC.joint _ ProbDist.uniform).fst) = 1
    rw [dmc_joint_fst, shannonEntropy_uniform, log2_card_bool]
  change mutualInfo P = 1 - w * binaryEntropy r - 3*p*(1-p)*binaryEntropy p
  unfold mutualInfo
  rw [hf]
  calc
    _ = 1 - (shannonEntropy P - shannonEntropy P.snd) := by ring
    _ = _ := by rw [hs]; ring

/-- The exact normalized information rate in the two-repetition example. Replacing
the repeated input pair by its single bit preserves mutual information. -/
theorem twoRepetition_rate_identity {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1/2) :
    let J := twoRepetitionJoint hp0.le (by linarith)
    let w := p^3 + (1-p)^3
    mutualInfo (J.map (fun t => ((t.1.1,t.1.1), (t.1.2.1,t.2)))) / 2 =
      (1 - w * binaryEntropy (p^3/w) - 3*p*(1-p)*binaryEntropy p) / 2 := by
  classical
  dsimp only
  let J := twoRepetitionJoint hp0.le (show p ≤ 1 by linarith)
  let P := J.map (fun t => (t.1.1, t.1.2.1, t.2))
  have h := threeObs_rate hp0 hp1
  rw [← twoRepetition_map] at h
  let e (x : Bool) := (x,x)
  have he : Function.Injective e := fun _ _ h => congrArg Prod.fst h
  let f (t : Bool × (Bool × Bool) × Bool) := (e t.1, t.2)
  have hf : Function.Injective f := fun x y h =>
    Prod.ext (he (congrArg Prod.fst h)) (congrArg (fun t : (Bool × Bool) × (Bool × Bool) × Bool =>
      t.2) h)
  have hfst : (P.map f).fst = P.fst.map e := by
    rw [← map_fst_eq_fst (P.map f), ← map_fst_eq_fst P]
    rw [map_comp_eq P f Prod.fst, map_comp_eq P Prod.fst e]
    rfl
  have hsnd : (P.map f).snd = P.snd := by
    rw [← map_snd_eq_snd (P.map f), map_comp_eq P f Prod.snd, ← map_snd_eq_snd P]
    rfl
  have hmap : mutualInfo (P.map f) = mutualInfo P := by
    unfold mutualInfo
    rw [hfst, hsnd, shannonEntropy_map_injective _ he, shannonEntropy_map_injective _ hf]
  change mutualInfo (J.map (fun t => ((t.1.1,t.1.1), (t.1.2.1,t.2)))) / 2 = _
  rw [← show P.map f = J.map (fun t => ((t.1.1,t.1.1), (t.1.2.1,t.2))) by
    unfold P; rw [map_comp_eq]; rfl, hmap]
  exact congrArg (fun x : ℝ => x / 2) h

private lemma threeObs_test_condEntropy {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1/2) :
    let P := (threeObs hp0.le (by linarith)).map (fun t => (t.2.2, t.2.1))
    let w := p^2 + (1-p)^2
    shannonEntropy P - shannonEntropy P.snd =
      w * binaryEntropy (p*(1-p)/w) + 2*p*(1-p) := by
  classical
  dsimp only
  have hp : p ≤ 1 := by linarith
  let P := (threeObs hp0.le hp).map (fun t => (t.2.2, t.2.1))
  let w := p^2 + (1-p)^2
  let r := p*(1-p)/w
  have hw : 0 < w := add_pos_of_pos_of_nonneg (pow_pos hp0 _) (sq_nonneg _)
  have hr0 : 0 ≤ r := div_nonneg (mul_nonneg hp0.le (by linarith)) hw.le
  have hr1 : r ≤ 1 := (div_le_one hw).mpr (by dsimp [w]; nlinarith [sq_nonneg (2*p-1)])
  let q (y : Bool × Bool) : ℝ :=
    if y.1 = y.2 then (if y.1 then 1-r else r) else 1/2
  have ht (y : Bool × Bool) : P.pmf (true, y) = P.snd.pmf y * q y := by
    rcases y with ⟨a,b⟩
    cases a <;> cases b <;>
      simp [P, ProbDist.snd, ProbDist.map, Fintype.sum_prod_type, Fintype.sum_bool,
        threeObs_pmf, bsc, q] <;>
      (try dsimp [r,w]) <;> field_simp [show p^2+(1-p)^2 ≠ 0 from hw.ne'] <;> ring
  have h := entropy_of_posteriors P q
    (fun t => by dsimp [q]; split_ifs <;> linarith)
    (fun t => by dsimp [q]; split_ifs <;> linarith) ht
  change shannonEntropy P - shannonEntropy P.snd = w*binaryEntropy r + 2*p*(1-p)
  rw [h]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, q]
  norm_num
  simp [P, ProbDist.snd, ProbDist.map, Fintype.sum_prod_type, threeObs_pmf, bsc]
  have hhalf : binaryEntropy ((2:ℝ)⁻¹) = 1 := by
    simpa only [one_div] using binaryEntropy_half
  rw [← binaryEntropy_symm r, hhalf]
  dsimp [w]
  ring

private lemma twoRepetitionTest_row_entropy (z : Bool × Bool) :
    shannonEntropy (dmcRow twoRepetitionTest z) = if z.1 = z.2 then 0 else 1 := by
  rcases z with ⟨a,b⟩
  cases a <;> cases b <;>
    simp [shannonEntropy, dmcRow, twoRepetitionTest, Fintype.sum_bool,
      negPLogP, log2, Real.log_div (by norm_num : (1:ℝ) ≠ 0) (by norm_num : (2:ℝ) ≠ 0)] <;>
    field_simp [Real.log_ne_zero_of_pos_of_ne_one (by norm_num : (0:ℝ)<2) (by norm_num)] <;>
    norm_num

private lemma test_cost_eq {A Y Z U : Type} [Fintype A] [Fintype Y] [Fintype Z] [Fintype U]
    (P : ProbDist A) (Q : DMC Z U) (z : A → Z) (y : A → Y) :
    let J := (testAt Q z).joint P
    condMutualInfo (J.map (fun t => (t.2,z t.1,y t.1))) =
      condEntropy (J.map (fun t => (t.2,y t.1))) -
        ∑ a, P.pmf a * shannonEntropy (dmcRow Q (z a)) := by
  dsimp only
  let J := (testAt Q z).joint P
  let T := J.map (fun t => (t.2,z t.1,y t.1))
  let S := J.map (fun t => (t.2,y t.1))
  have hfst : J.fst = P := dmc_joint_fst _ _
  have hproj {B : Type} [Fintype B] (f : A → B) :
      J.map (fun t => f t.1) = P.map f := by
    calc
      _ = (J.map Prod.fst).map f := (map_comp_eq J Prod.fst f).symm
      _ = _ := by rw [map_fst_eq_fst, hfst]
  have hY : S.snd = P.map y := by
    rw [← map_snd_eq_snd S]
    exact (map_comp_eq J (fun t => (t.2,y t.1)) Prod.snd).trans (hproj y)
  have hTY : T.map (fun t => (t.1,t.2.2)) = S :=
    map_comp_eq J (fun t => (t.2,z t.1,y t.1)) (fun t => (t.1,t.2.2))
  have hTZY : T.map (fun t => (t.2.1,t.2.2)) = P.map (fun a => (z a,y a)) :=
    (map_comp_eq J (fun t => (t.2,z t.1,y t.1)) (fun t => (t.2.1,t.2.2))).trans
      (hproj (fun a => (z a,y a)))
  have hT_Y : T.map (fun t => t.2.2) = S.snd :=
    (map_comp_eq J (fun t => (t.2,z t.1,y t.1)) (fun t => t.2.2)).trans
      ((hproj y).trans hY.symm)
  have h := test_entropy P Q z y
  change shannonEntropy T - shannonEntropy (P.map (fun a => (z a,y a))) = _ at h
  change condMutualInfo T = condEntropy S - _
  unfold condMutualInfo condEntropy
  rw [hTY, hTZY, hT_Y, ← h]
  ring

/-- The normalized pipe cost of the two-repetition test and its stated upper bound. -/
theorem twoRepetition_cost_identity {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1/2) :
    let J := twoRepetitionJoint hp0.le (by linarith)
    let w := p^2 + (1-p)^2
    let c := condMutualInfo (J.map (fun t => (t.1.2.2, t.2, t.1.2.1))) / 2
    c = w * binaryEntropy (p*(1-p)/w) / 2 ∧ c ≤ (1+(1-2*p)^2)/4 := by
  dsimp only
  have hp : p ≤ 1 := by linarith
  let P := (repeatedBroadcast hp0.le hp).joint ProbDist.uniform
  let J := twoRepetitionJoint hp0.le hp
  let w := p^2 + (1-p)^2
  let r := p*(1-p)/w
  let S := J.map (fun t => (t.2,t.1.2.1))
  have hS : S = (threeObs hp0.le hp).map (fun t => (t.2.2,t.2.1)) := by
    rw [← twoRepetition_map, map_comp_eq]
    rfl
  have hSval : condEntropy S = w*binaryEntropy r + 2*p*(1-p) := by
    rw [hS]
    exact threeObs_test_condEntropy hp0 hp1
  have hnoise : (∑ a, P.pmf a * shannonEntropy (dmcRow twoRepetitionTest a.2.2)) = 2*p*(1-p) := by
    simp only [twoRepetitionTest_row_entropy, P, DMC.joint, repeatedBroadcast, repeatedObservations,
      ProbDist.uniform, Fintype.card_bool, Nat.cast_ofNat, Fintype.sum_prod_type, Fintype.sum_bool, bsc]
    norm_num
    ring
  have h := test_cost_eq P twoRepetitionTest (fun t => t.2.2) (fun t => t.2.1)
  change condMutualInfo (J.map (fun t => (t.2,t.1.2.2,t.1.2.1))) = condEntropy S - _ at h
  rw [hnoise,hSval,add_sub_cancel_right] at h
  change condMutualInfo (J.map (fun t => (t.1.2.2,t.2,t.1.2.1))) / 2 = w * binaryEntropy r / 2 ∧ _
  rw [condMutualInfo_swap J (fun t => t.2) (fun t => t.1.2.2) (fun t => t.1.2.1), h]
  refine ⟨rfl, ?_⟩
  have hw : 0 < w := add_pos_of_pos_of_nonneg (sq_pos_of_pos hp0) (sq_nonneg _)
  have hr0 : 0 ≤ r := div_nonneg (mul_nonneg hp0.le (by linarith)) hw.le
  have hr1 : r ≤ 1 := (div_le_one hw).mpr (by dsimp [w]; nlinarith [sq_nonneg (2*p-1)])
  have hb := mul_le_mul_of_nonneg_left (binaryEntropy_le_one hr0 hr1) hw.le
  have hw' : w / 2 = (1+(1-2*p)^2)/4 := by dsimp [w]; ring
  rw [← hw']
  linarith only [hb]


private abbrev TwoWord := Fin 2 → Bool

private def repetitionInput (x : Bool) : TwoWord := fun _ => x

private theorem repetitionInput_injective : Function.Injective repetitionInput :=
  fun _ _ h => congrFun h 0

/-- The uniform prior on the two constant physical input words. -/
noncomputable def twoRepetitionBlockPrior : ProbDist TwoWord :=
  (ProbDist.uniform : ProbDist Bool).map repetitionInput

/-- The fair tie-breaking test on the physical two-use relay word. -/
noncomputable def twoRepetitionBlockTest : DMC TwoWord (Fin 2) where
  trans z j := twoRepetitionTest.trans (finTwoArrowEquiv Bool z) (finTwoEquiv j)
  nonneg z j := twoRepetitionTest.nonneg _ _
  sum_one z := by
    rw [finTwoEquiv.sum_comp]
    exact twoRepetitionTest.sum_one _

private abbrev PairJoint := (Bool × (Bool × Bool) × (Bool × Bool)) × Bool
private abbrev BlockJoint := (TwoWord × TwoWord × TwoWord) × Fin 2

private def repetitionJointEncode (t : PairJoint) : BlockJoint :=
  ((repetitionInput t.1.1,(finTwoArrowEquiv Bool).symm t.1.2.1,
    (finTwoArrowEquiv Bool).symm t.1.2.2),finTwoEquiv.symm t.2)

private theorem repetitionJointEncode_injective : Function.Injective repetitionJointEncode := by
  intro a b h
  exact Prod.ext
    (Prod.ext (repetitionInput_injective (congrArg (fun t : BlockJoint => t.1.1) h))
      (Prod.ext ((finTwoArrowEquiv Bool).symm.injective (congrArg (fun t : BlockJoint => t.1.2.1) h))
        ((finTwoArrowEquiv Bool).symm.injective (congrArg (fun t : BlockJoint => t.1.2.2) h))))
    (finTwoEquiv.symm.injective (congrArg Prod.snd h))

private theorem twoRepetitionBlock_row {p : ℝ} (hp : 0 < p) (hp' : p < 1/2)
    (x : Bool) (y z : Bool × Bool) :
    let W := primitiveBlockChannel (bscRelayBroadcast p p hp.le (by linarith) hp.le (by linarith)) 2
    W.trans (repetitionInput x) ((finTwoArrowEquiv Bool).symm y, (finTwoArrowEquiv Bool).symm z) =
      (repeatedBroadcast hp.le (by linarith)).trans x (y,z) := by
  dsimp only
  rw [symmetric_bsc_block_trans hp hp']
  simp [DMC.power, Fin.prod_univ_two, repetitionInput, repeatedBroadcast, repeatedObservations,
    finTwoArrowEquiv]

private theorem twoRepetitionBlock_joint {p : ℝ} (hp : 0 < p) (hp' : p < 1/2) :
    let W := primitiveBlockChannel (bscRelayBroadcast p p hp.le (by linarith) hp.le (by linarith)) 2
    (twoRepetitionJoint hp.le (by linarith)).map repetitionJointEncode =
      primitiveTestJoint W twoRepetitionBlockPrior twoRepetitionBlockTest := by
  dsimp only
  classical
  refine probDist_ext ?_
  rintro ⟨⟨x,y,z⟩,j⟩
  by_cases hx : x 0 = x 1
  · let a : PairJoint := ((x 0,finTwoArrowEquiv Bool y,finTwoArrowEquiv Bool z),finTwoEquiv j)
    have hrep : repetitionInput (x 0) = x := by
      funext i
      fin_cases i
      · rfl
      · exact hx
    have henc : repetitionJointEncode a = ((x,y,z),j) :=
      Prod.ext (Prod.ext hrep
        (Prod.ext ((finTwoArrowEquiv Bool).symm_apply_apply y)
          ((finTwoArrowEquiv Bool).symm_apply_apply z)))
        (finTwoEquiv.symm_apply_apply j)
    rw [← henc, pmf_map_of_injective _ _ repetitionJointEncode_injective]
    simp only [primitiveTestJoint, DMC.joint, testAt, repetitionJointEncode, twoRepetitionBlockPrior,
      pmf_map_of_injective _ _ repetitionInput_injective, twoRepetitionBlock_row hp hp',
      twoRepetitionBlockTest, Equiv.apply_symm_apply]
    rfl
  · have hno (b : Bool) : repetitionInput b ≠ x := by
      intro he
      exact hx ((congrFun he (0:Fin 2)).symm.trans (congrFun he (1:Fin 2)))
    have hprior : twoRepetitionBlockPrior.pmf x = 0 := by
      simp [twoRepetitionBlockPrior, ProbDist.map, hno]
    have hpush : ((twoRepetitionJoint hp.le (by linarith)).map repetitionJointEncode).pmf
        ((x,y,z),j) = 0 := by
      simp only [ProbDist.map]
      apply Finset.sum_eq_zero
      intro a _
      have hneq : repetitionJointEncode a ≠ ((x,y,z),j) :=
        fun h => hno a.1.1 (congrArg (fun t : BlockJoint => t.1.1) h)
      simp [hneq]
    simp [hpush,primitiveTestJoint,DMC.joint,hprior]

private theorem repetition_mutualInfo_recode {α β α' β' : Type}
    [Fintype α] [Fintype β] [Fintype α'] [Fintype β'] (P : ProbDist (α × β))
    (f : α → α') (g : β → β') (hf : Function.Injective f) (hg : Function.Injective g) :
    mutualInfo (P.map (Prod.map f g)) = mutualInfo P := by
  have hfg : Function.Injective (Prod.map f g) := by
    intro a b h
    exact Prod.ext (hf (congrArg Prod.fst h)) (hg (congrArg Prod.snd h))
  have hfst : (P.map (Prod.map f g)).fst = P.fst.map f := by
    rw [← map_fst_eq_fst, ← map_fst_eq_fst P, map_comp_eq, map_comp_eq]
    rfl
  have hsnd : (P.map (Prod.map f g)).snd = P.snd.map g := by
    rw [← map_snd_eq_snd, ← map_snd_eq_snd P, map_comp_eq, map_comp_eq]
    rfl
  unfold mutualInfo
  rw [hfst,hsnd,shannonEntropy_map_injective _ hf,shannonEntropy_map_injective _ hg,
    shannonEntropy_map_injective _ hfg]

private theorem repetition_condInfo_recode {α β γ α' β' γ' : Type}
    [Fintype α] [Fintype β] [Fintype γ] [Fintype α'] [Fintype β'] [Fintype γ']
    (P : ProbDist (α × β × γ)) (f : α → α') (g : β → β') (h : γ → γ')
    (hf : Function.Injective f) (hg : Function.Injective g) (hh : Function.Injective h) :
    condMutualInfo (P.map (fun t => (f t.1,g t.2.1,h t.2.2))) = condMutualInfo P := by
  let P' := P.map (fun t => (f t.1,t.2.1,h t.2.2))
  calc
    _ = condMutualInfo (P'.map (fun t => (t.1,g t.2.1,t.2.2))) := by
      dsimp [P']; rw [map_comp_eq]; rfl
    _ = condMutualInfo P' := condMutualInfo_map_mid_injective P' hg
    _ = _ := condMutualInfo_map_injective P f h hf hh

/-- The physical two-use BSC law has the stated closed-form rate and cost. -/
theorem twoRepetitionBlock_information {p : ℝ} (hp : 0 < p) (hp' : p < 1/2) :
    let W := primitiveBlockChannel (bscRelayBroadcast p p hp.le (by linarith) hp.le (by linarith)) 2
    let w₃ := p^3+(1-p)^3
    let w₂ := p^2+(1-p)^2
    primitiveTestRate W twoRepetitionBlockPrior twoRepetitionBlockTest / 2 =
      (1-w₃*binaryEntropy (p^3/w₃)-3*p*(1-p)*binaryEntropy p)/2 ∧
    primitiveTestCost W twoRepetitionBlockPrior twoRepetitionBlockTest / 2 =
      w₂*binaryEntropy (p*(1-p)/w₂)/2 := by
  dsimp only
  let J := twoRepetitionJoint hp.le (show p ≤ 1 by linarith)
  let e := (finTwoArrowEquiv Bool).symm
  let j := finTwoEquiv.symm
  have hinj : Function.Injective (Prod.map e j) := by
    intro a b h
    exact Prod.ext (e.injective (congrArg Prod.fst h)) (j.injective (congrArg Prod.snd h))
  have hrate := threeObs_rate hp hp'
  rw [← twoRepetition_map] at hrate
  constructor
  · unfold primitiveTestRate
    rw [← twoRepetitionBlock_joint hp hp', map_comp_eq]
    rw [← show (J.map (fun t => (t.1.1,t.1.2.1,t.2))).map
        (Prod.map repetitionInput (Prod.map e j)) =
          J.map ((fun t : BlockJoint => (t.1.1,t.1.2.1,t.2)) ∘ repetitionJointEncode) by
      rw [map_comp_eq]; rfl]
    rw [repetition_mutualInfo_recode _ _ _ repetitionInput_injective hinj,hrate]
  · unfold primitiveTestCost
    rw [← twoRepetitionBlock_joint hp hp', map_comp_eq]
    rw [← show (J.map (fun t => (t.1.2.2,t.2,t.1.2.1))).map
        (fun t => (e t.1,j t.2.1,e t.2.2)) =
          J.map ((fun t : BlockJoint => (t.1.2.2,t.2,t.1.2.1)) ∘ repetitionJointEncode) by
      rw [map_comp_eq]; rfl]
    rw [repetition_condInfo_recode _ _ _ _ e.injective j.injective e.injective]
    exact (twoRepetition_cost_identity hp hp').1

/-- The two-use test yields its exact printed rate at its exact printed pipe
budget in the operational BSC relay. The coding input is Kim, Allerton
2007, Proposition 3, Eq. (6), with the code model on p. 130. -/
theorem twoRepetition_operational_rate {p : ℝ} (hp : 0 < p) (hp' : p < 1/2)
    (kim : KimPrimitiveCfBound
      (primitiveBlockChannel (bscRelayBroadcast p p hp.le (by linarith) hp.le (by linarith)) 2)) :
    let w₃ := p^3+(1-p)^3
    let w₂ := p^2+(1-p)^2
    let r := (1-w₃*binaryEntropy (p^3/w₃)-3*p*(1-p)*binaryEntropy p)/2
    let budget := w₂*binaryEntropy (p*(1-p)/w₂)/2
    r ≤ primitiveBscRelayCapacity p p hp.le (by linarith) hp.le (by linarith) budget := by
  dsimp only
  let W := primitiveBlockChannel (bscRelayBroadcast p p hp.le (by linarith) hp.le (by linarith)) 2
  let R₀ := primitiveTestCost W twoRepetitionBlockPrior twoRepetitionBlockTest / 2
  have hR₀ : 0 ≤ R₀ := div_nonneg (condMutualInfo_nonneg _) (by norm_num)
  have hcard : 2 ≤ Fintype.card (Fin 2 → Bool)+1 := by simp
  have h := primitiveBscRelayCapacity_ge_superLetterCf hp.le (by linarith) hp.le (by linarith) hR₀
    (by decide : 0 < (2:ℕ)) kim twoRepetitionBlockPrior twoRepetitionBlockTest hcard
    (show primitiveTestCost W twoRepetitionBlockPrior twoRepetitionBlockTest ≤ R₀*(2:ℕ) by
      dsimp only [R₀]; push_cast; linarith)
  change primitiveTestRate W twoRepetitionBlockPrior twoRepetitionBlockTest / 2 ≤ _ at h
  rw [(twoRepetitionBlock_information hp hp').1] at h
  change _ ≤ primitiveBscRelayCapacity p p hp.le (by linarith) hp.le (by linarith) R₀ at h
  dsimp only [R₀] at h
  rw [(twoRepetitionBlock_information hp hp').2] at h
  exact h

/-- The exact lower-bound entropy expression in Eq. `rep2-gap`, before its
certified numerical comparison. -/
theorem twoRepetition_operational_gap_at_two_fifths
    (kim : KimPrimitiveCfBound (primitiveBlockChannel
      (bscRelayBroadcast (2/5) (2/5) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)) 2)) :
    let p : ℝ := 2/5
    let R₀ := (13/50)*binaryEntropy (6/13)
    primitiveBscRelayCapacity p p (by norm_num [p]) (by norm_num [p])
       (by norm_num [p]) (by norm_num [p]) R₀ -
      primitiveBscCFRateConcave p p (by norm_num [p]) (by norm_num [p])
       (by norm_num [p]) (by norm_num [p]) R₀ ≥
    (16/25)*binaryEntropy (2/5)-(7/50)*binaryEntropy (8/35)-
      (1/100)*binaryEntropy (6/13)-1/2 := by
  dsimp only
  have hp₀ : 0 < (2/5:ℝ) := by norm_num
  have hp₁ : (2/5:ℝ) < 1/2 := by norm_num
  have hR₀ : 0 ≤ (13/50)*binaryEntropy (6/13) :=
    mul_nonneg (by norm_num) (binaryEntropy_nonneg (by norm_num) (by norm_num))
  have hrate := twoRepetition_operational_rate hp₀ hp₁ kim
  have hcf := (cf_rates_universal_ceiling hp₀ hp₁ hR₀).2
  norm_num [cfSlope] at hrate hcf
  have hbudget : (13/25)*binaryEntropy (6/13)/2 = (13/50)*binaryEntropy (6/13) := by ring
  rw [hbudget] at hrate
  linarith only [hrate,hcf]

end InfoTheory.PaperProofs.PrimitiveBscRelay
