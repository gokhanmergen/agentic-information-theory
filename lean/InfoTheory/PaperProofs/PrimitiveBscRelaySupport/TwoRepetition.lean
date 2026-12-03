import InfoTheory.PaperProofs.PrimitiveBscRelaySupport.TestEntropy
import InfoTheory.Known.Certificates.BroadcastChannelThreeReceivers

/-! Exact information quantities of the two-repetition tie-breaking relay. -/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Known InfoTheory.Known.Operational
open InfoTheory.Known.Certificates.PrimitiveRelayChannelBsc (log2_card_bool)
open InfoTheory.Known.Certificates.BroadcastChannelThreeReceivers (condMutualInfo_swap)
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

end InfoTheory.PaperProofs.PrimitiveBscRelay
