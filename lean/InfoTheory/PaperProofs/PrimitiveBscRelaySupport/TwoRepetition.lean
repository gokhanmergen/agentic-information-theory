import InfoTheory.PaperProofs.PrimitiveBscRelaySupport.TestEntropy

/-! Exact information quantities of the two-repetition tie-breaking relay. -/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Known InfoTheory.Known.Operational
open InfoTheory.Known.Certificates.PrimitiveRelayChannelBsc (log2_card_bool)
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

end InfoTheory.PaperProofs.PrimitiveBscRelay
