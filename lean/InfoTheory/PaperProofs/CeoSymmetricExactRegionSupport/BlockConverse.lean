import InfoTheory.PaperProofs.CeoSymmetricExactRegionSupport.BlockLaws
import InfoTheory.PaperProofs.CeoSymmetricExactRegionSupport.Distortion

namespace InfoTheory.PaperProofs.CeoSymmetricExactRegion

open Finset Bridge Known.Operational
open InfoTheory.Problems.CeoProblemGeneral

noncomputable section

variable {M N : Type*} [Fintype M] [Fintype N]

private def sourceBlock (n : ℕ) : ProbDist (Fin n → Bool) := iidDist ProbDist.uniform n

private theorem sourceBlock_entropy (n : ℕ) : shannonEntropy (sourceBlock n) = n := by
  change shannonEntropy (piProdDist (fun _ : Fin n => (ProbDist.uniform : ProbDist Bool))) = _
  rw [shannonEntropy_piProdDist, Known.shannonEntropy_uniform]
  simp [log2, Real.log_pos one_lt_two |>.ne']

private theorem mutualInfo_joinLaw (P : ProbDist Bool) (K : Bool → ProbDist M) :
    mutualInfo (joinLaw P K) =
      shannonEntropy (mixtureDist P K) - ∑ x, P.pmf x * shannonEntropy (K x) := by
  unfold mutualInfo
  rw [joinLaw_fst, joinLaw_snd, shannonEntropy_joinLaw]
  ring

private theorem sensor_descriptionCost_sum_le {n : ℕ} (p : ℝ) (h₀ : 0 ≤ p) (h₁ : p ≤ 1)
    (enc : (Fin (n + 1) → Bool) → M) :
    (∑ i : Fin (n + 1), ∑ z, (sourceBlock n).pmf z *
      descriptionCost p h₀ h₁ (localEncoderLaw p h₀ h₁ enc i z)) ≤
      ∑ x, (sourceBlock (n + 1)).pmf x * shannonEntropy ((sensorLaw p h₀ h₁ x).map enc) := by
  let I (i : Fin (n + 1)) (x : Fin (n + 1) → Bool) :=
    mutualInfo ((sensorLaw p h₀ h₁ x).map (fun y => (y i, enc y)))
  have hpoint (x : Fin (n + 1) → Bool) :
      (∑ i, I i x) ≤ shannonEntropy ((sensorLaw p h₀ h₁ x).map enc) := by
    apply coordinate_mutualInfo_le_description
    intro i
    have h := congrArg ProbDist.fst (coordinate_description_joint p h₀ h₁ enc i x)
    rw [fst_map_eq, joinLaw_fst] at h
    exact h
  have hsum : (∑ x, (sourceBlock (n + 1)).pmf x * (∑ i, I i x)) ≤ _ :=
    sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpoint x) ((sourceBlock _).nonneg x)
  refine le_trans ?_ hsum
  apply le_of_eq
  simp_rw [mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [show sourceBlock (n + 1) = iidDist ProbDist.uniform (n + 1) from rfl, iid_uniform_split_sum i]
  apply sum_congr rfl
  intro z _
  congr 1
  unfold I
  rw [coordinate_description_joint, coordinate_description_joint]
  simp only [Fin.insertNth_apply_same, Fin.removeNth_insertNth, mutualInfo_joinLaw]
  simp only [← descriptionLaw_eq_mixture]
  simp only [descriptionCost, bscRow, bsc, Fintype.sum_bool,
    Bool.true_eq_false, Bool.false_eq_true, ite_false, ite_true]
  ring

private def hiddenMessages {n : ℕ} (p q : ℝ) (hp : 0 ≤ p) (hp₁ : p ≤ 1)
    (hq : 0 ≤ q) (hq₁ : q ≤ 1) (e₁ : (Fin n → Bool) → M) (e₂ : (Fin n → Bool) → N) :
    ProbDist ((Fin n → Bool) × (M × N)) :=
  joinLaw (sourceBlock n) (fun x => ((sensorLaw p hp hp₁ x).map e₁).prod ((sensorLaw q hq hq₁ x).map e₂))

private theorem estErrorProb_map_eq {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] [DecidableEq C]
    (J : ProbDist (A × B)) (f : A → C) (dec : B → C) :
    estErrorProb (J.map (fun z => (f z.1, z.2))) dec =
      ∑ z, J.pmf z * (if dec z.2 = f z.1 then 0 else 1) := by
  classical
  have h (P : ProbDist (C × B)) :
      estErrorProb P dec = ∑ z, P.pmf z * (if dec z.2 = z.1 then 0 else 1) := by
    unfold estErrorProb
    apply sum_congr rfl
    intro z _
    by_cases he : dec z.2 = z.1 <;> simp [he]
  rw [h, sum_map_apply]

private theorem coordinate_error {n : ℕ} (p q : ℝ) (hp : 0 ≤ p) (hp₁ : p ≤ 1)
    (hq : 0 ≤ q) (hq₁ : q ≤ 1) (e₁ : (Fin (n + 1) → Bool) → M) (e₂ : (Fin (n + 1) → Bool) → N)
    (dec : M × N → Fin (n + 1) → Bool) (i : Fin (n + 1)) :
    estErrorProb ((hiddenMessages p q hp hp₁ hq hq₁ e₁ e₂).map (fun z => (z.1 i, z.2)))
        (fun m => dec m i) =
      ∑ z, (sourceBlock n).pmf z * descriptionError
        (descriptionLaw p hp hp₁ (localEncoderLaw p hp hp₁ e₁ i z))
        (descriptionLaw q hq hq₁ (localEncoderLaw q hq hq₁ e₂ i z)) (fun m => dec m i) := by
  classical
  rw [estErrorProb_map_eq (hiddenMessages p q hp hp₁ hq hq₁ e₁ e₂) (fun x => x i) (fun m => dec m i),
    Fintype.sum_prod_type]
  simp only [hiddenMessages, joinLaw_pmf, ProbDist.prod]
  simp_rw [mul_assoc, ← mul_sum]
  rw [show sourceBlock (n + 1) = iidDist ProbDist.uniform (n + 1) from rfl, iid_uniform_split_sum i]
  apply sum_congr rfl
  intro z _
  congr 1
  have hm₁ (b : Bool) : (sensorLaw p hp hp₁ (i.insertNth b z)).map e₁ =
      descriptionLaw p hp hp₁ (localEncoderLaw p hp hp₁ e₁ i z) b := by
    rw [coordinate_description_marginal p hp hp₁ e₁ i, Fin.removeNth_insertNth, Fin.insertNth_apply_same]
  have hm₂ (b : Bool) : (sensorLaw q hq hq₁ (i.insertNth b z)).map e₂ =
      descriptionLaw q hq hq₁ (localEncoderLaw q hq hq₁ e₂ i z) b := by
    rw [coordinate_description_marginal q hq hq₁ e₂ i, Fin.removeNth_insertNth, Fin.insertNth_apply_same]
  simp only [Fin.insertNth_apply_same, hm₁, hm₂, Fintype.sum_prod_type, descriptionError]
  rw [← sum_add_distrib, sum_div]
  apply sum_congr rfl
  intro u _
  rw [← sum_add_distrib, sum_div]
  apply sum_congr rfl
  intro v _
  rcases Bool.eq_false_or_eq_true (dec (u, v) i) with he | he <;> simp [he]

private theorem descriptionError_le_one (L : Bool → ProbDist M) (R : Bool → ProbDist N)
    (dec : M × N → Bool) : descriptionError L R dec ≤ 1 := by
  unfold descriptionError
  have hs (b : Bool) : ∑ u, ∑ v, (L b).pmf u * (R b).pmf v = 1 := by
    simp_rw [← mul_sum, (R b).sum_one, mul_one]
    exact (L b).sum_one
  calc
    _ ≤ ∑ u, ∑ v, (((L false).pmf u * (R false).pmf v) +
        ((L true).pmf u * (R true).pmf v)) / 2 := by
      apply sum_le_sum
      intro u _
      apply sum_le_sum
      intro v _
      apply div_le_div_of_nonneg_right _ (by norm_num)
      cases dec (u, v)
      · exact le_add_of_nonneg_left (mul_nonneg ((L false).nonneg _) ((R false).nonneg _))
      · exact le_add_of_nonneg_right (mul_nonneg ((L true).nonneg _) ((R true).nonneg _))
    _ = 1 := by
      simp only [← sum_div, sum_add_distrib, hs]
      norm_num

/-- Distortion of the finite binary CEO code, computed from the source and the two messages. -/
def codeError {n : ℕ} (p q : ℝ) (hp : 0 ≤ p) (hp₁ : p ≤ 1)
    (hq : 0 ≤ q) (hq₁ : q ≤ 1) (e₁ : (Fin n → Bool) → M) (e₂ : (Fin n → Bool) → N)
    (dec : M × N → Fin n → Bool) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n,
    estErrorProb ((hiddenMessages p q hp hp₁ hq hq₁ e₁ e₂).map (fun z => (z.1 i, z.2)))
      (fun m => dec m i)

set_option maxHeartbeats 2000000 in
/-- The finite-block Hamming floor and sum-rate inequality before taking the rate limit. -/
theorem block_converse {n : ℕ} (p q : ℝ) (hp : 0 < p) (hpq : p ≤ q) (hq : q < 1 / 2)
    (e₁ : (Fin (n + 1) → Bool) → M) (e₂ : (Fin (n + 1) → Bool) → N)
    (dec : M × N → Fin (n + 1) → Bool) :
    let hp₁ : p ≤ 1 := by linarith
    let hq₁ : q ≤ 1 := by linarith
    let hq₀ : 0 ≤ q := hp.le.trans hpq
    let D := codeError p q hp.le hp₁ hq₀ hq₁ e₁ e₂ dec
    p ≤ D ∧ (D ≤ 1 / 2 → (n + 1 : ℕ) * singleAgentRate p D ≤
      shannonEntropy ((hiddenMessages p q hp.le hp₁ hq₀ hq₁ e₁ e₂).snd)) := by
  dsimp only
  have hp₁ : p ≤ 1 := by linarith
  have hq₁ : q ≤ 1 := by linarith
  have hq₀ : 0 ≤ q := hp.le.trans hpq
  let J := hiddenMessages p q hp.le hp₁ hq₀ hq₁ e₁ e₂
  let d (i : Fin (n + 1)) := estErrorProb (J.map (fun z => (z.1 i, z.2))) (fun m => dec m i)
  let D := codeError p q hp.le hp₁ hq₀ hq₁ e₁ e₂ dec
  let w : ℝ := 1 / ((n + 1 : ℕ) : ℝ)
  let δ (i : Fin (n + 1)) (z : Fin n → Bool) := descriptionError
    (descriptionLaw p hp.le hp₁ (localEncoderLaw p hp.le hp₁ e₁ i z))
    (descriptionLaw q hq₀ hq₁ (localEncoderLaw q hq₀ hq₁ e₂ i z)) (fun m => dec m i)
  have hp' : p < 1 / 2 := hpq.trans_lt hq
  have hj (i) : d i = ∑ z, (sourceBlock n).pmf z * δ i z :=
    coordinate_error p q hp.le hp₁ hq₀ hq₁ e₁ e₂ dec i
  have hlocal (i) (z) : p ≤ δ i z ∧ distortionCost p (δ i z) ≤
      descriptionCost p hp.le hp₁ (localEncoderLaw p hp.le hp₁ e₁ i z) +
        descriptionCost q hq₀ hq₁ (localEncoderLaw q hq₀ hq₁ e₂ i z) :=
    single_letter_converse hp hpq hq _ _ _
  have hd (i) : d i ∈ Set.Icc p 1 := by
    refine ⟨?_, estErrorProb_le_one _ _⟩
    rw [hj, ← one_mul p, ← (sourceBlock n).sum_one, sum_mul]
    exact sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hlocal i z).1 ((sourceBlock n).nonneg z)
  have hd₀ (i) : d i ∈ Set.Icc (0 : ℝ) 1 := ⟨hp.le.trans (hd i).1, (hd i).2⟩
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hw₁ : ∑ _i : Fin (n + 1), w = 1 := by
    simp [w, Nat.cast_add, div_eq_inv_mul, show (n : ℝ) + 1 ≠ 0 by positivity]
  have hDform : D = ∑ i : Fin (n + 1), w * d i := by unfold D codeError; rw [mul_sum]
  have hfloor : p ≤ D := by
    rw [hDform, ← one_mul p, ← hw₁, sum_mul]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hd i).1 hw
  refine ⟨hfloor, fun hD => ?_⟩
  change ((n + 1 : ℕ) : ℝ) * singleAgentRate p D ≤ shannonEntropy J.snd
  have hN : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
  have hFano : condEntropy J ≤ ((n + 1 : ℕ) : ℝ) * binaryEntropy D := by
    have hcoord := condEntropy_pi_le_sum (n + 1) J
    have hsum : condEntropy J ≤ ∑ i : Fin (n + 1), binaryEntropy (d i) :=
      hcoord.trans (sum_le_sum fun i _ => by
        have h := fano_inequality (J.map (fun z => (z.1 i, z.2))) (fun m => dec m i) (by decide)
        norm_num [Fintype.card_bool, log2] at h
        exact h)
    have hJ := binaryEntropy_concave.le_map_sum (w := fun _ : Fin (n + 1) => w) (p := d)
      (fun _ _ => hw) hw₁ (fun i _ => hd₀ i)
    simp only [smul_eq_mul, ← hDform, ← mul_sum] at hJ
    exact hsum.trans (by simpa [w, div_eq_mul_inv, mul_comm] using
      (div_le_iff₀ hN).mp (show (∑ i : Fin (n + 1), binaryEntropy (d i)) / ((n + 1 : ℕ) : ℝ) ≤
        binaryEntropy D by simpa [w, div_eq_mul_inv, mul_comm] using hJ))
  let E₁ := ∑ x, (sourceBlock (n + 1)).pmf x * shannonEntropy ((sensorLaw p hp.le hp₁ x).map e₁)
  let E₂ := ∑ x, (sourceBlock (n + 1)).pmf x * shannonEntropy ((sensorLaw q hq₀ hq₁ x).map e₂)
  have hCost : ((n + 1 : ℕ) : ℝ) * distortionCost p D ≤ E₁ + E₂ := by
    have hC := distortionCost_convexOn hp.le hp'
    have hJ := hC.map_sum_le (w := fun _ : Fin (n + 1) => w) (p := d)
      (fun _ _ => hw) hw₁ (fun i _ => hd i)
    simp only [smul_eq_mul, ← hDform, ← mul_sum] at hJ
    have hJ' : ((n + 1 : ℕ) : ℝ) * distortionCost p D ≤
        ∑ i : Fin (n + 1), distortionCost p (d i) := by
      rw [mul_comm]
      exact (le_div_iff₀ hN).mp (by simpa [w, div_eq_mul_inv, mul_comm] using hJ)
    have hstep (i : Fin (n + 1)) :
        distortionCost p (d i) ≤ ∑ z, (sourceBlock n).pmf z *
          (descriptionCost p hp.le hp₁ (localEncoderLaw p hp.le hp₁ e₁ i z) +
          descriptionCost q hq₀ hq₁ (localEncoderLaw q hq₀ hq₁ e₂ i z)) := by
      rw [hj]
      exact (hC.map_sum_le (fun z _ => (sourceBlock n).nonneg z) (sourceBlock n).sum_one
        (fun z _ => ⟨(hlocal i z).1, descriptionError_le_one _ _ _⟩)).trans
        (sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hlocal i z).2 ((sourceBlock n).nonneg z))
    refine hJ'.trans ((sum_le_sum fun i _ => hstep i).trans ?_)
    simp only [mul_add, sum_add_distrib]
    exact add_le_add (sensor_descriptionCost_sum_le p hp.le hp₁ e₁)
      (sensor_descriptionCost_sum_le q hq₀ hq₁ e₂)
  have hEnt : shannonEntropy J = ((n + 1 : ℕ) : ℝ) + E₁ + E₂ := by
    unfold J hiddenMessages
    rw [shannonEntropy_joinLaw, sourceBlock_entropy]
    simp_rw [shannonEntropy_prod, mul_add, sum_add_distrib]
    ring
  unfold condEntropy at hFano
  rw [hEnt] at hFano
  rw [← distortionCost_cancel hp' hD, mul_add, mul_sub, mul_one]
  linarith only [hFano, hCost]

private def tripleBlocks (n : ℕ) :
    ((Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool)) ≃ (Fin n → Bool × Bool × Bool) where
  toFun z i := (z.1 i, z.2.1 i, z.2.2 i)
  invFun z := (fun i => (z i).1, fun i => (z i).2.1, fun i => (z i).2.2)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem codeError_eq_operational {n : ℕ} (p q : ℝ) (hp : 0 ≤ p) (hp₁ : p ≤ 1)
    (hq : 0 ≤ q) (hq₁ : q ≤ 1) (e₁ : (Fin n → Bool) → M) (e₂ : (Fin n → Bool) → N)
    (dec : M × N → Fin n → Bool) :
    codeError p q hp hp₁ hq hq₁ e₁ e₂ dec =
      ∑ z : Fin n → Bool × Bool × Bool,
        (∏ i, (ProbDist.uniform : ProbDist Bool).pmf (z i).1 *
          (bsc p hp hp₁).trans (z i).1 (z i).2.1 * (bsc q hq hq₁).trans (z i).1 (z i).2.2) *
        ((1 / (n : ℝ)) * ∑ i, ceoBinHamming.dist (z i).1
          (dec (e₁ (fun j => (z j).2.1), e₂ (fun j => (z j).2.2)) i)) := by
  classical
  let J := hiddenMessages p q hp hp₁ hq hq₁ e₁ e₂
  have hpoint (i : Fin n) :
      estErrorProb (J.map (fun z => (z.1 i, z.2))) (fun m => dec m i) =
      ∑ x, ∑ y₁, ∑ y₂, (sourceBlock n).pmf x * (sensorLaw p hp hp₁ x).pmf y₁ *
        (sensorLaw q hq hq₁ x).pmf y₂ * ceoBinHamming.dist (x i) (dec (e₁ y₁, e₂ y₂) i) := by
    rw [estErrorProb_map_eq J (fun x => x i) (fun m => dec m i), Fintype.sum_prod_type]
    simp only [J, hiddenMessages, joinLaw_pmf, ProbDist.prod, Fintype.sum_prod_type]
    apply sum_congr rfl
    intro x _
    let c (u : M) (v : N) : ℝ := ceoBinHamming.dist (x i) (dec (u, v) i)
    have hc (u : M) (v : N) :
        (if dec (u, v) i = x i then 0 else 1 : ℝ) = c u v := by
      unfold c ceoBinHamming
      by_cases he : dec (u, v) i = x i <;> simp [eq_comm, he]
    simp only [hc]
    let P := sensorLaw p hp hp₁ x
    let Q := sensorLaw q hq hq₁ x
    change (∑ u, ∑ v, (sourceBlock n).pmf x * ((P.map e₁).pmf u * (Q.map e₂).pmf v) *
      c u v) = ∑ y₁, ∑ y₂, (sourceBlock n).pmf x * P.pmf y₁ * Q.pmf y₂ * c (e₁ y₁) (e₂ y₂)
    calc
      _ = (sourceBlock n).pmf x * ∑ u, (P.map e₁).pmf u * (∑ v, (Q.map e₂).pmf v * c u v) := by
        simp_rw [mul_sum]
        exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
      _ = (sourceBlock n).pmf x * ∑ y₁, P.pmf y₁ *
          (∑ y₂, Q.pmf y₂ * c (e₁ y₁) (e₂ y₂)) := by
        simp_rw [sum_map_apply]
      _ = _ := by
        simp_rw [mul_sum]
        exact sum_congr rfl fun y₁ _ => sum_congr rfl fun y₂ _ => by ring
  unfold codeError
  change (1 / (n : ℝ)) * (∑ i, estErrorProb (J.map _) _) = _
  simp only [hpoint]
  rw [← Fintype.sum_equiv (tripleBlocks n) _ _ (fun _ => rfl)]
  simp only [Fintype.sum_prod_type, tripleBlocks, Equiv.coe_fn_mk, sourceBlock, iidDist,
    sensorLaw, piProdDist, bscRow, Finset.prod_mul_distrib]
  simp_rw [mul_left_comm _ (1 / (n : ℝ)), ← mul_sum]
  congr 1
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  apply sum_congr rfl
  intro y₁ _
  rw [sum_comm]

private theorem log2_le_rate_floor {n : ℕ} {r : ℝ} (hr : 0 ≤ r) :
    log2 ((Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * r))) : ℕ) : ℝ) ≤ (n : ℝ) * r := by
  have hm : (0 : ℝ) < ((Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * r))) : ℕ) : ℝ) := by
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hl := Real.log_le_log hm (Known.Certificates.CeoProblemGeneral.natMaxFloor_rpow_le (n := n) hr)
  rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hl
  unfold log2
  exact (div_le_iff₀ (Real.log_pos one_lt_two)).mpr hl

private theorem positive_block_witness {p q R₁ R₂ D : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (hq : q < 1 / 2)
    (h : IsCEOAchievable ProbDist.uniform (bsc p hp.le (by linarith))
      (bsc q (hp.le.trans hpq) (by linarith)) ceoBinHamming R₁ R₂ D)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ d, p ≤ d ∧ d ≤ D + ε ∧ (d ≤ 1 / 2 → singleAgentRate p d ≤ R₁ + R₂ + 2 * ε) := by
  obtain ⟨n, hn⟩ := h.2.2 ε hε
  obtain ⟨e₁, e₂, dec, hdec⟩ := hn (n + 1) (Nat.le_succ n)
  let d := codeError p q hp.le (by linarith) (hp.le.trans hpq) (by linarith) e₁ e₂ dec
  have hD : d ≤ D + ε := by
    unfold d
    rw [codeError_eq_operational]
    exact hdec
  have hb := block_converse p q hp hpq hq e₁ e₂ dec
  refine ⟨d, hb.1, hD, fun hd => ?_⟩
  let m₁ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) * (R₁ + ε))))
  let m₂ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) * (R₂ + ε))))
  let J := hiddenMessages p q hp.le (by linarith) (hp.le.trans hpq) (by linarith) e₁ e₂
  have : Nonempty (Fin m₁) := ⟨⟨0, lt_of_lt_of_le (by decide) (le_max_left _ _)⟩⟩
  have : Nonempty (Fin m₂) := ⟨⟨0, lt_of_lt_of_le (by decide) (le_max_left _ _)⟩⟩
  have hlog := shannonEntropy_le_log2_card J.snd
  change shannonEntropy J.snd ≤ log2 (Fintype.card (Fin m₁ × Fin m₂) : ℝ) at hlog
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul,
    log2_mul_pos (by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _))
      (by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _))] at hlog
  have hr₁ := log2_le_rate_floor (n := n + 1) (r := R₁ + ε) (by linarith only [h.1, hε])
  have hr₂ := log2_le_rate_floor (n := n + 1) (r := R₂ + ε) (by linarith only [h.2.1, hε])
  change log2 (m₁ : ℝ) ≤ _ at hr₁
  change log2 (m₂ : ℝ) ≤ _ at hr₂
  have hbound := (hb.2 hd).trans hlog
  apply le_of_mul_le_mul_left _ (show 0 < ((n + 1 : ℕ) : ℝ) by positivity)
  nlinarith only [hbound, hr₁, hr₂]

/-- The best sensor crossover is a lower bound on operational Hamming distortion. -/
theorem operational_distortion_floor {p q R₁ R₂ D : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hq : q < 1 / 2)
    (h : IsCEOAchievable ProbDist.uniform (bsc p hp.le (by linarith))
      (bsc q (hp.le.trans hpq) (by linarith)) ceoBinHamming R₁ R₂ D) :
    p ≤ D := by
  by_contra! hlt
  obtain ⟨d, hpd, hd, _⟩ := positive_block_witness hp hpq hq h (ε := (p - D) / 2) (by linarith)
  linarith only [hlt, hpd, hd]

open Filter Set
open scoped Topology

/-- Sharp operational sum-rate converse for the ordered pair of crossover probabilities. -/
theorem operational_sum_rate_converse {p q R₁ R₂ D : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (hq : q < 1 / 2) (hD : D ≤ 1 / 2)
    (h : IsCEOAchievable ProbDist.uniform (bsc p hp.le (by linarith))
      (bsc q (hp.le.trans hpq) (by linarith)) ceoBinHamming R₁ R₂ D) :
    singleAgentRate p D ≤ R₁ + R₂ := by
  have hp' : p < 1 / 2 := hpq.trans_lt hq
  have hD₀ := operational_distortion_floor hp hpq hq h
  rcases hD.eq_or_lt with he | he
  · subst D
    unfold singleAgentRate
    rw [show (1 / 2 - p) / (1 - 2 * p) = 1 / 2 by
      apply (div_eq_iff (show 1 - 2 * p ≠ 0 by linarith)).mpr; ring, Known.binaryEntropy_half]
    linarith only [h.1, h.2.1]
  have hsmall : Ioo (0 : ℝ) (1 / 2 - D) ∈ 𝓝[>] 0 := Ioo_mem_nhdsGT (by linarith)
  have hmem : ∀ᶠ ε in 𝓝[>] (0 : ℝ), D + ε ∈ Icc p (1 / 2) :=
    mem_of_superset hsmall fun ε hε => ⟨by linarith only [hD₀, hε.1], by linarith only [hε.2]⟩
  have hlim : Tendsto (fun ε : ℝ => singleAgentRate p (D + ε)) (𝓝[>] 0) (𝓝 (singleAgentRate p D)) := by
    have ha : ContinuousAt (fun ε : ℝ => D + ε) 0 := by fun_prop
    have hb : Tendsto (fun ε : ℝ => D + ε) (𝓝[>] 0) (𝓝 D) := by
      simpa using ha.tendsto.mono_left nhdsWithin_le_nhds
    exact (singleAgentRate_continuousOn hp' D ⟨hD₀, he.le⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hb hmem)
  have hr : Tendsto (fun ε : ℝ => R₁ + R₂ + 2 * ε) (𝓝[>] 0) (𝓝 (R₁ + R₂)) := by
    have ha : ContinuousAt (fun ε : ℝ => R₁ + R₂ + 2 * ε) 0 := by fun_prop
    simpa using ha.tendsto.mono_left nhdsWithin_le_nhds
  apply le_of_tendsto_of_tendsto hlim hr
  filter_upwards [hsmall] with ε hε
  obtain ⟨d, hpd, hd, hrate⟩ := positive_block_witness hp hpq hq h hε.1
  have hDe : D + ε ≤ 1 / 2 := by linarith only [hε.2]
  exact ((singleAgentRate_antitoneOn hp') (show d ∈ Icc p (1 / 2) from ⟨hpd, hd.trans hDe⟩)
    (show D + ε ∈ Icc p (1 / 2) from ⟨hpd.trans hd, hDe⟩) hd).trans (hrate (hd.trans hDe))

end

end InfoTheory.PaperProofs.CeoSymmetricExactRegion
