import InfoTheory.Bridge.RateDistortion
import InfoTheory.PaperProofs.CeoSymmetricExactRegionSupport.EntropySeries
import InfoTheory.Problems.CeoProblemGeneral

namespace InfoTheory.PaperProofs.CeoSymmetricExactRegion

open Finset Bridge Real
open InfoTheory.Problems.CeoProblemGeneral

noncomputable section

variable {M N : Type*} [Fintype M] [Fintype N]

/-- Description law after a BSC observation of the given source bit. -/
def descriptionLaw (p : ℝ) (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (K : Bool → ProbDist M) (x : Bool) :
    ProbDist M :=
  mixtureDist
    (ProbDist.bernoulli (if x then 1 - p else p)
      (by cases x <;> simp <;> linarith)
      (by cases x <;> simp <;> linarith))
    K

private theorem descriptionLaw_pmf (p : ℝ) (h₀ : 0 ≤ p) (h₁ : p ≤ 1)
    (K : Bool → ProbDist M) (x : Bool) (m : M) :
    (descriptionLaw p h₀ h₁ K x).pmf m = ∑ y : Bool, (bsc p h₀ h₁).trans x y * (K y).pmf m := by
  simp only [descriptionLaw, mixtureDist, ProbDist.bernoulli]
  cases x <;> simp [bsc, Fintype.sum_bool]

private def messageWeight (K : Bool → ProbDist M) (m : M) : ℝ :=
  ((K true).pmf m + (K false).pmf m) / 2

private def messageBias (K : Bool → ProbDist M) (m : M) : ℝ :=
  ((K true).pmf m - (K false).pmf m) / ((K true).pmf m + (K false).pmf m)

private theorem messageWeight_nonneg (K : Bool → ProbDist M) (m : M) :
    0 ≤ messageWeight K m := by
  unfold messageWeight
  exact div_nonneg (add_nonneg ((K true).nonneg m) ((K false).nonneg m)) (by norm_num)

private theorem messageWeight_sum (K : Bool → ProbDist M) :
    ∑ m, messageWeight K m = 1 := by
  simp only [messageWeight]
  rw [← sum_div, sum_add_distrib, (K true).sum_one, (K false).sum_one]
  norm_num

private theorem messageBias_abs_le_one (K : Bool → ProbDist M) (m : M) :
    |messageBias K m| ≤ 1 := by
  let a := (K true).pmf m
  let b := (K false).pmf m
  have ha : 0 ≤ a := (K true).nonneg _
  have hb : 0 ≤ b := (K false).nonneg _
  change |(a - b) / (a + b)| ≤ 1
  rcases (add_nonneg ha hb).eq_or_lt with h | h
  · simp [← h]
  rw [abs_div, abs_of_pos h, div_le_one h]
  exact abs_le.mpr ⟨by linarith only [ha], by linarith only [hb]⟩

private theorem weight_mul_bias (K : Bool → ProbDist M) (m : M) :
    messageWeight K m * messageBias K m = ((K true).pmf m - (K false).pmf m) / 2 := by
  have ha := (K true).nonneg m
  have hb := (K false).nonneg m
  unfold messageWeight messageBias
  rcases (add_nonneg ha hb).eq_or_lt with h | h
  · have ha' : (K true).pmf m = 0 := by linarith
    have hb' : (K false).pmf m = 0 := by linarith
    simp [ha', hb']
  · field_simp

private theorem messageBias_centered (K : Bool → ProbDist M) :
    ∑ m, messageWeight K m * messageBias K m = 0 := by
  simp only [weight_mul_bias]
  rw [← sum_div, sum_sub_distrib, (K true).sum_one, (K false).sum_one, sub_self, zero_div]

private theorem message_pmf_bias (K : Bool → ProbDist M) (m : M) :
    (K true).pmf m = messageWeight K m * (1 + messageBias K m) ∧
    (K false).pmf m = messageWeight K m * (1 - messageBias K m) := by
  simp only [mul_add, mul_sub, mul_one, weight_mul_bias]
  dsimp [messageWeight]
  constructor <;> ring

private theorem descriptionLaw_weight {p : ℝ} (h₀ : 0 ≤ p) (h₁ : p ≤ 1)
    (K : Bool → ProbDist M) (m : M) :
    messageWeight (descriptionLaw p h₀ h₁ K) m = messageWeight K m := by
  simp only [messageWeight, descriptionLaw_pmf, bsc, Fintype.sum_bool,
    Bool.false_eq_true, Bool.true_eq_false, ite_false, ite_true]
  ring

private theorem descriptionLaw_bias {p : ℝ} (h₀ : 0 ≤ p) (h₁ : p ≤ 1)
    (K : Bool → ProbDist M) (m : M) :
    messageBias (descriptionLaw p h₀ h₁ K) m = (1 - 2 * p) * messageBias K m := by
  have hden := descriptionLaw_weight h₀ h₁ K m
  unfold messageWeight at hden
  have heq : (descriptionLaw p h₀ h₁ K true).pmf m + (descriptionLaw p h₀ h₁ K false).pmf m =
      (K true).pmf m + (K false).pmf m := by linarith only [hden]
  unfold messageBias
  rw [heq, ← mul_div_assoc]
  congr 1
  simp only [descriptionLaw_pmf, bsc, Fintype.sum_bool,
    Bool.false_eq_true, Bool.true_eq_false, ite_false, ite_true]
  ring

private theorem mean_description_entropy (K : Bool → ProbDist M) :
    (shannonEntropy (K true) + shannonEntropy (K false)) / 2 =
      (∑ m, negPLogP (messageWeight K m)) - ∑ m, messageWeight K m * psi (messageBias K m) := by
  unfold shannonEntropy
  rw [← sum_add_distrib, ← sum_sub_distrib]
  calc
    _ = ∑ m, (negPLogP ((K true).pmf m) + negPLogP ((K false).pmf m)) / 2 := sum_div ..
    _ = _ := ?_
  apply sum_congr rfl
  intro m _
  let w := messageWeight K m
  let s := messageBias K m
  have hw := messageWeight_nonneg K m
  have hs := abs_le.mp (messageBias_abs_le_one K m)
  have h₁ : 0 ≤ (1 + s) / 2 := by dsimp [s]; linarith only [hs.1]
  have h₂ : 0 ≤ 1 - (1 + s) / 2 := by dsimp [s]; linarith only [hs.2]
  have hwt : 0 ≤ 2 * w := by positivity
  have hm₁ : (K true).pmf m = (2 * w) * ((1 + s) / 2) :=
    (message_pmf_bias K m).1.trans (by ring)
  have hm₂ : (K false).pmf m = (2 * w) * (1 - (1 + s) / 2) :=
    (message_pmf_bias K m).2.trans (by ring)
  have htwo : negPLogP 2 = -2 := by
    have hlog : log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    simp [negPLogP, log2, div_self hlog]
  rw [hm₁, hm₂, negPLogP_mul hwt h₁, negPLogP_mul hwt h₂,
    negPLogP_mul (by norm_num : (0 : ℝ) ≤ 2) hw, htwo]
  change _ = negPLogP w - w * (1 - binaryEntropy ((1 + s) / 2))
  unfold binaryEntropy
  ring

/-- Conditional description information for a uniform binary source, in entropy form. -/
def descriptionCost (p : ℝ) (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (K : Bool → ProbDist M) : ℝ :=
    ((shannonEntropy (descriptionLaw p h₀ h₁ K true) +
      shannonEntropy (descriptionLaw p h₀ h₁ K false)) -
      (shannonEntropy (K true) + shannonEntropy (K false))) / 2

private theorem descriptionCost_eq_bias (p : ℝ) (h₀ : 0 ≤ p) (h₁ : p ≤ 1)
    (K : Bool → ProbDist M) :
    descriptionCost p h₀ h₁ K =
      ∑ m, messageWeight K m * biasCost (1 - 2 * p) (messageBias K m) := by
  unfold descriptionCost
  rw [sub_div, mean_description_entropy, mean_description_entropy]
  simp_rw [descriptionLaw_weight, descriptionLaw_bias, biasCost, mul_sub, sum_sub_distrib]
  ring

/-- Hamming error of two independent descriptions given the hidden source bit. -/
def descriptionError (L : Bool → ProbDist M) (R : Bool → ProbDist N) (dec : M × N → Bool) : ℝ :=
  ∑ u, ∑ v, (if dec (u, v) then (L false).pmf u * (R false).pmf v
    else (L true).pmf u * (R true).pmf v) / 2

private theorem description_advantage {p q : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1)
    (hq : 0 ≤ q) (hq₁ : q ≤ 1) (K : Bool → ProbDist M) (L : Bool → ProbDist N)
    (dec : M × N → Bool) (hr : 0 < 1 - 2 * p) :
    1 - 2 * descriptionError (descriptionLaw p hp hp₁ K) (descriptionLaw q hq hq₁ L) dec ≤
      (1 - 2 * p) * ∑ u, ∑ v, messageWeight K u * messageWeight L v *
        |messageBias K u + ((1 - 2 * q) / (1 - 2 * p)) * messageBias L v| := by
  let U := descriptionLaw p hp hp₁ K
  let V := descriptionLaw q hq hq₁ L
  let A (u : M) (v : N) := (U true).pmf u * (V true).pmf v
  let B (u : M) (v : N) := (U false).pmf u * (V false).pmf v
  have hsum (x : Bool) : ∑ u, ∑ v, (U x).pmf u * (V x).pmf v = 1 := by
    simp_rw [← mul_sum, (V x).sum_one, mul_one]
    exact (U x).sum_one
  have hform (u : M) (v : N) : (A u v - B u v) / 2 =
      messageWeight K u * messageWeight L v *
        ((1 - 2 * p) * messageBias K u + (1 - 2 * q) * messageBias L v) := by
    unfold A B
    rw [(message_pmf_bias U u).1, (message_pmf_bias U u).2,
      (message_pmf_bias V v).1, (message_pmf_bias V v).2]
    dsimp only [U, V]
    rw [descriptionLaw_bias, descriptionLaw_bias, descriptionLaw_weight, descriptionLaw_weight]
    ring
  calc
    _ = ∑ u, ∑ v, ((A u v + B u v) / 2 -
        (if dec (u, v) then B u v else A u v)) := by
      change 1 - 2 * (∑ u, ∑ v, (if dec (u, v) then B u v else A u v) / 2) = _
      simp only [← sum_div, sum_sub_distrib, sum_add_distrib]
      have hA : (∑ u, ∑ v, A u v) = 1 := hsum true
      have hB : (∑ u, ∑ v, B u v) = 1 := hsum false
      simp [hA, hB]
      ring
    _ ≤ ∑ u, ∑ v, |(A u v - B u v) / 2| := by
      apply sum_le_sum
      intro u _
      apply sum_le_sum
      intro v _
      cases dec (u, v)
      · simp only [Bool.false_eq_true, ite_false]
        linarith only [neg_abs_le ((A u v - B u v) / 2)]
      · simp only [ite_true]
        linarith only [le_abs_self ((A u v - B u v) / 2)]
    _ = _ := by
      simp only [hform]
      simp_rw [mul_sum]
      apply sum_congr rfl
      intro u _
      apply sum_congr rfl
      intro v _
      have he : (1 - 2 * p) * messageBias K u + (1 - 2 * q) * messageBias L v =
          (1 - 2 * p) * (messageBias K u + ((1 - 2 * q) / (1 - 2 * p)) * messageBias L v) := by
        field_simp
      simp only [he, abs_mul, abs_of_nonneg (messageWeight_nonneg K u),
        abs_of_nonneg (messageWeight_nonneg L v), abs_of_pos hr]
      ring

/-- The single-sensor rate function in bits on the feasible distortion interval. -/
def singleAgentRate (p D : ℝ) : ℝ := 1 - binaryEntropy ((D - p) / (1 - 2 * p))

/-- Bias cost as a function of the error of an arbitrary, possibly suboptimal, decoder. -/
def distortionCost (p D : ℝ) : ℝ := biasCost (1 - 2 * p) (max (1 - 2 * D) 0 / (1 - 2 * p))

set_option maxHeartbeats 1200000 in
/-- Single-letter Hamming error floor and conditional information bound. -/
theorem single_letter_converse {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hq : q < 1 / 2)
    (K : Bool → ProbDist M) (L : Bool → ProbDist N) (dec : M × N → Bool) :
    let hp₁ : p ≤ 1 := by linarith
    let hq₁ : q ≤ 1 := by linarith
    let hq₀ : 0 ≤ q := hp.le.trans hpq
    let d := descriptionError (descriptionLaw p hp.le hp₁ K) (descriptionLaw q hq₀ hq₁ L) dec
    p ≤ d ∧ distortionCost p d ≤ descriptionCost p hp.le hp₁ K + descriptionCost q hq₀ hq₁ L := by
  dsimp only
  let ρ := 1 - 2 * p
  let σ := 1 - 2 * q
  have hσ : 0 < σ := by dsimp [σ]; linarith
  have hσρ : σ ≤ ρ := by dsimp [σ, ρ]; linarith
  have hρ₁ : ρ < 1 := by dsimp [ρ]; linarith
  have hρ : 0 < ρ := hσ.trans_le hσρ
  let d := descriptionError (descriptionLaw p hp.le (by linarith) K)
    (descriptionLaw q (hp.le.trans hpq) (by linarith) L) dec
  let t := ∑ u, ∑ v, messageWeight K u * messageWeight L v *
    |messageBias K u + (σ / ρ) * messageBias L v|
  have ht₀ : 0 ≤ t := sum_nonneg fun u _ => sum_nonneg fun v _ =>
    mul_nonneg (mul_nonneg (messageWeight_nonneg K u) (messageWeight_nonneg L v)) (abs_nonneg _)
  have hs₀ : 0 ≤ σ / ρ := by positivity
  have hs₁ : σ / ρ ≤ 1 := (div_le_one hρ).mpr hσρ
  have hscaled (v) : |(σ / ρ) * messageBias L v| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hs₀]
    exact (mul_le_mul_of_nonneg_left (messageBias_abs_le_one L v) hs₀).trans (by simpa using hs₁)
  have hcenter : ∑ v, messageWeight L v * ((σ / ρ) * messageBias L v) = 0 := by
    simp only [mul_left_comm (messageWeight L _), ← mul_sum, messageBias_centered, mul_zero]
  have ht₁ : t ≤ 1 := expected_abs_add_le_one _ _ _ _ (messageWeight_nonneg K)
    (messageWeight_nonneg L) (messageWeight_sum K) (messageWeight_sum L) (messageBias_abs_le_one K)
    hscaled hcenter
  have hadv : 1 - 2 * d ≤ ρ * t := description_advantage _ _ _ _ K L dec hρ
  have hmax : max (1 - 2 * d) 0 / ρ ≤ t :=
    (div_le_iff₀ hρ).mpr (max_le (by simpa only [mul_comm t ρ] using hadv) (mul_nonneg ht₀ hρ.le))
  have hfloor : p ≤ d := by
    have h := hadv.trans (mul_le_mul_of_nonneg_left ht₁ hρ.le)
    dsimp [ρ] at h
    linarith only [h]
  refine ⟨hfloor, ?_⟩
  change biasCost ρ (max (1 - 2 * d) 0 / ρ) ≤ _
  rw [descriptionCost_eq_bias, descriptionCost_eq_bias]
  have hmem : max (1 - 2 * d) 0 / ρ ∈ Set.Icc 0 1 :=
    ⟨div_nonneg (le_max_right _ _) hρ.le, hmax.trans ht₁⟩
  refine (biasCost_monotoneOn hρ.le hρ₁.le hmem (show t ∈ Set.Icc 0 1 from ⟨ht₀, ht₁⟩) hmax).trans ?_
  exact separable_bias_inequality _ _ _ _ hσ hσρ hρ₁ (messageWeight_nonneg K)
      (messageWeight_nonneg L) (messageWeight_sum K) (messageWeight_sum L)
      (messageBias_abs_le_one K) (messageBias_abs_le_one L)
      (messageBias_centered K) (messageBias_centered L)

end

end InfoTheory.PaperProofs.CeoSymmetricExactRegion
