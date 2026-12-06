import InfoTheory.PaperProofs.HolderKlLogFreeRiskSupport.Redundancy
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

open MeasureTheory
open scoped ENNReal BigOperators

namespace InfoTheory.PaperProofs.HolderKlLogFreeRisk

variable {X ι : Type*} [MeasurableSpace X] [Fintype ι] [Nonempty ι]
variable {q : ι → X → ℝ}

/-- The one-step predictor obtained from two consecutive mixture marginals. -/
noncomputable def predict (q : ι → X → ℝ) (n : ℕ) (x : Word X n) (y : X) : ℝ :=
  blockMixture q (n+1) (x,y) / blockMixture q n x

theorem measurable_predict {μ : Measure X} [IsProbabilityMeasure μ]
    (hq : ∀ i, IsDensity μ (q i)) (n : ℕ) :
    Measurable (Function.uncurry (predict q n)) :=
  (blockMixture_density hq (n+1)).measurable.div
    ((blockMixture_density hq n).measurable.comp measurable_fst)

theorem predict_eq_sum_div (q : ι → X → ℝ) (n : ℕ) (x : Word X n) (y : X) :
    predict q n x y =
      (∑ i, likelihood (q i) n x * q i y) / ∑ i, likelihood (q i) n x := by
  unfold predict blockMixture
  change ((∑ i, likelihood (q i) n x * q i y) / Fintype.card ι) /
      ((∑ i, likelihood (q i) n x) / Fintype.card ι) = _
  exact div_div_div_cancel_right₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero :
    (Fintype.card ι : ℝ) ≠ 0) _ _

set_option maxHeartbeats 700000 in
theorem predict_density {μ : Measure X} [IsProbabilityMeasure μ]
    (hq : ∀ i, IsDensity μ (q i)) (hp : ∀ i x, 0 < q i x) (n : ℕ) (x : Word X n) :
    IsDensity μ (predict q n x) := by
  have hS : 0 < ∑ i, likelihood (q i) n x :=
    Finset.sum_pos (fun i _ => likelihood_pos (hp i) n x) Finset.univ_nonempty
  have hI (i : ι) : Integrable (fun y => likelihood (q i) n x * q i y) μ :=
    (hq i).integrable.const_mul _
  let S : ℝ := ∑ i, likelihood (q i) n x
  let g : X → ℝ := fun y => ∑ i, likelihood (q i) n x * q i y
  have hg : Measurable g := Finset.measurable_sum _ fun i _ =>
    measurable_const.mul (hq i).measurable
  have hEq : predict q n x = fun y => g y / S := funext (predict_eq_sum_div q n x)
  rw [hEq]
  refine ⟨hg.div_const S, fun y => div_nonneg (Finset.sum_nonneg fun i _ =>
    mul_nonneg (likelihood_pos (hp i) n x).le ((hp i y).le)) hS.le, ?_⟩
  have hNorm (i : ι) : (∫ y, likelihood (q i) n x * q i y ∂μ) = likelihood (q i) n x := by
    rw [integral_const_mul, (hq i).integral, mul_one]
  simp only [g, S, integral_div, integral_finsetSum Finset.univ (fun i _ => hI i), hNorm,
    div_self hS.ne']

theorem predict_bounds {l u : ℝ} (hl : 0 < l)
    (hq : ∀ i x, l ≤ q i x ∧ q i x ≤ u) (n : ℕ) (x : Word X n) (y : X) :
    l ≤ predict q n x y ∧ predict q n x y ≤ u := by
  have hp (i : ι) (z : X) := hl.trans_le (hq i z).1
  have hs : 0 < ∑ i, likelihood (q i) n x :=
    Finset.sum_pos (fun i _ => likelihood_pos (hp i) n x) Finset.univ_nonempty
  rw [predict_eq_sum_div]
  constructor
  · rw [le_div_iff₀ hs, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      rw [mul_comm l]
      exact mul_le_mul_of_nonneg_left (hq i y).1 (likelihood_pos (hp i) _ _).le
  · rw [div_le_iff₀ hs, mul_comm u, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hq i y).2
      (likelihood_pos (hp i) _ _).le

/-- Average of the predictors based on the prefixes of lengths zero through n. -/
noncomputable def prefixAverage (q : ι → X → ℝ) : (n : ℕ) → Word X n → X → ℝ
  | 0 => predict q 0
  | n+1 => fun x y => (((n : ℝ) + 1) * prefixAverage q n x.1 y + predict q (n+1) x y) / (n+2)

theorem measurable_prefixAverage {μ : Measure X} [IsProbabilityMeasure μ]
    (hq : ∀ i, IsDensity μ (q i)) (n : ℕ) :
    Measurable (Function.uncurry (prefixAverage q n)) := by
  induction n with
  | zero => exact measurable_predict hq 0
  | succ n ih =>
    let cut : Word X (n+1) × X → Word X n × X := fun w => (w.1.1,w.2)
    have hc : Measurable cut := (measurable_fst.comp measurable_fst).prodMk measurable_snd
    exact ((measurable_const.mul (ih.comp hc)).add (measurable_predict hq (n+1))).div_const _

set_option maxHeartbeats 700000 in
theorem prefixAverage_density {μ : Measure X} [IsProbabilityMeasure μ]
    (hq : ∀ i, IsDensity μ (q i)) (hp : ∀ i x, 0 < q i x) (n : ℕ) :
    ∀ x, IsDensity μ (prefixAverage q n x) := by
  induction n with
  | zero => exact predict_density hq hp 0
  | succ n ih =>
    intro x
    have hold := ih x.1
    have hnew := predict_density hq hp (n+1) x
    have hn : (0 : ℝ) < n+2 := by positivity
    have hmeas : Measurable (prefixAverage q (n+1) x) := by
      change Measurable (fun y : X =>
        (((n : ℝ)+1) * prefixAverage q n x.1 y + predict q (n+1) x y)/(n+2))
      exact ((measurable_const.mul hold.measurable).add hnew.measurable).div_const _
    refine ⟨hmeas, ?_, ?_⟩
    · intro y
      exact div_nonneg (add_nonneg (mul_nonneg (by positivity) (hold.nonneg y)) (hnew.nonneg y)) hn.le
    · change (∫ y, (((n : ℝ)+1) * prefixAverage q n x.1 y + predict q (n+1) x y)/(n+2) ∂μ) = 1
      rw [integral_div, integral_add (hold.integrable.const_mul _) hnew.integrable,
        integral_const_mul, hold.integral, hnew.integral, mul_one]
      convert div_self hn.ne' using 1 <;> ring

theorem prefixAverage_bounds {l u : ℝ} (hl : 0 < l)
    (hq : ∀ i x, l ≤ q i x ∧ q i x ≤ u) (n : ℕ) :
    ∀ x y, l ≤ prefixAverage q n x y ∧ prefixAverage q n x y ≤ u := by
  induction n with
  | zero => exact predict_bounds hl hq 0
  | succ n ih =>
    intro x y
    have hold := ih x.1 y
    have hnew := predict_bounds hl hq (n+1) x y
    have hn : (0 : ℝ) < n+2 := by positivity
    unfold prefixAverage
    constructor
    · apply (le_div_iff₀ hn).2
      linarith only [mul_le_mul_of_nonneg_left hold.1 (show 0 ≤ (n : ℝ)+1 by positivity), hnew.1]
    · apply (div_le_iff₀ hn).2
      linarith only [mul_le_mul_of_nonneg_left hold.2 (show 0 ≤ (n : ℝ)+1 by positivity), hnew.2]

/-- Concavity of the log applied to the last update of the Cesàro predictor. -/
theorem prefixAverage_log_step {l u : ℝ} (hl : 0 < l)
    (hq : ∀ i x, l ≤ q i x ∧ q i x ≤ u) (n : ℕ) (x : Word X (n+1)) (y : X) :
    ((n : ℝ)+1) * Real.log (prefixAverage q n x.1 y) + Real.log (predict q (n+1) x y) ≤
      ((n : ℝ)+2) * Real.log (prefixAverage q (n+1) x y) := by
  have hold := hl.trans_le (prefixAverage_bounds hl hq n x.1 y).1
  have hnew := hl.trans_le (predict_bounds hl hq (n+1) x y).1
  have hN : (0 : ℝ) < n+2 := by positivity
  have hWeight : ((n : ℝ)+1)/(n+2) + 1/(n+2) = 1 := by field_simp; ring
  have h := strictConcaveOn_log_Ioi.concaveOn.2 hold hnew
    (show 0 ≤ ((n : ℝ)+1)/(n+2) by positivity) (show 0 ≤ (1:ℝ)/(n+2) by positivity) hWeight
  simp only [smul_eq_mul] at h
  have hw (a b : ℝ) : (((n : ℝ)+1)/(n+2))*a + (1/(n+2))*b =
      (((n : ℝ)+1)*a+b)/(n+2) := by ring
  simp only [hw] at h
  change (((n : ℝ)+1)*Real.log (prefixAverage q n x.1 y) + Real.log (predict q (n+1) x y))/(n+2) ≤
    Real.log (prefixAverage q (n+1) x y) at h
  simpa only [mul_comm ((n : ℝ)+2)] using (div_le_iff₀ hN).1 h

end InfoTheory.PaperProofs.HolderKlLogFreeRisk
