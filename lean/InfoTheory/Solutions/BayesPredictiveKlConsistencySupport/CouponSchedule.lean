import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open scoped BigOperators ENNReal

/-!
# Schedule for the one-missing-coupon construction

The stage parameters depend only on the previous block's mass and sample
size and on the current raw fitted-model weight. The coupon-time existence
result is explicit so this module can be used separately from the
probabilistic estimates.
-/

namespace InfoTheory.Solutions.BayesPredictiveKlConsistency

/-- The deterministic sampling-time input for a block of equally likely atoms. -/
def CouponTimeExists : Prop :=
  ∀ (K : ℕ), 2 ≤ K → ∀ {b : ℝ}, 0 < b → b ≤ 1 / 2 →
    ∃ n : ℕ, 1 / 4 ≤ K * (1 - b)^n ∧ K * (1 - b)^n ≤ 1 / 2 ∧
      Real.log (2 * K) ≤ 2 * n * b

/-- Raw fitted-model weight and the mass budget inherited from earlier stages. -/
structure CouponState where
  weight : ℝ
  weight_pos : 0 < weight
  weight_le_one : weight ≤ 1
  budget : ℝ
  budget_pos : 0 < budget

/-- Required predictive deficit for a loss of sixteen times the stage number. -/
noncomputable def couponLoss (j : ℕ) (b : ℝ) : ℝ :=
  1 + 16 * ((j : ℝ) + 1) / b

/-- Choices at a single stage and the bounds used by the probability and risk proof. -/
structure CouponStage (j : ℕ) (δ : ℝ) (state : CouponState) where
  K : ℕ
  eta : ℝ
  n : ℕ
  nextWeight : ℝ
  two_le_K : 2 ≤ K
  eta_pos : 0 < eta
  eta_le_budget : eta ≤ state.budget
  eta_le_cap : eta ≤ (1 / 2 : ℝ) ^ (j + 2)
  eta_log_le : eta * Real.log K ≤ (1 / 2 : ℝ) ^ j
  n_gt_index : j < n
  coupon_lower : 1 / 4 ≤ K * (1 - eta / K)^n
  coupon_upper : K * (1 - eta / K)^n ≤ 1 / 2
  old_contamination : couponLoss j (eta / K) + Real.log (2 * K / state.weight) ≤ δ * n
  nextWeight_pos : 0 < nextWeight
  nextWeight_le_half : nextWeight ≤ state.weight / 2
  nextWeight_le_suppression :
    nextWeight ≤ (state.weight / (8 * K)) * Real.exp (-couponLoss j (eta / K))

namespace CouponStage

variable {j : ℕ} {δ : ℝ} {state : CouponState}

/-- True mass of each atom in a selected block. -/
noncomputable def atomMass (s : CouponStage j δ state) : ℝ :=
  s.eta / s.K

theorem atomMass_pos (s : CouponStage j δ state) : 0 < s.atomMass :=
  div_pos s.eta_pos (by exact_mod_cast (show 0 < s.K from (by decide : 0 < 2).trans_le s.two_le_K))

theorem n_pos (s : CouponStage j δ state) : 0 < s.n :=
  (Nat.zero_le j).trans_lt s.n_gt_index

theorem atomMass_mul_K (s : CouponStage j δ state) :
    s.atomMass * s.K = s.eta := by
  have hK : (s.K : ℝ) ≠ 0 := by
    exact_mod_cast (ne_of_gt ((show 0 < 2 by decide).trans_le s.two_le_K))
  exact div_mul_cancel₀ _ hK

theorem loss_ge_one (s : CouponStage j δ state) : 1 ≤ couponLoss j s.atomMass := by
  unfold couponLoss
  have : 0 ≤ 16 * ((j : ℝ) + 1) / s.atomMass := by positivity [s.atomMass_pos]
  linarith

theorem loss_sub_one_mul (s : CouponStage j δ state) :
    (couponLoss j s.atomMass - 1) * s.atomMass = 16 * ((j : ℝ) + 1) := by
  rw [couponLoss, add_sub_cancel_left, div_mul_cancel₀ _ s.atomMass_pos.ne']

theorem old_contamination_exp (s : CouponStage j δ state) :
    Real.exp (-(δ * (s.n : ℝ))) ≤
      (state.weight / (2 * s.K)) * Real.exp (-couponLoss j s.atomMass) := by
  have hK : (0 : ℝ) < s.K := by exact_mod_cast ((by decide : 0 < 2).trans_le s.two_le_K)
  have hratio : 0 < (2 * s.K : ℝ) / state.weight := by positivity [state.weight_pos]
  have h := Real.exp_le_exp.mpr (neg_le_neg s.old_contamination)
  rw [neg_add, Real.exp_add, Real.exp_neg (Real.log _), Real.exp_log hratio, inv_div] at h
  simpa only [atomMass, mul_comm] using h

/-- The next block is small enough for geometric decay and for the current
sample to avoid all later blocks with the required probability. -/
noncomputable def next (s : CouponStage j δ state) : CouponState where
  weight := s.nextWeight
  weight_pos := s.nextWeight_pos
  weight_le_one := s.nextWeight_le_half.trans (by linarith [state.weight_le_one])
  budget := min (s.eta / 2) (1 / (64 * (s.n : ℝ)))
  budget_pos := lt_min (by positivity [s.eta_pos]) (by positivity [s.n_pos])

end CouponStage

/-- Choose the block size, block mass, sampling time and following weight from
a positive mass budget and positive current weight. -/
theorem exists_coupon_stage (hTime : CouponTimeExists) (j : ℕ) {δ : ℝ}
    (hδ : 0 < δ) (state : CouponState) : Nonempty (CouponStage j δ state) := by
  let H : ℝ := 16 * ((j : ℝ) + 1)
  let A : ℝ := Real.log (2 / state.weight)
  let target : ℝ := max (2 * ((j : ℝ) + 1)) ((H + 2 + A) * 2 / δ)
  obtain ⟨m, hm⟩ := exists_nat_gt (Real.exp target / 2)
  let K : ℕ := max 2 m
  have hK : 2 ≤ K := le_max_left _ _
  have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hKpos : (0 : ℝ) < K := by linarith
  have hmK : (m : ℝ) ≤ K := by exact_mod_cast (show m ≤ K from le_max_right _ _)
  have htarget : target ≤ Real.log (2 * K) :=
    (Real.le_log_iff_exp_le (by positivity)).2 (by linarith)
  have htime_target : 2 * ((j : ℝ) + 1) ≤ Real.log (2 * K) :=
    (le_max_left _ _).trans htarget
  have hδ_target : H + 2 + A ≤ (δ / 2) * Real.log (2 * K) := by
    have h := (div_le_iff₀ hδ).mp ((le_max_right _ _).trans htarget)
    linarith only [h]
  have hlogK : 0 < Real.log K := Real.log_pos (by linarith)
  let eta : ℝ := min state.budget
    (min ((1 / 2 : ℝ) ^ (j + 2)) ((1 / 2 : ℝ) ^ j / Real.log K))
  have heta : 0 < eta := lt_min state.budget_pos (lt_min (by positivity) (by positivity))
  have heta_budget : eta ≤ state.budget := min_le_left _ _
  have heta_cap : eta ≤ (1 / 2 : ℝ) ^ (j + 2) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have heta_log : eta * Real.log K ≤ (1 / 2 : ℝ) ^ j :=
    (le_div_iff₀ hlogK).mp ((min_le_right _ _).trans (min_le_right _ _))
  have heta1 : eta ≤ 1 := heta_cap.trans (pow_le_one₀ (by norm_num) (by norm_num))
  let b : ℝ := eta / K
  have hb : 0 < b := div_pos heta hKpos
  have hb_half : b ≤ 1 / 2 := (div_le_iff₀ hKpos).2 (by linarith)
  obtain ⟨n, hCouponLow, hCouponHigh, hCouponLog⟩ := hTime K hK hb hb_half
  have hn : j < n := by
    have h1 : 2 * (n : ℝ) * b ≤ n := by
      nlinarith only [mul_le_mul_of_nonneg_left hb_half (Nat.cast_nonneg n : 0 ≤ (n : ℝ))]
    have hn' : (j : ℝ) < n := by linarith only [htime_target, hCouponLog, h1]
    exact_mod_cast hn'
  have hLarge : H + 2 + A ≤ δ * n * b := by
    refine hδ_target.trans ?_
    have h := mul_le_mul_of_nonneg_left hCouponLog hδ.le
    linarith only [h]
  have hLogSplit : Real.log (2 * K / state.weight) = A + Real.log K := by
    rw [show (2 * K : ℝ) / state.weight = (2 / state.weight) * K by ring,
      Real.log_mul (by positivity [state.weight_pos]) hKpos.ne']
  have hA : 0 ≤ A := Real.log_nonneg
    ((le_div_iff₀ state.weight_pos).2 (by linarith [state.weight_le_one]))
  have hb1 : b ≤ 1 := by linarith
  have hAb : A * b ≤ A := mul_le_of_le_one_right hA hb1
  have hLogKb : Real.log K * b ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos hKpos) hb.le
    have hmul : (K : ℝ) * b = eta := by rw [show b = eta / K by rfl, mul_comm,
      div_mul_cancel₀ _ hKpos.ne']
    linarith only [h, hmul, heta1, hb.le]
  have hSuppression : couponLoss j b + Real.log (2 * K / state.weight) ≤ δ * n := by
    apply (mul_le_mul_iff_left₀ hb).mp
    rw [couponLoss, hLogSplit, add_mul, add_mul, one_mul, div_mul_cancel₀ _ hb.ne',
      add_mul]
    change b + H + (A * b + Real.log K * b) ≤ δ * n * b
    linarith only [hAb, hLogKb, hb1, hLarge]
  let nextWeight : ℝ :=
    min (state.weight / 2) ((state.weight / (8 * K)) * Real.exp (-couponLoss j b))
  have hNext : 0 < nextWeight := lt_min (by positivity [state.weight_pos])
    (mul_pos (div_pos state.weight_pos (by positivity)) (Real.exp_pos _))
  exact ⟨{
    K := K
    eta := eta
    n := n
    nextWeight := nextWeight
    two_le_K := hK
    eta_pos := heta
    eta_le_budget := heta_budget
    eta_le_cap := heta_cap
    eta_log_le := heta_log
    n_gt_index := hn
    coupon_lower := hCouponLow
    coupon_upper := hCouponHigh
    old_contamination := hSuppression
    nextWeight_pos := hNext
    nextWeight_le_half := min_le_left _ _
    nextWeight_le_suppression := min_le_right _ _
  }⟩

section Recursion

variable (hTime : CouponTimeExists) (δ : ℕ → ℝ) (hδ : ∀ j, 0 < δ j)

/-- Choose a stage noncomputably from the bounds already established. -/
noncomputable def chooseCouponStage (j : ℕ) (state : CouponState) : CouponStage j (δ j) state :=
  Classical.choice (exists_coupon_stage hTime j (hδ j) state)

/-- The raw weight and mass budget at a stage, starting with weight one. -/
noncomputable def couponState : ℕ → CouponState
  | 0 => ⟨1, one_pos, le_rfl, 1, one_pos⟩
  | j + 1 =>
      (chooseCouponStage hTime δ hδ j (couponState j)).next

/-- The chosen parameters for each stage, with all probability and loss
inequalities available as fields. -/
noncomputable def couponStageAt (j : ℕ) : CouponStage j (δ j) (couponState hTime δ hδ j) :=
  chooseCouponStage hTime δ hδ j (couponState hTime δ hδ j)

@[simp] theorem couponState_weight_zero : (couponState hTime δ hδ 0).weight = 1 := rfl

theorem couponState_succ (j : ℕ) :
    couponState hTime δ hδ (j + 1) = (couponStageAt hTime δ hδ j).next := rfl

theorem couponState_weight_succ_le_half (j : ℕ) :
    (couponState hTime δ hδ (j + 1)).weight ≤ (couponState hTime δ hδ j).weight / 2 :=
  (couponStageAt hTime δ hδ j).nextWeight_le_half

theorem couponStage_eta_succ_le_half (j : ℕ) :
    (couponStageAt hTime δ hδ (j + 1)).eta ≤ (couponStageAt hTime δ hδ j).eta / 2 := by
  refine (couponStageAt hTime δ hδ (j + 1)).eta_le_budget.trans ?_
  rw [couponState_succ]
  exact min_le_left _ _

theorem couponStage_eta_succ_le_sample_budget (j : ℕ) :
    (couponStageAt hTime δ hδ (j + 1)).eta ≤ 1 / (64 * ((couponStageAt hTime δ hδ j).n : ℝ)) := by
  refine (couponStageAt hTime δ hδ (j + 1)).eta_le_budget.trans ?_
  rw [couponState_succ]
  exact min_le_right _ _

end Recursion

section Geometric

private theorem halfDecay_bound (f : ℕ → ℝ) (hstep : ∀ i, f (i + 1) ≤ f i / 2)
    (j k : ℕ) : f (j + k) ≤ f j * (1 / 2 : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      _ = f ((j + k) + 1) := rfl
      _ ≤ f (j + k) / 2 := hstep _
      _ ≤ (f j * (1 / 2 : ℝ) ^ k) / 2 :=
        div_le_div_of_nonneg_right ih (by norm_num)
      _ = _ := by rw [pow_succ]; ring

theorem summable_shift_of_halfDecay (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i)
    (hstep : ∀ i, f (i + 1) ≤ f i / 2) (j : ℕ) :
    Summable (fun i => f (j + i)) :=
  (summable_geometric_two.mul_left (f j)).of_nonneg_of_le
    (fun i => hf (j + i)) (halfDecay_bound f hstep j)

theorem tsum_shift_le_twice_of_halfDecay (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i)
    (hstep : ∀ i, f (i + 1) ≤ f i / 2) (j : ℕ) :
    (∑' i, f (j + i)) ≤ 2 * f j := by
  calc
    _ ≤ ∑' i, f j * (1 / 2 : ℝ) ^ i :=
      (summable_shift_of_halfDecay f hf hstep j).tsum_le_tsum
        (halfDecay_bound f hstep j) (summable_geometric_two.mul_left (f j))
    _ = _ := (hasSum_geometric_two.mul_left (f j)).tsum_eq.trans (mul_comm _ _)

/-- An upper tail expressed by a mask is the same sum as the shifted sequence. -/
theorem tsum_ite_ge_eq_tsum_shift (f : ℕ → ℝ≥0∞) (j : ℕ) :
    (∑' i, if j ≤ i then f i else 0) = ∑' i, f (j + i) := by
  have hinj : Function.Injective (fun i : ℕ => j + i) := fun _ _ h => Nat.add_left_cancel h
  have hs : Function.support (fun i => if j ≤ i then f i else 0) ⊆
      Set.range (fun i : ℕ => j + i) := by
    intro i hi
    by_cases hij : j ≤ i
    · exact ⟨i - j, by change j + (i - j) = i; omega⟩
    · exfalso
      apply hi
      change (if j ≤ i then f i else 0) = 0
      simp [hij]
  rw [← hinj.tsum_eq hs]
  exact tsum_congr (fun i => ite_eq_left (Nat.le_add_right j i))

variable (hTime : CouponTimeExists) (δ : ℕ → ℝ) (hδ : ∀ j, 0 < δ j)

theorem couponState_summable_weight : Summable (fun j => (couponState hTime δ hδ j).weight) := by
  simpa only [Nat.zero_add] using summable_shift_of_halfDecay
    (fun j => (couponState hTime δ hδ j).weight)
    (fun j => (couponState hTime δ hδ j).weight_pos.le)
    (couponState_weight_succ_le_half hTime δ hδ) 0

theorem couponState_summable_contamination :
    Summable (fun j => (couponState hTime δ hδ (j + 1)).weight) := by
  simpa only [Nat.add_comm 1] using summable_shift_of_halfDecay
    (fun j => (couponState hTime δ hδ j).weight)
    (fun j => (couponState hTime δ hδ j).weight_pos.le)
    (couponState_weight_succ_le_half hTime δ hδ) 1

theorem couponState_tsum_weight_tail_le (j : ℕ) :
    (∑' i, (couponState hTime δ hδ (j + i)).weight) ≤ 2 * (couponState hTime δ hδ j).weight :=
  tsum_shift_le_twice_of_halfDecay (fun j => (couponState hTime δ hδ j).weight)
    (fun j => (couponState hTime δ hδ j).weight_pos.le) (couponState_weight_succ_le_half hTime δ hδ) j

theorem couponState_tsum_contamination_le_one :
    (∑' j, (couponState hTime δ hδ (j + 1)).weight) ≤ 1 := by
  have h := couponState_tsum_weight_tail_le hTime δ hδ 1
  simp only [Nat.add_comm 1] at h
  have hw := couponState_weight_succ_le_half hTime δ hδ 0
  rw [couponState_weight_zero] at hw
  linarith

/-- The total raw mass of all later fitted models and current-or-later
contaminations is at most four times the next fitted-block weight. -/
theorem couponState_future_rawWeight_le (j : ℕ) :
    (∑' i, if j ≤ i then ENNReal.ofReal (couponState hTime δ hδ (i + 1)).weight else 0) +
        (∑' i, if j + 1 ≤ i then ENNReal.ofReal (couponState hTime δ hδ i).weight else 0) ≤
      ENNReal.ofReal (4 * (couponState hTime δ hδ (j + 1)).weight) := by
  rw [tsum_ite_ge_eq_tsum_shift, tsum_ite_ge_eq_tsum_shift]
  simp only [show ∀ i : ℕ, j + i + 1 = j + 1 + i by omega]
  have hs := summable_shift_of_halfDecay (fun i => (couponState hTime δ hδ i).weight)
    (fun i => (couponState hTime δ hδ i).weight_pos.le) (couponState_weight_succ_le_half hTime δ hδ)
    (j + 1)
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun i => (couponState hTime δ hδ (j + 1 + i)).weight_pos.le) hs]
  have hbound := couponState_tsum_weight_tail_le hTime δ hδ (j + 1)
  rw [← ENNReal.ofReal_add (tsum_nonneg (fun i => (couponState hTime δ hδ
    (j + 1 + i)).weight_pos.le)) (tsum_nonneg (fun i => (couponState hTime δ hδ
    (j + 1 + i)).weight_pos.le))]
  exact ENNReal.ofReal_le_ofReal (by linarith)

private theorem hasSum_couponEtaCap :
    HasSum (fun j : ℕ => (1 / 2 : ℝ) ^ (j + 2)) (1 / 2) := by
  convert hasSum_geometric_two.mul_left (1 / 4 : ℝ) using 1
  · funext j
    rw [pow_add]
    ring
  · norm_num

theorem couponStage_summable_eta : Summable (fun j => (couponStageAt hTime δ hδ j).eta) :=
  hasSum_couponEtaCap.summable.of_nonneg_of_le
    (fun j => (couponStageAt hTime δ hδ j).eta_pos.le)
    (fun j => (couponStageAt hTime δ hδ j).eta_le_cap)

theorem couponStage_tsum_eta_le_half :
    (∑' j, (couponStageAt hTime δ hδ j).eta) ≤ 1 / 2 :=
  ((couponStage_summable_eta hTime δ hδ).tsum_le_tsum
    (fun j => (couponStageAt hTime δ hδ j).eta_le_cap) hasSum_couponEtaCap.summable).trans_eq
    hasSum_couponEtaCap.tsum_eq

theorem couponStage_tsum_eta_tail_le (j : ℕ) :
    (∑' i, (couponStageAt hTime δ hδ (j + 1 + i)).eta) ≤
      1 / (32 * ((couponStageAt hTime δ hδ j).n : ℝ)) := by
  refine (tsum_shift_le_twice_of_halfDecay (fun i => (couponStageAt hTime δ hδ i).eta)
    (fun i => (couponStageAt hTime δ hδ i).eta_pos.le) (couponStage_eta_succ_le_half hTime δ hδ)
    (j + 1)).trans ?_
  calc
    _ ≤ 2 * (1 / (64 * ((couponStageAt hTime δ hδ j).n : ℝ))) :=
      mul_le_mul_of_nonneg_left (couponStage_eta_succ_le_sample_budget hTime δ hδ j)
        (by norm_num)
    _ = _ := by
      have hn : (((couponStageAt hTime δ hδ j).n : ℝ)) ≠ 0 := by
        exact_mod_cast (couponStageAt hTime δ hδ j).n_pos.ne'
      field_simp
      norm_num

end Geometric

end InfoTheory.Solutions.BayesPredictiveKlConsistency
