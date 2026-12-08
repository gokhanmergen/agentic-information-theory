import InfoTheory.Bridge.Mathlib
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.Functional
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Exponential tilting for the frozen maximal-erasure coding model. -/

open scoped BigOperators Topology
open Filter
open InfoTheory.Problems.ZeroUndetectedErrorCapacity

namespace InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Cumulative log-likelihood in bits. -/
noncomputable def blockLogLikelihood (W : DMC X Y) (w : Supp W → ℝ)
    {n : ℕ} (x : Fin n → X) (y : Fin n → Y) : ℝ :=
  ∑ i, logLikelihood W w (x i) (y i)

private theorem mul_exp_neg_blockLog (W : DMC X Y) {w : Supp W → ℝ}
    (hw : ∀ p, 0 < w p) {n M : ℕ} {enc : Fin M → Fin n → X}
    {dec : (Fin n → Y) → Option (Fin M)} (p : CorrectPair W enc dec) :
    (W.power n).trans (enc p.val.1) p.val.2 *
      (2 : ℝ) ^ (-blockLogLikelihood W w (enc p.val.1) p.val.2) =
    ∏ i, w (correctCoord W p i) := by
  classical
  have hpos := (power_trans_pos_iff W _ _).mp p.property.2
  have hlog (i : Fin n) :
      (2 : ℝ) ^ (-logLikelihood W w (enc p.val.1 i) (p.val.2 i)) =
        supportWeight W w (enc p.val.1 i) (p.val.2 i) / W.trans (enc p.val.1 i) (p.val.2 i) := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    unfold logLikelihood log2
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [mul_div_cancel₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne',
      Real.exp_log (div_pos (hpos i) (supportWeight_pos hw _ _)), inv_div]
  unfold blockLogLikelihood
  rw [← Finset.sum_neg_distrib, Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2)]
  change (∏ i, W.trans (enc p.val.1 i) (p.val.2 i)) *
    (∏ i, (2 : ℝ) ^ (-logLikelihood W w (enc p.val.1 i) (p.val.2 i))) = _
  simp_rw [hlog, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun i _ => by
    rw [mul_div_cancel₀ _ (hpos i).ne', supportWeight_of_pos _ (hpos i)]
    rfl)

/-- Unnormalized tilted mass of the correct-decoding event. Dividing by the code
size gives the expectation for equiprobable messages. -/
theorem tiltedSuccess_le_one (W : DMC X Y) {w : Supp W → ℝ}
    (hw : InThetaBody (compatGraph W)ᶜ w) (hp : ∀ p, 0 < w p)
    {n M : ℕ} {enc : Fin M → Fin n → X} {dec : (Fin n → Y) → Option (Fin M)}
    (hcode : IsZeroUndetectedErrorCode W n M enc dec) :
    ∑ p : CorrectPair W enc dec, (W.power n).trans (enc p.val.1) p.val.2 *
      (2 : ℝ) ^ (-blockLogLikelihood W w (enc p.val.1) p.val.2) ≤ 1 := by
  simp_rw [mul_exp_neg_blockLog W hp]
  exact finiteBlock_bessel W hcode hw

/-- The contribution to success from pairs below a likelihood threshold. -/
theorem success_below_threshold (W : DMC X Y) {w : Supp W → ℝ}
    (hw : InThetaBody (compatGraph W)ᶜ w) (hp : ∀ p, 0 < w p)
    {n M : ℕ} {enc : Fin M → Fin n → X} {dec : (Fin n → Y) → Option (Fin M)}
    (hcode : IsZeroUndetectedErrorCode W n M enc dec) (a : ℝ) :
    (∑ p : CorrectPair W enc dec, if blockLogLikelihood W w (enc p.val.1) p.val.2 ≤ a
      then (W.power n).trans (enc p.val.1) p.val.2 else 0) ≤ (2 : ℝ) ^ a := by
  calc
    _ ≤ ∑ p : CorrectPair W enc dec, (2 : ℝ) ^ a *
        ((W.power n).trans (enc p.val.1) p.val.2 *
         (2 : ℝ) ^ (-blockLogLikelihood W w (enc p.val.1) p.val.2)) := by
      refine Finset.sum_le_sum fun p _ => ?_
      split_ifs with h
      · rw [← mul_assoc, mul_comm ((2 : ℝ)^a), mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        refine le_mul_of_one_le_right (W.power n |>.nonneg _ _) ?_
        exact Real.one_le_rpow (by norm_num) (by linarith)
      · exact mul_nonneg (by positivity) (mul_nonneg ((W.power n).nonneg _ _) (by positivity))
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right (by positivity) (tiltedSuccess_le_one W hw hp hcode)

private noncomputable def rowMgf (W : DMC X Y) (w : Supp W → ℝ) (x : X) (t : ℝ) : ℝ :=
  ∑ y, W.trans x y * Real.exp (t * logLikelihood W w x y)

private theorem rowMgf_hoeffding (W : DMC X Y) (w : Supp W → ℝ) (x : X)
    {a b : ℝ} (hab : a ≤ b) (h : ∀ y, logLikelihood W w x y ∈ Set.Icc a b) (t : ℝ) :
    rowMgf W w x t ≤ Real.exp (t * rowCost W w x + t^2 * (b-a)^2 / 8) := by
  classical
  letI : MeasurableSpace Y := ⊤
  letI : MeasurableSingletonClass Y := ⟨fun _ => trivial⟩
  let P : ProbDist Y := ⟨W.trans x,W.nonneg x,W.sum_one x⟩
  let μ := Bridge.toMeasure P
  letI : MeasureTheory.IsProbabilityMeasure μ := Bridge.isProbabilityMeasure_toMeasure P
  let Z := logLikelihood W w x
  have hInt (f : Y → ℝ) : (∫ y, f y ∂μ) = ∑ y, W.trans x y * f y := by
    change (∫ y, f y ∂(Bridge.toPMF P).toMeasure) = _
    rw [PMF.integral_eq_sum]
    simp only [Bridge.toPMF_apply,ENNReal.toReal_ofReal (W.nonneg x _), smul_eq_mul, P]
  have hm : (∫ y, Z y ∂μ) = rowCost W w x := hInt _
  have hh := (ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc
    (μ := μ) (measurable_of_countable Z).aemeasurable
    (MeasureTheory.ae_of_all μ h)).mgf_le t
  unfold ProbabilityTheory.mgf at hh
  rw [hm, hInt] at hh
  have hh' : rowMgf W w x t * Real.exp (-(t * rowCost W w x)) ≤
      Real.exp (t^2 * (b-a)^2 / 8) := by
    have he : (∑ y, W.trans x y * Real.exp (t*(Z y-rowCost W w x))) =
        rowMgf W w x t * Real.exp (-(t*rowCost W w x)) := by
      simp_rw [mul_sub,Real.exp_sub,div_eq_mul_inv,← mul_assoc,← Finset.sum_mul,Real.exp_neg]
      rfl
    rw [he] at hh
    push_cast at hh
    rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hab)] at hh
    convert hh using 1 <;> ring
  calc
    rowMgf W w x t = (rowMgf W w x t * Real.exp (-(t * rowCost W w x))) *
        Real.exp (t * rowCost W w x) := by rw [mul_assoc,Real.exp_neg,inv_mul_cancel₀ (Real.exp_pos _).ne',mul_one]
    _ ≤ Real.exp (t^2 * (b-a)^2 / 8) * Real.exp (t * rowCost W w x) :=
      mul_le_mul_of_nonneg_right hh' (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add,add_comm]

private theorem rowMgf_lt_exp (W : DMC X Y) (w : Supp W → ℝ) {r : ℝ}
    (hr : witnessCost W w < r) :
    ∃ t > 0, ∀ x, rowMgf W w x t < Real.exp (t * r) := by
  have hd (x : X) : HasDerivAt (rowMgf W w x) (rowCost W w x) 0 := by
    unfold rowMgf rowCost
    apply HasDerivAt.fun_sum
    intro y _
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (logLikelihood W w x y)).exp.const_mul
      (W.trans x y))
  have he : HasDerivAt (fun t : ℝ => Real.exp (t * r)) r 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const r).exp
  have hlim (x : X) := ((hd x).sub he).tendsto_slope_zero_right
  have hslope (x : X) :
      ∀ᶠ t : ℝ in 𝓝[>] 0, (t⁻¹ * (rowMgf W w x t - Real.exp (t * r))) < 0 := by
    have hneg : rowCost W w x - r < 0 := sub_neg.mpr ((rowCost_le_witnessCost W w x).trans_lt hr)
    have h0 : rowMgf W w x 0 = 1 := by simp [rowMgf, W.sum_one]
    simpa [h0, smul_eq_mul] using (hlim x).eventually (Iio_mem_nhds hneg)
  have hpositive : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, hall⟩ := (hpositive.and (Filter.eventually_all.mpr hslope)).exists
  exact ⟨t, ht, fun x => sub_neg.mp (neg_of_mul_neg_right (hall x) (inv_pos.mpr ht).le)⟩

private theorem tail_le_pow (W : DMC X Y) (w : Supp W → ℝ) {t r ρ : ℝ}
    (ht : 0 < t) (hmgf : ∀ x, rowMgf W w x t / Real.exp (t * r) ≤ ρ)
    {n : ℕ} (x : Fin n → X) :
    (∑ y : Fin n → Y, if (n : ℝ) * r < blockLogLikelihood W w x y
      then (W.power n).trans x y else 0) ≤ ρ ^ n := by
  calc
    _ ≤ ∑ y : Fin n → Y, ∏ i, W.trans (x i) (y i) *
        (Real.exp (t * logLikelihood W w (x i) (y i)) / Real.exp (t * r)) := by
      refine Finset.sum_le_sum fun y _ => ?_
      split_ifs with hy
      · change (∏ i, W.trans (x i) (y i)) ≤ _
        rw [Finset.prod_mul_distrib, Finset.prod_div_distrib, ← Real.exp_sum,
          ← Finset.mul_sum, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← Real.exp_nat_mul]
        refine le_mul_of_one_le_right (Finset.prod_nonneg fun i _ => W.nonneg _ _) ?_
        rw [one_le_div (Real.exp_pos _), Real.exp_le_exp]
        unfold blockLogLikelihood at hy
        simpa only [mul_left_comm t] using mul_le_mul_of_nonneg_left hy.le ht.le
      · exact Finset.prod_nonneg fun i _ => mul_nonneg (W.nonneg _ _) (by positivity)
    _ = ∏ i, (rowMgf W w (x i) t / Real.exp (t * r)) := by
      rw [← Fintype.prod_sum (fun i (y : Y) => W.trans (x i) y *
        (Real.exp (t * logLikelihood W w (x i) y) / Real.exp (t * r)))]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [rowMgf, Finset.sum_div, mul_div_assoc]
    _ ≤ _ := by
      have h : (∏ i : Fin n, rowMgf W w (x i) t / Real.exp (t * r)) ≤ ∏ _i : Fin n, ρ :=
        Finset.prod_le_prod₀ (fun i _ => div_nonneg (Finset.sum_nonneg (fun y _ =>
          mul_nonneg (W.nonneg (x i) y) (Real.exp_pos _).le)) (Real.exp_pos _).le)
          (fun i _ => hmgf (x i))
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h

/-- The upper-tail part of the tilted converse obeys Hoeffding's bound, using
any common interval containing the single-letter log likelihoods. -/
theorem blockLogLikelihood_hoeffding (W : DMC X Y) [Nonempty X] (w : Supp W → ℝ)
    {a b r : ℝ} (hab : a < b)
    (h : ∀ x y, logLikelihood W w x y ∈ Set.Icc a b)
    (hr : witnessCost W w < r) {n : ℕ} (x : Fin n → X) :
    (∑ y : Fin n → Y, if (n : ℝ)*r < blockLogLikelihood W w x y
      then (W.power n).trans x y else 0) ≤
      Real.exp (-2 * (n : ℝ) * (r-witnessCost W w)^2 / (b-a)^2) := by
  let Δ := r-witnessCost W w
  have hΔ : 0 < Δ := sub_pos.mpr hr
  have hwidth : 0 < (b-a)^2 := sq_pos_of_pos (sub_pos.mpr hab)
  let t := 4*Δ/(b-a)^2
  have ht : 0 < t := div_pos (by positivity) hwidth
  have hm (x : X) : rowMgf W w x t / Real.exp (t*r) ≤
      Real.exp (-2*Δ^2/(b-a)^2) := by
    have he := rowMgf_hoeffding W w x hab.le (h x) t
    refine (div_le_div_of_nonneg_right he (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_sub]
    apply Real.exp_le_exp.mpr
    have hμ := mul_le_mul_of_nonneg_left (rowCost_le_witnessCost W w x) ht.le
    refine le_trans (show t * rowCost W w x + t^2*(b-a)^2/8-t*r ≤
      t*witnessCost W w + t^2*(b-a)^2/8-t*r from by linarith) (le_of_eq ?_)
    change t*witnessCost W w + t^2*(b-a)^2/8 - t*r = _
    have he : witnessCost W w = r-Δ := by unfold Δ; ring
    rw [he]
    unfold t
    field_simp [hwidth.ne']
    ring
  refine (tail_le_pow W w ht hm x).trans_eq ?_
  rw [← Real.exp_nat_mul]
  congr 1
  unfold Δ
  ring

private theorem sum_supported_correct (W : DMC X Y) {n M : ℕ}
    (enc : Fin M → Fin n → X) (dec : (Fin n → Y) → Option (Fin M))
    (a : Fin M → (Fin n → Y) → ℝ) :
    (∑ p : CorrectPair W enc dec, (W.power n).trans (enc p.val.1) p.val.2 * a p.val.1 p.val.2) =
      ∑ m, ∑ y, if dec y = some m then (W.power n).trans (enc m) y * a m y else 0 := by
  classical
  rw [← Fintype.sum_prod_type']
  rw [← Finset.sum_filter]
  let f (p : Fin M × (Fin n → Y)) := (W.power n).trans (enc p.1) p.2 * a p.1 p.2
  change (∑ p : CorrectPair W enc dec, f p.val) =
    ∑ p ∈ Finset.univ.filter (fun p : Fin M × (Fin n → Y) => dec p.2 = some p.1), f p
  rw [← Finset.sum_subtype
    (Finset.univ.filter (fun p : Fin M × (Fin n → Y) =>
      dec p.2 = some p.1 ∧ 0 < (W.power n).trans (enc p.1) p.2)) (by simp) f]
  refine Finset.sum_subset ?_ ?_
  · intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.1⟩
  · intro p hp₀ hp
    have h := (Finset.mem_filter.mp hp₀).2
    have hle : (W.power n).trans (enc p.1) p.2 ≤ 0 := le_of_not_gt (fun hp' => hp (by simp [h, hp']))
    simp [f, le_antisymm hle ((W.power n).nonneg _ _)]

/-- Total correct decoding mass over all messages, without dividing by code size. -/
noncomputable def totalSuccess (W : DMC X Y) {n M : ℕ}
    (enc : Fin M → Fin n → X) (dec : (Fin n → Y) → Option (Fin M)) : ℝ :=
  ∑ p : CorrectPair W enc dec, (W.power n).trans (enc p.val.1) p.val.2

theorem totalSuccess_eq (W : DMC X Y) {n M : ℕ}
    (enc : Fin M → Fin n → X) (dec : (Fin n → Y) → Option (Fin M)) :
    totalSuccess W enc dec = ∑ m, (1 - zueMsgError W n M enc dec m) := by
  classical
  have h := sum_supported_correct W enc dec (fun _ _ => 1)
  simp only [mul_one] at h
  rw [totalSuccess, h]
  refine Finset.sum_congr rfl fun m _ => ?_
  unfold zueMsgError
  have he (y : Fin n → Y) :
      (if dec y = some m then (W.power n).trans (enc m) y else 0) +
        (if dec y ≠ some m then (W.power n).trans (enc m) y else 0) =
      (W.power n).trans (enc m) y := by
    by_cases hd : dec y = some m <;> simp [hd]
  have hs := congrArg (fun f : (Fin n → Y) → ℝ => ∑ y, f y) (funext he)
  simp only [Finset.sum_add_distrib, (W.power n).sum_one] at hs
  linarith

/-- Finite-block exponential strong converse. The two terms in the bound are
the contribution below the likelihood threshold and a Chernoff tail. -/
theorem totalSuccess_le_exponential (W : DMC X Y) [Nonempty X] {w : Supp W → ℝ}
    (hw : InThetaBody (compatGraph W)ᶜ w) (hp : ∀ p, 0 < w p) {r : ℝ}
    (hr : witnessCost W w < r) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ {n M : ℕ}
      {enc : Fin M → Fin n → X} {dec : (Fin n → Y) → Option (Fin M)},
      IsZeroUndetectedErrorCode W n M enc dec →
      totalSuccess W enc dec ≤ (2 : ℝ) ^ ((n : ℝ) * r) + (M : ℝ) * ρ ^ n := by
  classical
  obtain ⟨t, ht, hmgf⟩ := rowMgf_lt_exp W w hr
  let ρ := Finset.univ.sup' Finset.univ_nonempty (fun x : X =>
    rowMgf W w x t / Real.exp (t * r))
  have hρ (x : X) : rowMgf W w x t / Real.exp (t * r) ≤ ρ :=
    Finset.le_sup' (fun x => rowMgf W w x t / Real.exp (t * r)) (Finset.mem_univ x)
  have hρ₁ : ρ < 1 := by
    obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun x => rowMgf W w x t / Real.exp (t * r))
    change ρ = _ at hx
    rw [hx]
    exact (div_lt_one (Real.exp_pos _)).mpr (hmgf x)
  refine ⟨ρ, (div_nonneg (Finset.sum_nonneg (fun y _ => mul_nonneg
    (W.nonneg (Classical.arbitrary X) y) (Real.exp_pos _).le)) (Real.exp_pos _).le).trans
    (hρ (Classical.arbitrary X)), hρ₁, ?_⟩
  intro n M enc dec hcode
  let a : ℝ := n * r
  have hlow := success_below_threshold W hw hp hcode a
  have hhigh :
      (∑ p : CorrectPair W enc dec, if a < blockLogLikelihood W w (enc p.val.1) p.val.2
        then (W.power n).trans (enc p.val.1) p.val.2 else 0) ≤ (M : ℝ) * ρ ^ n := by
    calc
      _ = ∑ m : Fin M, ∑ y, if dec y = some m then
          if a < blockLogLikelihood W w (enc m) y then (W.power n).trans (enc m) y else 0
          else 0 := by
        simpa only [mul_ite, mul_one, mul_zero] using sum_supported_correct W enc dec
          (fun m y => if a < blockLogLikelihood W w (enc m) y then 1 else 0)
      _ ≤ ∑ _m : Fin M, ρ ^ n := by
        refine Finset.sum_le_sum fun m _ => le_trans ?_ (tail_le_pow W w ht hρ (enc m))
        refine Finset.sum_le_sum fun y _ => ?_
        by_cases hd : dec y = some m
        · simp [hd, a]
        · simp only [if_neg hd]
          split_ifs
          · exact (W.power n).nonneg _ _
          · exact le_rfl
      _ = _ := by simp [nsmul_eq_mul]
  have hsplit : totalSuccess W enc dec =
      (∑ p : CorrectPair W enc dec, if blockLogLikelihood W w (enc p.val.1) p.val.2 ≤ a
        then (W.power n).trans (enc p.val.1) p.val.2 else 0) +
      ∑ p : CorrectPair W enc dec, if a < blockLogLikelihood W w (enc p.val.1) p.val.2
        then (W.power n).trans (enc p.val.1) p.val.2 else 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by
      by_cases he : blockLogLikelihood W w (enc p.val.1) p.val.2 ≤ a
      · simp [he, not_lt.mpr he]
      · simp [he, lt_of_not_ge he]
  rw [hsplit]
  exact add_le_add hlow hhigh

/-- At a rate (R) above the witness cost, average success is eventually
bounded by the sum of two decaying geometric sequences. -/
theorem averageSuccess_strongConverse (W : DMC X Y) [Nonempty X] {w : Supp W → ℝ}
    (hw : InThetaBody (compatGraph W)ᶜ w) (hp : ∀ p, 0 < w p) {R : ℝ}
    (hR : witnessCost W w < R) :
    ∃ α ρ : ℝ, 0 ≤ α ∧ α < 1 ∧ 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ᶠ n : ℕ in atTop, ∀ {M : ℕ}
        {enc : Fin M → Fin n → X} {dec : (Fin n → Y) → Option (Fin M)},
        IsZeroUndetectedErrorCode W n M enc dec →
        (2 : ℝ) ^ ((n : ℝ) * R) - 1 ≤ M →
        totalSuccess W enc dec / (M : ℝ) ≤ 2 * α ^ n + ρ ^ n := by
  obtain ⟨r, hr, hrR⟩ := exists_between hR
  obtain ⟨ρ, hρ, hρ₁, hb⟩ := totalSuccess_le_exponential W hw hp hr
  let α := (2 : ℝ) ^ (r - R)
  have hα : 0 ≤ α := Real.rpow_nonneg (by norm_num) _
  have hα₁ : α < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hrR)
  have hRpos : 0 < R :=
    (rowCost_nonneg W hw hp (Classical.arbitrary X)).trans_lt
      ((rowCost_le_witnessCost W w _).trans_lt hR)
  refine ⟨α, ρ, hα, hα₁, hρ, hρ₁, ?_⟩
  filter_upwards [eventually_ge_atTop (max 1 ⌈R⁻¹⌉₊)] with n hn M enc dec hcode hM
  have hnR : 1 ≤ (n : ℝ) * R := by
    have hh : R⁻¹ ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hn))
    exact (inv_le_iff_one_le_mul₀ hRpos).mp hh
  have hn2 : (2 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R) := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hnR
  have hMh : (2 : ℝ)^((n : ℝ) * R) / 2 ≤ M := by linarith
  have hMp : (0 : ℝ) < M := by linarith
  calc
    _ ≤ ((2 : ℝ) ^ ((n : ℝ) * r) + (M : ℝ) * ρ ^ n) / M :=
      div_le_div_of_nonneg_right (hb hcode) hMp.le
    _ = (2 : ℝ)^((n : ℝ) * r) / M + ρ^n := by
      rw [add_div, mul_div_cancel_left₀ _ hMp.ne']
    _ ≤ 2 * α^n + ρ^n := by
      gcongr
      calc
        _ ≤ (2 : ℝ)^((n : ℝ) * r) / ((2 : ℝ)^((n : ℝ) * R) / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hMh
        _ = _ := by
          rw [div_div_eq_mul_div, mul_comm _ (2 : ℝ), mul_div_assoc,
            ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2), ← mul_sub, mul_comm (n : ℝ),
            Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]

/-- Every fixed rate strictly above the optimized theta value has exponentially
small average success, uniformly over strict erasures-only codes. -/
theorem thetaCirc_strongConverse (W : DMC X Y) [Nonempty X] {R : ℝ} (hR : thetaCirc W < R) :
    ∃ α ρ : ℝ, 0 ≤ α ∧ α < 1 ∧ 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ᶠ n : ℕ in atTop, ∀ {M : ℕ}
        {enc : Fin M → Fin n → X} {dec : (Fin n → Y) → Option (Fin M)},
        IsZeroUndetectedErrorCode W n M enc dec →
        (2 : ℝ) ^ ((n : ℝ) * R) - 1 ≤ M →
        totalSuccess W enc dec / (M : ℝ) ≤ 2 * α ^ n + ρ ^ n := by
  obtain ⟨z,hz,hzp⟩ := exists_positive_witness W
  have hn : {r : ℝ | ∃ w, InThetaBody (compatGraph W)ᶜ w ∧
      (∀ p, 0 < w p) ∧ witnessCost W w = r}.Nonempty := ⟨_,z,hz,hzp,rfl⟩
  obtain ⟨r, ⟨w,hw,hp,rfl⟩, hr⟩ := exists_lt_of_csInf_lt hn hR
  exact averageSuccess_strongConverse W hw hp hr

/-- The upper bound holds for the exact maximal-erasure achievability predicate. -/
theorem achievable_le_witnessCost (W : DMC X Y) [Nonempty X] {w : Supp W → ℝ}
    (hw : InThetaBody (compatGraph W)ᶜ w) (hp : ∀ p, 0 < w p) {R : ℝ}
    (hR : IsZueAchievable W R) : R ≤ witnessCost W w := by
  by_contra! hbad
  obtain ⟨α, ρ, hα, hα₁, hρ, hρ₁, hev⟩ := averageSuccess_strongConverse W hw hp hbad
  obtain ⟨N, hN⟩ := hR.2 (1/2) (by norm_num)
  have ht : Tendsto (fun n : ℕ => 2 * α^n + ρ^n) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hα hα₁).const_mul 2).add
      (tendsto_pow_atTop_nhds_zero_of_lt_one hρ hρ₁)
  obtain ⟨n, hconv, hn, hlt⟩ :=
    (hev.and ((eventually_ge_atTop N).and (ht.eventually (Iio_mem_nhds
      (by norm_num : (0 : ℝ) < 1/2))))).exists
  let M := Nat.max 1 (Nat.floor ((2 : ℝ)^((n : ℝ) * R)))
  obtain ⟨enc, dec, hcode, herr⟩ := hN n hn
  have hM : (0 : ℝ) < M := Nat.cast_pos.mpr ((Nat.zero_lt_succ 0).trans_le (le_max_left _ _))
  have hfloor : (2 : ℝ)^((n : ℝ) * R) - 1 ≤ (M : ℝ) :=
    (Nat.sub_one_lt_floor _).le.trans (Nat.cast_le.mpr (le_max_right _ _))
  have hupper := (hconv hcode hfloor).trans_lt hlt
  change totalSuccess W enc dec / (M : ℝ) < 1/2 at hupper
  rw [div_lt_iff₀ hM, totalSuccess_eq] at hupper
  have hlower : (M : ℝ) * (1/2) ≤ ∑ m : Fin M, (1 - zueMsgError W n M enc dec m) := by
    simpa [nsmul_eq_mul] using Finset.sum_le_sum (fun m (_ : m ∈ Finset.univ) =>
      (by linarith only [herr m] : (1/2 : ℝ) ≤ 1 - zueMsgError W n M enc dec m))
  linarith

/-- The compatibility-graph theta converse for the frozen operational capacity. -/
theorem zeroUndetectedErrorCapacity_le_thetaCirc (W : DMC X Y) [Nonempty X] :
    zeroUndetectedErrorCapacity W ≤ thetaCirc W := by
  have hR : ({R : ℝ | IsZueAchievable W R} : Set ℝ).Nonempty := by
    refine ⟨0, le_rfl, fun ε hε => ⟨0, fun n _ => ?_⟩⟩
    have h : Nat.max 1 (Nat.floor ((2 : ℝ)^((n : ℝ) * 0))) = 1 := by simp
    rw [h]
    refine ⟨fun _ _ => Classical.arbitrary X, fun _ => some 0, ?_, fun m => ?_⟩
    · intro m m' _ hm
      exact (hm (Subsingleton.elim m m')).elim
    · have hm : m = 0 := Subsingleton.elim _ _
      simp [zueMsgError, hm, hε.le]
  obtain ⟨w, hw, hp⟩ := exists_positive_witness W
  refine le_csInf ⟨_, w, hw, hp, rfl⟩ ?_
  rintro t ⟨z, hz, hpz, rfl⟩
  exact csSup_le hR (fun _ hr => achievable_le_witnessCost W hz hpz hr)

end InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse
