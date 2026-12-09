import InfoTheory.Known.Certificates.BinarySkewSymmetricBc
import InfoTheory.Known.Certificates.BroadcastChannel

/-!
# An explicit randomized-time-division point of Marton's region on the BSSC

This module works with the frozen objects of `InfoTheory.Problems.BinarySkewSymmetricBc`
(`binarySkewSymmetricBC`, `martonInnerBound`, `bcCapacityRegion`, `bsscMartonSumRate`,
`bsscSumCapacity`). It machine-checks that **both sides of the frozen statement strictly exceed
the time-sharing value `log₂(5/4)`**, with the explicit lower bound

  `5/2 - (27/20) log₂ 3 ≈ 0.360300624 ≤ bsscMartonSumRate ≤ bsscSumCapacity`.

The point comes from randomized time division (Hajek–Pursley 1979; Geng–Jog–Nair–Wang 2013):
`W ~ Unif{0,1}`; given `W = 0`, `X ~ Bern(1/5)`, `U = X`, `V = 0`; given `W = 1`,
`X ~ Bern(4/5)`, `U = 0`, `V = X`. Its sum rate is
`h(1/4) + h(1/10)/2 - h(2/5)/2 - 1/5`, and at `a = 1/5` every `log₂ 5` term cancels, leaving
`5/2 - (27/20) log₂ 3`. The Marton optimum `0.3616428844…` is attained at the irrational
`a* = (15 - √105)/30`; the rational `a = 1/5` loses about `1.34 × 10⁻³` bits.

## Main results
* `rtd_mem_martonInnerBound` — the rate pair
  `(21/10 - (9/20) log₂ 3 - (1/2) log₂ 5, 2/5 + (1/2) log₂ 5 - (9/10) log₂ 3)` lies in the
  frozen Marton region (all five information quantities are computed exactly).
* `rtd_le_bsscMartonSumRate` — `5/2 - (27/20) log₂ 3 ≤ bsscMartonSumRate`.
* `bsscMartonSumRate_le_bsscSumCapacity` — Marton is achievable (via the Bridge Marton coding
  theorem), so the Marton side never exceeds the operational side.
* `log2_five_fourths_lt_bsscMartonSumRate`, `log2_five_fourths_lt_bsscSumCapacity` — both sides
  strictly beat time sharing; `bsscMartonSumRate_gt_036` — both are `> 0.36`.

The logarithm estimates reduce to the integer facts `3^27 · 5^20 < 2^90` and `3^135 < 2^214`.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.BsscRtdMartonPoint

open InfoTheory InfoTheory.Bridge InfoTheory.Known InfoTheory.Known.Operational
open InfoTheory.Problems.BinarySkewSymmetricBc
open InfoTheory.Known.Certificates.BinarySkewSymmetricBc (negPLogP_half
  log2_five_fourths log_two_pos sum_le_of_mem_box)
open InfoTheory.Known.Certificates.BroadcastChannel (martonInnerBound_subset_box
  martonInnerBound_subset_bcCapacityRegion')

/-! ### The randomized-time-division distribution -/

/-- `(W, U, V, X)`: `W = 0 ⇒ X ~ Bern(1/5), U = X, V = 0`; `W = 1 ⇒ X ~ Bern(4/5), U = 0, V = X`;
`W` uniform. -/
noncomputable def rtd : ProbDist (Fin 2 × Fin 2 × Fin 2 × Bool) where
  pmf := fun t =>
    if t.1 = 0 then
      (if t.2.2.1 = 0 ∧ t.2.1 = (if t.2.2.2 then 1 else 0) then
        (if t.2.2.2 then 1 / 10 else 2 / 5) else 0)
    else
      (if t.2.1 = 0 ∧ t.2.2.1 = (if t.2.2.2 then 1 else 0) then
        (if t.2.2.2 then 2 / 5 else 1 / 10) else 0)
  nonneg := fun t => by
    rcases t with ⟨w, u, v, x⟩
    fin_cases w <;> fin_cases u <;> fin_cases v <;> cases x <;> simp <;> norm_num
  sum_one := by
    simp [Fintype.sum_prod_type, Fin.sum_univ_two]
    norm_num

/-! ### `-r log₂ r` at the rationals that occur, in terms of `log₂ 3` and `log₂ 5` -/

/-- `negPLogP r = -r · ln r / ln 2` for `r > 0`. -/
lemma negPLogP_of_pos {r : ℝ} (hr : 0 < r) :
    negPLogP r = -r * (Real.log r / Real.log 2) := by
  unfold negPLogP log2
  simp only [not_le.mpr hr, ↓reduceIte]

/-- Shorthands `L₃ = log₂ 3`, `L₅ = log₂ 5`. -/
noncomputable abbrev L3 : ℝ := Real.log 3 / Real.log 2
noncomputable abbrev L5 : ℝ := Real.log 5 / Real.log 2

lemma l2 : Real.log 2 ≠ 0 := log_two_pos.ne'

lemma nl_quarter : negPLogP (1 / 4) = 1 / 2 := by
  rw [negPLogP_of_pos (by norm_num), show (1 / 4 : ℝ) = (2 ^ 2)⁻¹ by norm_num,
    Real.log_inv, Real.log_pow]
  field_simp [l2]
  ring

lemma nl_three_quarters : negPLogP (3 / 4) = 3 / 2 - 3 / 4 * L3 := by
  rw [negPLogP_of_pos (by norm_num), show (3 / 4 : ℝ) = 3 / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow]
  field_simp [l2]
  ring

lemma nl_fifth : negPLogP (1 / 5) = 1 / 5 * L5 := by
  rw [negPLogP_of_pos (by norm_num), show (1 / 5 : ℝ) = 5⁻¹ by norm_num, Real.log_inv]
  field_simp [l2]

lemma nl_two_fifths : negPLogP (2 / 5) = -(2 / 5) + 2 / 5 * L5 := by
  rw [negPLogP_of_pos (by norm_num), Real.log_div (by norm_num) (by norm_num)]
  field_simp [l2]
  ring

lemma nl_tenth : negPLogP (1 / 10) = 1 / 10 + 1 / 10 * L5 := by
  rw [negPLogP_of_pos (by norm_num), show (1 / 10 : ℝ) = (2 * 5)⁻¹ by norm_num,
    Real.log_inv, Real.log_mul (by norm_num) (by norm_num)]
  field_simp [l2]

lemma nl_three_tenths : negPLogP (3 / 10) = 3 / 10 + 3 / 10 * L5 - 3 / 10 * L3 := by
  rw [negPLogP_of_pos (by norm_num), show (3 / 10 : ℝ) = 3 / (2 * 5) by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
  field_simp [l2]
  ring

lemma nl_twentieth : negPLogP (1 / 20) = 1 / 10 + 1 / 20 * L5 := by
  rw [negPLogP_of_pos (by norm_num), show (1 / 20 : ℝ) = (2 ^ 2 * 5)⁻¹ by norm_num,
    Real.log_inv, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
  field_simp [l2]
  ring

lemma nl_nine_twentieths : negPLogP (9 / 20) = 9 / 10 + 9 / 20 * L5 - 9 / 10 * L3 := by
  rw [negPLogP_of_pos (by norm_num), show (9 / 20 : ℝ) = 3 ^ 2 / (2 ^ 2 * 5) by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
    Real.log_pow, Real.log_pow]
  field_simp [l2]
  ring

/-! ### Integer-power bounds on `log₂ 3`, `log₂ 5` -/

/-- If `a^n < 2^m` then `n · log₂ a < m`. -/
lemma lt_of_pow_lt {a : ℝ} (ha : 0 < a) {n m : ℕ} (h : a ^ n < 2 ^ m) :
    (n : ℝ) * (Real.log a / Real.log 2) < m := by
  have := Real.log_lt_log (pow_pos ha n) h
  rw [Real.log_pow, Real.log_pow] at this
  rw [← mul_div_assoc, div_lt_iff₀ log_two_pos]
  exact this

/-- If `2^m < a^n` then `m < n · log₂ a`. -/
lemma gt_of_lt_pow {a : ℝ} (_ha : 0 < a) {n m : ℕ} (h : 2 ^ m < a ^ n) :
    (m : ℝ) < n * (Real.log a / Real.log 2) := by
  have := Real.log_lt_log (by positivity) h
  rw [Real.log_pow, Real.log_pow] at this
  rw [← mul_div_assoc, lt_div_iff₀ log_two_pos]
  exact this

lemma L3_gt : 3 / 2 < L3 := by
  have := gt_of_lt_pow (a := 3) (n := 2) (m := 3) (by norm_num) (by norm_num)
  push_cast at this; linarith

lemma L3_lt : L3 < 8 / 5 := by
  have := lt_of_pow_lt (a := 3) (n := 5) (m := 8) (by norm_num) (by norm_num)
  push_cast at this; linarith

lemma L5_gt : 23 / 10 < L5 := by
  have := gt_of_lt_pow (a := 5) (n := 10) (m := 23) (by norm_num) (by norm_num)
  push_cast at this; linarith

lemma L5_lt : L5 < 7 / 3 := by
  have := lt_of_pow_lt (a := 5) (n := 3) (m := 7) (by norm_num) (by norm_num)
  push_cast at this; linarith

set_option maxRecDepth 20000 in
/-- `27 log₂ 3 + 20 log₂ 5 < 90`, from `3^27 · 5^20 < 2^90`. -/
lemma key_tsharing : 27 * L3 + 20 * L5 < 90 := by
  have h := Real.log_lt_log (by positivity)
    (show (3 : ℝ) ^ 27 * 5 ^ 20 < 2 ^ 90 by norm_num)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_pow] at h
  have e : 27 * L3 + 20 * L5 = (27 * Real.log 3 + 20 * Real.log 5) / Real.log 2 := by
    simp only [L3, L5]; field_simp [l2]
  rw [e, div_lt_iff₀ log_two_pos]
  push_cast at h; linarith

/-- `135 log₂ 3 < 214`, from `3^135 < 2^214`. -/
lemma key_036 : 135 * L3 < 214 := by
  have := lt_of_pow_lt (a := 3) (n := 135) (m := 214) (by norm_num) (by norm_num)
  push_cast at this; linarith

/-! ### The Marton point -/

/-- Receiver-1 rate `I(W,U; Y₁) = 21/10 - (9/20) log₂ 3 - (1/2) log₂ 5 ≈ 0.2258`. -/
noncomputable def rate₁ : ℝ := 21 / 10 - 9 / 20 * L3 - 1 / 2 * L5

/-- Receiver-2 rate `I(V; Y₂ | W) = 2/5 + (1/2) log₂ 5 - (9/10) log₂ 3 ≈ 0.1345`. -/
noncomputable def rate₂ : ℝ := 2 / 5 + 1 / 2 * L5 - 9 / 10 * L3

/-- The RTD sum rate `5/2 - (27/20) log₂ 3 ≈ 0.360300624`. -/
noncomputable def rtdSum : ℝ := 5 / 2 - 27 / 20 * (Real.log 3 / Real.log 2)

lemma rate_sum : rate₁ + rate₂ = rtdSum := by
  unfold rate₁ rate₂ rtdSum L3 L5; ring

/-- **The RTD rate pair lies in the frozen Marton region of the BSSC.** All five information
quantities of `rtd` are evaluated exactly; `I(U; V | W) = 0`. -/
theorem rtd_mem_martonInnerBound :
    (rate₁, rate₂) ∈ martonInnerBound binarySkewSymmetricBC := by
  have h3a := L3_gt; have h3b := L3_lt; have h5a := L5_gt; have h5b := L5_lt
  refine subset_closure ⟨?_, ?_, 2, 2, 2, rtd, ?_⟩
  · unfold rate₁; linarith
  · unfold rate₂; linarith
  simp only []
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    simp [mutualInfo, condMutualInfo, shannonEntropy, ProbDist.map, ProbDist.fst,
      ProbDist.snd, rtd, binarySkewSymmetricBC, Fintype.sum_prod_type, Fin.sum_univ_two]
    norm_num
    rw [Bridge.negPLogP_zero]
    simp only [negPLogP_half, nl_quarter, nl_three_quarters, nl_fifth, nl_two_fifths,
      nl_tenth, nl_three_tenths, nl_twentieth, nl_nine_twentieths]
    simp only [rate₁, rate₂]
    linarith

/-- **Lower bound on the frozen Marton sum rate:** `5/2 - (27/20) log₂ 3 ≤ bsscMartonSumRate`. -/
theorem rtd_le_bsscMartonSumRate : rtdSum ≤ bsscMartonSumRate := by
  unfold bsscMartonSumRate
  refine le_csSup ⟨2 * log2 (5 / 4), fun s hs => ?_⟩ ⟨(rate₁, rate₂), ?_, ?_⟩
  · obtain ⟨p, hp, rfl⟩ := hs
    exact sum_le_of_mem_box (martonInnerBound_subset_box _ hp)
  · exact rtd_mem_martonInnerBound
  · exact rate_sum.symm

/-- **Marton's sum rate never exceeds the operational sum capacity** (Bridge Marton coding
theorem), so the Statement is equivalent to `bsscSumCapacity ≤ bsscMartonSumRate`. -/
theorem bsscMartonSumRate_le_bsscSumCapacity : bsscMartonSumRate ≤ bsscSumCapacity := by
  unfold bsscMartonSumRate bsscSumCapacity
  have hne : ({s : ℝ | ∃ p ∈ martonInnerBound binarySkewSymmetricBC, s = p.1 + p.2}).Nonempty :=
    ⟨_, (rate₁, rate₂), rtd_mem_martonInnerBound, rfl⟩
  refine csSup_le hne (fun s hs => ?_)
  obtain ⟨p, hp, rfl⟩ := hs
  refine le_csSup ⟨2 * log2 (5 / 4), fun s hs => ?_⟩
    ⟨p, martonInnerBound_subset_bcCapacityRegion' _ hp, rfl⟩
  obtain ⟨q, hq, rfl⟩ := hs
  exact sum_le_of_mem_box (bcCapacityRegion_subset_Icc_prod_Icc _ hq)

theorem statement_iff_capacity_le : Statement ↔ bsscSumCapacity ≤ bsscMartonSumRate :=
  ⟨fun h => h.le, fun h => le_antisymm h bsscMartonSumRate_le_bsscSumCapacity⟩

theorem rtd_le_bsscSumCapacity : rtdSum ≤ bsscSumCapacity :=
  rtd_le_bsscMartonSumRate.trans bsscMartonSumRate_le_bsscSumCapacity

/-- `log₂(5/4) < 5/2 - (27/20) log₂ 3`. -/
theorem log2_five_fourths_lt_rtdSum : log2 (5 / 4) < rtdSum := by
  have k := key_tsharing
  rw [log2_five_fourths]
  unfold rtdSum
  simp only [L3, L5] at k
  have e : (Real.log 5 - 2 * Real.log 2) / Real.log 2 = Real.log 5 / Real.log 2 - 2 := by
    field_simp [l2]
  rw [e]; linarith

/-- `0.36 < 5/2 - (27/20) log₂ 3`. -/
theorem rtdSum_gt_036 : (36 / 100 : ℝ) < rtdSum := by
  have k := key_036
  unfold rtdSum; simp only [L3] at k; linarith

/-- **Marton strictly beats time sharing on the BSSC** (frozen objects). -/
theorem log2_five_fourths_lt_bsscMartonSumRate : log2 (5 / 4) < bsscMartonSumRate :=
  log2_five_fourths_lt_rtdSum.trans_le rtd_le_bsscMartonSumRate

/-- **The operational sum capacity strictly beats time sharing on the BSSC.** -/
theorem log2_five_fourths_lt_bsscSumCapacity : log2 (5 / 4) < bsscSumCapacity :=
  log2_five_fourths_lt_rtdSum.trans_le rtd_le_bsscSumCapacity

/-- Both sides of the frozen statement exceed `0.36`. -/
theorem bsscMartonSumRate_gt_036 :
    (36 / 100 : ℝ) < bsscMartonSumRate ∧ (36 / 100 : ℝ) < bsscSumCapacity :=
  ⟨rtdSum_gt_036.trans_le rtd_le_bsscMartonSumRate, rtdSum_gt_036.trans_le rtd_le_bsscSumCapacity⟩

end InfoTheory.PaperProofs.BsscRtdMartonPoint

run_cmd do
  for result in [
      ``InfoTheory.PaperProofs.BsscRtdMartonPoint.rtd_mem_martonInnerBound,
      ``InfoTheory.PaperProofs.BsscRtdMartonPoint.rtd_le_bsscMartonSumRate,
      ``InfoTheory.PaperProofs.BsscRtdMartonPoint.bsscMartonSumRate_le_bsscSumCapacity,
      ``InfoTheory.PaperProofs.BsscRtdMartonPoint.statement_iff_capacity_le,
      ``InfoTheory.PaperProofs.BsscRtdMartonPoint.rtd_le_bsscSumCapacity,
      ``InfoTheory.PaperProofs.BsscRtdMartonPoint.log2_five_fourths_lt_bsscMartonSumRate,
      ``InfoTheory.PaperProofs.BsscRtdMartonPoint.log2_five_fourths_lt_bsscSumCapacity,
      ``InfoTheory.PaperProofs.BsscRtdMartonPoint.bsscMartonSumRate_gt_036] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
