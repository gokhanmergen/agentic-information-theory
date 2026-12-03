import InfoTheory.Solutions.PrimitiveRelayChannelBscSupport.Maj3Disproof

/-! The operational three-repetition majority witness in Theorem 4(a). -/

open InfoTheory InfoTheory.Problems.PrimitiveRelayChannelBsc
open InfoTheory.Solutions.PrimitiveRelayChannelBscSupport

namespace InfoTheory.PaperProofs.PrimitiveBscRelay

/-- Both inequalities of the three-repetition majority rate in Theorem 4(a).
The rate is normalized by three physical channel uses per repeated bit. -/
theorem majority_three_rate {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    let q := 3 * p^2 * (1-p) + p^3
    let r := (q^2 + (1-q)^2) * (1 - binaryEntropy (q^2 / (q^2 + (1-q)^2))) / 3
    let k := 1-2*q
    let capacity := primitiveBscRelayCapacity p p hp0.le (by linarith) hp0.le (by linarith) (1/3)
    k^2 / (3 * (1+k^2) * Real.log 2) ≤ r ∧ r ≤ capacity := by
  dsimp only
  set q := 3 * p^2 * (1-p) + p^3
  have hp' : 0 < 1-p := by linarith
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := by
    have h : 0 < (1-p)^2 * (1+2*p) := by positivity
    dsimp [q]
    nlinarith only [h]
  have hrate := maj3_rate_le_primitiveBscRelayCapacity p hp0.le (show p ≤ 1 by linarith) hq0.le hq1.le
  change (bscRelayBroadcast q q hq0.le hq1.le hq0.le hq1.le).mutualInfo ProbDist.uniform / 3 ≤ _ at hrate
  have hpin := div_le_div_of_nonneg_right (bscRelayBroadcast_mutualInfo_uniform_ge hq0 hq1)
    (show (0 : ℝ) ≤ 3 by norm_num)
  rw [bscRelayBroadcast_mutualInfo_uniform hq0 hq1] at hrate hpin
  constructor
  · rw [div_div] at hpin
    convert hpin using 1
    congr 1
    ring
  · exact hrate

/-- Finite analytic reduction of the three-letter witness at the printed parameters.
The entropy expression on the left is evaluated by exact-rational log enclosures. -/
theorem majority_three_gap_of_entropy_gap :
    let p := witnessP
    let q := witnessQ
    let h0 := witnessP_pos.le
    let h1 : p ≤ 1 := by unfold p witnessP; norm_num
    (q^2 + (1-q)^2) * (1 - binaryEntropy (q^2 / (q^2 + (1-q)^2))) / 3 -
      (1 - binaryEntropy p + 1/1203) ≤
      primitiveBscRelayCapacity p p h0 h1 h0 h1 (1/3) -
        primitiveBscCFRateConcave p p h0 h1 h0 h1 (1/3) := by
  dsimp only
  have hk : (1 - 2*witnessP)^3 + (1 - 2*witnessP)^2 ≤ 1 := by
    unfold witnessP
    norm_num
  have hcf := primitiveBscCFRateConcave_le_tangent witnessP_pos witnessP_lt_half hk
    (show (0:ℝ) ≤ 1/3 by norm_num)
  have hrate := (majority_three_rate witnessP_pos witnessP_lt_half).2
  change _ ≤ primitiveBscRelayCapacity witnessP witnessP _ _ _ _ _ at hrate
  have hSlope : ((1-2*witnessP)^2 / (1+(1-2*witnessP)^2)) * (1/3) = 1/1203 := by
    unfold witnessP
    norm_num
  rw [hSlope] at hcf
  exact sub_le_sub hrate hcf

/-- The rational-arithmetic separation at the same witness, in bits per physical use. -/
theorem majority_three_rational_gap :
    let p := witnessP
    let h0 := witnessP_pos.le
    let h1 : p ≤ 1 := by unfold p witnessP; norm_num
    (3997 / 100000000 : ℝ) <
      primitiveBscRelayCapacity p p h0 h1 h0 h1 (1/3) -
        primitiveBscCFRateConcave p p h0 h1 h0 h1 (1/3) := by
  dsimp only
  have hk : (1 - 2*witnessP)^3 + (1 - 2*witnessP)^2 ≤ 1 := by
    unfold witnessP
    norm_num
  have hcf := primitiveBscCFRateConcave_le_tangent witnessP_pos witnessP_lt_half hk
    (show (0:ℝ) ≤ 1/3 by norm_num)
  have hrate := (majority_three_rate witnessP_pos witnessP_lt_half).1.trans
    (majority_three_rate witnessP_pos witnessP_lt_half).2
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog' : Real.log 2 < 7/10 := Real.log_two_lt_d9.trans (by norm_num)
  have hu := one_sub_binaryEntropy_le (show 1/4 ≤ witnessP by unfold witnessP; norm_num)
    (show witnessP ≤ 3/4 by unfold witnessP; norm_num)
  let L := Real.log 2
  have hu' : (1 - binaryEntropy witnessP) * L ≤ 801 / 640000 := by
    have hb := (le_div_iff₀ (show 0 < 2 * Real.log 2 by positivity)).mp hu
    unfold witnessP at hb ⊢
    norm_num only at hb
    change _ * Real.log 2 ≤ _
    nlinarith only [hb]
  have hs : ((1-2*witnessP)^2 / (1+(1-2*witnessP)^2)) * (1/3) = 1/1203 := by
    unfold witnessP
    norm_num
  have hq : (1 - 2 * witnessQ)^2 / (3 * (1+(1 - 2 * witnessQ)^2) * L) * L =
      1437601 / 772312803 := by
    rw [div_mul_eq_mul_div, mul_comm (3 * (1 + (1 - 2 * witnessQ)^2)) L]
    rw [mul_comm ((1 - 2 * witnessQ)^2) L, mul_div_mul_left _ _ (show L ≠ 0 from hlog.ne')]
    unfold witnessQ witnessP
    norm_num
  have hl : (3997 / 100000000 + 1/1203) * L + 801/640000 <
      (1437601 / 772312803 : ℝ) := by
    calc
      _ ≤ ((3997 / 100000000 + 1/1203) * (7/10) + 801/640000 : ℝ) := by
        exact add_le_add (mul_le_mul_of_nonneg_left hlog'.le
          (show (0 : ℝ) ≤ 3997 / 100000000 + 1/1203 by norm_num)) le_rfl
      _ < _ := by norm_num
  have hcf' := mul_le_mul_of_nonneg_right hcf hlog.le
  rw [hs] at hcf'
  have hrate' := mul_le_mul_of_nonneg_right hrate hlog.le
  change (1 - 2 * witnessQ)^2 / (3 * (1+(1 - 2 * witnessQ)^2) * L) * L ≤ _ at hrate'
  rw [hq] at hrate'
  apply lt_of_mul_lt_mul_right _ hlog.le
  change (3997 / 100000000) * L < _
  simp only [L] at hl hu' hcf' hrate' ⊢
  linarith only [hl, hu', hcf', hrate']

end InfoTheory.PaperProofs.PrimitiveBscRelay
