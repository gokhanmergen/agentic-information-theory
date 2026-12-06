import InfoTheory.Solutions.DnaStorageUnorderedChannelSupport.OrderedDeletionPacking
import InfoTheory.Solutions.DnaStorageUnorderedChannelSupport.IndexedRates
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Ordered deletion achievability from fixed-block likelihood packing
-/

open scoped BigOperators Topology
open Filter

namespace InfoTheory.Solutions.DnaStorageUnorderedChannel

open Bridge

private theorem log_partition_cost_eventually (e : ℝ) (he : 0 < e) :
    ∀ᶠ b : ℕ in atTop, 0 < b ∧ log2 ((b : ℝ) + 1) < (b : ℝ) * e := by
  have ht : Tendsto (fun b : ℕ => (b : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop _ tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun b : ℕ => log2 ((b : ℝ) + 1) / (b : ℝ)) atTop (𝓝 0) := by
    convert (Real.tendsto_pow_logb_div_mul_add_atTop (b := (2 : ℝ)) 1 (-1) 1 (by norm_num)).comp ht using 1
    funext b
    simp [Real.logb, log2]
  filter_upwards [eventually_ge_atTop (1 : ℕ), (tendsto_order.1 hl).2 _ he] with b hb hlog
  have hb' : 0 < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  exact ⟨by omega, by simpa only [mul_comm e] using (div_lt_iff₀ hb').mp hlog⟩

set_option maxHeartbeats 600000 in
/-- Every strictly subcapacity nonnegative rate is achievable on the
ordered deletion channel, in maximal error and at every large length. -/
theorem orderedDeletionRate_lt_capacity {d r : ℝ} (hd₀ : 0 ≤ d) (hd₁ : d ≤ 1)
    (hr₀ : 0 ≤ r) (hr : r < binaryDeletionCapacity d) :
    OrderedDeletionRate d r := by
  let C := binaryDeletionCapacity d
  let s := (C - r) / 2
  have hs : 0 < s := by dsimp [s]; linarith
  obtain ⟨b, hb, hlog⟩ := (log_partition_cost_eventually (s / 4) (by positivity)).exists
  let W := deletionDMC d hd₀ hd₁ b
  have hsup : (b : ℝ) * (r + s) < W.capacity := by
    change _ < (deletionDMC d hd₀ hd₁ b).capacity
    rw [deletionDMC_capacity]
    have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
    have hcap := (le_div_iff₀ hb').mp (Known.binaryDeletionCapacity_le_maxMI_div d hb)
    have hlt : r + s < C := by dsimp [s]; linarith
    have hmul := mul_lt_mul_of_pos_left hlt hb'
    rw [mul_comm (b : ℝ) C] at hmul
    exact hmul.trans_le hcap
  obtain ⟨_, ⟨P, rfl⟩, hP⟩ := (lt_csSup_iff (Known.capacity_set_bddAbove W)
    (Known.capacity_set_nonempty W)).mp hsup
  let δ := (b : ℝ) * s / 12
  have hδ : 0 < δ := by
    have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
    dsimp [δ]
    positivity
  let I := W.mutualInfo P - 3 * δ
  let e := I - (b : ℝ) * r - log2 ((b : ℝ) + 1)
  have he : 0 < e := by
    dsimp [e, I, δ]
    nlinarith
  let A := 2 * ((b : ℝ) + 1) * (2 : ℝ) ^ ((b : ℝ) * r)
  have hA : 0 < A := by dsimp [A]; positivity
  intro ε hε
  obtain ⟨t₀, ht₀⟩ := joint_aep_prob_tendsto_one (W.joint P) hδ (show 0 < ε / 4 by positivity)
  obtain ⟨t₁, ht₁⟩ := eventually_atTop.1
    (Known.CostConstrainedCoding.eventually_two_rpow_neg_le he (show 0 < ε / (4 * A) by positivity))
  refine ⟨b * max t₀ t₁, fun L hL K hK hKR => ?_⟩
  let t := L / b
  let m := L % b
  have hm : m < b := Nat.mod_lt L hb
  have hlen : blockLength b m t = L := by
    rw [blockLength_eq, Nat.mul_comm, Nat.add_comm]
    exact Nat.mod_add_div L b
  have ht : max t₀ t₁ ≤ t := by
    apply (Nat.le_div_iff_mul_le hb).2
    simpa only [Nat.mul_comm] using hL
  have haep : 1 - ∑ xy ∈ jointTypicalSet (W.joint P) t δ,
      (jointIidDist (W.joint P) t).pmf xy ≤ ε / 4 := by
    have hh := ht₀ t ((le_max_left _ _).trans ht)
    linarith
  have hLl : (L : ℝ) ≤ (t : ℝ) * b + b := by
    have hh : L ≤ t * b + b := by have := blockLength_eq b m t; omega
    exact_mod_cast hh
  have hKe : (K : ℝ) ≤ (2 : ℝ) ^ ((t : ℝ) * (b : ℝ) * r + (b : ℝ) * r) := by
    apply hKR.trans
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith [mul_le_mul_of_nonneg_right hLl hr₀]
  have hBb : (0 : ℝ) < (b : ℝ) + 1 := by positivity
  have hBe : ((b : ℝ) + 1) = (2 : ℝ) ^ log2 ((b : ℝ) + 1) := by
    rw [Real.rpow_def_of_pos (by norm_num), log2, mul_comm,
      div_mul_cancel₀ _ (Real.log_pos (by norm_num)).ne', Real.exp_log hBb]
  have hvolume : ((b : ℝ) + 1) ^ (t + 1) =
      ((b : ℝ) + 1) * (2 : ℝ) ^ ((t : ℝ) * log2 ((b : ℝ) + 1)) := by
    rw [pow_succ, mul_comm]
    congr 1
    rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast, ← hBe]
  have hsmall : (2 * (K : ℝ)) * ((b : ℝ) + 1) ^ (t + 1) * ((2 : ℝ) ^ ((t : ℝ) * I))⁻¹ ≤ ε / 4 := by
    calc
      _ ≤ (2 * (2 : ℝ) ^ ((t : ℝ) * (b : ℝ) * r + (b : ℝ) * r)) *
          ((b : ℝ) + 1) ^ (t + 1) * ((2 : ℝ) ^ ((t : ℝ) * I))⁻¹ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKe (by norm_num)) (by positivity))
          (by positivity)
      _ = A * (2 : ℝ) ^ (-((t : ℝ) * e)) := by
        rw [hvolume, ← Real.rpow_neg (by norm_num), Real.rpow_add (by norm_num)]
        dsimp [A, e]
        have hmul :
            (2 : ℝ) ^ ((t : ℝ) * b * r) * (2 : ℝ) ^ ((t : ℝ) * log2 ((b : ℝ) + 1)) *
              (2 : ℝ) ^ (-((t : ℝ) * I)) =
            (2 : ℝ) ^ (-((t : ℝ) * (I - (b : ℝ) * r - log2 ((b : ℝ) + 1)))) := by
          rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
          congr 1
          ring
        rw [← hmul]
        ring
      _ ≤ _ := by
        have hh := ht₁ t ((le_max_right _ _).trans ht)
        have h := mul_le_mul_of_nonneg_left hh hA.le
        refine h.trans_eq ?_
        field_simp
  apply exists_ordered_partition_code hd₀ hd₁ hlen hm.le hK P hε haep
  push_cast
  change 2 * (ε / 4 + 2 * (K : ℝ) * ((b : ℝ) + 1) ^ (t + 1) *
    ((2 : ℝ) ^ ((t : ℝ) * I))⁻¹) ≤ ε
  linarith

run_cmd do
  let decl := ``orderedDeletionRate_lt_capacity
  let extra := (← Lean.collectAxioms decl).filter
    fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.DnaStorageUnorderedChannel
