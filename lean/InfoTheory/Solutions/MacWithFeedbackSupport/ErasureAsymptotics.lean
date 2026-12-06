import InfoTheory.Solutions.MacWithFeedbackSupport.ErasureRegionLower
import Mathlib.Analysis.SpecificLimits.Basic

namespace InfoTheory.Solutions.MacWithFeedbackSupport

open Filter
open scoped Topology
open InfoTheory.Problems.MacWithFeedback (coverLeungKLetterRegion)

private theorem retainedProbability_add_loss (m k : ℕ) :
    retainedProbability m k +
      ((1 / 2 : ℝ)^k * ((Finset.univ.filter
        (fun s : Finset (Fin k) => s.card < m)).card : ℝ)) = 1 := by
  have hcard := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Finset (Fin k))))
    (fun s => m ≤ s.card)
  simp only [not_le, Finset.card_univ, Fintype.card_finset, Fintype.card_fin] at hcard
  have hc : ((Finset.univ.filter (fun s : Finset (Fin k) => m ≤ s.card)).card : ℝ) +
      ((Finset.univ.filter (fun s : Finset (Fin k) => s.card < m)).card : ℝ) = (2 : ℝ)^k := by
    exact_mod_cast hcard
  rw [retainedProbability, ← mul_add, hc, ← mul_pow]
  norm_num

private theorem retainedProbability_le_one (m k : ℕ) : retainedProbability m k ≤ 1 := by
  have h := retainedProbability_add_loss m k
  have hp : 0 ≤ (1 / 2 : ℝ)^k *
      ((Finset.univ.filter (fun s : Finset (Fin k) => s.card < m)).card : ℝ) := by positivity
  linarith only [h, hp]

private theorem retainedProbability_ge_of_tail {m k : ℕ} (h : (2 : ℝ) * m < k) :
    1 - (k : ℝ) / ((k : ℝ) - 2 * m)^2 ≤ retainedProbability m k := by
  linarith only [retainedProbability_add_loss m k, half_mask_lower_tail h]

private theorem retainedProbability_tendsto (m L : ℕ) (hm : 0 < m) :
    Tendsto (fun n : ℕ => retainedProbability (L * (m * (n + 1))) ((2 * L + 1) * (m * (n + 1))))
      atTop (𝓝 1) := by
  let C : ℝ := (2 * (L : ℝ) + 1) / m
  have hl : Tendsto (fun n : ℕ => 1 - C * (1 / ((n : ℝ) + 1))) atTop (𝓝 (1 : ℝ)) := by
    simpa only [mul_zero, sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul C)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds ?_ ?_
  · intro n
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have he : (2 : ℝ) * ((L * (m * (n + 1)) : ℕ) : ℝ) <
        (((2 * L + 1) * (m * (n + 1)) : ℕ) : ℝ) := by
      push_cast
      nlinarith only [mul_pos hmR hn]
    refine le_trans ?_ (retainedProbability_ge_of_tail he)
    apply sub_le_sub_left
    dsimp [C]
    push_cast
    rw [show (2 * (L : ℝ) + 1) * (m * ((n : ℝ) + 1)) -
        2 * (L * (m * ((n : ℝ) + 1))) = m * ((n : ℝ) + 1) by ring]
    apply le_of_eq
    field_simp
    <;> ring
  · exact fun n => retainedProbability_le_one _ _

/-- The strategy-level lower inclusion, Chebyshev's inequality and closure transfer
half a base rate pair whenever that pair persists at all positive multiples of its
horizon. The containing region may be the operational feedback region. -/
theorem half_rate_mem_of_divisibility (W : MACChannel (Fin 2) (Fin 2) (Fin 2))
    {T : Set (ℝ × ℝ)} (hT : IsClosed T)
    (hV : ∀ k > 0, coverLeungKLetterRegion k (thinBinary W (1 / 2) (by norm_num) (by norm_num)) ⊆ T)
    {m : ℕ} (hm : 0 < m) {r : ℝ × ℝ}
    (hdiv : ∀ n > 0, r ∈ coverLeungKLetterRegion (n * m) W) :
    (r.1 / 2, r.2 / 2) ∈ T := by
  have hL (L : ℕ) (hL : 0 < L) :
      ((L : ℝ) / (2 * L + 1) * r.1, (L : ℝ) / (2 * L + 1) * r.2) ∈ T := by
    let c := (L : ℝ) / (2 * L + 1)
    let seq (n : ℕ) := retainedProbability (L * (m * (n + 1))) ((2 * L + 1) * (m * (n + 1)))
    have hlim : Tendsto seq atTop (𝓝 1) := retainedProbability_tendsto m L hm
    have ht : Tendsto (fun n => (seq n * c * r.1, seq n * c * r.2)) atTop
        (𝓝 (c * r.1, c * r.2)) := by
      simpa only [one_mul] using
        ((hlim.mul_const c).mul_const r.1).prodMk_nhds ((hlim.mul_const c).mul_const r.2)
    apply hT.mem_of_tendsto ht
    filter_upwards [] with n
    let M := L * (m * (n + 1))
    let K := (2 * L + 1) * (m * (n + 1))
    have hM : 0 < M := by dsimp [M]; positivity
    have hK : 0 < K := by dsimp [K]; positivity
    have hmem : r ∈ coverLeungKLetterRegion M W := by
      rw [show M = (L * (n + 1)) * m by dsimp [M]; ring]
      exact hdiv _ (by positivity)
    have hfrac : (M : ℝ) / K = c := by
      dsimp [M, K, c]
      push_cast
      have hmR : (0 : ℝ) < m := by exact_mod_cast hm
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hL' : (0 : ℝ) ≤ L := by positivity
      field_simp
    simpa only [hfrac] using hV K hK (half_region_retained_lower W hM hK hmem)
  have hj : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / (2 * ((n : ℝ) + 1) + 1)) atTop
      (𝓝 (1 / 2 : ℝ)) := by
    have hsmall : Tendsto (fun n : ℕ => 1 / (2 * ((n : ℝ) + 1) + 1)) atTop (𝓝 (0 : ℝ)) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        tendsto_one_div_add_atTop_nhds_zero_nat (fun n => by positivity) ?_
      intro n
      exact one_div_le_one_div_of_le (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hrew (n : ℕ) : ((n : ℝ) + 1) / (2 * ((n : ℝ) + 1) + 1) =
        1 / 2 - (1 / 2) * (1 / (2 * ((n : ℝ) + 1) + 1)) := by
      have h : 0 < 2 * ((n : ℝ) + 1) + 1 := by positivity
      field_simp
      <;> ring
    have hsub := (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub (hsmall.const_mul (1 / 2))
    simpa only [mul_zero, sub_zero] using hsub.congr (fun n => (hrew n).symm)
  have ht : Tendsto (fun n : ℕ =>
      ((((n : ℝ) + 1) / (2 * ((n : ℝ) + 1) + 1)) * r.1,
       (((n : ℝ) + 1) / (2 * ((n : ℝ) + 1) + 1)) * r.2)) atTop
      (𝓝 ((1 / 2 : ℝ) * r.1, (1 / 2 : ℝ) * r.2)) :=
    (hj.mul_const r.1).prodMk_nhds (hj.mul_const r.2)
  have hmem := hT.mem_of_tendsto ht (Eventually.of_forall fun n => by
    simpa only [Nat.cast_add, Nat.cast_one] using hL (n + 1) (Nat.succ_pos _))
  convert hmem using 2 <;> ring

end InfoTheory.Solutions.MacWithFeedbackSupport

open Lean Elab Command in
run_cmd do
  let decl := ``InfoTheory.Solutions.MacWithFeedbackSupport.half_rate_mem_of_divisibility
  for ax in ← collectAxioms decl do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError m!"{decl} depends on non-standard axiom {ax}"
