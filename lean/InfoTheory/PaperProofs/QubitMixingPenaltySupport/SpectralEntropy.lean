import InfoTheory.Core.Entropy

/-!
# Entropy from the largest eigenvalue and the quadratic spectral moment
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.QubitMixingPenalty

private theorem mul_log_inv_le_half {u : ℝ} (hu : 0 < u) :
    u * Real.log (1 / u) ≤ 1 / 2 := by
  have h := Real.log_le_sub_one_of_pos (div_pos one_pos (mul_pos (by norm_num) hu) :
    0 < 1 / (2 * u))
  rw [show (1 / (2 * u) : ℝ) = (1 / u) / 2 by ring,
    Real.log_div (by positivity) (by norm_num)] at h
  have hm := mul_le_mul_of_nonneg_left h hu.le
  have hs : u * (1 / u / 2 - 1) = 1 / 2 - u := by field_simp
  rw [hs] at hm
  have hl := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  nlinarith [mul_nonneg hu.le (show 0 ≤ 1 - Real.log 2 by linarith)]

private theorem negPLogP_mul_log_two {x : ℝ} (hx : 0 ≤ x) :
    negPLogP x * Real.log 2 = -x * Real.log x := by
  rcases hx.eq_or_lt with h | h
  · simp [← h, negPLogP]
  · simp [negPLogP, log2, not_le_of_gt h]
    field_simp [ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2))]

/-- A distribution with mass `1 - r` at one point has the stated entropy lower
bound when its tail mass satisfies `(1-u) * θ ≤ r ≤ u ≤ 1/4`. -/
theorem entropy_of_small_tail {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (j : ι) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    {u θ : ℝ} (hu : 0 < u) (huq : u ≤ 1 / 4) (hθ : 0 ≤ θ)
    (hupper : 1 - p j ≤ u) (hlower : (1 - u) * θ ≤ 1 - p j) :
    θ * log2 (1 / u) ≤ ∑ i, negPLogP (p i) := by
  let r := 1 - p j
  let L := Real.log (1 / u)
  have hsplit (f : ι → ℝ) :
      (∑ i ∈ Finset.univ.erase j, f i) + f j = ∑ i, f i :=
    Finset.sum_erase_add _ _ (Finset.mem_univ _)
  have htail : ∑ i ∈ Finset.univ.erase j, p i = r := by
    dsimp [r]
    linarith [hsplit p]
  have hr : 0 ≤ r := by
    rw [← htail]
    exact Finset.sum_nonneg (fun i _ => hp i)
  have hL : 0 ≤ L := by
    apply Real.log_nonneg
    exact (le_div_iff₀ hu).mpr (by linarith)
  have hmain : (1 - r) * r ≤ -p j * Real.log (p j) := by
    have hpos : 0 < p j := by linarith
    have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hpos) (hp j)
    dsimp [r]
    nlinarith
  have hsmall : ∀ i ∈ Finset.univ.erase j, p i * L ≤ -p i * Real.log (p i) := by
    intro i hi
    rcases (hp i).eq_or_lt with h | h
    · simp [← h]
    have hiu : p i ≤ u := calc
      p i ≤ ∑ k ∈ Finset.univ.erase j, p k :=
        Finset.single_le_sum (fun k _ => hp k) hi
      _ = r := htail
      _ ≤ u := hupper
    have hlog := Real.log_le_log h hiu
    dsimp [L]
    rw [one_div, Real.log_inv]
    nlinarith [mul_le_mul_of_nonneg_left hlog (hp i)]
  have hentropy : r * L + (1 - r) * r ≤ ∑ i, -p i * Real.log (p i) := by
    have := Finset.sum_le_sum hsmall
    rw [← Finset.sum_mul, htail] at this
    rw [← hsplit (fun i => -p i * Real.log (p i))]
    linarith
  have hgap : (1 - u) ^ 2 - u * L ≥ 0 := by
    have := mul_log_inv_le_half hu
    have hs : 0 ≤ (1 / 4 - u) * (7 / 4 - u) :=
      mul_nonneg (by linarith) (by linarith)
    dsimp [L]
    nlinarith
  have htarget : θ * L ≤ r * L + (1 - r) * r := by
    have hr' : (1 - u) * θ ≤ r := hlower
    have h1 := mul_le_mul_of_nonneg_right hr' (show 0 ≤ 1 - u by linarith)
    have h2 := mul_le_mul_of_nonneg_right
      (show u * L ≤ (1 - u) ^ 2 by linarith) hθ
    have h3 := mul_le_mul_of_nonneg_right (show 1 - u ≤ 1 - r from by
      linarith [show r ≤ u from hupper]) hr
    have h4 := mul_le_mul_of_nonneg_right hr' hL
    calc
      θ * L = ((1 - u) * θ) * L + (u * L) * θ := by ring
      _ ≤ r * L + (1 - r) * r := by nlinarith
  have hln : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply (mul_le_mul_iff_of_pos_right hln).mp
  rw [Finset.sum_mul]
  simp_rw [negPLogP_mul_log_two (hp _)]
  calc
    (θ * log2 (1 / u)) * Real.log 2 = θ * L := by
      dsimp [log2, L]
      field_simp
    _ ≤ _ := htarget.trans hentropy

end InfoTheory.PaperProofs.QubitMixingPenalty

run_cmd do
  let result := ``InfoTheory.PaperProofs.QubitMixingPenalty.entropy_of_small_tail
  let axioms ← Lean.collectAxioms result
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "{result} depends on disallowed axioms: {extra}"
