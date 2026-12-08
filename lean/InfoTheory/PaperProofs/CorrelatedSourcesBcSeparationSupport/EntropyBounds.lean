import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation

open Filter
open scoped Topology

/-- Private-message guarantee in terms of mutual information and conditional entropies. -/
noncomputable def privateFactor (i a b : ℝ) : ℝ :=
  (i + a + b) / (2 * i + a + b)

/-- Joint common/private guarantee in terms of mutual information and conditional entropies. -/
noncomputable def jointFactor (i a b : ℝ) : ℝ :=
  if a = 0 ∨ b = 0 then 1
  else 1 - a * b / (a + b)^2 * (1 - i^2 / ((i + a) * (i + b)))

/-- Equal-marginal lower-bound curve as a function of joint divided by marginal entropy. -/
noncomputable def separationCurve (t : ℝ) : ℝ :=
  max (t / 2) ((t^2 - 4 * t + 7) / 4)

/-- Universal constant from the two separation strategies. -/
noncomputable def separationConstant : ℝ := (3 - Real.sqrt 2) / 2

theorem separationConstant_pos : 0 < separationConstant := by
  unfold separationConstant
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]

theorem separationConstant_lt_one : separationConstant < 1 := by
  unfold separationConstant
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h : 1 < Real.sqrt 2 := by
    by_contra! hl
    nlinarith [Real.sqrt_nonneg 2, mul_nonneg (Real.sqrt_nonneg 2) (sub_nonneg.mpr hl)]
  linarith

theorem inv_separationConstant : separationConstant⁻¹ = (6 + 2 * Real.sqrt 2) / 7 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  rw [← one_div]
  apply (div_eq_iff separationConstant_pos.ne').mpr
  unfold separationConstant
  nlinarith

theorem privateFactor_eq_one_sub {i a b : ℝ} (hd : 2 * i + a + b ≠ 0) :
    privateFactor i a b = 1 - i / (2 * i + a + b) := by
  unfold privateFactor
  apply (eq_sub_iff_add_eq).mpr
  rw [← add_div]
  exact (div_eq_iff hd).mpr (by ring)

theorem jointFactor_eq_original {i a b : ℝ} (hi : 0 ≤ i) (ha : 0 < a) (hb : 0 < b) :
    jointFactor i a b =
      1 - a * b * ((i + a) * b + (i + b) * a - a * b) /
        ((i + a) * (i + b) * (a + b)^2) := by
  rw [jointFactor, ite_eq_right (not_or.mpr ⟨ha.ne', hb.ne'⟩)]
  have hsum : 0 < a + b := by positivity
  have h₁ : 0 < i + a := by positivity
  have h₂ : 0 < i + b := by positivity
  field_simp
  ring

private theorem symmetric_comparison {i a b : ℝ} (hi : 0 < i) (ha : 0 < a) (hb : 0 < b) :
    let x := i / (2 * i + a + b)
    3 / 4 + x^2 ≤ jointFactor i a b ∧
      (3 / 4 + x^2 = jointFactor i a b ↔ a = b) := by
  dsimp
  rw [jointFactor, ite_eq_right (not_or.mpr ⟨ha.ne', hb.ne'⟩)]
  let d := 2 * i + a + b
  let p := (i + a) * (i + b)
  let r := a * b / (a + b)^2
  have hd : 0 < d := by dsimp [d]; positivity
  have hp : 0 < p := by dsimp [p]; positivity
  have hs : 0 < (a + b)^2 := by positivity
  have hr : r ≤ 1 / 4 := by
    apply (div_le_iff₀ hs).mpr
    nlinarith [sq_nonneg (a - b)]
  have hr_strict (hne : a ≠ b) : r < 1 / 4 := by
    apply (div_lt_iff₀ hs).mpr
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hne)]
  have hbracket : 0 < 1 - i^2 / p := by
    apply sub_pos.mpr
    apply (div_lt_iff₀ hp).mpr
    dsimp [p]
    nlinarith [mul_pos hi ha, mul_pos hi hb, mul_pos ha hb]
  have hcompare : 4 * (i / d)^2 ≤ i^2 / p := by
    calc
      4 * (i / d)^2 = i^2 / (d^2 / 4) := by field_simp
      _ ≤ i^2 / p := by
        apply div_le_div_of_nonneg_left (sq_nonneg _) hp
        dsimp [p, d]
        nlinarith [sq_nonneg (a - b)]
  change 3 / 4 + (i / d)^2 ≤ 1 - r * (1 - i^2 / p) ∧
    (3 / 4 + (i / d)^2 = 1 - r * (1 - i^2 / p) ↔ a = b)
  have hmain : r * (1 - i^2 / p) ≤ (1 / 4) * (1 - i^2 / p) :=
    mul_le_mul_of_nonneg_right hr hbracket.le
  refine ⟨by linarith, ⟨fun he => ?_, fun he => ?_⟩⟩
  · by_contra hne
    have := mul_lt_mul_of_pos_right (hr_strict hne) hbracket
    linarith
  · subst b
    dsimp [r, p, d]
    have ha' : a ≠ 0 := ha.ne'
    have hia : i + a ≠ 0 := by positivity
    have hia' : 2 * i + a + a ≠ 0 := by positivity
    have haa : a + a ≠ 0 := by positivity
    field_simp
    ring

theorem equalMarginalFactors {h t : ℝ} (hh : 0 < h) (ht : t ∈ Set.Icc (1 : ℝ) 2) :
    max (privateFactor ((2 - t) * h) ((t - 1) * h) ((t - 1) * h))
      (jointFactor ((2 - t) * h) ((t - 1) * h) ((t - 1) * h)) = separationCurve t := by
  have hp : privateFactor ((2 - t) * h) ((t - 1) * h) ((t - 1) * h) = t / 2 := by
    unfold privateFactor
    rw [show 2 * ((2 - t) * h) + (t - 1) * h + (t - 1) * h = 2 * h by ring]
    field_simp
    ring
  rw [hp, separationCurve]
  congr 1
  rcases eq_or_lt_of_le ht.1 with h₁ | h₁
  · subst t
    norm_num [jointFactor]
  · have ha : (t - 1) * h ≠ 0 := mul_ne_zero (sub_ne_zero.mpr h₁.ne') hh.ne'
    have hb : (2 - t) * h + (t - 1) * h = h := by ring
    have hs : (t - 1) * h + (t - 1) * h ≠ 0 := by
      rw [← two_mul]
      positivity
    rw [jointFactor, ite_eq_right (not_or.mpr ⟨ha, ha⟩), hb]
    field_simp
    ring

/-- The best of the two factors has its unique minimum up to entropy scaling. -/
theorem separationConstant_le_max {i a b : ℝ}
    (hi : 0 ≤ i) (ha : 0 ≤ a) (hb : 0 ≤ b) (hh : 0 < i + a + b) :
    separationConstant ≤ max (privateFactor i a b) (jointFactor i a b) ∧
      (max (privateFactor i a b) (jointFactor i a b) = separationConstant ↔
        a = Real.sqrt 2 * i ∧ b = Real.sqrt 2 * i) := by
  have hs : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have hsp : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hbelow := separationConstant_lt_one
  rcases eq_or_lt_of_le hi with rfl | hi'
  · have hne : a + b ≠ 0 := by linarith
    have hp : privateFactor 0 a b = 1 := by simpa [privateFactor] using div_self hne
    have hlt : separationConstant < max (privateFactor 0 a b) (jointFactor 0 a b) :=
      hbelow.trans_le (hp ▸ le_max_left _ _)
    refine ⟨hlt.le, ⟨fun h => (hlt.ne h.symm).elim, ?_⟩⟩
    rintro ⟨ha', hb'⟩
    simp [ha', hb'] at hh
  by_cases hab : a = 0 ∨ b = 0
  · have hj : jointFactor i a b = 1 := ite_eq_left hab
    have hlt : separationConstant < max (privateFactor i a b) (jointFactor i a b) :=
      hbelow.trans_le (hj ▸ le_max_right _ _)
    refine ⟨hlt.le, ⟨fun h => (hlt.ne h.symm).elim, ?_⟩⟩
    rintro ⟨ha', hb'⟩
    rcases hab with hab | hab
    · exact False.elim ((mul_pos hsp hi').ne' (ha' ▸ hab))
    · exact False.elim ((mul_pos hsp hi').ne' (hb' ▸ hab))
  rw [not_or] at hab
  have ha' := lt_of_le_of_ne ha (Ne.symm hab.1)
  have hb' := lt_of_le_of_ne hb (Ne.symm hab.2)
  let x := i / (2 * i + a + b)
  let x₀ := (Real.sqrt 2 - 1) / 2
  have hx : 0 < x := by dsimp [x]; positivity
  have hx₀ : 0 < x₀ := by dsimp [x₀]; unfold separationConstant at hbelow; linarith
  have hpriv : privateFactor i a b = 1 - x := privateFactor_eq_one_sub (by positivity)
  have hc₁ : separationConstant = 1 - x₀ := by unfold separationConstant x₀; ring
  have hc₂ : separationConstant = 3 / 4 + x₀^2 := by
    dsimp [separationConstant, x₀]
    nlinarith
  have hj := symmetric_comparison hi' ha' hb'
  change 3 / 4 + x^2 ≤ jointFactor i a b ∧
    (3 / 4 + x^2 = jointFactor i a b ↔ a = b) at hj
  have hx_eq : x = x₀ ↔ a + b = 2 * Real.sqrt 2 * i := by
    have hd : 2 * i + a + b ≠ 0 := by positivity
    have hh₀ : x₀ * (2 * i + 2 * Real.sqrt 2 * i) = i := by
      dsimp [x₀]
      linear_combination i * hs
    dsimp [x]
    rw [div_eq_iff hd, ← sub_eq_zero]
    constructor
    · intro he
      have hzero : x₀ * (a + b - 2 * Real.sqrt 2 * i) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hx₀.ne')
    · intro he
      linarith [congrArg (x₀ * ·) he]
  rcases lt_trichotomy x x₀ with hl | he | hl
  · have hlt : separationConstant < privateFactor i a b := by rw [hpriv, hc₁]; linarith
    refine ⟨hlt.le.trans (le_max_left _ _), ⟨fun hh => ?_, fun hh => ?_⟩⟩
    · exact False.elim ((hlt.trans_le (le_max_left _ _)).ne hh.symm)
    · exact False.elim (hl.ne (hx_eq.mpr (by rw [hh.1, hh.2]; ring)))
  · have hr : privateFactor i a b = separationConstant := by rw [hpriv, he, ← hc₁]
    have hjl : separationConstant ≤ jointFactor i a b := by rw [hc₂, ← he]; exact hj.1
    have hsum := hx_eq.mp he
    rw [hr, max_eq_right hjl]
    refine ⟨hjl, ⟨fun h => ?_, fun h => ?_⟩⟩
    · have hab' := hj.2.mp (by rw [he, ← hc₂, h])
      constructor <;> linarith
    · rw [hc₂, ← he]
      exact (hj.2.mpr (h.1.trans h.2.symm)).symm
  · have hlt : separationConstant < jointFactor i a b := by
      rw [hc₂]
      have := mul_pos (sub_pos.mpr hl) (add_pos hx hx₀)
      linarith [show x₀^2 < x^2 by nlinarith, hj.1]
    refine ⟨hlt.le.trans (le_max_right _ _), ⟨fun hh => ?_, fun hh => ?_⟩⟩
    · exact False.elim ((hlt.trans_le (le_max_right _ _)).ne hh.symm)
    · exact False.elim (hl.ne (hx_eq.mpr (by rw [hh.1, hh.2]; ring)).symm)

private theorem jointFactor_comm (i a b : ℝ) : jointFactor i a b = jointFactor i b a := by
  simp [jointFactor, or_comm, mul_comm, add_comm]

private theorem jointLoss_le_left {i a b : ℝ} (hi : 0 ≤ i) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    1 - jointFactor i a b ≤ a / (i + a) := by
  by_cases hab : a = 0 ∨ b = 0
  · rw [jointFactor, ite_eq_left hab, sub_self]
    positivity
  have ha' := lt_of_le_of_ne ha (Ne.symm (not_or.mp hab).1)
  have hb' := lt_of_le_of_ne hb (Ne.symm (not_or.mp hab).2)
  have hia : 0 < i + a := by positivity
  have hib : 0 < i + b := by positivity
  have hab' : 0 < a + b := by positivity
  let K := (i * (a + b) + a * b) / ((i + b) * (a + b))
  have hK : K ≤ 1 := by
    apply (div_le_one (mul_pos hib hab')).mpr
    nlinarith [sq_nonneg b]
  have hloss : 1 - jointFactor i a b = (a / (i + a)) * (b / (a + b)) * K := by
    rw [jointFactor, ite_eq_right hab]
    dsimp [K]
    field_simp
    ring
  rw [hloss]
  exact (mul_le_of_le_one_right (by positivity) hK).trans
    (mul_le_of_le_one_right (by positivity) ((div_le_one hab').mpr (by linarith)))

/-- Finite deficit bound yielding the near-functional asymptotic guarantee. -/
theorem jointLoss_le_min {i a b : ℝ} (hi : 0 ≤ i) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    1 - jointFactor i a b ≤ min (a / (i + a)) (b / (i + b)) := by
  refine le_min (jointLoss_le_left hi ha hb) ?_
  rw [jointFactor_comm]
  exact jointLoss_le_left hi hb ha

/-- Any separation performance trapped between the two guarantees and one approaches one as
the normalized mutual information tends to zero. -/
theorem tendsto_one_of_mutualInformation {ι : Type*} {l : Filter ι} {i a b r : ι → ℝ}
    (hd : ∀ n, 2 * i n + a n + b n ≠ 0) (hupper : ∀ n, r n ≤ 1)
    (hlower : ∀ n, privateFactor (i n) (a n) (b n) ≤ r n)
    (h : Tendsto (fun n => i n / (2 * i n + a n + b n)) l (𝓝 0)) :
    Tendsto r l (𝓝 1) := by
  have ht : Tendsto (fun n => 1 - i n / (2 * i n + a n + b n)) l (𝓝 1) := by
    simpa using tendsto_const_nhds.sub h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds _ hupper
  intro n
  change 1 - i n / (2 * i n + a n + b n) ≤ r n
  rw [← privateFactor_eq_one_sub (hd n)]
  exact hlower n

/-- Any separation performance trapped between the joint guarantee and one approaches one
when the smaller normalized conditional entropy tends to zero. -/
theorem tendsto_one_of_conditionalEntropy {ι : Type*} {l : Filter ι} {i a b r : ι → ℝ}
    (hi : ∀ n, 0 ≤ i n) (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n)
    (hupper : ∀ n, r n ≤ 1) (hlower : ∀ n, jointFactor (i n) (a n) (b n) ≤ r n)
    (h : Tendsto (fun n => min (a n / (i n + a n)) (b n / (i n + b n))) l (𝓝 0)) :
    Tendsto r l (𝓝 1) := by
  have ht : Tendsto (fun n => 1 - min (a n / (i n + a n)) (b n / (i n + b n))) l (𝓝 1) := by
    simpa using tendsto_const_nhds.sub h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds _ hupper
  intro n
  linarith [jointLoss_le_min (hi n) (ha n) (hb n), hlower n]

theorem separationCurve_at_three_halves : separationCurve (3 / 2) = 13 / 16 := by
  norm_num [separationCurve, max_def]

end InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation
