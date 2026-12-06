import InfoTheory.Solutions.PolarCodeScalingExponentSupport.ChannelDegradation
import InfoTheory.Solutions.RelayChannelSupport.ChongMotaniInequalities

/-! Bhattacharyya overlap and the low-entropy bound for products. -/

open scoped BigOperators

namespace InfoTheory.Solutions.PolarCodeScalingExponent

private theorem posteriorCellEntropy_le_overlap {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    posteriorCellEntropy a b ≤ 2 * Real.sqrt (a * b) := by
  rcases (add_nonneg ha hb).eq_or_lt with h | h
  · have ha' : a = 0 := by linarith
    have hb' : b = 0 := by linarith
    simp [ha', hb', posteriorCellEntropy]
  let q := a / (a + b)
  have hq₀ : 0 ≤ q := div_nonneg ha h.le
  have hq₁ : q ≤ 1 := (div_le_one h).mpr (le_add_of_nonneg_right hb)
  have hsq : (a + b) ^ 2 * (q * (1 - q)) = a * b := by
    dsimp [q]
    field_simp [h.ne']
    ring
  have hs : (a + b) * Real.sqrt (q * (1 - q)) = Real.sqrt (a * b) := by
    rw [← hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h.le]
  rw [posteriorCellEntropy_as_first ha hb]
  calc
    _ ≤ (a + b) * (2 * Real.sqrt (q * (1 - q))) := mul_le_mul_of_nonneg_left
      (InfoTheory.Solutions.RelayChannelSupport.ChongMotani.binaryEntropy_le_two_sqrt hq₀ hq₁) h.le
    _ = _ := by rw [mul_left_comm, hs]

namespace FiniteBMS

/-- Bhattacharyya overlap of the two output laws. -/
noncomputable def bhattacharyya (W : FiniteBMS) : ℝ :=
  ∑ y, Real.sqrt (W.channel.trans 0 y * W.channel.trans 1 y)

theorem bhattacharyya_nonneg (W : FiniteBMS) : 0 ≤ W.bhattacharyya :=
  Finset.sum_nonneg fun y _ => Real.sqrt_nonneg _

theorem bhattacharyya_le_one (W : FiniteBMS) : W.bhattacharyya ≤ 1 := by
  unfold bhattacharyya
  simp_rw [Real.sqrt_mul (W.channel.nonneg 0 _)]
  have h := Real.sum_sqrt_mul_sqrt_le Finset.univ (W.channel.nonneg 0) (W.channel.nonneg 1)
  simpa only [W.channel.sum_one, Real.sqrt_one, mul_one] using h

theorem entropy_le_bhattacharyya (W : FiniteBMS) : W.entropy ≤ W.bhattacharyya := by
  unfold entropy bhattacharyya
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ =>
    posteriorCellEntropy_le_overlap (W.channel.nonneg 0 y) (W.channel.nonneg 1 y))
    (by norm_num : 0 ≤ (1 / 2 : ℝ))).trans_eq ?_
  rw [← Finset.mul_sum]
  ring

/-- A uniform reverse comparison near the noiseless endpoint. -/
theorem bhattacharyya_sq_le_entropy_twice (W : FiniteBMS) :
    W.bhattacharyya ^ 2 ≤ 2 * W.entropy := by
  let f (y : W.Output) := min (W.channel.trans 0 y) (W.channel.trans 1 y)
  let g (y : W.Output) := max (W.channel.trans 0 y) (W.channel.trans 1 y)
  have hf (y : W.Output) : 0 ≤ f y := le_min (W.channel.nonneg 0 y) (W.channel.nonneg 1 y)
  have hg (y : W.Output) : 0 ≤ g y := (W.channel.nonneg 0 y).trans (le_max_left _ _)
  have heq (y : W.Output) :
      Real.sqrt (W.channel.trans 0 y * W.channel.trans 1 y) = Real.sqrt (f y) * Real.sqrt (g y) := by
    rw [← Real.sqrt_mul (hf y)]
    change Real.sqrt (W.channel.trans 0 y * W.channel.trans 1 y) =
      Real.sqrt (min (W.channel.trans 0 y) (W.channel.trans 1 y) *
        max (W.channel.trans 0 y) (W.channel.trans 1 y))
    rw [mul_comm (min _ _), max_mul_min]
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun y => Real.sqrt (f y))
    (fun y => Real.sqrt (g y))
  simp only [Real.sq_sqrt (hf _), Real.sq_sqrt (hg _)] at h
  simp only [bhattacharyya, heq]
  refine h.trans ?_
  have hg' : (∑ y, g y) ≤ 2 := by
    calc
      _ ≤ ∑ y, (W.channel.trans 0 y + W.channel.trans 1 y) := Finset.sum_le_sum fun y _ =>
        max_le (le_add_of_nonneg_right (W.channel.nonneg _ _)) (le_add_of_nonneg_left (W.channel.nonneg _ _))
      _ = _ := by rw [Finset.sum_add_distrib, W.channel.sum_one, W.channel.sum_one]; norm_num
  have hf' : 2 * (∑ y, f y) ≤ ∑ y, posteriorCellEntropy (W.channel.trans 0 y) (W.channel.trans 1 y) :=
    by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun y _ =>
      twice_min_le_posteriorCellEntropy (W.channel.nonneg _ _) (W.channel.nonneg _ _)
  exact (mul_le_mul_of_nonneg_left hg' (Finset.sum_nonneg fun y _ => hf y)).trans (by
    unfold entropy
    linarith)

theorem bhattacharyya_pair (W : FiniteBMS) (x z : ZMod 2) :
    (∑ y, Real.sqrt (W.channel.trans x y * W.channel.trans z y)) =
      if x = z then 1 else W.bhattacharyya := by
  rcases zmodTwo_eq_zero_or_one x with rfl | rfl <;>
    rcases zmodTwo_eq_zero_or_one z with rfl | rfl <;>
    simp only [ite_true, ite_eq_right (show (0 : ZMod 2) ≠ 1 by decide),
      ite_eq_right (show (1 : ZMod 2) ≠ 0 by decide), bhattacharyya]
  · simp_rw [← pow_two, Real.sqrt_sq (W.channel.nonneg 0 _), W.channel.sum_one]
  · exact Finset.sum_congr rfl fun y _ => by rw [mul_comm]
  · simp_rw [← pow_two, Real.sqrt_sq (W.channel.nonneg 1 _), W.channel.sum_one]

end FiniteBMS

/-- The Hamming weight of a word over the binary field. -/
def binaryWeight {Ι : Type*} [Fintype Ι] (v : Ι → ZMod 2) : ℕ :=
  (Finset.univ.filter fun i => v i ≠ 0).card

private theorem zmodTwo_add_eq_zero (x y : ZMod 2) : x + y = 0 ↔ x = y := by
  rcases zmodTwo_eq_zero_or_one x with rfl | rfl <;>
    rcases zmodTwo_eq_zero_or_one y with rfl | rfl <;> decide

/-- The overlap of two product output laws depends only on the Hamming
distance between their input words. -/
theorem bhattacharyya_product {Ι : Type*} [Fintype Ι] [DecidableEq Ι]
    (W : FiniteBMS) (u v : Ι → ZMod 2) :
    (∑ y : Ι → W.Output,
      Real.sqrt ((∏ i, W.channel.trans (u i) (y i)) * ∏ i, W.channel.trans (v i) (y i))) =
      W.bhattacharyya ^ binaryWeight (u + v) := by
  have hroot (y : Ι → W.Output) :
      Real.sqrt ((∏ i, W.channel.trans (u i) (y i)) * ∏ i, W.channel.trans (v i) (y i)) =
        ∏ i, Real.sqrt (W.channel.trans (u i) (y i) * W.channel.trans (v i) (y i)) := by
    rw [← Finset.prod_mul_distrib]
    exact Real.sqrt_prod _ fun i _ => mul_nonneg (W.channel.nonneg _ _) (W.channel.nonneg _ _)
  simp_rw [hroot]
  rw [← Fintype.prod_sum (fun i y => Real.sqrt (W.channel.trans (u i) y * W.channel.trans (v i) y))]
  simp_rw [W.bhattacharyya_pair]
  have h (i : Ι) : (if u i = v i then 1 else W.bhattacharyya) =
      if (u + v) i ≠ 0 then W.bhattacharyya else 1 := by
    simp [Pi.add_apply, zmodTwo_add_eq_zero]
  simp_rw [h]
  rw [← Finset.prod_filter, Finset.prod_const]
  rfl

run_cmd do
  for decl in [``FiniteBMS.entropy_le_bhattacharyya, ``FiniteBMS.bhattacharyya_sq_le_entropy_twice,
      ``bhattacharyya_product] do
    let extra := (← Lean.collectAxioms decl).filter
      fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.PolarCodeScalingExponent
