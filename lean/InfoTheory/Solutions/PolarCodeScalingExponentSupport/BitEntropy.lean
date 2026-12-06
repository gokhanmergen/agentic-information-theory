import InfoTheory.Solutions.PolarCodeScalingExponentSupport.SCError
import InfoTheory.Known.Entropy

/-! Conditional entropy and bit risk for the exact frozen BSC likelihood. -/

open scoped BigOperators

namespace InfoTheory.Solutions.PolarCodeScalingExponent
open Problems.PolarCodeScalingExponent

private theorem bscPolarWeight_sum_one {ℓ m : ℕ} (G : Fin ℓ → Fin ℓ → ZMod 2)
    (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (u : PolarWord ℓ m) :
    ∑ y, polarBscWeight G p hp₀ hp₁ u y = 1 := by
  unfold polarBscWeight
  rw [← Fintype.prod_sum (fun (j : Fin m → Fin ℓ) (y : Bool) =>
    (bsc p hp₀ hp₁).trans (decide (polarEncode ℓ m G u j = 1)) y)]
  simp only [DMC.sum_one, Finset.prod_const_one]

theorem bitChannelLik_nonneg {ℓ m : ℕ} (hℓ : 0 < ℓ)
    (G : Fin ℓ → Fin ℓ → ZMod 2) (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (t : Fin (ℓ ^ m)) (y : PolarOutput ℓ m) (pre : Fin t.val → ZMod 2) (b : ZMod 2) :
    0 ≤ bitChannelLik ℓ m hℓ G p hp₀ hp₁ t y pre b := by
  unfold bitChannelLik
  refine Finset.sum_nonneg fun u _ => ?_
  split_ifs
  · exact polarBscWeight_nonneg G p hp₀ hp₁ u y
  · exact le_rfl

private theorem likelihood_weighted_sum {ℓ m : ℕ} (hℓ : 0 < ℓ)
    (G : Fin ℓ → Fin ℓ → ZMod 2) (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (t : Fin (ℓ ^ m)) (y : PolarOutput ℓ m)
    (f : (Fin t.val → ZMod 2) × ZMod 2 → ℝ) :
    (∑ a, bitChannelLik ℓ m hℓ G p hp₀ hp₁ t y a.1 a.2 * f a) =
      ∑ u, polarBscWeight G p hp₀ hp₁ u y * f (polarPrefix hℓ t u, u (polarIdx ℓ m hℓ t)) := by
  classical
  let out (u : PolarWord ℓ m) := (polarPrefix hℓ t u, u (polarIdx ℓ m hℓ t))
  have hrow (a : (Fin t.val → ZMod 2) × ZMod 2) :
      bitChannelLik ℓ m hℓ G p hp₀ hp₁ t y a.1 a.2 =
        ∑ u, if out u = a then polarBscWeight G p hp₀ hp₁ u y else 0 := by
    unfold bitChannelLik
    refine Finset.sum_congr rfl fun u _ => ?_
    have heq : out u = a ↔
        (∀ s : Fin t.val, u (polarIdx ℓ m hℓ ⟨s.val, s.isLt.trans t.isLt⟩) = a.1 s) ∧
          u (polarIdx ℓ m hℓ t) = a.2 := by
      rw [Prod.ext_iff, funext_iff]
      rfl
    by_cases he : out u = a
    · simp [he, heq.mp he, polarBscWeight]
    · simp [he, mt heq.mpr he]
  simp_rw [hrow, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp [out]

private theorem sum_zmod_two (f : ZMod 2 → ℝ) : ∑ b, f b = f 0 + f 1 :=
  Fin.sum_univ_two f

/-- The exact uniformly averaged SC bit error is the sum of the smaller
likelihood in each observation/prefix cell. -/
theorem polarUniformBitError_eq_min_likelihood {ℓ m : ℕ} (hℓ : 0 < ℓ)
    (G : Fin ℓ → Fin ℓ → ZMod 2) (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (t : Fin (ℓ ^ m)) :
    polarUniformBitError hℓ G p hp₀ hp₁ t =
      (1 / (Fintype.card (PolarWord ℓ m) : ℝ)) *
        ∑ y : PolarOutput ℓ m, ∑ pre : Fin t.val → ZMod 2,
          min (bitChannelLik ℓ m hℓ G p hp₀ hp₁ t y pre 0)
            (bitChannelLik ℓ m hℓ G p hp₀ hp₁ t y pre 1) := by
  classical
  unfold polarUniformBitError polarBitErrorGiven
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  let f (a : (Fin t.val → ZMod 2) × ZMod 2) : ℝ :=
    if scDecoder ℓ m hℓ G p hp₀ hp₁ t y a.1 ≠ a.2 then 1 else 0
  have h := likelihood_weighted_sum hℓ G p hp₀ hp₁ t y f
  simp only [f, mul_ite, mul_one, mul_zero] at h
  rw [← h, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun pre _ => ?_
  rw [sum_zmod_two]
  simp only [Prod.fst, Prod.snd]
  by_cases hx : bitChannelLik ℓ m hℓ G p hp₀ hp₁ t y pre 0 <
      bitChannelLik ℓ m hℓ G p hp₀ hp₁ t y pre 1
  · simp [scDecoder, hx, min_eq_left hx.le]
  · simp [scDecoder, hx, min_eq_right (le_of_not_gt hx)]

/-- The mass-weighted entropy of a binary posterior cell. -/
noncomputable def posteriorCellEntropy (a b : ℝ) : ℝ :=
  (a + b) * binaryEntropy (min a b / (a + b))

private theorem two_mul_le_binaryEntropy {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 2) :
    2 * x ≤ binaryEntropy x := by
  have hx₁ : x ≤ 1 := by linarith
  have hc := Real.strictConcave_binEntropy.concaveOn.2
    (show (0 : ℝ) ∈ Set.Icc 0 1 from ⟨le_rfl, zero_le_one⟩)
    (show (2 : ℝ)⁻¹ ∈ Set.Icc 0 1 from by constructor <;> norm_num)
    (show 0 ≤ 1 - 2 * x by linarith) (show 0 ≤ 2 * x by positivity)
    (show 1 - 2 * x + 2 * x = 1 by ring)
  rw [Real.binEntropy_zero, Real.binEntropy_two_inv] at hc
  simp only [smul_eq_mul, mul_zero, zero_add] at hc
  rw [show 2 * x * (2 : ℝ)⁻¹ = x by ring] at hc
  rw [Known.binaryEntropy_eq_binEntropy hx hx₁]
  exact (le_div_iff₀ (Real.log_pos (by norm_num))).2 hc

/-- The Bayes error in each posterior cell is bounded by half its entropy. -/
theorem twice_min_le_posteriorCellEntropy {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    2 * min a b ≤ posteriorCellEntropy a b := by
  by_cases h : a + b = 0
  · have ha' : a = 0 := by linarith
    have hb' : b = 0 := by linarith
    simp [ha', hb', posteriorCellEntropy]
  have hp : 0 < a + b := lt_of_le_of_ne (by positivity) (Ne.symm h)
  have hmass : 2 * min a b ≤ a + b := by
    linarith [min_le_left a b, min_le_right a b]
  have hq := two_mul_le_binaryEntropy (div_nonneg (le_min ha hb) hp.le)
    ((div_le_iff₀ hp).mpr (by linarith))
  have hm := mul_le_mul_of_nonneg_left hq hp.le
  unfold posteriorCellEntropy
  have he : (a + b) * (2 * (min a b / (a + b))) = 2 * min a b := by field_simp
  rw [he] at hm
  exact hm

/-- The mean conditional entropy of the frozen uniform-input bit-channel.
Each observation cell is weighted by its likelihood mass. -/
noncomputable def polarBitEntropy {ℓ m : ℕ} (hℓ : 0 < ℓ)
    (G : Fin ℓ → Fin ℓ → ZMod 2) (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (t : Fin (ℓ ^ m)) : ℝ :=
  (1 / (Fintype.card (PolarWord ℓ m) : ℝ)) *
    ∑ y : PolarOutput ℓ m, ∑ pre : Fin t.val → ZMod 2,
      posteriorCellEntropy (bitChannelLik ℓ m hℓ G p hp₀ hp₁ t y pre 0)
        (bitChannelLik ℓ m hℓ G p hp₀ hp₁ t y pre 1)

theorem polarUniformBitError_le_half_entropy {ℓ m : ℕ} (hℓ : 0 < ℓ)
    (G : Fin ℓ → Fin ℓ → ZMod 2) (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (t : Fin (ℓ ^ m)) :
    polarUniformBitError hℓ G p hp₀ hp₁ t ≤ polarBitEntropy hℓ G p hp₀ hp₁ t / 2 := by
  rw [polarUniformBitError_eq_min_likelihood, polarBitEntropy, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun pre _ => ?_
  have h := twice_min_le_posteriorCellEntropy
    (bitChannelLik_nonneg hℓ G p hp₀ hp₁ t y pre 0)
    (bitChannelLik_nonneg hℓ G p hp₀ hp₁ t y pre 1)
  linarith

theorem polarBitEntropy_mem_interval {ℓ m : ℕ} (hℓ : 0 < ℓ)
    (G : Fin ℓ → Fin ℓ → ZMod 2) (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (t : Fin (ℓ ^ m)) :
    polarBitEntropy hℓ G p hp₀ hp₁ t ∈ Set.Icc 0 1 := by
  classical
  let L := bitChannelLik ℓ m hℓ G p hp₀ hp₁ t
  have hcell (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
      0 ≤ posteriorCellEntropy a b ∧ posteriorCellEntropy a b ≤ a + b := by
    constructor
    · exact (mul_nonneg (by norm_num) (le_min ha hb)).trans (twice_min_le_posteriorCellEntropy ha hb)
    · by_cases h : a + b = 0
      · simp [posteriorCellEntropy, h]
      have hp : 0 < a + b := lt_of_le_of_ne (by positivity) (Ne.symm h)
      unfold posteriorCellEntropy
      have hq : min a b / (a + b) ≤ 1 := (div_le_one hp).mpr (by linarith [min_le_left a b])
      simpa using mul_le_mul_of_nonneg_left
        (Known.binaryEntropy_le_one (div_nonneg (le_min ha hb) hp.le) hq) hp.le
  have hsum :
      (∑ y : PolarOutput ℓ m, ∑ pre : Fin t.val → ZMod 2, (L y pre 0 + L y pre 1)) =
        (Fintype.card (PolarWord ℓ m) : ℝ) := by
    have hy (y : PolarOutput ℓ m) :
        (∑ pre : Fin t.val → ZMod 2, (L y pre 0 + L y pre 1)) =
          ∑ u, polarBscWeight G p hp₀ hp₁ u y := by
      have h := likelihood_weighted_sum hℓ G p hp₀ hp₁ t y (fun _ => 1)
      rw [Fintype.sum_prod_type] at h
      simpa only [mul_one, sum_zmod_two, L] using h
    simp_rw [hy]
    rw [Finset.sum_comm]
    simp [bscPolarWeight_sum_one]
  have hpos : 0 < (Fintype.card (PolarWord ℓ m) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  constructor
  · unfold polarBitEntropy
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun pre _ =>
      (hcell _ _ (bitChannelLik_nonneg hℓ G p hp₀ hp₁ t y pre 0)
        (bitChannelLik_nonneg hℓ G p hp₀ hp₁ t y pre 1)).1)
  · unfold polarBitEntropy
    calc
      _ ≤ (1 / (Fintype.card (PolarWord ℓ m) : ℝ)) *
          ∑ y, ∑ pre, (L y pre 0 + L y pre 1) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun pre _ =>
            (hcell _ _ (bitChannelLik_nonneg hℓ G p hp₀ hp₁ t y pre 0)
              (bitChannelLik_nonneg hℓ G p hp₀ hp₁ t y pre 1)).2) (by positivity)
      _ = _ := by rw [hsum, one_div, inv_mul_cancel₀ hpos.ne']

run_cmd do
  for decl in [``bitChannelLik_nonneg, ``polarUniformBitError_eq_min_likelihood,
      ``polarUniformBitError_le_half_entropy, ``polarBitEntropy_mem_interval] do
    let extra := (← Lean.collectAxioms decl).filter
      fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.PolarCodeScalingExponent
