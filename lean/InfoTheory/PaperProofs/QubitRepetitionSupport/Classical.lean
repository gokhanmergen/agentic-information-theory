import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Real.Sqrt

open scoped BigOperators
open Finset

namespace InfoTheory.PaperProofs.QubitRepetition

/-- Probability of a particular bit of Bernoulli noise. -/
noncomputable def noiseBit (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

/-- Probability of a particular independent Bernoulli noise word. -/
noncomputable def noiseWord (p : ℝ) {n : ℕ} (w : Fin n → Bool) : ℝ :=
  ∏ i, noiseBit p (w i)

/-- Bitwise complement of a binary word. -/
def flipWord {n : ℕ} (w : Fin n → Bool) : Fin n → Bool := fun i => !(w i)

theorem noiseWord_nonneg {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    {n : ℕ} (w : Fin n → Bool) : 0 ≤ noiseWord p w := by
  apply Finset.prod_nonneg
  intro i _
  cases w i <;> simp [noiseBit, hp, sub_nonneg.mpr hp']

theorem noiseWord_pos {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    {n : ℕ} (w : Fin n → Bool) : 0 < noiseWord p w := by
  apply Finset.prod_pos
  intro i _
  cases w i <;> simp [noiseBit, hp, sub_pos.mpr hp']

theorem sum_noiseWord (p : ℝ) (n : ℕ) :
    ∑ w : Fin n → Bool, noiseWord p w = 1 := by
  unfold noiseWord
  rw [← Fintype.prod_sum]
  simp [noiseBit]

/-- Output law for a fair bit sent repeatedly through a binary symmetric channel. -/
noncomputable def received (p : ℝ) {n : ℕ} (w : Fin n → Bool) : ℝ :=
  (noiseWord p w + noiseWord p (flipWord w)) / 2

/-- The Bayes error mass attached to a particular received word, with a fair prior. -/
noncomputable def errorMass (p : ℝ) {n : ℕ} (w : Fin n → Bool) : ℝ :=
  min (noiseWord p w) (noiseWord p (flipWord w)) / 2

theorem sum_received (p : ℝ) (n : ℕ) :
    ∑ w : Fin n → Bool, received p w = 1 := by
  let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
    ⟨flipWord, flipWord, by intro w; funext i; simp [flipWord],
      by intro w; funext i; simp [flipWord]⟩
  have h : (∑ w : Fin n → Bool, noiseWord p (flipWord w)) =
      ∑ w : Fin n → Bool, noiseWord p w := e.sum_comp (noiseWord p)
  simp only [received, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib, h, sum_noiseWord]
  norm_num

private theorem min_le_sqrt_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    min a b ≤ Real.sqrt (a * b) := by
  apply (Real.le_sqrt (le_min ha hb) (mul_nonneg ha hb)).2
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, sq]
    exact mul_le_mul_of_nonneg_left hab ha
  · rw [min_eq_right hba, sq, mul_comm a b]
    exact mul_le_mul_of_nonneg_left hba hb

/-- A Bhattacharyya bound on the error probability of optimal decoding. -/
theorem errorMass_sum_le {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (n : ℕ) :
    (∑ w : Fin n → Bool, errorMass p w) ≤ (2 * Real.sqrt (p * (1 - p))) ^ n / 2 := by
  have h : ∀ w : Fin n → Bool, noiseWord p w * noiseWord p (flipWord w) =
      (p * (1 - p)) ^ n := by
    intro w
    simp only [noiseWord, ← Finset.prod_mul_distrib]
    rw [show (∏ i, noiseBit p (w i) * noiseBit p (flipWord w i)) =
        ∏ _ : Fin n, p * (1 - p) by
      apply Finset.prod_congr rfl
      intro i _
      cases h : w i <;> simp [noiseBit, flipWord, h, mul_comm]]
    simp
  calc
    (∑ w : Fin n → Bool, errorMass p w) ≤
        ∑ _w : Fin n → Bool, Real.sqrt ((p * (1 - p))^n) / 2 := by
      apply Finset.sum_le_sum
      intro w _
      exact div_le_div_of_nonneg_right (by
        rw [← h w]
        exact min_le_sqrt_mul (noiseWord_nonneg hp hp' w)
          (noiseWord_nonneg hp hp' (flipWord w))) (by norm_num)
    _ = _ := by
      have hsqrt (x : ℝ) (hx : 0 ≤ x) (k : ℕ) : Real.sqrt (x^k) = Real.sqrt x ^ k := by
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ' x, Real.sqrt_mul hx, ih, pow_succ']
      rw [hsqrt _ (mul_nonneg hp (sub_nonneg.mpr hp'))]
      simp [mul_pow, mul_div_assoc]

private theorem sqrt_one_sub_le_exp (x : ℝ) :
    Real.sqrt (1 - x) ≤ Real.exp (-x / 2) := by
  apply (Real.sqrt_le_left (Real.exp_nonneg _)).2
  rw [sq, ← Real.exp_add, show -x / 2 + -x / 2 = -x by ring]
  linarith only [Real.add_one_le_exp (-x)]

/-- Exponential error bound for crossover probability 1/2 - δ. -/
theorem repetition_error_le {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 2) (n : ℕ) :
    (∑ w : Fin n → Bool, errorMass (1 / 2 - δ) w) ≤
      Real.exp (-2 * (n : ℝ) * δ^2) / 2 := by
  have hp : 0 ≤ 1 / 2 - δ := by linarith
  have hp' : 0 ≤ 1 - (1 / 2 - δ) := by linarith
  have hs : 2 * Real.sqrt ((1 / 2 - δ) * (1 - (1 / 2 - δ))) =
      Real.sqrt (1 - 4 * δ^2) := by
    rw [show 1 - 4 * δ^2 = 4 * ((1 / 2 - δ) * (1 - (1 / 2 - δ))) by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hbase : 2 * Real.sqrt ((1 / 2 - δ) * (1 - (1 / 2 - δ))) ≤
      Real.exp (-2 * δ^2) := by
    rw [hs, show -2 * δ^2 = -(4 * δ^2) / 2 by ring]
    exact sqrt_one_sub_le_exp _
  refine (errorMass_sum_le hp (by linarith) n).trans ?_
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [← show (n : ℝ) * (-2 * δ^2) = -2 * (n : ℝ) * δ^2 by ring, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) hbase _

/-- The conditional entropy in nats of the fair repeated bit given its received word. -/
noncomputable def conditionalEntropy (p : ℝ) (n : ℕ) : ℝ :=
  ∑ w : Fin n → Bool, received p w *
    Real.binEntropy (noiseWord p w / (noiseWord p w + noiseWord p (flipWord w)))

theorem conditionalEntropy_le {p : ℝ} (hp : 0 < p) (hp' : p < 1) (n : ℕ) :
    conditionalEntropy p n ≤ Real.binEntropy (∑ w : Fin n → Bool, errorMass p w) := by
  let err := fun w : Fin n → Bool => min (noiseWord p w) (noiseWord p (flipWord w)) /
    (noiseWord p w + noiseWord p (flipWord w))
  have hpos : ∀ w : Fin n → Bool, 0 < noiseWord p w + noiseWord p (flipWord w) :=
    fun w => add_pos (noiseWord_pos hp hp' w) (noiseWord_pos hp hp' (flipWord w))
  have hmem : ∀ w, err w ∈ Set.Icc (0 : ℝ) 1 := by
    intro w
    constructor
    · exact div_nonneg (le_min (noiseWord_pos hp hp' w).le
        (noiseWord_pos hp hp' (flipWord w)).le) (hpos w).le
    · apply (div_le_one (hpos w)).2
      exact (min_le_left _ _).trans (le_add_of_nonneg_right (noiseWord_pos hp hp' (flipWord w)).le)
  have hs := Real.strictConcave_binEntropy.concaveOn.le_map_sum
    (t := (univ : Finset (Fin n → Bool))) (w := received p) (p := err)
    (fun w _ => by unfold received; positivity [hpos w]) (sum_received p n)
    (fun w _ => hmem w)
  simp only [smul_eq_mul] at hs
  have hprod (w : Fin n → Bool) : received p w * err w = errorMass p w := by
    unfold received err errorMass
    field_simp [(hpos w).ne']
  simp_rw [hprod] at hs
  refine le_trans ?_ hs
  apply Finset.sum_le_sum
  intro w _
  apply le_of_eq
  congr 1
  unfold err
  rcases le_total (noiseWord p w) (noiseWord p (flipWord w)) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, ← Real.binEntropy_one_sub]
    congr 1
    field_simp [(hpos w).ne']
    ring

private theorem binEntropy_le {x : ℝ} (hx' : x < 1) :
    Real.binEntropy x ≤ x * (1 - Real.log x) := by
  have h := Real.one_sub_inv_le_log_of_pos (show 0 < 1 - x by linarith)
  have hmul := mul_le_mul_of_nonneg_left h (show 0 ≤ 1 - x by linarith)
  have hCancel : (1 - x) * ((1 - x)⁻¹) = 1 := mul_inv_cancel₀ (by linarith)
  rw [mul_sub, mul_one, hCancel] at hmul
  rw [Real.binEntropy, Real.log_inv, Real.log_inv]
  linarith

theorem binEntropy_small_sum {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ 1 / 100)
    (hb : 0 ≤ b) (hbb : b ≤ 1 / 9) :
    Real.binEntropy a + Real.binEntropy b ≤ 2 * Real.log 2 / 3 := by
  have hlog₁ : Real.log 100 ≤ 7 * Real.log 2 := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 100)
      (by norm_num : (100 : ℝ) ≤ 2 ^ 7)
    simpa only [Real.log_pow, Nat.cast_ofNat] using h
  have hlog₂ : Real.log 9 ≤ 10 / 3 * Real.log 2 := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 9 ^ 3)
      (by norm_num : (9 : ℝ)^3 ≤ 2^10)
    rw [Real.log_pow, Real.log_pow] at h
    norm_num at h
    linarith
  have h₁ := binEntropy_le (by norm_num : (1 / 100 : ℝ) < 1)
  have h₂ := binEntropy_le (by norm_num : (1 / 9 : ℝ) < 1)
  rw [one_div, Real.log_inv] at h₁ h₂
  have hm := Real.binEntropy_strictMonoOn.monotoneOn
  have h₁' := hm (show a ∈ Set.Icc (0 : ℝ) 2⁻¹ from ⟨ha, hab.trans (by norm_num)⟩)
    (show (1 / 100 : ℝ) ∈ Set.Icc (0 : ℝ) 2⁻¹ by norm_num) hab
  have h₂' := hm (show b ∈ Set.Icc (0 : ℝ) 2⁻¹ from ⟨hb, hbb.trans (by norm_num)⟩)
    (show (1 / 9 : ℝ) ∈ Set.Icc (0 : ℝ) 2⁻¹ by norm_num) hbb
  linarith only [Real.log_two_gt_d9, h₁, h₂, h₁', h₂', hlog₁, hlog₂]

end InfoTheory.PaperProofs.QubitRepetition

run_cmd do
  for result in #[``InfoTheory.PaperProofs.QubitRepetition.repetition_error_le,
      ``InfoTheory.PaperProofs.QubitRepetition.conditionalEntropy_le,
      ``InfoTheory.PaperProofs.QubitRepetition.binEntropy_small_sum] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
