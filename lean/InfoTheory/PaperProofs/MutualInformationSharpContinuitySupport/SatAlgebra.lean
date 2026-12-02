import InfoTheory.PaperProofs.MutualInformationSharpContinuitySupport.Sharpness

/-!
# Real-variable lemmas behind the saturation thresholds (paper, Theorem 4)

* `sum_sq_le_floor_fract`: for `tᵢ ∈ [0,1]`, `∑ tᵢ² ≤ ⌊S⌋ + {S}²` with `S = ∑ tᵢ`
  (the value of the convex maximization `f_d` at its extreme points).
* `affine_gap`: `(2m+1)(k + θ²) ≤ (k + θ)² + m(m+1)` for integers `k ≥ 0`, `m`, `θ ∈ [0,1]`
  (eq. (affine-gap)).
* `quad_box_bound`: for `tᵢ ∈ [0,1]` and `m : ℕ`, `(2m+1) ∑ tᵢ² ≤ (∑ tᵢ)² + m(m+1)`.
* `floorFract_mono`: `S ↦ ⌊S⌋ + {S}²` is nondecreasing.
* `cmi_mi_gap`: the closed form (cmi-mi-gap) of `ε*_MI - ε*_CMI`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.MutualInformationSharpContinuity

/-- `g(x) = x(1-x)`: `g({S + t}) ≤ g({S}) + g(t)` for `t ∈ [0, 1]`. -/
lemma fract_step (S t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Int.fract (S + t) * (1 - Int.fract (S + t)) ≤
      Int.fract S * (1 - Int.fract S) + t * (1 - t) := by
  set a := Int.fract S with ha
  have ha0 : 0 ≤ a := Int.fract_nonneg S
  have ha1 : a < 1 := Int.fract_lt_one S
  have hS : S = ⌊S⌋ + a := (Int.floor_add_fract S).symm
  by_cases hlt : a + t < 1
  · have hf : Int.fract (S + t) = a + t := by
      rw [Int.fract_eq_iff]
      refine ⟨by linarith, hlt, ⌊S⌋, ?_⟩
      linarith [Int.floor_add_fract S]
    rw [hf]; nlinarith
  · push_neg at hlt
    have hf : Int.fract (S + t) = a + t - 1 := by
      rw [Int.fract_eq_iff]
      refine ⟨by linarith, by linarith, ⌊S⌋ + 1, ?_⟩
      push_cast; linarith [Int.floor_add_fract S]
    rw [hf]; nlinarith

lemma sum_g_ge {ι : Type*} (t : ι → ℝ) (ht : ∀ i, 0 ≤ t i ∧ t i ≤ 1) (s : Finset ι) :
    Int.fract (∑ i ∈ s, t i) * (1 - Int.fract (∑ i ∈ s, t i)) ≤
      ∑ i ∈ s, t i * (1 - t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, add_comm (t j)]
    have := fract_step (∑ i ∈ s, t i) (t j) (ht j).1 (ht j).2
    linarith

/-- `∑ tᵢ² ≤ ⌊S⌋ + {S}²` for `tᵢ ∈ [0, 1]`. -/
lemma sum_sq_le_floor_fract {ι : Type*} [Fintype ι] (t : ι → ℝ) (ht : ∀ i, 0 ≤ t i ∧ t i ≤ 1) :
    ∑ i, t i ^ 2 ≤ ⌊∑ i, t i⌋ + Int.fract (∑ i, t i) ^ 2 := by
  have hg := sum_g_ge t ht Finset.univ
  have h1 : ∑ i, t i ^ 2 = ∑ i, t i - ∑ i, t i * (1 - t i) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  have h2 := Int.floor_add_fract (∑ i, t i)
  rw [h1]
  nlinarith

lemma int_consec_nonneg (j : ℤ) : (0 : ℝ) ≤ (j : ℝ) * ((j : ℝ) - 1) := by
  rcases le_or_gt j 0 with h | h
  · have : (j : ℝ) ≤ 0 := by exact_mod_cast h
    nlinarith
  · have : (1 : ℝ) ≤ j := by exact_mod_cast h
    nlinarith

/-- eq. (affine-gap): `(2m+1)(k + θ²) ≤ (k + θ)² + m(m+1)` for integers `k, m` and `θ ∈ [0, 1]`,
`m ≥ 0`. -/
lemma affine_gap (k m : ℤ) (hm : 0 ≤ m) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    (2 * (m : ℝ) + 1) * ((k : ℝ) + θ ^ 2) ≤ ((k : ℝ) + θ) ^ 2 + (m : ℝ) * ((m : ℝ) + 1) := by
  have hmR : (0 : ℝ) ≤ m := by exact_mod_cast hm
  have v0 := int_consec_nonneg (k - m)
  have v1 := int_consec_nonneg (k - m + 1)
  push_cast at v0 v1
  -- value(θ) = 2mθ(1-θ) + (1-θ) v0 + θ v1
  have key : ((k : ℝ) + θ) ^ 2 + (m : ℝ) * ((m : ℝ) + 1) - (2 * (m : ℝ) + 1) * ((k : ℝ) + θ ^ 2) =
      2 * m * θ * (1 - θ) + (1 - θ) * (((k : ℝ) - m) * ((k : ℝ) - m - 1)) +
        θ * (((k : ℝ) - m + 1) * ((k : ℝ) - m + 1 - 1)) := by ring
  have : 0 ≤ 2 * (m : ℝ) * θ * (1 - θ) := by
    have := mul_nonneg h0 (sub_nonneg.mpr h1); nlinarith
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) v0, mul_nonneg h0 v1]

/-- For `tᵢ ∈ [0,1]` and `m : ℕ`: `(2m+1) ∑ tᵢ² ≤ (∑ tᵢ)² + m(m+1)`. -/
lemma quad_box_bound {ι : Type*} [Fintype ι] (t : ι → ℝ) (ht : ∀ i, 0 ≤ t i ∧ t i ≤ 1) (m : ℕ) :
    (2 * (m : ℝ) + 1) * ∑ i, t i ^ 2 ≤ (∑ i, t i) ^ 2 + (m : ℝ) * ((m : ℝ) + 1) := by
  have h1 := sum_sq_le_floor_fract t ht
  have h2 := affine_gap ⌊∑ i, t i⌋ (m : ℤ) (by positivity) (θ := Int.fract (∑ i, t i))
    (Int.fract_nonneg _) (Int.fract_lt_one _).le
  rw [Int.floor_add_fract] at h2
  push_cast at h2
  have hm : (0 : ℝ) ≤ 2 * (m : ℝ) + 1 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 hm]

/-- `F(S) = ⌊S⌋ + {S}²` is nondecreasing. -/
lemma floorFract_mono {S S' : ℝ} (h : S ≤ S') :
    (⌊S⌋ : ℝ) + Int.fract S ^ 2 ≤ (⌊S'⌋ : ℝ) + Int.fract S' ^ 2 := by
  have hf := Int.floor_le_floor h
  rcases eq_or_lt_of_le hf with he | hlt
  · have h1 : Int.fract S ≤ Int.fract S' := by
      unfold Int.fract; rw [he]; linarith
    rw [he]
    nlinarith [Int.fract_nonneg S]
  · have hlt' : (⌊S⌋ : ℝ) + 1 ≤ ⌊S'⌋ := by exact_mod_cast hlt
    have := Int.fract_lt_one S
    nlinarith [Int.fract_nonneg S, Int.fract_nonneg S', sq_nonneg (Int.fract S')]

/-- The MI saturation overlap: `f_d(1) = m/d + (1 - m/√d)²` with `m = ⌊√d⌋`. -/
noncomputable def epsMI (d : ℕ) : ℝ :=
  1 - (⌊Real.sqrt d⌋₊ : ℝ) / d - (1 - (⌊Real.sqrt d⌋₊ : ℝ) / Real.sqrt d) ^ 2

/-- The CMI saturation threshold `1 - (d + m² + m)/(d(2m+1))`. -/
noncomputable def epsCMI (d : ℕ) : ℝ :=
  1 - ((d : ℝ) + (⌊Real.sqrt d⌋₊ : ℝ) ^ 2 + ⌊Real.sqrt d⌋₊) / ((d : ℝ) * (2 * ⌊Real.sqrt d⌋₊ + 1))

/-- **Theorem 4, eq. (cmi-mi-gap)**: `ε*_MI(d) - ε*_CMI(d) = 2m(√d - m)(m + 1 - √d)/(d(2m+1))`,
which is `≥ 0`, and `= 0` iff `√d = m`. -/
theorem cmi_mi_gap {d : ℕ} (hd : 1 ≤ d) :
    epsMI d - epsCMI d =
      2 * (⌊Real.sqrt d⌋₊ : ℝ) * (Real.sqrt d - ⌊Real.sqrt d⌋₊) * (⌊Real.sqrt d⌋₊ + 1 - Real.sqrt d) /
        ((d : ℝ) * (2 * ⌊Real.sqrt d⌋₊ + 1)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hs : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd0.le
  have hs0 : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd0
  unfold epsMI epsCMI
  set s := Real.sqrt (d : ℝ) with hsdef
  set m : ℝ := (⌊s⌋₊ : ℝ)
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  rw [← hs]
  field_simp
  ring

lemma cmi_mi_gap_nonneg {d : ℕ} (hd : 1 ≤ d) : 0 ≤ epsMI d - epsCMI d := by
  rw [cmi_mi_gap hd]
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hs0 : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
  have h1 : (⌊Real.sqrt d⌋₊ : ℝ) ≤ Real.sqrt d := Nat.floor_le hs0
  have h2 : Real.sqrt d < ⌊Real.sqrt d⌋₊ + 1 := Nat.lt_floor_add_one _
  apply div_nonneg
  · have := Nat.cast_nonneg (α := ℝ) ⌊Real.sqrt d⌋₊
    have a := mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * ⌊Real.sqrt d⌋₊)
      (sub_nonneg.mpr h1)) (by linarith : (0 : ℝ) ≤ ⌊Real.sqrt d⌋₊ + 1 - Real.sqrt d)
    simpa [mul_assoc] using a
  · positivity

/-- Strict separation `ε*_CMI(d) < ε*_MI(d)` iff `d` is not a perfect square (for `d ≥ 2`). -/
lemma cmi_mi_gap_pos_iff {d : ℕ} (hd : 2 ≤ d) :
    epsCMI d < epsMI d ↔ ¬ ∃ n : ℕ, n * n = d := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hs0 : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
  have h1 : (⌊Real.sqrt d⌋₊ : ℝ) ≤ Real.sqrt d := Nat.floor_le hs0
  have h2 : Real.sqrt d < ⌊Real.sqrt d⌋₊ + 1 := Nat.lt_floor_add_one _
  have hm1 : (1 : ℝ) ≤ ⌊Real.sqrt d⌋₊ := by
    have : (1 : ℝ) ≤ Real.sqrt d := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt (by exact_mod_cast (show 1 ≤ d by omega))
    exact_mod_cast Nat.le_floor (by exact_mod_cast this)
  rw [← sub_pos, cmi_mi_gap (by omega)]
  constructor
  · intro hpos ⟨n, hn⟩
    have hsq : Real.sqrt d = n := by
      rw [← hn]; push_cast; exact Real.sqrt_mul_self (Nat.cast_nonneg n)
    rw [hsq, Nat.floor_natCast, sub_self, mul_zero, zero_mul, zero_div] at hpos
    exact lt_irrefl _ hpos
  · intro hns
    have hne : (⌊Real.sqrt d⌋₊ : ℝ) ≠ Real.sqrt d := by
      intro he
      apply hns
      refine ⟨⌊Real.sqrt d⌋₊, ?_⟩
      have : ((⌊Real.sqrt d⌋₊ * ⌊Real.sqrt d⌋₊ : ℕ) : ℝ) = (d : ℝ) := by
        push_cast; rw [he]; exact Real.mul_self_sqrt hd0.le
      exact_mod_cast this
    have hlt : (⌊Real.sqrt d⌋₊ : ℝ) < Real.sqrt d := lt_of_le_of_ne h1 hne
    apply div_pos
    · have := mul_pos (mul_pos (by linarith : (0 : ℝ) < 2 * ⌊Real.sqrt d⌋₊)
        (sub_pos.mpr hlt)) (by linarith : (0 : ℝ) < ⌊Real.sqrt d⌋₊ + 1 - Real.sqrt d)
      simpa [mul_assoc] using this
    · positivity

end InfoTheory.PaperProofs.MutualInformationSharpContinuity
