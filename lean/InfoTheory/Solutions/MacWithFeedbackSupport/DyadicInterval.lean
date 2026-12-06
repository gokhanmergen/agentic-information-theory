import InfoTheory.Solutions.MacWithFeedbackSupport.DyadicLog

open scoped BigOperators

namespace InfoTheory.Solutions.MacWithFeedbackSupport

/-- Closed interval with signed integer endpoints on the grid of denominator `dyadicScale`. -/
structure DyadicInterval where
  lower : ℤ
  upper : ℤ

namespace DyadicInterval

def encloses (I : DyadicInterval) (x : ℝ) : Prop :=
  (I.lower : ℝ) ≤ (dyadicScale : ℝ) * x ∧ (dyadicScale : ℝ) * x ≤ (I.upper : ℝ)

def zero : DyadicInterval := ⟨0, 0⟩

def one : DyadicInterval := ⟨dyadicScale, dyadicScale⟩

def add (I J : DyadicInterval) : DyadicInterval :=
  ⟨I.lower + J.lower, I.upper + J.upper⟩

def neg (I : DyadicInterval) : DyadicInterval :=
  ⟨-I.upper, -I.lower⟩

def sub (I J : DyadicInterval) : DyadicInterval := I.add J.neg

/-- Multiply by the nonnegative fraction `n/d`, rounding both endpoints outwards. -/
def scale (I : DyadicInterval) (n d : ℕ) : DyadicInterval :=
  ⟨I.lower * n / d, -((-I.upper * n) / d)⟩

def fraction (n d : ℕ) : DyadicInterval := one.scale n d

def log₂ (n d : ℕ) : DyadicInterval :=
  ⟨(scaledLog2Bounds n d).1, (scaledLog2Bounds n d).2⟩

def entropyTerm (n d : ℕ) : DyadicInterval :=
  if n = 0 then zero else (log₂ n d).neg.scale n d

def sum {A : Type*} [Fintype A] (I : A → DyadicInterval) : DyadicInterval :=
  ⟨∑ a, (I a).lower, ∑ a, (I a).upper⟩

theorem zero_sound : zero.encloses 0 := by simp [zero, encloses]

theorem one_sound : one.encloses 1 := by simp [one, encloses]

theorem add_sound {I J : DyadicInterval} {x y : ℝ} (hI : I.encloses x) (hJ : J.encloses y) :
    (I.add J).encloses (x + y) := by
  unfold add encloses at *
  push_cast
  rw [mul_add]
  exact ⟨add_le_add hI.1 hJ.1, add_le_add hI.2 hJ.2⟩

theorem neg_sound {I : DyadicInterval} {x : ℝ} (hI : I.encloses x) :
    I.neg.encloses (-x) := by
  unfold neg encloses at *
  push_cast
  rw [mul_neg]
  exact ⟨neg_le_neg hI.2, neg_le_neg hI.1⟩

theorem sub_sound {I J : DyadicInterval} {x y : ℝ} (hI : I.encloses x) (hJ : J.encloses y) :
    (I.sub J).encloses (x - y) := by
  rw [sub_eq_add_neg]
  exact add_sound hI (neg_sound hJ)

private theorem int_floor_le (a b : ℤ) (hb : 0 < b) :
    ((a / b : ℤ) : ℝ) ≤ (a : ℝ) / b := by
  rw [le_div_iff₀ (by exact_mod_cast hb : (0 : ℝ) < b)]
  exact_mod_cast (Int.ediv_mul_le a hb.ne')

theorem scale_sound {I : DyadicInterval} {x : ℝ} (hI : I.encloses x) {n d : ℕ} (hd : 0 < d) :
    (I.scale n d).encloses (x * ((n : ℝ) / d)) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hdz : (0 : ℤ) < d := by exact_mod_cast hd
  have hflo := int_floor_le (I.lower * n) d hdz
  have hfhi := neg_le_neg (int_floor_le (-I.upper * n) d hdz)
  have hl := mul_le_mul_of_nonneg_right hI.1 (show (0 : ℝ) ≤ (n : ℝ) / d by positivity)
  have hh := mul_le_mul_of_nonneg_right hI.2 (show (0 : ℝ) ≤ (n : ℝ) / d by positivity)
  simp only [encloses, scale]
  push_cast [Int.cast_neg] at hflo hfhi ⊢
  rw [← mul_assoc]
  exact ⟨hflo.trans (by simpa only [mul_div_assoc] using hl),
    hh.trans (by simpa only [neg_mul, neg_div, neg_neg, mul_div_assoc] using hfhi)⟩

theorem fraction_sound (n : ℕ) {d : ℕ} (hd : 0 < d) :
    (fraction n d).encloses ((n : ℝ) / d) := by
  simpa only [fraction, one_mul] using scale_sound (n := n) one_sound hd

theorem log₂_sound {n d : ℕ} (hn : 0 < n) (hnd : n ≤ d) :
    (log₂ n d).encloses (log2 ((n : ℝ) / d)) :=
  scaledLog2Bounds_sound hn hnd

theorem entropyTerm_sound {n d : ℕ} (hd : 0 < d) (hn : n ≤ d) :
    (entropyTerm n d).encloses (negPLogP ((n : ℝ) / d)) := by
  by_cases h : n = 0
  · subst n
    simpa [entropyTerm, negPLogP] using zero_sound
  · have hp : 0 < (n : ℝ) / d := div_pos (by exact_mod_cast Nat.pos_of_ne_zero h)
      (by exact_mod_cast hd)
    rw [entropyTerm, ite_eq_right h, negPLogP, ite_eq_right (not_le.mpr hp)]
    rw [neg_mul_comm]
    simpa only [mul_comm] using scale_sound (n := n)
      (neg_sound (log₂_sound (Nat.pos_of_ne_zero h) hn)) hd

theorem sum_sound {A : Type*} [Fintype A] {I : A → DyadicInterval} {x : A → ℝ}
    (h : ∀ a, (I a).encloses (x a)) : (sum I).encloses (∑ a, x a) := by
  unfold encloses sum
  push_cast
  rw [Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun a _ => (h a).1, Finset.sum_le_sum fun a _ => (h a).2⟩

theorem upper_sound {I : DyadicInterval} {x : ℝ} (h : I.encloses x) :
    x ≤ (I.upper : ℝ) / dyadicScale :=
  (le_div_iff₀ (by exact_mod_cast dyadicScale_pos)).2 (by simpa [mul_comm] using h.2)

theorem lower_sound {I : DyadicInterval} {x : ℝ} (h : I.encloses x) :
    (I.lower : ℝ) / dyadicScale ≤ x :=
  (div_le_iff₀ (by exact_mod_cast dyadicScale_pos)).2 (by simpa [mul_comm] using h.1)

end DyadicInterval
end InfoTheory.Solutions.MacWithFeedbackSupport

open Lean Elab Command in
run_cmd do
  for decl in [``InfoTheory.Solutions.MacWithFeedbackSupport.DyadicInterval.entropyTerm_sound,
      ``InfoTheory.Solutions.MacWithFeedbackSupport.DyadicInterval.add_sound,
      ``InfoTheory.Solutions.MacWithFeedbackSupport.DyadicInterval.sub_sound,
      ``InfoTheory.Solutions.MacWithFeedbackSupport.DyadicInterval.sum_sound,
      ``InfoTheory.Solutions.MacWithFeedbackSupport.DyadicInterval.lower_sound,
      ``InfoTheory.Solutions.MacWithFeedbackSupport.DyadicInterval.upper_sound] do
    for ax in ← collectAxioms decl do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError m!"{decl} depends on non-standard axiom {ax}"
