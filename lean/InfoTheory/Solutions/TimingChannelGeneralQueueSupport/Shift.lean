import InfoTheory.Known.Certificates.TimingChannelGeneralQueue
import Mathlib.MeasureTheory.Group.Integral

namespace InfoTheory.Solutions.TimingChannelGeneralQueueSupport

open MeasureTheory
open InfoTheory.Problems.TimingChannelGeneralQueue
open InfoTheory.Known.Certificates.TimingChannelGeneralQueue

/-- An additive service delay is equivalent on each finite trace to
shifting the zero-based arrival and departure epochs by adjacent offsets. -/
theorem lindleyDepartures_indexShift {n : ℕ} (a s : Fin n → ℝ) (c : ℝ) (i : Fin n) :
    lindleyDepartures n (fun j => a j + (j.val : ℝ) * c) (fun j => s j + c) i =
      lindleyDepartures n a s i + ((i.val : ℝ) + 1) * c := by
  obtain ⟨k, hk⟩ := i
  induction k with
  | zero =>
      rw [lindleyDepartures_zero, lindleyDepartures_zero]
      simp
      ring
  | succ k ih =>
      rw [lindleyDepartures_succ _ _ k hk, lindleyDepartures_succ a s k hk, ih (by omega)]
      simp only [Nat.cast_succ]
      rw [max_add_add_right]
      ring

theorem lastDeparture_indexShift (n : ℕ) (a s : Fin n → ℝ) (c : ℝ) :
    lastDeparture n (fun j => a j + (j.val : ℝ) * c) (fun j => s j + c) =
      lastDeparture n a s + (n : ℝ) * c := by
  unfold lastDeparture
  split_ifs with hn
  · rw [lindleyDepartures_indexShift, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    ring
  · have hz : n = 0 := by omega
    simp [hz]

/-- The nonnegative prefix maximum of the arrival epochs, computed by a
queue with zero service times. -/
def orderedArrivals {n : ℕ} (a : Fin n → ℝ) : Fin n → ℝ :=
  lindleyDepartures n a fun _ => 0

theorem orderedArrivals_nonnegative {n : ℕ} (a : Fin n → ℝ) (i : Fin n) :
    0 ≤ orderedArrivals a i := by
  obtain ⟨k, hk⟩ := i
  induction k with
  | zero =>
      simp [orderedArrivals, lindleyDepartures_zero]
  | succ k ih =>
      unfold orderedArrivals
      rw [lindleyDepartures_succ a _ k hk, add_zero]
      exact (ih (by omega)).trans (le_max_right _ _)

theorem orderedArrivals_monotone {n : ℕ} (a : Fin n → ℝ) : Monotone (orderedArrivals a) := by
  cases n with
  | zero => intro i; exact Fin.elim0 i
  | succ n =>
      rw [Fin.monotone_iff_le_succ]
      intro i
      exact lindleyDepartures_mono a (fun _ => 0) (fun _ => le_rfl) (i.val) (by omega)

theorem orderedArrivals_le_lindleyDepartures {n : ℕ} (a s : Fin n → ℝ)
    (hs : ∀ i, 0 ≤ s i) (i : Fin n) : orderedArrivals a i ≤ lindleyDepartures n a s i := by
  unfold orderedArrivals
  obtain ⟨k, hk⟩ := i
  induction k with
  | zero =>
      rw [lindleyDepartures_zero, lindleyDepartures_zero]
      exact add_le_add le_rfl (hs ⟨0, hk⟩)
  | succ k ih =>
      rw [lindleyDepartures_succ _ _ k hk, lindleyDepartures_succ a s k hk]
      exact add_le_add (max_le_max le_rfl (ih (by omega))) (hs ⟨k + 1, hk⟩)

/-- Repairing arbitrary real arrival epochs by the nonnegative prefix maximum
does not change departures when service times are nonnegative. -/
theorem lindleyDepartures_orderedArrivals {n : ℕ} (a s : Fin n → ℝ)
    (hs : ∀ i, 0 ≤ s i) (i : Fin n) :
    lindleyDepartures n (orderedArrivals a) s i = lindleyDepartures n a s i := by
  obtain ⟨k, hk⟩ := i
  induction k with
  | zero =>
      rw [lindleyDepartures_zero, lindleyDepartures_zero]
      simp [orderedArrivals, lindleyDepartures_zero]
  | succ k ih =>
      rw [lindleyDepartures_succ _ _ k hk, lindleyDepartures_succ a s k hk, ih (by omega)]
      have hb := orderedArrivals_le_lindleyDepartures a s hs ⟨k, by omega⟩
      unfold orderedArrivals at *
      rw [lindleyDepartures_succ a _ k hk, add_zero, max_assoc, max_eq_right hb]

/-- A shifted queue can also be run as an unshifted queue with valid emission
epochs by taking the nonnegative prefix maximum after subtracting index offsets. -/
theorem lindleyDepartures_indexUnshift {n : ℕ} (a s : Fin n → ℝ)
    (hs : ∀ i, 0 ≤ s i) (c : ℝ) (i : Fin n) :
    lindleyDepartures n a (fun j => s j + c) i =
      lindleyDepartures n (orderedArrivals (fun j => a j - (j.val : ℝ) * c)) s i +
        ((i.val : ℝ) + 1) * c := by
  rw [lindleyDepartures_orderedArrivals _ s hs]
  have h := lindleyDepartures_indexShift (fun j => a j - (j.val : ℝ) * c) s c i
  simpa only [sub_add_cancel] using h

/-- Translating a density leaves the frozen differential entropy expression unchanged. -/
private theorem differentialEntropy_shift (p q : ℝ → ℝ) (c : ℝ)
    (h : ∀ x, p (x + c) = q x) :
    (∫ x : ℝ, if p x ≤ 0 then 0 else -p x * Real.log (p x)) =
      ∫ x : ℝ, if q x ≤ 0 then 0 else -q x * Real.log (q x) := by
  calc
    _ = ∫ x : ℝ, if p (x + c) ≤ 0 then 0 else -p (x + c) * Real.log (p (x + c)) :=
      (integral_add_right_eq_self (fun x : ℝ =>
        if p x ≤ 0 then 0 else -p x * Real.log (p x)) c).symm
    _ = _ := by simp only [h]

/-- When the reciprocal packet rates differ by the service delay, the two
frozen feedback capacity expressions agree per packet. -/
theorem queueFeedbackCapacity_perPacket_shift
    (S T : ServiceDensity) (c lam lam₀ : ℝ) (hlam : lam ≠ 0) (hlam₀ : lam₀ ≠ 0)
    (hpdf : ∀ x, S.pdf (x + c) = T.pdf x) (hmean : S.mean = T.mean + c)
    (hrate : 1 / lam = 1 / lam₀ + c) :
    queueFeedbackCapacity S lam / lam = queueFeedbackCapacity T lam₀ / lam₀ := by
  have hbudget : 1 / lam - S.mean = 1 / lam₀ - T.mean := by
    rw [hrate, hmean]
    ring
  have hconv (W : ServiceDensity) (y : ℝ) :
      (∫ w : ℝ, W.pdf w * S.pdf ((y + c) - w)) =
        ∫ w : ℝ, W.pdf w * T.pdf (y - w) := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun w => by
      change W.pdf w * S.pdf ((y + c) - w) = W.pdf w * T.pdf (y - w)
      rw [show (y + c) - w = (y - w) + c by ring, hpdf]
  unfold queueFeedbackCapacity
  simp only [mul_div_cancel_left₀ _ hlam, mul_div_cancel_left₀ _ hlam₀]
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq, hbudget, differentialEntropy_shift _ _ c hpdf]
  apply exists_congr
  intro W
  have hWS := differentialEntropy_shift
    (fun y => ∫ w : ℝ, W.pdf w * S.pdf (y - w))
    (fun y => ∫ w : ℝ, W.pdf w * T.pdf (y - w)) c (hconv W)
  rw [hWS]

end InfoTheory.Solutions.TimingChannelGeneralQueueSupport
