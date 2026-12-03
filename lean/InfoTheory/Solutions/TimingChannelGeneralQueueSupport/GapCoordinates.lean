import InfoTheory.Known.Certificates.TimingChannelGeneralQueue
import Mathlib.MeasureTheory.Integral.Pi

open scoped BigOperators ENNReal

namespace InfoTheory.Solutions.TimingChannelGeneralQueueSupport

open InfoTheory.Problems.TimingChannelGeneralQueue
open InfoTheory.Known.Certificates.TimingChannelGeneralQueue
open MeasureTheory

/-- Convert successive time increments to absolute epochs. -/
def gapEpochs {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  Fin.partialSum x i.succ

/-- The epoch preceding packet index i. The time origin precedes packet 0. -/
def previousEpoch {n : ℕ} (d : Fin n → ℝ) (i : Fin (n+1)) : ℝ :=
  Fin.cases 0 d i

/-- Convert absolute epochs to successive time increments. -/
def epochGaps {n : ℕ} (d : Fin n → ℝ) (i : Fin n) : ℝ :=
  d i - previousEpoch d i.castSucc

@[simp] theorem previousEpoch_gapEpochs {n : ℕ} (x : Fin n → ℝ) (i : Fin (n+1)) :
    previousEpoch (gapEpochs x) i = Fin.partialSum x i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [previousEpoch]
  · rfl

@[simp] theorem epochGaps_gapEpochs {n : ℕ} (x : Fin n → ℝ) :
    epochGaps (gapEpochs x) = x := by
  funext i
  rw [epochGaps, previousEpoch_gapEpochs, gapEpochs, Fin.partialSum_succ]
  abel

theorem partialSum_last_eq_sum {n : ℕ} (x : Fin n → ℝ) :
    Fin.partialSum x (Fin.last n) = ∑ i, x i := by
  rw [Fin.partialSum, List.take_of_length_le (by simp), List.sum_ofFn]

@[fun_prop] theorem continuous_fifoPartialSum {n : ℕ} (i : Fin (n+1)) :
    Continuous (fun x : Fin n → ℝ => Fin.partialSum x i) := by
  refine Fin.inductionOn i ?_ (fun j ih => ?_)
  · simpa only [Fin.partialSum_zero] using (continuous_const : Continuous fun _ : Fin n → ℝ => (0 : ℝ))
  · simp only [Fin.partialSum_succ]
    exact ih.add (continuous_apply j)

@[fun_prop] theorem continuous_gapEpochs {n : ℕ} :
    Continuous (gapEpochs (n := n)) := by
  apply continuous_pi
  intro i
  exact continuous_fifoPartialSum i.succ

@[fun_prop] theorem continuous_epochGaps {n : ℕ} :
    Continuous (epochGaps (n := n)) := by
  apply continuous_pi
  intro i
  have hp (j : Fin (n+1)) : Continuous (fun d : Fin n → ℝ => previousEpoch d j) := by
    refine Fin.cases ?_ (fun j => ?_) j
    · exact continuous_const
    · exact continuous_apply j
  exact (continuous_apply i).sub (hp i.castSucc)

theorem gapEpochs_nonneg {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) (i : Fin n) :
    0 ≤ gapEpochs x i := by
  have hp (j : Fin (n+1)) : 0 ≤ Fin.partialSum x j := by
    refine Fin.inductionOn j (by simp) fun k ih => ?_
    rw [Fin.partialSum_succ]
    exact add_nonneg ih (hx k)
  exact hp _

theorem gapEpochs_monotone {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    Monotone (gapEpochs x) := by
  cases n with
  | zero => intro i; exact Fin.elim0 i
  | succ n =>
    rw [Fin.monotone_iff_le_succ]
    intro j
    change Fin.partialSum x j.castSucc.succ ≤ Fin.partialSum x j.succ.succ
    rw [Fin.partialSum_succ x j.succ, Fin.castSucc_succ]
    exact le_add_of_nonneg_right (hx j.succ)

/-- If successive departure gaps obey the FIFO recursion then their partial
sums are the exact frozen departure epochs. -/
theorem gapEpochs_eq_lindley_of_recursion {n : ℕ} (x s y : Fin n → ℝ)
    (h : ∀ i : Fin n, y i - max (gapEpochs x i - Fin.partialSum y i.castSucc) 0 = s i) :
    gapEpochs y = lindleyDepartures n (gapEpochs x) s := by
  ext i
  obtain ⟨k, hk⟩ := i
  have heq (i : Fin n) :
      gapEpochs y i = max (gapEpochs x i) (Fin.partialSum y i.castSucc) + s i := by
    have h' := h i
    have hm : max (gapEpochs x i - Fin.partialSum y i.castSucc) 0 =
        max (gapEpochs x i) (Fin.partialSum y i.castSucc) - Fin.partialSum y i.castSucc := by
      rw [← max_sub_sub_right, sub_self]
    rw [hm] at h'
    rw [gapEpochs, Fin.partialSum_succ]
    linarith
  induction k with
  | zero =>
    rw [heq, lindleyDepartures_zero _ _ hk]
    have hi : (⟨0, hk⟩ : Fin n).castSucc = 0 := rfl
    simp only [hi, Fin.partialSum_zero]
  | succ k ih =>
    rw [heq, lindleyDepartures_succ _ _ k hk]
    have hn : k < n := by omega
    have hi : ((⟨k+1, hk⟩ : Fin n).castSucc) = (⟨k, hn⟩ : Fin n).succ := rfl
    rw [hi, ← gapEpochs, ih hn]

theorem lastDeparture_eq_sum_of_gapEpochs {n : ℕ} (a s y : Fin n → ℝ)
    (h : gapEpochs y = lindleyDepartures n a s) :
    lastDeparture n a s = ∑ i, y i := by
  cases n with
  | zero => simp [lastDeparture]
  | succ n =>
    have hn : 0 < n+1 := Nat.succ_pos _
    rw [lastDeparture, dite_eq_left hn, ← h]
    change Fin.partialSum y (Fin.last (n+1)) = _
    exact partialSum_last_eq_sum y

/-- Integrate a measurable nonnegative function by separating the first
coordinate of a finite real vector from the remaining coordinates. -/
theorem lintegral_fin_cons_volume (n : ℕ) (F : (Fin (n+1) → ℝ) → ℝ≥0∞)
    (hF : Measurable F) :
    (∫⁻ x, F x) = ∫⁻ t : ℝ, ∫⁻ xs : Fin n → ℝ, F (Fin.cons t xs) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm
  have he : MeasurePreserving e ((volume : Measure ℝ).prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm
  rw [← he.lintegral_comp_emb e.measurableEmbedding]
  have hcomp : Measurable (fun z : ℝ × (Fin n → ℝ) => F (e z)) := hF.comp e.measurable
  rw [lintegral_prod _ hcomp.aemeasurable]
  simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]

end InfoTheory.Solutions.TimingChannelGeneralQueueSupport
