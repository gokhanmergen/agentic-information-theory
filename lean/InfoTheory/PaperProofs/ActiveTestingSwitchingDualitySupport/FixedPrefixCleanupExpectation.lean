module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The nonnegative expectation of a natural-valued count is the sum of its
strict survival probabilities. -/
theorem cleanup_lintegral_count_eq_tsum_survival (μ : Measure Ω) {N : Ω → ℕ}
    (hN : Measurable N) :
    (∫⁻ ω, (N ω : ℝ≥0∞) ∂μ) = ∑' n : ℕ, μ {ω | n < N ω} := by
  let E (n : ℕ) := {ω | n < N ω}
  have hE (n : ℕ) : MeasurableSet (E n) := measurableSet_lt measurable_const hN
  let f (n : ℕ) := (E n).indicator (fun _ => (1 : ℝ≥0∞))
  have hω (ω : Ω) : (N ω : ℝ≥0∞) = ∑' n : ℕ, f n ω := by
    rw [tsum_eq_sum (s := Finset.range (N ω))]
    · rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ≥0∞))]
      · simp
      · intro n hn
        exact Set.indicator_of_mem (Finset.mem_range.mp hn) _
    · intro n hn
      exact indicator_of_notMem (by simpa [E] using hn) _
  calc
    _ = ∫⁻ ω, ∑' n : ℕ, f n ω ∂μ := lintegral_congr hω
    _ = ∑' n : ℕ, ∫⁻ ω, f n ω ∂μ :=
      lintegral_tsum (fun n => (measurable_const.indicator (hE n)).aemeasurable)
    _ = _ := tsum_congr (fun n => by rw [lintegral_indicator_const (hE n), one_mul])

/-- An entry-dependent geometric survival estimate implies a mean sweep
bound affine in the expected entry magnitude, with an explicit convergent
geometric remainder whenever the rate is smaller than one. -/
theorem cleanup_expected_sweeps_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    {N : Ω → ℕ} (hN : Measurable N) {X : Ω → ℝ} (hX : Measurable X)
    (hX₀ : ∀ ω, 0 ≤ X ω) (B q : ℝ≥0∞)
    (hTail : ∀ n : ℕ, μ {ω | n+1 < N ω ∧ X ω ≤ ((n+1 : ℕ) : ℝ)/2} ≤ B*q^(n+1)) :
    (∫⁻ ω, (N ω : ℝ≥0∞) ∂μ) ≤
      1 + 2*(∫⁻ ω, ENNReal.ofReal (X ω) ∂μ) + B*q*(1-q)⁻¹ := by
  let M (ω : Ω) : ℕ := ⌊2*X ω⌋₊
  have hM : Measurable M := Nat.measurable_floor.comp (measurable_const.mul hX)
  have hMain (n : ℕ) : μ {ω | n+1 < N ω} ≤ μ {ω | n < M ω} + B*q^(n+1) := by
    let G := {ω | n+1 < N ω ∧ X ω ≤ ((n+1 : ℕ) : ℝ)/2}
    have hCover : {ω | n+1 < N ω} ⊆ {ω | n < M ω} ∪ G := by
      intro ω hω
      by_cases h : X ω ≤ ((n+1 : ℕ) : ℝ)/2
      · exact Or.inr ⟨hω,h⟩
      · have hfloor : n+1 ≤ M ω := Nat.le_floor (by linarith)
        exact Or.inl (Nat.lt_of_succ_le hfloor)
    exact (measure_mono hCover).trans ((measure_union_le _ _).trans (add_le_add_right (hTail n) _))
  have hEntry : (∫⁻ ω, (M ω : ℝ≥0∞) ∂μ) ≤ 2*(∫⁻ ω, ENNReal.ofReal (X ω) ∂μ) := by
    rw [← lintegral_const_mul 2 hX.ennreal_ofReal]
    apply lintegral_mono
    intro ω
    have hFloor : (M ω : ℝ) ≤ 2*X ω := Nat.floor_le (mul_nonneg (by norm_num) (hX₀ ω))
    have he := ENNReal.ofReal_le_ofReal hFloor
    rwa [ENNReal.ofReal_natCast, ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
      ENNReal.ofReal_ofNat] at he
  rw [cleanup_lintegral_count_eq_tsum_survival μ hN,
    tsum_eq_zero_add' CompleteLattice.summable]
  calc
    _ ≤ 1 + ∑' n : ℕ, (μ {ω | n < M ω} + B*q^(n+1)) :=
      add_le_add (prob_le_one) (tsum_le_tsum hMain)
    _ = 1 + (∫⁻ ω, (M ω : ℝ≥0∞) ∂μ) + B*q*(1-q)⁻¹ := by
      rw [tsum_add, ← cleanup_lintegral_count_eq_tsum_survival μ hM,
        ENNReal.tsum_mul_left, ENNReal.tsum_geometric_add_one, mul_assoc, add_assoc]
    _ ≤ _ := add_le_add_left (add_le_add_right hEntry _) _

/-- Number of possibly partial sweeps of width `r` needed for `n` samples. -/
def cleanupSweepCount (r n : ℕ) : ℕ :=
  (n+r-1)/r

theorem lt_cleanupSweepCount_iff {r : ℕ} (hr : 0 < r) (n k : ℕ) :
    k < cleanupSweepCount r n ↔ r*k < n := by
  rw [cleanupSweepCount, Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hr,
    Nat.add_mul, Nat.one_mul, Nat.mul_comm k r]
  omega

/-- Each full or partial sweep takes at most the core size in samples. -/
theorem le_mul_cleanupSweepCount {r : ℕ} (hr : 0 < r) (n : ℕ) :
    n ≤ r*cleanupSweepCount r n := by
  exact le_of_not_gt fun h =>
    (lt_irrefl _) ((lt_cleanupSweepCount_iff hr n _).mpr h)

/-- The expected stopped sample count from a sweep survival estimate, without
assuming the final sweep was completed. -/
theorem cleanup_expected_duration_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    {r : ℕ} (hr : 0 < r) {D : Ω → ℕ} (hD : Measurable D) {X : Ω → ℝ} (hX : Measurable X)
    (hX₀ : ∀ ω, 0 ≤ X ω) (B q : ℝ≥0∞)
    (hTail : ∀ n : ℕ, μ {ω | r*(n+1) < D ω ∧ X ω ≤ ((n+1 : ℕ) : ℝ)/2} ≤ B*q^(n+1)) :
    (∫⁻ ω, (D ω : ℝ≥0∞) ∂μ) ≤
      (r:ℝ≥0∞)*(1 + 2*(∫⁻ ω, ENNReal.ofReal (X ω) ∂μ) + B*q*(1-q)⁻¹) := by
  let N (ω : Ω) := cleanupSweepCount r (D ω)
  have hN : Measurable N := (measurable_of_countable (cleanupSweepCount r)).comp hD
  have hBound := cleanup_expected_sweeps_le μ hN hX hX₀ B q
    (by intro n; simpa only [N,lt_cleanupSweepCount_iff hr] using hTail n)
  calc
    _ ≤ ∫⁻ ω, (r:ℝ≥0∞)*(N ω:ℝ≥0∞) ∂μ := by
      apply lintegral_mono
      intro ω
      change (D ω : ℝ≥0∞) ≤ (r:ℝ≥0∞)*(N ω:ℝ≥0∞)
      rw [← Nat.cast_mul]
      exact Nat.cast_le.mpr (le_mul_cleanupSweepCount hr (D ω))
    _ = (r:ℝ≥0∞)*(∫⁻ ω, (N ω:ℝ≥0∞) ∂μ) :=
      lintegral_const_mul _ (measurable_of_countable (fun n : ℕ => (n:ℝ≥0∞)) |>.comp hN)
    _ ≤ _ := by gcongr

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

open Lean Elab Command

run_cmd do
  for result in [
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.cleanup_lintegral_count_eq_tsum_survival,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.cleanup_expected_sweeps_le,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.lt_cleanupSweepCount_iff,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.le_mul_cleanupSweepCount,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.cleanup_expected_duration_le] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
