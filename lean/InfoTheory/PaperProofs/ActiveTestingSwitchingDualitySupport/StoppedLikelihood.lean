module

public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic

@[expose] public section

open MeasureTheory
open scoped ENNReal Function

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

variable {Ω : Type*} [m : MeasurableSpace Ω]

/-- Glue the likelihood ratios of fixed-time laws on their respective stopping
slices. The event is measurable at the stop in the sense that its intersection
with each stopping slice is measurable in that fixed-time sigma algebra. -/
theorem stopped_likelihood_on_event (P Q : Measure Ω)
    (mTime : ℕ → MeasurableSpace Ω) (hm : ∀ n, mTime n ≤ m)
    (S : ℕ → Ω → ℝ) (hS : ∀ n, Measurable[mTime n] (S n))
    (τ : Ω → ℕ) (E : Set Ω)
    (hE : ∀ n, MeasurableSet[mTime n] (E ∩ {ω | τ ω = n}))
    (hlaw : ∀ n, Q.trim (hm n) = (P.trim (hm n)).withDensity
      (fun ω => ENNReal.ofReal (Real.exp (-S n ω)))) :
    Q E = ∫⁻ ω in E, ENNReal.ofReal (Real.exp (-S (τ ω) ω)) ∂P := by
  let A (n : ℕ) := E ∩ {ω | τ ω = n}
  have hA (n : ℕ) : MeasurableSet (A n) := hm n _ (hE n)
  have hdisj : Pairwise (Disjoint on A) := by
    intro n k hne
    exact Set.disjoint_left.mpr (fun ω hn hk => hne (hn.2.symm.trans hk.2))
  have hcover : (⋃ n, A n) = E := by
    ext ω
    simp [A]
  have hslice (n : ℕ) :
      Q (A n) = ∫⁻ ω in A n, ENNReal.ofReal (Real.exp (-S (τ ω) ω)) ∂P := by
    have hf : Measurable[mTime n] (fun ω => ENNReal.ofReal (Real.exp (-S n ω))) := by
      let _ : MeasurableSpace Ω := mTime n
      exact (hS n).neg.exp.ennreal_ofReal
    calc
      Q (A n) = (Q.trim (hm n)) (A n) := (trim_measurableSet_eq (hm n) (hE n)).symm
      _ = ∫⁻ ω in A n, ENNReal.ofReal (Real.exp (-S n ω)) ∂P := by
        rw [hlaw n, withDensity_apply _ (hE n), restrict_trim (hm n) P (hE n),
          lintegral_trim (hm n) hf]
      _ = _ := setLIntegral_congr_fun (hA n) (fun ω hw => by rw [hw.2])
  rw [← hcover, measure_iUnion hdisj hA, lintegral_iUnion hA hdisj]
  exact tsum_congr hslice

/-- The scalar bound on the exponential deficit used in Lemma 2. -/
theorem exponential_deficit_bound (y : ℝ) :
    0 ≤ Real.exp y - 1 - y ∧ |y| - 1 ≤ Real.exp y - 1 - y := by
  constructor
  · linarith [Real.add_one_le_exp y]
  · rcases le_total 0 y with hy | hy
    · rw [abs_of_nonneg hy]
      linarith [Real.two_mul_le_exp (x := y)]
    · rw [abs_of_nonpos hy]
      linarith [Real.exp_pos y]

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
