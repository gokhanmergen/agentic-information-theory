import Mathlib.Analysis.Real.Sqrt
import Mathlib.Order.LiminfLimsup

/-! Passing from the normalized Schur–Hadamard amplitude to the
normalized positive Heisenberg coefficient. -/

open Filter

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

/-- The positive liminf criterion is unchanged by multiplying the
square of a sequence in the unit interval by four. -/
theorem normalizedAmplitude_liminf_pos_iff (f : ℕ → ℝ) (hn : ∀ i, 0 ≤ f i) (h1 : ∀ i, f i ≤ 1) :
    0 < liminf (fun n => 4*(f n)^2) atTop ↔ 0 < liminf f atTop := by
  let F (n : ℕ) := 4*(f n)^2
  have hnF (n : ℕ) : 0 ≤ F n := by dsimp [F]; positivity
  have h4F (n : ℕ) : F n ≤ 4 := by
    dsimp only [F]
    calc
      _ ≤ 4*(1:ℝ)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hn n) (h1 n) 2) (by norm_num)
      _ = _ := by norm_num
  have hBound : (atTop : Filter ℕ).IsBoundedUnder (· ≥ ·) f := ⟨0,eventually_map.mpr (Eventually.of_forall hn)⟩
  have hBoundF : (atTop : Filter ℕ).IsBoundedUnder (· ≥ ·) F := ⟨0,eventually_map.mpr (Eventually.of_forall hnF)⟩
  constructor
  · intro h
    change 0 < liminf F atTop at h
    let c := Real.sqrt (liminf F atTop/8)
    have hc : 0 < c := Real.sqrt_pos.2 (by positivity)
    have hx : 4*c^2 < liminf F atTop := by
      dsimp only [c]
      rw [Real.sq_sqrt (by positivity)]
      linarith
    have hE : ∀ᶠ i in atTop, c ≤ f i :=
      (eventually_lt_of_lt_liminf hx hBoundF).mono fun i hi => by
        by_contra! hf
        have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hn i) hf.le 2) (by norm_num : 0 ≤ (4:ℝ))
        exact (not_lt_of_ge hh) hi
    exact hc.trans_le (le_liminf_of_le (isCoboundedUnder_ge_of_le atTop h1) hE)
  · intro h
    let c := liminf f atTop/2
    have hc : 0 < c := by dsimp only [c]; linarith
    have hx : c < liminf f atTop := by dsimp only [c]; linarith
    have hE : ∀ᶠ i in atTop, 4*c^2 ≤ F i :=
      (eventually_lt_of_lt_liminf hx hBound).mono fun i hi => by
        dsimp only [F]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc.le hi.le 2) (by norm_num)
    exact (show 0 < 4*c^2 by positivity).trans_le
      (le_liminf_of_le (isCoboundedUnder_ge_of_le atTop h4F) hE)

end InfoTheory.PaperProofs.CorrelatedQuantumMetrology
