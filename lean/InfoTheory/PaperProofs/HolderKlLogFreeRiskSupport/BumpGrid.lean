import InfoTheory.PaperProofs.HolderKlLogFreeRiskSupport.SmoothBump

open MeasureTheory Set Metric
open scoped Function

namespace InfoTheory.PaperProofs.HolderKlLogFreeRisk

/-- Midpoints of the regular grid in the ball for the sup norm. -/
noncomputable def gridCenter {d m : ℕ} (a : Ambient d) (s : ℝ) (i : Fin d → Fin m) :
    Ambient d := fun j => a j - s + (2 * (i j : ℝ)+1)*(s/m)

theorem gridCell_subset {d m : ℕ} (hm : 0 < m) {s : ℝ} (hs : 0 < s)
    (a : Ambient d) (i : Fin d → Fin m) :
    ball (gridCenter a s i) (s/m) ⊆ ball a s := by
  intro x hx
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hr : 0 < s/m := div_pos hs hmR
  rw [mem_ball, dist_eq_norm, pi_norm_lt_iff hs]
  intro j
  have hj := (norm_le_pi_norm _ j).trans_lt (show ‖x-gridCenter a s i‖ < s/m by
    simpa only [mem_ball, dist_eq_norm] using hx)
  change |x j - gridCenter a s i j| < s/m at hj
  change |x j - a j| < s
  rw [abs_lt] at hj ⊢
  have hj0 : (0 : ℝ) ≤ (i j : ℝ) := Nat.cast_nonneg _
  have hjm : (i j : ℝ)+1 ≤ (m : ℝ) := by exact_mod_cast (i j).isLt
  have hmul := mul_le_mul_of_nonneg_right hjm hr.le
  have he : (m : ℝ)*(s/m) = s := by field_simp
  dsimp [gridCenter] at hj
  constructor <;> nlinarith only [hj.1, hj.2, mul_nonneg hj0 hr.le, hmul, he]

theorem gridCell_disjoint {d m : ℕ} (hm : 0 < m) {s : ℝ} (hs : 0 < s) (a : Ambient d) :
    Pairwise (Disjoint on fun i : Fin d → Fin m => ball (gridCenter a s i) (s/m)) := by
  intro i k hik
  obtain ⟨j,hj⟩ : ∃ j, i j ≠ k j := by
    by_contra! h
    exact hik (funext h)
  apply ball_disjoint_ball
  rw [dist_eq_norm]
  have hcoe : (i j : ℕ) ≠ (k j : ℕ) := fun h => hj (Fin.ext h)
  have hr : 0 < s/(m : ℝ) := div_pos hs (Nat.cast_pos.mpr hm)
  refine le_trans ?_ (norm_le_pi_norm _ j)
  change s/m+s/m ≤ |gridCenter a s i j - gridCenter a s k j|
  have he : gridCenter a s i j - gridCenter a s k j =
      (2*(s/m))*((i j : ℝ)-(k j : ℝ)) := by unfold gridCenter; ring
  rw [he, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*(s/(m : ℝ))), ← two_mul]
  refine le_mul_of_one_le_right (by positivity) ?_
  rcases lt_or_gt_of_ne hcoe with h | h
  · have hn : (i j : ℝ)+1 ≤ (k j : ℝ) := by exact_mod_cast h
    rw [abs_of_nonpos (by linarith)]
    linarith
  · have hn : (k j : ℝ)+1 ≤ (i j : ℝ) := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith)]
    linarith

/-- The two centers in a cell are offset in the first coordinate. -/
noncomputable def bumpCenter {d : ℕ} (j : Fin d) (x : Ambient d) (r : ℝ) (b : Bool) :
    Ambient d := x + Pi.single j (if b then r/2 else -(r/2))

theorem bump_closedBall_subset {d : ℕ} (j : Fin d) (x : Ambient d) {r : ℝ} (hr : 0 < r) (b : Bool) :
    closedBall (bumpCenter j x r b) (r/4) ⊆ ball x r := by
  have hd : dist (bumpCenter j x r b) x ≤ r/2 := by
    rw [dist_eq_norm, bumpCenter, add_sub_cancel_left, Pi.norm_single, Real.norm_eq_abs]
    cases b <;> simp [abs_of_pos (show 0 < r/2 by positivity)]
  intro y hy
  rw [mem_closedBall] at hy
  rw [mem_ball]
  exact (dist_triangle y (bumpCenter j x r b) x).trans_lt (by linarith)

theorem bump_closedBalls_disjoint {d : ℕ} (j : Fin d) (x : Ambient d) {r : ℝ} (hr : 0 < r) :
    Disjoint (closedBall (bumpCenter j x r false) (r/4))
      (closedBall (bumpCenter j x r true) (r/4)) := by
  apply closedBall_disjoint_closedBall
  rw [dist_eq_norm]
  refine lt_of_lt_of_le ?_ (norm_le_pi_norm _ j)
  change r/4+r/4 < |bumpCenter j x r false j - bumpCenter j x r true j|
  simp only [bumpCenter, Bool.false_eq_true, ↓reduceIte, Pi.add_apply, Pi.single_eq_same]
  rw [show x j + -(r/2) - (x j+r/2) = -r by ring, abs_neg, abs_of_pos hr]
  linarith

end InfoTheory.PaperProofs.HolderKlLogFreeRisk
