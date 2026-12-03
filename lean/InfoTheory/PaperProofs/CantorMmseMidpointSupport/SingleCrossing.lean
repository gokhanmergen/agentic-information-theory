import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace InfoTheory.PaperProofs.CantorMmseMidpoint

/-- The no-downward-crossing clause of Guo, Wu, Shamai and Verdú,
*Estimation in Gaussian Noise*, IEEE Trans. Inf. Theory 57(4), 2011,
p. 2378, Proposition 16(2) and the sentence following (82), with Gaussian
variance `V > 0`. -/
def GaussianSingleCrossing (m : ℝ → ℝ) : Prop :=
  ∀ ⦃V a b : ℝ⦄, 0 < V → 0 ≤ a → a < b →
    V / (1 + a * V) = m a → m b ≤ V / (1 + b * V)

/-- Eq. (sc-interval), given the cited single-crossing theorem and the two strict
bounds on scaled MMSE. Positivity of the posterior variance and the linear-MMSE
bound supply the latter hypotheses for a nonconstant square-integrable input. -/
theorem single_crossing_interval_bound {m : ℝ → ℝ} (hcross : GaussianSingleCrossing m)
    (hscaled : ∀ x, 0 < x → x * m x ∈ Set.Ioo (0 : ℝ) 1)
    {a b γ v : ℝ} (ha : 0 < a) (hγa : a ≤ γ) (hγb : γ ≤ b)
    (hv : 0 < v) (hvvb : v ≤ b * m b) :
    let vb := b * m b
    vb ∈ Set.Ioo (0 : ℝ) 1 ∧
      vb / (vb + b / a * (1 - vb)) ≤ γ * m γ ∧
      v / (v + b / a * (1 - v)) ≤ vb / (vb + b / a * (1 - vb)) := by
  dsimp only
  have hγ : 0 < γ := ha.trans_le hγa
  have hb : 0 < b := hγ.trans_le hγb
  set vb := b * m b with hvb
  have hγlo := (hscaled γ hγ).1
  have hγhi := (hscaled γ hγ).2
  have hvbRange : vb ∈ Set.Ioo (0 : ℝ) 1 := hscaled b hb
  have hmγ : 0 < m γ := pos_of_mul_pos_right hγlo hγ.le
  have hgapγ : 0 < 1 - γ * m γ := sub_pos.mpr hγhi
  have hgapb : 0 < 1 - vb := sub_pos.mpr hvbRange.2
  have hgapv : 0 < 1 - v := sub_pos.mpr (hvvb.trans_lt hvbRange.2)
  refine ⟨hvbRange, ?_, ?_⟩
  · have hregression : m b ≤ m γ / (1 + (b - γ) * m γ) := by
      rcases eq_or_lt_of_le hγb with rfl | hlt
      · simp
      · let V := m γ / (1 - γ * m γ)
        have hV : 0 < V := div_pos hmγ hgapγ
        have hcomp (x : ℝ) :
            V / (1 + x * V) = m γ / (1 + (x - γ) * m γ) := by
          have hfactor :
              1 + x * V = (1 + (x - γ) * m γ) / (1 - γ * m γ) := by
            apply (eq_div_iff hgapγ.ne').mpr
            calc
              (1 + x * V) * (1 - γ * m γ) = (1 - γ * m γ) + x * m γ := by
                rw [add_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hgapγ.ne']
              _ = 1 + (x - γ) * m γ := by ring
          rw [hfactor]
          exact div_div_div_cancel_right₀ hgapγ.ne' _ _
        rw [← hcomp b]
        exact hcross hV hγ.le hlt ((hcomp γ).trans (by simp))
    have hden : 0 < 1 + (b - γ) * m γ :=
      add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (sub_nonneg.mpr hγb) hmγ.le)
    have hpoint : vb / (vb + b / γ * (1 - vb)) ≤ γ * m γ := by
      rw [div_le_iff₀ (add_pos (hvbRange.1) (mul_pos (div_pos hb hγ) hgapb))]
      have hmain := (le_div_iff₀ hden).mp hregression
      have heq : (γ * m γ) * (vb + b / γ * (1 - vb)) =
          (b * m γ) + (γ - b) * m γ * vb := by
        field_simp [hγ.ne']
        ring
      rw [heq, hvb]
      nlinarith [mul_le_mul_of_nonneg_left hmain hb.le]
    refine le_trans ?_ hpoint
    have hratio : b / γ ≤ b / a := div_le_div_of_nonneg_left hb.le ha hγa
    exact div_le_div_of_nonneg_left hvbRange.1.le
      (add_pos hvbRange.1 (mul_pos (div_pos hb hγ) hgapb))
      (add_le_add_right (mul_le_mul_of_nonneg_right hratio hgapb.le) _)
  · rw [div_le_div_iff₀ (add_pos hv (mul_pos (div_pos hb ha) hgapv))
      (add_pos hvbRange.1 (mul_pos (div_pos hb ha) hgapb))]
    nlinarith [mul_le_mul_of_nonneg_left hvvb (div_pos hb ha).le]

end InfoTheory.PaperProofs.CantorMmseMidpoint
