import InfoTheory.PaperProofs.HolderKlLogFreeRiskSupport.Cube
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

open MeasureTheory Set Metric
open scoped ENNReal ContDiff

namespace InfoTheory.PaperProofs.HolderKlLogFreeRisk

theorem cube_midpoint_ball_subset (d : ℕ) :
    ball (fun _ : Fin d => (1 : ℝ)/2) (1/2) ⊆ cube d := by
  intro x hx
  rw [mem_ball, dist_eq_norm] at hx
  constructor <;> intro i
  all_goals
    have h := (norm_le_pi_norm (x - fun _ : Fin d => (1 : ℝ)/2) i).trans_lt hx
    change |x i - 1/2| < 1/2 at h
    have hh := abs_lt.mp h
    first | change (0 : ℝ) ≤ x i | change x i ≤ (1 : ℝ)
    linarith

theorem cube_interior_nonempty (d : ℕ) : (interior (cube d)).Nonempty :=
  ⟨fun _ => 1/2, interior_maximal (cube_midpoint_ball_subset d) isOpen_ball (mem_ball_self (by norm_num))⟩

theorem uniqueDiffOn_cube (d : ℕ) : UniqueDiffOn ℝ (cube d) :=
  uniqueDiffOn_convex (convex_Icc _ _) (cube_interior_nonempty d)

private noncomputable def unitBump (d : ℕ) : Ambient d → ℝ :=
  ExistsContDiffBumpBase.u

private theorem unitBump_smooth (d : ℕ) : ContDiff ℝ ∞ (unitBump d) :=
  ExistsContDiffBumpBase.u_smooth _

private theorem unitBump_support (d : ℕ) : Function.support (unitBump d) = ball 0 1 :=
  ExistsContDiffBumpBase.u_support _

private theorem unitBump_compact (d : ℕ) : HasCompactSupport (unitBump d) :=
  ExistsContDiffBumpBase.u_compact_support _

noncomputable def bumpIntegral (d : ℕ) : ℝ := ∫ x, unitBump d x

theorem bumpIntegral_pos (d : ℕ) : 0 < bumpIntegral d := by
  exact (integral_pos_iff_support_of_nonneg
    (fun x => ExistsContDiffBumpBase.u_nonneg x)
    ((unitBump_smooth d).continuous.integrable_of_hasCompactSupport (unitBump_compact d))).mpr
      (by change 0 < volume (Function.support (unitBump d));
          rw [unitBump_support]; exact measure_ball_pos _ _ zero_lt_one)

/-- A bump with support radius h and height proportional to h^β. -/
noncomputable def rescaledBump {d : ℕ} (β amplitude h : ℝ) (z : Ambient d) (x : Ambient d) : ℝ :=
  (amplitude * h^β) * unitBump d (h⁻¹ • (x-z))

theorem rescaledBump_nonneg {d : ℕ} {β amplitude h : ℝ} (hamplitude : 0 ≤ amplitude) (hh : 0 ≤ h)
    (z x : Ambient d) : 0 ≤ rescaledBump β amplitude h z x :=
  mul_nonneg (mul_nonneg hamplitude (Real.rpow_nonneg hh _)) (ExistsContDiffBumpBase.u_nonneg _)

theorem rescaledBump_smooth {d : ℕ} (β amplitude h : ℝ) (z : Ambient d) :
    ContDiff ℝ ∞ (rescaledBump β amplitude h z) := by
  change ContDiff ℝ ∞ (fun x : Ambient d => (amplitude*h^β) • unitBump d (h⁻¹ • (x-z)))
  have hlin : ContDiff ℝ ∞ (fun x : Ambient d => h⁻¹ • (x-z)) :=
    (contDiff_id.sub (contDiff_const (c := z))).const_smul h⁻¹
  exact ((unitBump_smooth d).comp hlin).const_smul (amplitude*h^β)

theorem rescaledBump_support {d : ℕ} {β amplitude h : ℝ} (hamplitude : 0 < amplitude) (hh : 0 < h) (z : Ambient d) :
    Function.support (rescaledBump β amplitude h z) = ball z h := by
  ext x
  have S := unitBump_support d
  have hz : (amplitude * h^β) ≠ 0 := (mul_pos hamplitude (Real.rpow_pos_of_pos hh _)).ne'
  rw [Function.mem_support, rescaledBump, mul_ne_zero_iff, and_iff_right hz,
    ← Function.mem_support, S, mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_inv, abs_of_pos hh, inv_mul_lt_iff₀ hh, mul_one, mem_ball, dist_eq_norm]

theorem rescaledBump_tsupport {d : ℕ} {β amplitude h : ℝ} (hamplitude : 0 < amplitude) (hh : 0 < h) (z : Ambient d) :
    tsupport (rescaledBump β amplitude h z) = closedBall z h := by
  rw [tsupport, rescaledBump_support hamplitude hh, closure_ball _ hh.ne']

theorem rescaledBump_integral {d : ℕ} {β amplitude h : ℝ} (hh : 0 < h) (z : Ambient d) :
    (∫ x, rescaledBump β amplitude h z x) = amplitude * h^(β+d) * bumpIntegral d := by
  unfold rescaledBump
  rw [integral_const_mul, integral_sub_right_eq_self (fun x => unitBump d (h⁻¹ • x)) z,
    Measure.integral_comp_inv_smul_of_nonneg volume (unitBump d) hh.le]
  simp only [Module.finrank_pi, Fintype.card_fin, smul_eq_mul, bumpIntegral]
  rw [Real.rpow_add_natCast hh.ne']
  ring

private theorem unitBump_holder {d l : ℕ} {α : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : Ambient d,
      ‖iteratedFDeriv ℝ l (unitBump d) x - iteratedFDeriv ℝ l (unitBump d) y‖ ≤
        C * ‖x-y‖^α := by
  obtain ⟨B,hB,hD⟩ := (unitBump_compact d).exists_bound_iteratedFDeriv (unitBump_smooth d) (l+1)
  have hc : Differentiable ℝ (iteratedFDeriv ℝ l (unitBump d)) :=
    (unitBump_smooth d).differentiable_iteratedFDeriv (by exact_mod_cast ENat.natCast_lt_top l)
  have hd (x y : Ambient d) :
      ‖iteratedFDeriv ℝ l (unitBump d) x - iteratedFDeriv ℝ l (unitBump d) y‖ ≤ B * ‖x-y‖ := by
    apply (convex_univ : Convex ℝ (univ : Set (Ambient d))).norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => hc.differentiableAt)
    · intro x _
      rw [norm_fderiv_iteratedFDeriv]
      exact hD (l+1) le_rfl x
    · exact mem_univ _
    · exact mem_univ _
  refine ⟨2*B+1, by positivity, fun x y => ?_⟩
  by_cases hxy : ‖x-y‖ ≤ 1
  · have hr : ‖x-y‖ ≤ ‖x-y‖^α := by
      nth_rw 1 [← Real.rpow_one ‖x-y‖]
      exact Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) hxy hα.le hα₁
    exact (hd x y).trans ((mul_le_mul_of_nonneg_left hr hB).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (norm_nonneg _) _)))
  · have hr : 1 ≤ ‖x-y‖^α := Real.one_le_rpow (le_of_not_ge hxy) hα.le
    calc
      _ ≤ 2*B := (norm_sub_le _ _).trans (by linarith only [hD l (Nat.le_succ _) x, hD l (Nat.le_succ _) y])
      _ ≤ (2*B+1)*‖x-y‖^α := by
        linarith only [mul_le_mul_of_nonneg_left hr (show 0 ≤ 2*B+1 by positivity)]

theorem rescaledBump_holder {d l : ℕ} {α : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {amplitude h : ℝ}, 0 < amplitude → 0 < h → ∀ z x y : Ambient d,
      ‖iteratedFDeriv ℝ l (rescaledBump (l+α) amplitude h z) x -
        iteratedFDeriv ℝ l (rescaledBump (l+α) amplitude h z) y‖ ≤ amplitude*C*‖x-y‖^α := by
  obtain ⟨C,hC,hD⟩ := unitBump_holder (d := d) (l := l) hα hα₁
  refine ⟨C,hC,?_⟩
  intro amplitude h hamplitude hh z x y
  have hD_eq (t : Ambient d) :
      iteratedFDeriv ℝ l (rescaledBump (l+α) amplitude h z) t =
        (amplitude*h^α) • iteratedFDeriv ℝ l (unitBump d) (h⁻¹ • (t-z)) := by
    let F : Ambient d → ℝ := fun v => unitBump d (h⁻¹ • v)
    have hF : ContDiff ℝ ∞ F := (unitBump_smooth d).comp (contDiff_id.const_smul _)
    have hFt : ContDiffAt ℝ l (fun v => F (v-z)) t :=
      ((hF.comp (contDiff_id.sub contDiff_const)).of_le (by exact_mod_cast le_top)).contDiffAt
    change iteratedFDeriv ℝ l (fun v => (amplitude*h^((l : ℝ)+α)) • F (v-z)) t = _
    rw [iteratedFDeriv_const_smul_apply' hFt, iteratedFDeriv_comp_sub (f := F)]
    have ht : iteratedFDeriv ℝ l F = fun v =>
        (h⁻¹)^l • iteratedFDeriv ℝ l (unitBump d) (h⁻¹ • v) :=
      iteratedFDeriv_comp_const_smul _ ((unitBump_smooth d).of_le (by exact_mod_cast le_top))
    rw [ht]
    simp only [smul_smul, inv_pow]
    congr 1
    rw [add_comm (l : ℝ), Real.rpow_add_natCast hh.ne']
    field_simp
  rw [hD_eq x, hD_eq y, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (hD (h⁻¹ • (x-z)) (h⁻¹ • (y-z))) (by positivity)).trans_eq ?_
  rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh.le),
    Real.mul_rpow (inv_nonneg.mpr hh.le) (norm_nonneg _), Real.inv_rpow hh.le]
  field_simp [(Real.rpow_pos_of_pos hh α).ne']

end InfoTheory.PaperProofs.HolderKlLogFreeRisk
