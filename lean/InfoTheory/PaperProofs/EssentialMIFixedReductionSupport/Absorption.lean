import InfoTheory.PaperProofs.EssentialMIFixedReductionSupport.Scalar
import InfoTheory.PaperProofs.EssentialMIFixedReductionSupport.Laplace
import Mathlib.Analysis.Calculus.Taylor

/-!
# Clipped-dual control of a light merge

The clipping threshold and the absorption ratio are uniform in the two
likelihood ratios. This gives a bound for adjacent masses regardless of the
target alphabet.
-/

open Set Filter
open scoped Topology BigOperators

namespace InfoTheory.PaperProofs.EssentialMIFixedReduction

theorem klKernel_eq_mul_phi {x a : ℝ} (ha : 0 < a) :
    klKernel x a = a * phi (x / a) := by
  unfold klKernel phi
  field_simp [ha.ne']

theorem klKernel_nonnegative {x a : ℝ} (hx : 0 ≤ x) (ha : 0 < a) :
    0 ≤ klKernel x a := by
  rw [klKernel_eq_mul_phi ha]
  exact mul_nonneg ha.le (phi_nonneg (div_nonneg hx ha.le))

private theorem phi_antitoneOn : AntitoneOn phi (Icc 0 1) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) continuous_phi.continuousOn ?_ ?_
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_phi hx.1.ne').differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [(hasDerivAt_phi hx.1.ne').deriv]
    exact Real.log_nonpos hx.1.le hx.2.le

private noncomputable def expRemainder (t : ℝ) : ℝ := Real.exp t - 1 - t

private theorem expRemainder_quad (t : ℝ) :
    Real.exp (min 0 t) * (t ^ 2 / 2) ≤ expRemainder t ∧
      expRemainder t ≤ Real.exp (max 0 t) * (t ^ 2 / 2) := by
  by_cases ht : t = 0
  · simp [ht, expRemainder]
  have ht' : 0 ≠ t := Ne.symm ht
  obtain ⟨s, hs, h⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (x := t) (x₀ := 0) (n := 1)
    ht' Real.contDiff_exp.contDiffOn
  have hd : iteratedDerivWithin 1 Real.exp (uIcc 0 t) 0 = 1 := by
    rw [iteratedDerivWithin_one,
      (Real.hasDerivAt_exp 0).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_uIcc ht' _ left_mem_uIcc), Real.exp_zero]
  rw [iteratedDerivWithin_one] at hd
  simp [taylorWithinEval_succ, taylor_within_zero_eval, hd, iteratedDeriv_eq_iterate,
    Real.iter_deriv_exp, Nat.factorial] at h
  have hh : expRemainder t = Real.exp s * (t ^ 2 / 2) := by
    unfold expRemainder
    linarith
  rw [hh]
  exact ⟨mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hs.1.le) (by positivity),
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hs.2.le) (by positivity)⟩

private theorem expRemainder_le_dual {t : ℝ} (ht : 0 ≤ t) :
    expRemainder t ≤ phi (Real.exp t) := by
  let g := fun z : ℝ => phi (Real.exp z) - expRemainder z
  have hg : Continuous g := by
    exact (continuous_phi.comp Real.continuous_exp).sub (by unfold expRemainder; fun_prop)
  have hd (z : ℝ) : HasDerivAt g (phi (Real.exp z)) z := by
    have h := ((hasDerivAt_phi (Real.exp_ne_zero z)).comp z (Real.hasDerivAt_exp z)).sub
      (((Real.hasDerivAt_exp z).sub_const 1).sub (hasDerivAt_id z))
    convert h using 1
    · rfl
    · simp [phi, Real.log_exp]
      ring
  have hm : MonotoneOn g (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hg.continuousOn
      (fun z _ => (hd z).differentiableAt.differentiableWithinAt) ?_
    intro z _
    rw [(hd z).deriv]
    exact phi_nonneg (Real.exp_pos z).le
  have h := hm (show (0 : ℝ) ∈ Ici 0 by simp) (show t ∈ Ici 0 from ht) ht
  have hg₀ : g 0 = 0 := by simp [g, expRemainder, phi_one]
  rw [hg₀] at h
  exact sub_nonneg.mp h

private theorem dualIdentity {x a : ℝ} (hx : 0 ≤ x) (ha : 0 < a) (t : ℝ) :
    klKernel x a - (t * (x - a) - a * expRemainder t) =
      klKernel x (a * Real.exp t) := by
  rcases eq_or_lt_of_le hx with rfl | hx
  · simp [klKernel, expRemainder]
    ring
  · unfold klKernel expRemainder
    rw [Real.log_div hx.ne' ha.ne', Real.log_div hx.ne' (by positivity),
      Real.log_mul ha.ne' (Real.exp_ne_zero t), Real.log_exp]
    ring

private theorem dualLower {x a : ℝ} (hx : 0 ≤ x) (ha : 0 < a) (t : ℝ) :
    t * (x - a) - a * expRemainder t ≤ klKernel x a := by
  apply sub_nonneg.mp
  rw [dualIdentity hx ha]
  exact klKernel_nonnegative hx (by positivity)

private theorem expRemainder_pair {η H t : ℝ} (hη : 0 < η) (hH : 0 ≤ H) (ht : -H ≤ t) :
    expRemainder t + η * expRemainder (-t / η) ≤
      (1 + Real.exp H * Real.exp (H / η) / η) * expRemainder t := by
  have hquad := expRemainder_quad t
  have hquad' := expRemainder_quad (-t / η)
  have heH : 1 ≤ Real.exp H := Real.one_le_exp hH
  have heHη : 1 ≤ Real.exp (H / η) := Real.one_le_exp (div_nonneg hH hη.le)
  have hsq : 0 ≤ t ^ 2 / 2 := by positivity
  by_cases htp : 0 ≤ t
  · rw [min_eq_left htp, Real.exp_zero, one_mul] at hquad
    rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr htp) hη.le),
      Real.exp_zero, one_mul] at hquad'
    have h := mul_le_mul_of_nonneg_left hquad'.2 hη.le
    have hid : η * ((-t / η) ^ 2 / 2) = (t ^ 2 / 2) / η := by field_simp
    rw [hid] at h
    have hp : 1 ≤ Real.exp H * Real.exp (H / η) := one_le_mul_of_one_le_of_one_le heH heHη
    have h₂ := mul_le_mul_of_nonneg_right hp (div_nonneg hsq hη.le)
    have h₃ := mul_le_mul_of_nonneg_left hquad.1
      (show 0 ≤ Real.exp H * Real.exp (H / η) / η by positivity)
    nlinarith only [h, h₂, h₃,
      show Real.exp H * Real.exp (H / η) * (t ^ 2 / 2 / η) =
        Real.exp H * Real.exp (H / η) / η * (t ^ 2 / 2) by ring]
  · have htn := (lt_of_not_ge htp).le
    rw [min_eq_right htn] at hquad
    rw [max_eq_right (div_nonneg (neg_nonneg.mpr htn) hη.le)] at hquad'
    have hExp := Real.exp_le_exp.mpr (show -t / η ≤ H / η from
      div_le_div_of_nonneg_right (by linarith) hη.le)
    have hExp' := Real.exp_le_exp.mpr ht
    have heq : Real.exp H * Real.exp (-H) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hlo : t ^ 2 / 2 ≤ Real.exp H * expRemainder t := by
      have h := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right hExp' hsq).trans hquad.1) (Real.exp_pos H).le
      rwa [← mul_assoc, heq, one_mul] at h
    have hhi : expRemainder (-t / η) ≤ Real.exp (H / η) * ((-t / η) ^ 2 / 2) :=
      hquad'.2.trans (mul_le_mul_of_nonneg_right hExp (by positivity))
    have h := mul_le_mul_of_nonneg_left hhi hη.le
    have hid : η * (Real.exp (H / η) * ((-t / η) ^ 2 / 2)) =
        (Real.exp (H / η) / η) * (t ^ 2 / 2) := by field_simp
    rw [hid] at h
    have h₁ := mul_le_mul_of_nonneg_left hlo (show 0 ≤ Real.exp (H / η) / η by positivity)
    calc
      expRemainder t + η * expRemainder (-t / η) ≤
          expRemainder t + Real.exp (H / η) / η * (Real.exp H * expRemainder t) :=
        add_le_add le_rfl (h.trans h₁)
      _ = _ := by ring

private theorem expRemainder_le_phi {H t : ℝ} (hH : 0 ≤ H) (ht : -H ≤ t) :
    expRemainder t ≤ Real.exp H * phi (Real.exp t) := by
  by_cases htp : 0 ≤ t
  · exact (expRemainder_le_dual htp).trans
      (le_mul_of_one_le_left (phi_nonneg (Real.exp_pos _).le) (Real.one_le_exp hH))
  · have htn := (lt_of_not_ge htp).le
    have h₁ := (expRemainder_quad t).2
    rw [max_eq_left htn, Real.exp_zero, one_mul] at h₁
    have h₂ := (expRemainder_quad (-t)).1
    rw [min_eq_left (neg_nonneg.mpr htn), Real.exp_zero, one_mul, neg_sq] at h₂
    have hid : phi (Real.exp t) = Real.exp t * expRemainder (-t) := by
      unfold phi expRemainder
      rw [Real.log_exp, mul_sub, mul_sub, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
      ring
    have hexp : 1 ≤ Real.exp H * Real.exp t := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by linarith)
    have hnn : 0 ≤ expRemainder (-t) := (by positivity : (0 : ℝ) ≤ t ^ 2 / 2).trans h₂
    rw [hid, ← mul_assoc]
    exact h₁.trans (h₂.trans (le_mul_of_one_le_left hnn hexp))

private theorem exists_clip_threshold {η : ℝ} (hη : 0 < η) :
    ∃ H : ℝ, 0 ≤ H ∧ Real.exp (-H) ≤ η / 4 ∧ 1 / 2 ≤ phi (Real.exp (-H)) := by
  have hlim := Real.tendsto_exp_neg_atTop_nhds_zero
  have hlim' : Tendsto (fun H : ℝ => phi (Real.exp (-H))) atTop (𝓝 1) := by
    simpa only [Function.comp_def, phi_zero] using
      (continuous_phi.continuousAt (x := 0)).tendsto.comp hlim
  have hevent : ∀ᶠ H : ℝ in atTop, 0 ≤ H ∧
      Real.exp (-H) ≤ η / 4 ∧ 1 / 2 ≤ phi (Real.exp (-H)) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ),
      hlim.eventually (Iio_mem_nhds (show (0 : ℝ) < η / 4 by positivity)),
      hlim'.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with H hH ha hb
    exact ⟨hH, ha.le, hb.le⟩
  exact hevent.exists

/-- Clipped-dual absorption. The mass-ratio test depends only on `η`.
The inequality holds for zero as well as positive likelihood ratios. -/
theorem kl_absorption {η : ℝ} (hη : 0 < η) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ {a b x y : ℝ},
      0 < a → 0 < b → b ≤ κ * a → 0 ≤ x → 0 ≤ y →
      (1 - η) * klKernel x a - η * klKernel y b ≤ klKernel (x + y) (a + b) := by
  obtain ⟨H, hH, hclipSmall, hclipLarge⟩ := exists_clip_threshold hη
  let D := 1 + Real.exp H * Real.exp (H / η) / η
  let κ := η / (2 * Real.exp H * D)
  have hD : 0 < D := by dsimp [D]; positivity
  have hκ : 0 < κ := by dsimp [κ]; positivity
  refine ⟨κ, hκ, ?_⟩
  intro a b x y ha hb hba hx hy
  let d := a * Real.exp (-H)
  let t := if x ≤ d then -H else Real.log (x / a)
  have hd : 0 < d := by dsimp [d]; positivity
  have hcut : Real.exp (-H) ≤ 1 := by
    simpa using Real.exp_le_exp.mpr (show -H ≤ 0 by linarith)
  have hclip_aux (hxd : x ≤ d) :
      phi (Real.exp (-H)) ≤ phi (x / a) := by
    have hdiv : x / a ≤ Real.exp (-H) := (div_le_iff₀ ha).mpr (by simpa [d, mul_comm] using hxd)
    exact phi_antitoneOn ⟨div_nonneg hx ha.le, hdiv.trans hcut⟩
      ⟨(Real.exp_pos _).le, hcut⟩ hdiv
  have huncut (hxd : ¬ x ≤ d) : 0 < x / a ∧ Real.exp (-H) < x / a := by
    have hdiv := (lt_div_iff₀ ha).mpr (by simpa [d, mul_comm] using lt_of_not_ge hxd)
    exact ⟨(Real.exp_pos _).trans hdiv, hdiv⟩
  have ht : -H ≤ t := by
    unfold t
    split_ifs with h
    · exact le_rfl
    · rw [← Real.log_exp (-H)]
      exact (Real.strictMonoOn_log (Real.exp_pos _) (huncut h).1 (huncut h).2).le
  have hmain : a * phi (Real.exp t) ≤ klKernel x a := by
    rw [klKernel_eq_mul_phi ha]
    apply mul_le_mul_of_nonneg_left _ ha.le
    unfold t
    split_ifs with h
    · exact hclip_aux h
    · rw [Real.exp_log (huncut h).1]
  have hcost : klKernel x (a * Real.exp t) ≤ η / 2 * klKernel x a := by
    unfold t
    split_ifs with h
    · change klKernel x d ≤ _
      have hxd : x / d ≤ 1 := (div_le_one hd).mpr h
      have hl : Real.log (x / d) ≤ 0 := Real.log_nonpos (div_nonneg hx hd.le) hxd
      have hk : klKernel x d ≤ d := by
        unfold klKernel
        linarith [mul_nonpos_of_nonneg_of_nonpos hx hl]
      have hscaled : a / 2 ≤ klKernel x a := by
        rw [klKernel_eq_mul_phi ha]
        linarith [mul_le_mul_of_nonneg_left (hclipLarge.trans (hclip_aux h)) ha.le]
      apply hk.trans
      have hbnd := mul_le_mul_of_nonneg_left hclipSmall ha.le
      have hbnd' := mul_le_mul_of_nonneg_left hscaled (show 0 ≤ η / 2 by positivity)
      dsimp [d]
      nlinarith only [hbnd, hbnd']
    · have he : a * (x / a) = x := by field_simp
      rw [Real.exp_log (huncut h).1, he]
      simp [klKernel]
      exact mul_nonneg (by positivity) (klKernel_nonnegative hx ha)
  have hrem : b * (expRemainder t + η * expRemainder (-t / η)) ≤
      η / 2 * klKernel x a := by
    have h₁ := mul_le_mul_of_nonneg_left (expRemainder_pair hη hH ht) hb.le
    have h₂ := mul_le_mul_of_nonneg_left (expRemainder_le_phi hH ht)
      (show 0 ≤ b * D by positivity)
    have h₃ : b * D * Real.exp H ≤ η / 2 * a := by
      have hh := mul_le_mul_of_nonneg_right hba (show 0 ≤ D * Real.exp H by positivity)
      convert hh using 1
      · ring
      · dsimp [κ]
        field_simp [hD.ne', Real.exp_ne_zero]
    have h₄ := mul_le_mul_of_nonneg_right h₃ (phi_nonneg (Real.exp_pos t).le)
    have h₅ := mul_le_mul_of_nonneg_left hmain (show 0 ≤ η / 2 by positivity)
    change _ ≤ b * (D * expRemainder t) at h₁
    nlinarith only [h₁, h₂, h₄, h₅]
  have hdual := dualIdentity hx ha t
  have hbig := dualLower (add_nonneg hx hy) (add_pos ha hb) t
  have hsmall := mul_le_mul_of_nonneg_left (dualLower hy hb (-t / η)) hη.le
  have hcancel : η * (-t / η) = -t := by field_simp
  rw [mul_sub, ← mul_assoc, hcancel] at hsmall
  nlinarith only [hbig, hsmall, hdual, hcost, hrem]

end InfoTheory.PaperProofs.EssentialMIFixedReduction
