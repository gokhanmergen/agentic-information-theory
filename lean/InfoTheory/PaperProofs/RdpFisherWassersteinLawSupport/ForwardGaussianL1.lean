import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.ForwardGaussianSemigroup
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Continuity of Lebesgue (L^1) under translations

Approximation by compactly supported continuous functions, combined with
dominated convergence on a fixed compact set, handles finite-dimensional
Lebesgue densities without smoothness assumptions.
-/

open MeasureTheory Filter
open scoped ENNReal Topology

namespace InfoTheory.PaperProofs.RdpFisherWassersteinLaw

noncomputable section

variable {d : ℕ}

private abbrev Coordinates (d : ℕ) := Fin d → ℝ

private theorem compact_translation_tendsto {g : Coordinates d → ℝ}
    (hg : Continuous g) (hc : HasCompactSupport g) :
    Tendsto (fun s : Coordinates d => ∫ y, ‖g (y-s) - g y‖) (𝓝 0) (𝓝 0) := by
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuous hg
  obtain ⟨R, hR⟩ := hc.isBounded.subset_closedBall (0 : Coordinates d)
  let U := Metric.closedBall (0 : Coordinates d) (R + 1)
  let D := U.indicator (fun _ : Coordinates d => 2 * B)
  let F (s y : Coordinates d) := ‖g (y-s) - g y‖
  have hD : Integrable D volume :=
    (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne).integrable_indicator
      Metric.isClosed_closedBall.measurableSet
  have hB₀ : 0 ≤ B := (norm_nonneg (g 0)).trans (hB 0)
  have hNm : ∀ᶠ s : Coordinates d in 𝓝 0, AEStronglyMeasurable (F s) volume :=
    Eventually.of_forall fun _ => ((hg.comp (continuous_id.sub continuous_const)).sub hg).norm.aestronglyMeasurable
  have hN : ∀ᶠ s : Coordinates d in 𝓝 0, ∀ᵐ y ∂volume, ‖F s y‖ ≤ D y := by
    filter_upwards [Metric.ball_mem_nhds (0 : Coordinates d) one_pos] with s hs
    have hs' : ‖s‖ < 1 := by simpa [Metric.mem_ball] using hs
    refine ae_of_all _ fun y => ?_
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    by_cases hy : y ∈ U
    · rw [show D y = 2 * B from Set.indicator_of_mem hy _]
      have hh := (norm_sub_le (g (y-s)) (g y)).trans (add_le_add (hB _) (hB _))
      simpa only [F, two_mul] using hh
    · have hy' : R + 1 < ‖y‖ := by simpa [U, Metric.mem_closedBall, not_le] using hy
      have hys : R < ‖y - s‖ := by
        have hh := norm_add_le (y-s) s
        rw [sub_add_cancel] at hh
        linarith
      have hz (x : Coordinates d) (hx : R < ‖x‖) : g x = 0 := by
        by_contra! hne
        have hh := hR (subset_tsupport g hne)
        have : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall] using hh
        exact (not_le.mpr hx) this
      rw [show D y = 0 from Set.indicator_of_notMem hy _]
      simp [F, hz (y-s) hys, hz y (by linarith)]
  have hlim : ∀ᵐ y ∂volume, Tendsto (fun s : Coordinates d => F s y) (𝓝 0) (𝓝 0) :=
    ae_of_all _ fun y => by
      have hh : Continuous (fun s : Coordinates d => F s y) :=
        ((hg.comp (continuous_const.sub continuous_id)).sub continuous_const).norm
      simpa [F] using hh.continuousAt.tendsto (x := (0 : Coordinates d))
  simpa only [F, integral_zero] using tendsto_integral_filter_of_dominated_convergence
    (μ := volume) (f := fun _ : Coordinates d => (0 : ℝ)) D hNm hN hD hlim

/-- Lebesgue (L^1) continuity under translations in the same coordinates
as the forward Gaussian density. -/
theorem integral_norm_translation_sub_tendsto (f : Coordinates d → ℝ) (hf : Integrable f volume) :
    Tendsto (fun s : Coordinates d => ∫ y, ‖f (y-s) - f y‖) (𝓝 0) (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    exact Eventually.of_forall fun _ => ha.trans_le (integral_nonneg fun _ => norm_nonneg _)
  · intro ε hε
    obtain ⟨g, hgc, hfg, hg, hgi⟩ :=
      hf.exists_hasCompactSupport_integral_sub_le (show 0 < ε / 4 by positivity)
    have hlim := (tendsto_order.1 (compact_translation_tendsto hg hgc)).2 (ε / 4) (by positivity)
    filter_upwards [hlim] with s ha
    have h1 : Integrable (fun y => ‖f (y - s) - g (y - s)‖) volume :=
      ((hf.sub hgi).comp_sub_right s).norm
    have h2 : Integrable (fun y => ‖g (y - s) - g y‖) volume :=
      ((hgi.comp_sub_right s).sub hgi).norm
    have h3 : Integrable (fun y => ‖f y - g y‖) volume := (hf.sub hgi).norm
    have hi : Integrable (fun y => ‖f (y - s) - f y‖) volume :=
      ((hf.comp_sub_right s).sub hf).norm
    have hpt (y : Coordinates d) :
        ‖f (y - s) - f y‖ ≤ ‖f (y - s) - g (y - s)‖ + ‖g (y - s) - g y‖ + ‖f y - g y‖ := by
      have ha := dist_triangle (f (y-s)) (g (y-s)) (f y)
      have hb := dist_triangle (g (y-s)) (g y) (f y)
      simp only [dist_eq_norm] at ha hb
      rw [norm_sub_rev (g y)] at hb
      linarith
    have hb := integral_mono hi ((h1.add h2).add h3) hpt
    have h12 : Integrable (fun y => ‖f (y - s) - g (y - s)‖ + ‖g (y - s) - g y‖) volume :=
      h1.add h2
    change (∫ y, ‖f (y - s) - f y‖) ≤
      ∫ y, ‖f (y-s) - g (y-s)‖ + ‖g (y-s) - g y‖ + ‖f y - g y‖ at hb
    rw [integral_add h12 h3, integral_add h1 h2, integral_sub_right_eq_self
      (fun y => ‖f y - g y‖) s] at hb
    linarith only [ha, hb, hfg, hε]

end
end InfoTheory.PaperProofs.RdpFisherWassersteinLaw
