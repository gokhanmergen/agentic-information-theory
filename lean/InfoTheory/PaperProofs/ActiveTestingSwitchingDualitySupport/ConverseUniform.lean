module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.OperationalConverse
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

open Filter
open scoped Topology

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

variable {X : Type*} {ℱ : Filter X} {L ε ζ : X → ℝ}

private theorem tendsto_stop_slack {B η v K : ℝ}
    (hB : 0 ≤ B) (hK : 0 < K) (hη : 0 < η)
    (hL : Tendsto L ℱ atTop) (hε : Tendsto ε ℱ (𝓝 0))
    (hζ : Tendsto (fun x => ζ x / L x) ℱ (𝓝 0)) :
    Tendsto (fun x => stoppedDwellSlack (ε x) η (L x) (ζ x) (v^2*B*L x/K)) ℱ (𝓝 0) := by
  have he : Tendsto (fun x => ε x / η) ℱ (𝓝 0) := by simpa using hε.div_const η
  have hz : Tendsto (fun x => (ζ x + Real.log (2/η)) / L x) ℱ (𝓝 0) := by
    simpa only [add_div, add_zero] using hζ.add (hL.const_div_atTop (Real.log (2/η)))
  let k := v^2*B/K
  have hk : 0 ≤ k := div_nonneg (mul_nonneg (sq_nonneg v) hB) hK.le
  have hr : Tendsto (fun x => (Real.sqrt k/η) / Real.sqrt (L x)) ℱ (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp hL).const_div_atTop _
  have hr' : Tendsto (fun x => Real.sqrt (v^2*B*L x/K)/(η*L x)) ℱ (𝓝 0) := by
    apply hr.congr'
    filter_upwards [hL.eventually_gt_atTop 0] with x hx
    have hsq := Real.sq_sqrt hx.le
    have ht : v^2*B*L x/K = k*L x := by dsimp [k]; ring
    rw [ht, Real.sqrt_mul hk, ← hsq]
    rw [Real.sqrt_sq (Real.sqrt_nonneg _)]
    have hn : Real.sqrt (L x) ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
    field_simp
  simpa only [stoppedDwellSlack, add_zero] using (he.add hz).add hr'

/-- At any fixed depth all stopping margins eventually hold, even
after propagating the increased budget and the relaxed error and
likelihood bounds needed by the restarted policies. -/
theorem eventually_converseReady {B η δ v K : ℝ} (hB : 0 ≤ B) (hK : 0 < K)
    (hη : 0 < η) (hδ : 0 < δ) (hL : Tendsto L ℱ atTop) (hε : Tendsto ε ℱ (𝓝 0))
    (hζ : Tendsto (fun x => ζ x / L x) ℱ (𝓝 0)) (r : ℕ) :
    ∀ᶠ x in ℱ, converseReady η δ (L x) v K r B (ε x) (ζ x) := by
  induction r generalizing B ε ζ with
  | zero => exact Eventually.of_forall fun _ => trivial
  | succ r ih =>
    have hε' : Tendsto (fun x => Real.sqrt (ε x)) ℱ (𝓝 0) := by
      have hh : Tendsto (fun x => Real.sqrt (ε x)) ℱ (𝓝 (Real.sqrt 0)) :=
        ((Real.continuous_sqrt.tendsto 0).comp hε).congr (fun _ => rfl)
      simpa only [Real.sqrt_zero] using hh
    have hζ' : Tendsto (fun x => (ζ x + Real.log (1/η))/L x) ℱ (𝓝 0) := by
      simpa only [add_div,add_zero] using hζ.add (hL.const_div_atTop (Real.log (1/η)))
    have hNext := ih (div_nonneg hB hη.le) hε' hζ'
    have hstop := (tendsto_stop_slack (v := v) hB hK hη hL hε hζ).eventually_lt_const
      (by linarith only [hδ] : 0 < 2*δ)
    have he := hε.eventually_lt_const (by linarith only [hη] : 0 < η/2)
    filter_upwards [he,hstop,hNext] with x hx hz hnext
    exact ⟨hx.le,hz.le,hnext⟩

/-- The accumulated discard error tends to zero for any fixed depth. -/
theorem tendsto_converseLoss {m v K η δ B floor : ℝ}
    (hL : Tendsto L ℱ atTop) (hε : Tendsto ε ℱ (𝓝 0)) (r : ℕ) :
    Tendsto (fun x => converseLoss m v K η δ (L x) floor r B (ε x)) ℱ (𝓝 0) := by
  induction r generalizing B ε with
  | zero => exact tendsto_const_nhds
  | succ r ih =>
    have hε' : Tendsto (fun x => Real.sqrt (ε x)) ℱ (𝓝 0) := by
      have hh : Tendsto (fun x => Real.sqrt (ε x)) ℱ (𝓝 (Real.sqrt 0)) :=
        ((Real.continuous_sqrt.tendsto 0).comp hε).congr (fun _ => rfl)
      simpa only [Real.sqrt_zero] using hh
    have ht1 : Tendsto (fun x => m * Real.sqrt (ε x)) ℱ (𝓝 0) := by
      simpa using hε'.const_mul m
    have ht2 : Tendsto (fun x => m^2*v^2*B/(K*δ^2*L x)) ℱ (𝓝 0) := by
      apply (hL.const_div_atTop (m^2*v^2*B/(K*δ^2))).congr
      intro x
      simp [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]
    have hs : Tendsto (fun x => switchingException m v K δ (L x) B (ε x)) ℱ (𝓝 0) := by
      simpa only [switchingException, add_zero] using ht1.add ht2
    have hi := ih (B := B/η) hε'
    simpa only [converseLoss, mul_zero, zero_mul, add_zero] using
      (hi.const_mul m).add ((hs.mul_const ((r:ℝ)+1)).mul_const floor)

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
