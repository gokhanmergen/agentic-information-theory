import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.SqueezedOperationalSpin
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.SqueezedRaisedCosineX

/-! Transferring the complete raised-cosine branch to the operational
adaptive optimum. -/

open Filter
open scoped Topology Matrix InnerProductSpace BigOperators

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

noncomputable section

variable {d : ℕ} {K : Type} [Fintype K]

local notation "Probe" => EuclideanSpace ℂ (Fin d)

/-- Every allowed raised-cosine width yields the exact operational
squeezed lower bound of the correlated dephasing theorem. -/
theorem raisedCosineSqueezed_le_adaptiveSup
    (e : Fin d ≃ Fin d) (u : Probe) (hu : ‖u‖=1) (h : Fin d → ℝ) (J : K → Fin d → ℝ)
    (hh : ∀ s, h (e s) = -h s) (hJ : ∀ k s, J k (e s) = -J k s)
    (ω t : ℝ) (ht : 0 < t) (L : ℕ) (hL : 2 ≤ L) :
    let Ω := ∑ s, Complex.normSq (u s)*h s
    let Γ := ∑ k, (∑ s, Complex.normSq (u s)*J k s)^2
    4*Ω^2*t^2*Real.cos (raisedCosineAngle L)^2 / (4*raisedCosineVariance L+4*Γ*t) ≤
      sSup (dephasingAdaptiveInformationValues h J ω t) := by
  dsimp only
  let Ω := ∑ s, Complex.normSq (u s)*h s
  let Γ := ∑ k, (∑ s, Complex.normSq (u s)*J k s)^2
  let Δ := raisedCosineVariance L
  let x := 4*Γ*t
  have hΓ : 0 ≤ Γ := by dsimp only [Γ]; positivity
  have hx : 0 ≤ x := by dsimp only [x]; positivity
  have hΔ : 0 < Δ := raisedCosineVariance_pos L hL
  have hL' : 0 < L := by omega
  let f (j : ℕ) := 4*Ω^2*t^2*(raisedCosineDickeMean (2*j) L)^2 /
    (4*Δ + (2*j:ℕ)*(Real.exp (x/(2*j:ℕ))-1))
  have hmul : Tendsto (fun j : ℕ => 2*j) atTop atTop :=
    tendsto_atTop_mono (fun j => show j ≤ 2*j by omega) tendsto_id
  have hf : Tendsto f atTop (𝓝 (4*Ω^2*t^2*Real.cos (raisedCosineAngle L)^2 / (4*Δ+x))) := by
    have hn := (((raisedCosineDickeMean_tendsto L hL').comp hmul).pow 2).const_mul (4*Ω^2*t^2)
    have hd := (tendsto_const_nhds (x := 4*Δ)).add ((squeezedMemory_variance_increment_limit x).comp hmul)
    exact hn.div hd (by positivity)
  apply le_of_tendsto hf
  filter_upwards [eventually_ge_atTop L] with j hj
  have hj' : 0 < j := hL'.trans_le hj
  have hcount : 0 < 2*j := by omega
  let τ := t/(2*j:ℕ)
  let η := Real.exp (-2*Γ*τ)
  let μ := raisedCosineDickeMean (2*j) L
  have hη : 0 < η := Real.exp_pos _
  have hηle : η ≤ 1 := Real.exp_le_one_iff.2 (by
    have hτ : 0 ≤ τ := by dsimp only [τ]; positivity
    linarith [mul_nonneg hΓ hτ])
  have hxη : η^2 * Real.exp (x/(2*j:ℕ)) = 1 := by
    dsimp only [x,η,τ]
    rw [pow_two,← Real.exp_add,← Real.exp_add]
    have he : -2*Γ*(t/(2*j:ℕ))+ -2*Γ*(t/(2*j:ℕ))+ 4*Γ*t/(2*j:ℕ) = 0 := by ring
    rw [he,Real.exp_zero]
  have hV : 0 < η^2*Δ+(1-η^2)*(2*j:ℕ)/4 := by
    have H : η^2 ≤ (1:ℝ)^2 := pow_le_pow_left₀ hη.le hηle 2
    rw [one_pow] at H
    positivity
  let ρ := raisedCosineMemoryState j L
  have hρ := raisedCosineMemoryState_posSemidef j L
  have htrace := raisedCosineMemoryState_trace j L hL' hj
  have hY : (ρ*(logicalJy*logicalJy)).trace.re = Δ := raisedCosineMemoryState_Jy_variance_eq j L hL' hj
  have hX : (ρ*logicalJx).trace.re = j*μ := by
    have H := (div_eq_iff (show (j:ℝ) ≠ 0 by positivity)).1
      (raisedCosineMemoryState_X_normalized j L hL' hj)
    exact H.trans (mul_comm _ _)
  have H := squeezedMemory_spin_le_adaptiveSup hcount e u hu h J hh hJ ω t ht ρ hρ htrace
    (by dsimp only; rw [hY]; exact hV)
  dsimp only at H
  change (2*τ*Ω*η*(ρ*logicalJx).trace.re)^2 /
    (η^2*(ρ*(logicalJy*logicalJy)).trace.re+(1-η^2)*(2*j:ℕ)/4) ≤ _ at H
  rw [hX,hY] at H
  refine le_trans ?_ H
  apply le_of_eq
  have hDen : 0 < 4*Δ+(2*j:ℕ)*(Real.exp (x/(2*j:ℕ))-1) := by
    have hE : 1 ≤ Real.exp (x/(2*j:ℕ)) := Real.one_le_exp_iff.2 (by positivity)
    positivity
  change (4*Ω^2*t^2*μ^2/(4*Δ+(2*j:ℕ)*(Real.exp (x/(2*j:ℕ))-1))) = _
  have heN : (2*τ*Ω*η*(j*μ))^2 = Ω^2*t^2*η^2*μ^2 := by
    dsimp only [τ]
    push_cast
    field_simp
  rw [heN]
  apply (div_eq_div_iff hDen.ne' hV.ne').2
  linear_combination -(Ω^2*t^2*μ^2*(2*j:ℕ)) * hxη

end
end InfoTheory.PaperProofs.CorrelatedQuantumMetrology
