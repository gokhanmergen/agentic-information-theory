import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.SqueezedOperationalMemory

/-! Operational transfer of the collective-spin variance bound at any
specified operating frequency. -/

open InfoTheory
open scoped Matrix InnerProductSpace ComplexOrder BigOperators

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

noncomputable section

variable {d m : ℕ} {K : Type} [Fintype K]

local notation "Probe" => EuclideanSpace ℂ (Fin d)

private def logicalFrameRotation (Ω τ ω₀ : ℝ) : LogicalOperator m :=
  Matrix.diagonal fun x => Complex.exp (Complex.I*((ω₀*τ*Ω*logicalMagnetization x:ℝ):ℂ))

private theorem logicalFrameRotation_conjTranspose_mul (Ω τ ω₀ : ℝ) :
    (logicalFrameRotation (m := m) Ω τ ω₀)ᴴ * logicalFrameRotation Ω τ ω₀ = 1 := by
  unfold logicalFrameRotation
  rw [Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal']
  have h (x : LogicalBits m) : star (Complex.exp (Complex.I*((ω₀*τ*Ω*logicalMagnetization x:ℝ):ℂ))) *
      Complex.exp (Complex.I*((ω₀*τ*Ω*logicalMagnetization x:ℝ):ℂ)) = 1 := by
    simp only [Complex.star_def,← Complex.exp_conj,map_mul,Complex.conj_I,Complex.conj_ofReal,neg_mul,
      ← Complex.exp_add,neg_add_cancel,Complex.exp_zero]
  simp only [Pi.mul_apply,Pi.star_apply,h,Matrix.diagonal_one]

private theorem logicalMemoryFrequencyPath_frame (Ω Γ τ ω₀ ω : ℝ) (ρ : LogicalOperator m) :
    let U := logicalFrameRotation Ω τ ω₀
    logicalMemoryFrequencyPath Ω Γ τ ω (U*ρ*Uᴴ) =
      logicalMemoryFrequencyPath Ω Γ τ (ω-ω₀) ρ := by
  dsimp only
  ext x y
  simp only [logicalMemoryFrequencyPath,logicalMemoryDecay,logicalFrameRotation,Matrix.of_apply,
    Matrix.diagonal_conjTranspose,Matrix.diagonal_mul,Matrix.mul_diagonal,Pi.star_apply,
    Complex.star_def,← Complex.exp_conj,map_mul,Complex.conj_I,Complex.conj_ofReal,Complex.ofReal_sub]
  calc
    _ = Complex.exp ((ω:ℂ)*(-Complex.I*((τ*Ω*(logicalMagnetization x-logicalMagnetization y):ℝ):ℂ)) +
        Complex.I*((ω₀*τ*Ω*logicalMagnetization x:ℝ):ℂ) -
        Complex.I*((ω₀*τ*Ω*logicalMagnetization y:ℝ):ℂ)) *
        (Real.exp (-2*Γ*τ):ℂ)^logicalDisagreement x y*ρ x y := by
          simp only [sub_eq_add_neg,Complex.exp_add,← neg_mul]
          ring
    _ = _ := by
      have he : (ω:ℂ)*(-Complex.I*((τ*Ω*(logicalMagnetization x-logicalMagnetization y):ℝ):ℂ)) +
          Complex.I*((ω₀*τ*Ω*logicalMagnetization x:ℝ):ℂ) -
          Complex.I*((ω₀*τ*Ω*logicalMagnetization y:ℝ):ℂ) =
          ((ω:ℂ)-(ω₀:ℂ))*(-Complex.I*((τ*Ω*(logicalMagnetization x-logicalMagnetization y):ℝ):ℂ)) := by
        push_cast
        ring
      rw [he]
      ring

/-- The exact finite collective-spin lower bound transfers to the
physical adaptive optimum for every positive interrogation time and
operating frequency. The initial memory may be entangled. -/
theorem squeezedMemory_spin_le_adaptiveSup (hm : 0 < m)
    (e : Fin d ≃ Fin d) (u : Probe) (hu : ‖u‖=1) (h : Fin d → ℝ) (J : K → Fin d → ℝ)
    (hh : ∀ s, h (e s) = -h s) (hJ : ∀ k s, J k (e s) = -J k s)
    (ω t : ℝ) (ht : 0 < t) (ρ : LogicalOperator m) (hρ : ρ.PosSemidef) (htrace : ρ.trace=1)
    (hvar : let Γ := ∑ k, (∑ s, Complex.normSq (u s)*J k s)^2
      let η := Real.exp (-2*Γ*(t/m))
      0 < η^2*(ρ*(logicalJy*logicalJy)).trace.re + (1-η^2)*m/4) :
    let Ω := ∑ s, Complex.normSq (u s)*h s
    let Γ := ∑ k, (∑ s, Complex.normSq (u s)*J k s)^2
    let τ := t/m
    let η := Real.exp (-2*Γ*τ)
    (2*τ*Ω*η*(ρ*logicalJx).trace.re)^2 /
      (η^2*(ρ*(logicalJy*logicalJy)).trace.re + (1-η^2)*m/4) ≤
        sSup (dephasingAdaptiveInformationValues h J ω t) := by
  dsimp only
  let Ω := ∑ s, Complex.normSq (u s)*h s
  let Γ := ∑ k, (∑ s, Complex.normSq (u s)*J k s)^2
  let τ := t/m
  let η := Real.exp (-2*Γ*τ)
  let U : LogicalOperator m := logicalFrameRotation Ω τ ω
  let ρ' := U*ρ*Uᴴ
  have hρ' : ρ'.PosSemidef := hρ.mul_mul_conjTranspose_same U
  have htrace' : ρ'.trace=1 := by
    change (U*ρ*Uᴴ).trace = _
    rw [Matrix.trace_mul_comm,← Matrix.mul_assoc,logicalFrameRotation_conjTranspose_mul,Matrix.one_mul,htrace]
  let T := logicalMemoryFrequencyTangent Ω Γ τ ρ
  have hframe (w : ℝ) : logicalMemoryFrequencyPath Ω Γ τ w ρ' = logicalMemoryFrequencyPath Ω Γ τ (w-ω) ρ :=
    logicalMemoryFrequencyPath_frame Ω Γ τ ω w ρ
  have hstate : logicalMemoryFrequencyPath Ω Γ τ ω ρ' = logicalMemoryDecay η ρ := by
    rw [hframe,sub_self]
    ext i j
    simp [logicalMemoryFrequencyPath,η]
  have hT : (Matrix.of fun i j => deriv (fun w => logicalMemoryFrequencyPath Ω Γ τ w ρ' i j) ω) = T := by
    ext i j
    have H := logicalMemoryFrequencyPath_hasDerivAt Ω Γ τ ρ i j
    have hq : HasDerivAt (fun w : ℝ => w-ω) 1 ω := (hasDerivAt_id ω).sub_const ω
    have H0 : HasDerivAt (fun w => logicalMemoryFrequencyPath Ω Γ τ w ρ i j) (T i j) (ω-ω) := by
      simpa only [sub_self,T] using H
    have H' := HasDerivAt.scomp (h := fun w : ℝ => w-ω) ω H0 hq
    simp_rw [hframe]
    simpa only [Matrix.of_apply,T,Function.comp_def,one_smul,sub_self] using H'.deriv
  let E := (T*logicalJy).trace.re
  let V := sldInformation (logicalMemoryDecay η ρ) logicalJy
  let c := E/V
  let X : LogicalOperator m := (c:ℂ) • logicalJy
  have hX : X.IsHermitian := by
    change ((c:ℂ) • logicalJy)ᴴ = _
    simp [X,logicalJy_isHermitian.eq]
  have H := squeezedMemoryObjective_le_adaptiveSup hm e u hu h J hh hJ ω t ht ρ' hρ' htrace' X hX
  dsimp only at H
  change sldObjective (logicalMemoryFrequencyPath Ω Γ τ ω ρ')
    (Matrix.of fun i j => deriv (fun w => logicalMemoryFrequencyPath Ω Γ τ w ρ' i j) ω) X ≤ _ at H
  rw [hstate,hT,show X = (c:ℂ) • logicalJy from rfl,sld_objective_scale] at H
  have hE : E = (2*τ*Ω*η)*(ρ*logicalJx).trace.re := by
    dsimp only [E,T]
    rw [logicalMemoryFrequencyTangent_trace_Jy,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  have hV : V = η^2*(ρ*(logicalJy*logicalJy)).trace.re + (1-η^2)*m/4 := by
    have hmoment := congrArg Complex.re (logicalMemoryDecay_trace_Jy_sq η ρ)
    have he : (1-(η:ℂ)^2)*(m:ℂ)/4 = (((1-η^2)*(m:ℝ)/4 : ℝ):ℂ) := by
      push_cast
      ring
    simp only [htrace,mul_one,he] at hmoment
    unfold V sldInformation
    simpa only [← Complex.ofReal_pow,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero] using hmoment
  have hVp : 0 < V := hV.symm ▸ hvar
  have heq : 2*c*E-c^2*V = E^2/V := by
    dsimp only [c]
    field_simp
    ring
  change 2*c*E-c^2*V ≤ _ at H
  rw [heq,hE,hV] at H
  exact H

end
end InfoTheory.PaperProofs.CorrelatedQuantumMetrology
