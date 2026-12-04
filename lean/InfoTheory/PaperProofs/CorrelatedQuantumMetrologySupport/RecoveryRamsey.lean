import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.RecoveryLogical
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.RamseySLD
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.SLDLimit
import Mathlib.Analysis.Calculus.Deriv.Star

/-! Ramsey information of the recovered logical limit. -/

open Filter
open scoped BigOperators Matrix Topology ComplexOrder

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

noncomputable section

variable {S K : Type*} [Fintype S] [Fintype K]

/-- The single-qubit visibility reached by repeated reflection recovery. -/
def recoveredLimitVisibility (Ω Γ t ω : ℝ) : ℂ :=
  Complex.exp ((t : ℂ) * (-2 * Complex.I * (ω : ℂ) * (Ω : ℂ) - 2 * (Γ : ℂ)))

/-- Exact SLD information at the recovered Ramsey limit. -/
theorem recoveredLimitRamsey_information (Ω Γ t ω : ℝ) :
    let z := recoveredLimitVisibility Ω Γ t ω
    ∃ L, IsSLD (ramseyState z) (ramseyTangent z (-2*Ω*t)) L ∧
      sldInformation (ramseyState z) L = 4*Ω^2*t^2*Real.exp (-4*Γ*t) := by
  dsimp only
  let z := recoveredLimitVisibility Ω Γ t ω
  obtain ⟨L,hL,hinfo⟩ := ramsey_sld_information z (-2*Ω*t)
  refine ⟨L,hL,?_⟩
  rw [hinfo]
  have hz : Complex.normSq z = Real.exp (-4*Γ*t) := by
    dsimp only [z, recoveredLimitVisibility]
    rw [Complex.normSq_eq_norm_sq, Complex.norm_exp, pow_two, ← Real.exp_add]
    congr 1
    simp [Complex.mul_re, Complex.mul_im, Complex.sub_re]
    ring
  rw [hz]
  ring

def scalarRamseyTangent (b : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, b/2; star b / 2, 0]

theorem ramseyState_hasDerivAt {f : ℝ → ℂ} {v : ℂ} {ω : ℝ}
    (hf : HasDerivAt f v ω) (i j : Fin 2) :
    HasDerivAt (fun t => ramseyState (f t) i j) (scalarRamseyTangent v i j) ω := by
  fin_cases i <;> fin_cases j
  · exact hasDerivAt_const _ _
  · exact hf.div_const (2:ℂ)
  · exact hf.star.div_const (2:ℂ)
  · exact hasDerivAt_const _ _

/-- Entrywise convergence of both the logical Ramsey states and their
frequency tangents. The derivative limit includes the product-rule factor
from all of the equal-duration physical recovery steps. -/
theorem recoveredRamsey_state_and_tangent_limit
    (p h : S → ℝ) (J : K → S → ℝ) (ω t : ℝ) (hp : ∑ s, p s = 1) (ht : 0 < t) :
    let Ω := ∑ s, p s * h s
    let Γ := ∑ k, (∑ s, p s * J k s)^2
    let z := recoveredLimitVisibility Ω Γ t ω
    let f := fun m : ℕ => fun u : ℝ => recoveredCoherence p h J u (t/m)^m
    (∀ i j, Tendsto (fun m => ramseyState (f m ω) i j) atTop (𝓝 ((ramseyState z) i j))) ∧
      ∀ i j, Tendsto (fun m => scalarRamseyTangent (deriv (f m) ω) i j) atTop
        (𝓝 (ramseyTangent z (-2*Ω*t) i j)) := by
  dsimp only
  let Ω := ∑ s, p s * h s
  let Γ := ∑ k, (∑ s, p s * J k s)^2
  let z := recoveredLimitVisibility Ω Γ t ω
  let f := fun m : ℕ => fun u : ℝ => recoveredCoherence p h J u (t/m)^m
  have hz : Tendsto (fun m => f m ω) atTop (𝓝 z) :=
    recoveredCoherence_power_limit p h J ω t hp ht
  have he : Tendsto (fun m => deriv (f m) ω) atTop (𝓝 ((t:ℂ) * z * (-2*Complex.I*(Ω:ℂ)))) :=
    recoveredCoherence_derivative_power_limit p h J ω t hp ht
  have b : (t:ℂ) * z * (-2*Complex.I*(Ω:ℂ)) = Complex.I*((-2*Ω*t : ℝ) : ℂ)*z := by
    push_cast
    ring
  rw [b] at he
  constructor
  · intro i j
    fin_cases i <;> fin_cases j
    · simpa [ramseyState] using tendsto_const_nhds (x := (1/2:ℂ)) (f := atTop (α := ℕ))
    · simpa [ramseyState, f, z, Ω, Γ] using hz.div_const (2:ℂ)
    · simpa [ramseyState, f, z, Ω, Γ] using ((continuous_star.continuousAt.tendsto).comp hz).div_const (2:ℂ)
    · simpa [ramseyState] using tendsto_const_nhds (x := (1/2:ℂ)) (f := atTop (α := ℕ))
  · intro i j
    fin_cases i <;> fin_cases j
    · simpa [scalarRamseyTangent, ramseyTangent] using tendsto_const_nhds (x := (0:ℂ)) (f := atTop (α := ℕ))
    · simpa [scalarRamseyTangent, ramseyTangent, f, z, Ω, Γ] using he.div_const (2:ℂ)
    · simpa [scalarRamseyTangent, ramseyTangent, f, z, Ω, Γ] using ((continuous_star.continuousAt.tendsto).comp he).div_const (2:ℂ)
    · simpa [scalarRamseyTangent, ramseyTangent] using tendsto_const_nhds (x := (0:ℂ)) (f := atTop (α := ℕ))

/-- A uniform upper bound on the finite logical Ramsey QFI bounds the
limit from above, giving the exact single-interrogation lower coefficient
when the finite Ramsey family is allowed operationally. -/
theorem recoveredRamsey_lower_of_uniform_bound
    (p h : S → ℝ) (J : K → S → ℝ) (ω t : ℝ) (hp : ∑ s, p s = 1) (ht : 0 < t)
    (c : ℝ)
    (hf : ∀ᶠ m : ℕ in atTop,
      let f := fun u => recoveredCoherence p h J u (t/m)^m
      let ρ := ramseyState (f ω)
      ρ.PosSemidef ∧ ∃ L, IsSLD ρ (scalarRamseyTangent (deriv f ω)) L ∧ sldInformation ρ L ≤ c) :
    let Ω := ∑ s, p s * h s
    let Γ := ∑ k, (∑ s, p s * J k s)^2
    4*Ω^2*t^2*Real.exp (-4*Γ*t) ≤ c := by
  let Ω := ∑ s, p s * h s
  let Γ := ∑ k, (∑ s, p s * J k s)^2
  let z := recoveredLimitVisibility Ω Γ t ω
  obtain ⟨L,hL,hinfo⟩ := recoveredLimitRamsey_information Ω Γ t ω
  obtain ⟨hρ,hA⟩ := recoveredRamsey_state_and_tangent_limit p h J ω t hp ht
  have he := sld_information_le_of_pointwise_limit
    (fun m : ℕ => ramseyState (recoveredCoherence p h J ω (t/m)^m))
    (fun m : ℕ => scalarRamseyTangent (deriv (fun u => recoveredCoherence p h J u (t/m)^m) ω))
    (ramseyState z) (ramseyTangent z (-2*Ω*t)) L hL hρ hA c hf
  change 4*Ω^2*t^2*Real.exp (-4*Γ*t) ≤ c
  rw [← hinfo]
  exact he

end
end InfoTheory.PaperProofs.CorrelatedQuantumMetrology
