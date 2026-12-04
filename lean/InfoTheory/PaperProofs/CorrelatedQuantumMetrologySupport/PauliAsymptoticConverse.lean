import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.PauliOperationalScaling
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.LindbladOperationalConverse

/-! Exact Heisenberg coefficient and zero-amplitude SQL for the
physical multi-axis operational QFI. -/

open Filter
open scoped BigOperators Matrix Matrix.Norms.L2Operator Topology

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

noncomputable section

variable {n : ℕ} {KX KY KZ : Type*} [Fintype KX] [Fintype KY] [Fintype KZ]

/-- The physical adaptive QFI obeys the asymptotic gauge upper bound
with the attained Schur–Hadamard coefficient, uniformly in the
operating frequency and interrogation time. -/
theorem pauliAdaptiveInformation_le_distance_gauge
    (X : Matrix (Fin n) KX ℝ) (Y : Matrix (Fin n) KY ℝ) (Z : Matrix (Fin n) KZ ℝ) (g : Fin n → ℝ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (ω t : ℝ), 0 ≤ t →
      sSup (lindbladAdaptiveInformationValues (spinPauliJump .z g) (physicalPauliJumps X Y Z) ω t) ≤
        4*(Real.sqrt (t*c)+t*pauliHeisenbergAmplitude X Y Z g)^2 := by
  let H := spinPauliJump .z g
  let J := physicalPauliJumps X Y Z
  obtain ⟨S,hS,hSh,hlam⟩ := (pauliLindbladDistance_isLeast X Y Z g).1
  have hJ (k : KX ⊕ KY ⊕ KZ) : (J k).IsHermitian := by
    rcases k with k | (k | k)
    · exact spinPauliJump_isHermitian .x _
    · exact spinPauliJump_isHermitian .y _
    · exact spinPauliJump_isHermitian .z _
  obtain ⟨h₀,a,η,hη,hG⟩ := pauliLindbladSpan_has_Hermitian_gauge J hJ S hSh hS
  refine ⟨‖∑ k, (lindbladGaugeNoise J a η k)ᴴ*lindbladGaugeNoise J a η k‖,norm_nonneg _,?_⟩
  intro ω t ht
  have h := lindbladAdaptiveInformationSup_gauged_le H (spinPauliJump_isHermitian .z g) J h₀ a η hη ω t ht
  dsimp only at h
  change pauliHeisenbergAmplitude X Y Z g = ‖H-S‖ at hlam
  simpa only [← hG,norm_sub_rev S H,← hlam] using h

/-- The exact long-time coefficient of the physical adaptive QFI. -/
theorem pauliAdaptiveInformation_tendsto_heisenberg
    (X : Matrix (Fin n) KX ℝ) (Y : Matrix (Fin n) KY ℝ) (Z : Matrix (Fin n) KZ ℝ)
    (g : Fin n → ℝ) (ω : ℝ) :
    Tendsto (fun t : ℝ => sSup (lindbladAdaptiveInformationValues (spinPauliJump .z g)
      (physicalPauliJumps X Y Z) ω t)/t^2) atTop (𝓝 (4*(pauliHeisenbergAmplitude X Y Z g)^2)) := by
  let lam := pauliHeisenbergAmplitude X Y Z g
  obtain ⟨c,hc,hupper⟩ := pauliAdaptiveInformation_le_distance_gauge X Y Z g
  have hi : Tendsto (fun t : ℝ => c/t) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul c
  have hu : Tendsto (fun t : ℝ => 4*(Real.sqrt (c/t)+lam)^2) atTop (𝓝 (4*lam^2)) := by
    simpa only [Real.sqrt_zero,zero_add,Function.comp_def] using
      (((Real.continuous_sqrt.tendsto 0).comp hi).add_const lam).pow 2 |>.const_mul 4
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
    have ht' : 0 < t := zero_lt_one.trans_le ht
    exact (le_div_iff₀ (by positivity : 0 < t^2)).2 (pauliHeisenberg_lower_adaptiveSup X Y Z g ω t ht'.le)
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
    have ht' : 0 < t := zero_lt_one.trans_le ht
    have hfactor : t*c = t^2*(c/t) := by field_simp
    have hroot : Real.sqrt (t*c) = t*Real.sqrt (c/t) := by
      rw [hfactor, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht'.le]
    apply (div_le_iff₀ (by positivity : 0 < t^2)).2
    convert hupper ω t ht'.le using 1
    rw [hroot,← mul_add,mul_pow]
    ring

/-- Zero Heisenberg amplitude implies a uniform linear-in-time
information bound for every operating frequency. -/
theorem pauliAdaptiveInformation_sql_of_zero_amplitude
    (X : Matrix (Fin n) KX ℝ) (Y : Matrix (Fin n) KY ℝ) (Z : Matrix (Fin n) KZ ℝ)
    (g : Fin n → ℝ) (h : pauliHeisenbergAmplitude X Y Z g=0) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (ω t : ℝ), 0 ≤ t →
      sSup (lindbladAdaptiveInformationValues (spinPauliJump .z g) (physicalPauliJumps X Y Z) ω t) ≤ c*t := by
  obtain ⟨c,hc,hu⟩ := pauliAdaptiveInformation_le_distance_gauge X Y Z g
  refine ⟨4*c,by positivity,?_⟩
  intro ω t ht
  have htc : 0 ≤ t*c := by positivity
  have hul := hu ω t ht
  rw [h,mul_zero,add_zero,Real.sq_sqrt htc] at hul
  convert hul using 1
  ring

end
end InfoTheory.PaperProofs.CorrelatedQuantumMetrology
