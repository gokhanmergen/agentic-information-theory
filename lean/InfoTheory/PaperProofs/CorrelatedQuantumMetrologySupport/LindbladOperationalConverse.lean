import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.LindbladOperationalBounds
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.LindbladEulerGaugeConverse

/-! The uniform controlled Lindblad bound with a fixed probe gauge,
independent of all noiseless ancilla and control dimensions. -/

open InfoTheory
open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

noncomputable section

variable {P K : Type*} [Fintype P] [DecidableEq P] [Fintype K]

private theorem map_lindbladGaugeTerm {T : Type*} [Fintype T] [DecidableEq T]
    (F : Matrix P P ℂ →⋆ₐ[ℂ] Matrix T T ℂ) (J : K → Matrix P P ℂ)
    (h₀ : ℝ) (a : K → ℂ) (η : Matrix K K ℂ) :
    F (lindbladGaugeTerm J h₀ a η) = lindbladGaugeTerm (fun k => F (J k)) h₀ a η := by
  have hstar (A : Matrix P P ℂ) : F Aᴴ=(F A)ᴴ := map_star F A
  simp only [lindbladGaugeTerm,map_smul,hstar,map_mul,map_sum,map_add,map_one]

private theorem map_lindbladGaugeNoiseGram {T : Type*} [Fintype T] [DecidableEq T]
    (F : Matrix P P ℂ →⋆ₐ[ℂ] Matrix T T ℂ) (J : K → Matrix P P ℂ)
    (a : K → ℂ) (η : Matrix K K ℂ) :
    F (∑ k, (lindbladGaugeNoise J a η k)ᴴ*lindbladGaugeNoise J a η k) =
      ∑ k, (lindbladGaugeNoise (fun j => F (J j)) a η k)ᴴ*lindbladGaugeNoise (fun j => F (J j)) a η k := by
  have hstar (A : Matrix P P ℂ) : F Aᴴ=(F A)ᴴ := map_star F A
  simp only [map_sum,map_mul,hstar]
  simp only [lindbladGaugeNoise,map_smul,map_add,map_one,map_sum]

/-- A single physical probe gauge bounds the entire operational
information supremum. The probe noise constant is independent of
time, frequency, ancilla size, and the interleaved controls. -/
theorem lindbladAdaptiveInformationSup_gauged_le (H : Matrix P P ℂ) (hH : H.IsHermitian)
    (J : K → Matrix P P ℂ) (h₀ : ℝ) (a : K → ℂ) (η : Matrix K K ℂ) (hη : η.IsHermitian)
    (ω t : ℝ) (ht : 0 ≤ t) :
    let A₀ := ∑ k, (lindbladGaugeNoise J a η k)ᴴ*lindbladGaugeNoise J a η k
    let B₀ := lindbladGaugeTerm J h₀ a η-H
    sSup (lindbladAdaptiveInformationValues H J ω t) ≤ 4*(Real.sqrt (t*‖A₀‖)+t*‖B₀‖)^2 := by
  classical
  dsimp only
  let A₀ := ∑ k, (lindbladGaugeNoise J a η k)ᴴ*lindbladGaugeNoise J a η k
  let B₀ := lindbladGaugeTerm J h₀ a η-H
  by_cases hn : (lindbladAdaptiveInformationValues H J ω t).Nonempty
  · apply csSup_le hn
    intro v hv
    rcases hv with ⟨A,fA,d,m,hm,e,C,ρ,B,L,_,hB,hL,rfl⟩
    letI := fA
    letI : DecidableEq A := Classical.decEq A
    let F := (Matrix.reindexStarAlgEquiv ℂ ℂ e).toStarAlgHom.comp (withNoiselessAncillaHom (A := A))
    let H' := withNoiselessAncilla (A := A) H
    let J' k := withNoiselessAncilla (A := A) (J k)
    let h := F H
    let j k := F (J k)
    let τ := t/m
    have hh : h.IsHermitian := by
      change star (F H) = F H
      rw [← map_star,show star H = H from hH.eq]
    have hτ : 0 ≤ τ := by positivity
    have htau : (m:ℝ)*τ=t := by
      have hm' : (m:ℝ) ≠ 0 := by positivity
      dsimp only [τ]
      field_simp
    have hre (w : ℝ) : lindbladControlledOutput H' J' e w τ C ρ m =
        lindbladLinearControlledOutput (matrixLindbladEvolution h j w τ) C ρ.mat m :=
      lindbladControlledOutput_eq_linear H' J' e w τ C ρ m
    have hi := lindbladLinearControlledEvolution_gauged_information_le h hh j h₀ a η hη ω τ hτ C ρ m B L
      (by simpa only [← hre] using hB) (by simpa only [← hre] using hL)
    dsimp only at hi
    rw [htau,← hre,← map_lindbladGaugeNoiseGram F J,← map_lindbladGaugeTerm F J,← map_sub] at hi
    refine hi.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ 2) (by norm_num))
    exact add_le_add (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
      (NonUnitalStarAlgHom.norm_apply_le F A₀) ht))
      (mul_le_mul_of_nonneg_left (NonUnitalStarAlgHom.norm_apply_le F B₀) ht)
  · have he : lindbladAdaptiveInformationValues H J ω t = ∅ := Set.not_nonempty_iff_eq_empty.mp hn
    rw [he,Real.sSup_empty]
    positivity

end
end InfoTheory.PaperProofs.CorrelatedQuantumMetrology
