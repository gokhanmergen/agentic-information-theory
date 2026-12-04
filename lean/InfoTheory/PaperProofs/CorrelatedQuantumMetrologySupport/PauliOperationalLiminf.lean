import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.PauliAsymptoticConverse
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.PauliLiminf

/-! The positive normalized Heisenberg criterion for a sequence of
physical arrays with uniform coupling. -/

open Filter
open scoped BigOperators Matrix Matrix.Norms.L2Operator Topology

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

noncomputable section

/-- An array with uniform signal has a nonnegative Schur–Hadamard
amplitude at most the number of its probes. -/
theorem pauliHeisenbergAmplitude_uniform_bounds {n : ℕ}
    {KX KY KZ : Type*} [Fintype KX] [Fintype KY] [Fintype KZ]
    (X : Matrix (Fin n) KX ℝ) (Y : Matrix (Fin n) KY ℝ) (Z : Matrix (Fin n) KZ ℝ) :
    0 ≤ pauliHeisenbergAmplitude X Y Z 1 ∧ pauliHeisenbergAmplitude X Y Z 1 ≤ n := by
  let W := pauliOddColumns X Y Z
  obtain ⟨w,_,hw,hW,_,hmax⟩ := dephasingNullBoxGauge 1 zero_lt_one W 1
  have h : pauliHeisenbergAmplitude X Y Z 1 = spinDotFunctional 1 w := by
    apply IsGreatest.csSup_eq
    exact ⟨⟨w,hw,hW,rfl⟩,by rintro _ ⟨z,hz,hzW,rfl⟩; exact hmax z hz hzW⟩
  rw [h]
  refine ⟨?_,?_⟩
  · simpa using hmax 0 (by simp) (by simp)
  · rw [spinDotFunctional_apply]
    simp only [Pi.one_apply,one_mul]
    have hb (i : Fin n) : w i ≤ 1 :=
      (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using (norm_le_pi_norm w i).trans hw)
    simpa using Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hb i)

/-- Positive limiting normalized quantum information is equivalent to
positive liminf of the normalized box amplitude. This form permits
arbitrary factored arrays at each dimension. -/
theorem pauliAdaptiveInformation_normalized_liminf_pos_iff
    (X Y Z : (n : ℕ) → Matrix (Fin n) (Fin n) ℝ) (ω : ℝ) :
    let F (n : ℕ) (t : ℝ) := sSup (lindbladAdaptiveInformationValues
      (spinPauliJump .z (1 : Fin n → ℝ)) (physicalPauliJumps (X n) (Y n) (Z n)) ω t)
    let a (n : ℕ) := pauliHeisenbergAmplitude (X n) (Y n) (Z n) 1/(n:ℝ)
    0 < liminf (fun n : ℕ => liminf (fun t : ℝ => F n t / ((n:ℝ)^2*t^2)) atTop) atTop ↔
      0 < liminf a atTop := by
  dsimp only
  let f (n : ℕ) := pauliHeisenbergAmplitude (X n) (Y n) (Z n) 1/(n:ℝ)
  have hn (n : ℕ) : 0 ≤ f n := div_nonneg (pauliHeisenbergAmplitude_uniform_bounds _ _ _).1 (by positivity)
  have h1 (n : ℕ) : f n ≤ 1 := by
    by_cases h : n=0
    · simp [f,h]
    · exact (div_le_iff₀ (by positivity : (0:ℝ) < n)).2 (by simpa using (pauliHeisenbergAmplitude_uniform_bounds (X n) (Y n) (Z n)).2)
  have hl (n : ℕ) :
      liminf (fun t : ℝ => sSup (lindbladAdaptiveInformationValues
        (spinPauliJump .z (1 : Fin n → ℝ)) (physicalPauliJumps (X n) (Y n) (Z n)) ω t)/((n:ℝ)^2*t^2)) atTop =
        4*(f n)^2 := by
    have h := (pauliAdaptiveInformation_tendsto_heisenberg (X n) (Y n) (Z n) 1 ω).div_const ((n:ℝ)^2)
    have he (p : ℝ) : p^2/(n:ℝ)^2 = (p/(n:ℝ))^2 := (div_pow _ _ _).symm
    simpa only [div_div,mul_comm (_^2 : ℝ) ((n:ℝ)^2),mul_div_assoc,he,f] using h.liminf_eq
  simp_rw [hl]
  exact normalizedAmplitude_liminf_pos_iff f hn h1

end

end InfoTheory.PaperProofs.CorrelatedQuantumMetrology
