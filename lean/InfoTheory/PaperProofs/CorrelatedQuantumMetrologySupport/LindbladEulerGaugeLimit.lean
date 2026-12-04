import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.LindbladEulerGaugeGram

/-! The two scaled Stinespring coefficients have exact finite limits
at zero step size, for every frequency. -/

open Filter
open scoped BigOperators Matrix Matrix.Norms.L2Operator Topology

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

noncomputable section

variable {S K : Type*} [Fintype S] [DecidableEq S] [Fintype K]

private theorem lindbladEulerKraus_none_zero (H : Matrix S S ℂ) (J : K → Matrix S S ℂ) (ω : ℝ) :
    lindbladEulerKraus H J ω 0 none = 1 := by
  simp [lindbladEulerKraus]

private theorem lindbladEulerKraus_none_continuousAt (H : Matrix S S ℂ) (J : K → Matrix S S ℂ) (ω : ℝ) :
    ContinuousAt (fun δ => lindbladEulerKraus H J ω δ none) 0 := by
  letI := NormedAlgebra.restrictScalars ℚ ℂ (Matrix S S ℂ)
  have hU : Continuous (lindbladStepSignalUnitary H ω) := by
    unfold lindbladStepSignalUnitary
    apply NormedSpace.exp_continuous.comp
    fun_prop
  exact (lindbladStepNormalizer_hasDerivAt_zero (lindbladJumpGram J) (lindbladJumpGram_posSemidef J)).continuousAt.mul
    hU.continuousAt

private theorem gaugeRow_continuousAt (H : Matrix S S ℂ) (J : K → Matrix S S ℂ)
    (h₀ : ℝ) (a : K → ℂ) (η : Matrix K K ℂ) (ω : ℝ) (k : Option K) :
    ContinuousAt (fun δ => lindbladEulerGaugeRow H J h₀ a η ω δ k) 0 := by
  have hb := lindbladEulerKraus_none_continuousAt H J ω
  cases k with
  | none => exact (continuousAt_const.mul hb).sub (hb.mul continuousAt_const)
  | some k =>
    have hδ : ContinuousAt (fun δ : ℝ => (δ:ℂ)) 0 := Complex.continuous_ofReal.continuousAt
    exact (continuousAt_const.mul hb).sub (hδ.smul ((continuousAt_const.mul hb).mul continuousAt_const))

private theorem gaugeRow_conjTranspose_tendsto (H : Matrix S S ℂ) (J : K → Matrix S S ℂ)
    (h₀ : ℝ) (a : K → ℂ) (η : Matrix K K ℂ) (ω : ℝ) (k : Option K) :
    Tendsto (fun δ => (lindbladEulerGaugeRow H J h₀ a η ω δ k)ᴴ) (𝓝 0)
      (𝓝 ((lindbladEulerGaugeRow H J h₀ a η ω 0 k)ᴴ)) :=
  (continuous_id.matrix_conjTranspose.tendsto _).comp (gaugeRow_continuousAt H J h₀ a η ω k)

/-- The scaled derivative Gram converges to the sum of the Hermitian
square terms of the jump gauges. -/
theorem lindbladEulerGaugeScaledAlpha_tendsto (H : Matrix S S ℂ) (J : K → Matrix S S ℂ)
    (h₀ : ℝ) (a : K → ℂ) (η : Matrix K K ℂ) (ω : ℝ) :
    Tendsto (lindbladEulerGaugeScaledAlpha H J h₀ a η ω) (𝓝 0)
      (𝓝 (∑ k, (lindbladGaugeNoise J a η k)ᴴ * lindbladGaugeNoise J a η k)) := by
  let Q := fun δ => lindbladEulerGaugeRow H J h₀ a η ω δ
  have hGram (k : Option K) : Tendsto (fun δ => (Q δ k)ᴴ*Q δ k) (𝓝 0) (𝓝 ((Q 0 k)ᴴ*Q 0 k)) :=
    (gaugeRow_conjTranspose_tendsto H J h₀ a η ω k).mul (gaugeRow_continuousAt H J h₀ a η ω k)
  have ht := (tendsto_id.smul (hGram none)).add (tendsto_finsetSum (Finset.univ : Finset K) (fun k _ => hGram (some k)))
  have hz (k : K) : (Q 0 (some k))ᴴ*Q 0 (some k) =
      (lindbladGaugeNoise J a η k)ᴴ*lindbladGaugeNoise J a η k := by
    simp only [Q,lindbladEulerGaugeRow,lindbladEulerKraus_none_zero,Matrix.mul_one,Complex.ofReal_zero,
      zero_smul,sub_zero,lindbladGaugeNoise,Matrix.conjTranspose_smul,Matrix.mul_smul,Matrix.smul_mul,smul_smul]
    rw [show Complex.I*star Complex.I=1 by simp [Complex.I_sq],one_smul]
  change Tendsto (fun δ => δ • ((Q δ none)ᴴ * Q δ none) + ∑ k, (Q δ (some k))ᴴ * Q δ (some k))
    (𝓝 0) (𝓝 (∑ k, (lindbladGaugeNoise J a η k)ᴴ * lindbladGaugeNoise J a η k))
  simpa only [id_eq,zero_smul,zero_add,hz] using ht

/-- The scaled connection converges to the residual Hermitian signal
with the sign corresponding to `i W† V`. -/
theorem lindbladEulerGaugeScaledBeta_tendsto (H : Matrix S S ℂ) (hH : H.IsHermitian)
    (J : K → Matrix S S ℂ) (h₀ : ℝ) (a : K → ℂ) (η : Matrix K K ℂ) (hη : η.IsHermitian) (ω : ℝ) :
    Tendsto (lindbladEulerGaugeScaledBeta H J h₀ a η ω) (𝓝 0)
      (𝓝 (lindbladGaugeTerm J h₀ a η - H)) := by
  let Q := fun δ => lindbladEulerGaugeRow H J h₀ a η ω δ
  let B := fun δ => lindbladEulerKraus H J ω δ none
  have hb : Tendsto B (𝓝 0) (𝓝 1) := by
    have h := lindbladEulerKraus_none_continuousAt H J ω
    exact (lindbladEulerKraus_none_zero H J ω) ▸ h
  have hNone := (gaugeRow_conjTranspose_tendsto H J h₀ a η ω none).mul hb
  have hk (k : K) : Tendsto (fun δ => (Q δ (some k))ᴴ*(J k*B δ))
      (𝓝 0) (𝓝 ((Q 0 (some k))ᴴ*(J k*1))) :=
    (gaugeRow_conjTranspose_tendsto H J h₀ a η ω (some k)).mul (tendsto_const_nhds.mul hb)
  have ht := hNone.add (tendsto_finsetSum (Finset.univ : Finset K) (fun k _ => hk k))
  have hlim : (Q 0 none)ᴴ*1 + (∑ k, (Q 0 (some k))ᴴ*(J k*1)) = lindbladGaugeTerm J h₀ a η - H := by
    simp only [Q,lindbladEulerGaugeRow,lindbladEulerKraus_none_zero,Matrix.mul_one,Complex.ofReal_zero,
      zero_smul,sub_zero,Matrix.conjTranspose_sub,Matrix.conjTranspose_add,Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one,Matrix.conjTranspose_sum,star_star,show star (h₀:ℂ) = (h₀:ℂ) from by simp,hH.eq,
      Matrix.add_mul,Matrix.one_mul,Matrix.sum_mul,Matrix.smul_mul,Finset.sum_add_distrib]
    have he (k l : K) : star (η k l) = η l k := by
      exact congrArg (fun X : Matrix K K ℂ => X l k) hη.eq
    simp_rw [he]
    unfold lindbladGaugeTerm
    rw [Finset.sum_comm (f := fun k l => η l k • ((J l)ᴴ*J k)),Finset.sum_add_distrib]
    abel
  rw [← hlim]
  exact ht

end
end InfoTheory.PaperProofs.CorrelatedQuantumMetrology
