import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.LindbladEulerGaugePhysical
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.LindbladEulerGaugeLimit
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.LindbladEulerZeroGaugeLimit
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.LindbladNumbering

/-! The finite scaled Kraus bound passes through the actual physical
subdivision limit with the same original fixed controls. -/

open InfoTheory Filter
open scoped BigOperators Matrix Matrix.Norms.L2Operator Topology

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

noncomputable section

variable {K : Type*} [Fintype K] {d : ℕ}

local notation "Mat" => Matrix (Fin d) (Fin d) ℂ

/-- A fixed Hermitian gauge gives the full physical controlled
Lindblad QFI bound, for every retained finite density matrix and
frequency-independent finite schedule. -/
theorem lindbladLinearControlledEvolution_gauged_information_le
    (H : Mat) (hH : H.IsHermitian) (J : K → Mat) (h₀ : ℝ) (a : K → ℂ) (η : Matrix K K ℂ)
    (hη : η.IsHermitian) (ω τ : ℝ) (hτ : 0 ≤ τ) (C : ℕ → QuantumChannel d d)
    (ρ : DensityMatrix d) (m : ℕ) (B L : Mat)
    (hB : ∀ i j, HasDerivAt
      (fun w => lindbladLinearControlledOutput (matrixLindbladEvolution H J w τ) C ρ.mat m i j)
      (B i j) ω)
    (hL : IsSLD (lindbladLinearControlledOutput (matrixLindbladEvolution H J ω τ) C ρ.mat m) B L) :
    let A₀ := ∑ k, (lindbladGaugeNoise J a η k)ᴴ*lindbladGaugeNoise J a η k
    let B₀ := lindbladGaugeTerm J h₀ a η-H
    sldInformation (lindbladLinearControlledOutput (matrixLindbladEvolution H J ω τ) C ρ.mat m) L ≤
      4*(Real.sqrt (((m:ℝ)*τ)*‖A₀‖) + ((m:ℝ)*τ)*‖B₀‖)^2 := by
  dsimp only
  let δ (n : ℕ) := τ/((n:ℝ)+1)
  let A := lindbladEulerGaugeScaledAlpha H J h₀ a η ω
  let Z := lindbladEulerGaugeScaledBeta H J h₀ a η ω
  let A₀ := ∑ k, (lindbladGaugeNoise J a η k)ᴴ*lindbladGaugeNoise J a η k
  let Z₀ := lindbladGaugeTerm J h₀ a η-H
  let D (n : ℕ) := A (δ n)-δ n • (Z (δ n))^2
  let c (n : ℕ) := 4*(Real.sqrt (((m:ℝ)*τ)*‖D n‖) + ((m:ℝ)*τ)*‖Z (δ n)‖)^2
  have hδ : Tendsto δ atTop (𝓝 0) := by
    simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one,δ] using
      (tendsto_const_div_atTop_nhds_zero_nat τ).comp (tendsto_add_atTop_nat 1)
  have hA := (lindbladEulerGaugeScaledAlpha_tendsto H J h₀ a η ω).comp hδ
  have hZ := (lindbladEulerGaugeScaledBeta_tendsto H hH J h₀ a η hη ω).comp hδ
  have hD : Tendsto D atTop (𝓝 A₀) := by
    simpa only [D, Function.comp_def,zero_smul,sub_zero,A₀] using hA.sub (hδ.smul (hZ.pow 2))
  have hc : Tendsto c atTop (𝓝 (4*(Real.sqrt (((m:ℝ)*τ)*‖A₀‖)+((m:ℝ)*τ)*‖Z₀‖)^2)) := by
    exact ((((Real.continuous_sqrt.tendsto _).comp (hD.norm.const_mul ((m:ℝ)*τ))).add
      (hZ.norm.const_mul ((m:ℝ)*τ))).pow 2).const_mul 4
  apply lindbladLinearControlledEvolution_information_le_of_refined_bounds H hH J ω τ hτ C ρ m B L hB hL hc
  apply Eventually.of_forall
  intro n
  have hn : 0 < (n:ℝ)+1 := by positivity
  have hδₙ : 0 ≤ δ n := div_nonneg hτ hn.le
  obtain ⟨Y,hY,⟨M,hM⟩,hbound⟩ := lindbladEulerControlledOutput_gauged_information_le
    H hH J h₀ a η hη ω (δ n) hδₙ (eulerRefinedControls C n) ρ (m*(n+1))
  have hscale : ((m*(n+1):ℕ):ℝ)*δ n=(m:ℝ)*τ := by
    simp only [δ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    field_simp
  refine ⟨Y,M,?_,?_,?_⟩
  · simpa only [lindbladEulerControlledOutput_refine,δ] using hY
  · simpa only [lindbladEulerControlledOutput_refine,δ] using hM
  · simpa only [c,lindbladEulerControlledOutput_refine,hscale,D,A,Z] using hbound M hM

end
end InfoTheory.PaperProofs.CorrelatedQuantumMetrology
