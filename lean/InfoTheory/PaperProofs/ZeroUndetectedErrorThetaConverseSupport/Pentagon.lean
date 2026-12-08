import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.GraphNoise
import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.Numerics

/-! The certified noisy-pentagon upper bound. -/

open scoped BigOperators Classical InfoTheory.Known

namespace InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse

private theorem cycle5_regular (x : ZMod 5) :
    (@Finset.filter (ZMod 5) ((cycleGraph 5).Adj x)
      (fun y => Classical.propDecidable ((cycleGraph 5).Adj x y)) Finset.univ).card = 2 := by
  have h : ∀ x : ZMod 5, (Finset.univ.filter (fun y => decide ((cycleGraph 5).Adj x y) = true)).card = 2 := by
    decide
  convert h x using 2
  ext y
  simp

/-- The graph-noise channel on the pentagon with crossover probability 1/100. -/
noncomputable def noisyPentagon : DMC (ZMod 5) (ZMod 5) :=
  graphNoise (cycleGraph 5) 2 cycle5_regular (by decide) (1/100) (by norm_num) (by norm_num)

theorem noisyPentagon_thetaCirc_lt : thetaCirc noisyPentagon < (1154022 / 1000000 : ℝ) := by
  have hs : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have h25 : Real.sqrt 5 < (5 : ℝ) / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hsmall : (1 / 100 : ℝ) ≤ 1 - lovaszTheta (cycleGraph 5) / Fintype.card (ZMod 5) := by
    rw [InfoTheory.Known.lovaszTheta_cycle5]
    norm_num [ZMod.card]
    linarith
  have h := graphNoise_thetaCirc_le_linear (cycleGraph 5) 2 cycle5_regular
    (by decide) (1 / 100) (by norm_num) (by norm_num) hsmall
  rw [InfoTheory.Known.lovaszTheta_cycle5] at h
  have hϕ : (0 : ℝ) < (Real.sqrt 5 + 1) / 2 := by positivity
  have he : (5 - Real.sqrt 5) / 2 = Real.sqrt 5 / ((Real.sqrt 5 + 1) / 2) := by
    field_simp [hϕ.ne']
    nlinarith
  have hl : log2 ((5 - Real.sqrt 5) / 2) =
      log2 (Real.sqrt 5) - log2 ((Real.sqrt 5 + 1) / 2) := by
    rw [he]
    unfold log2
    rw [Real.log_div hs.ne' hϕ.ne', sub_div]
  have hslog : log2 (Real.sqrt 5) = (1/2 : ℝ) * log2 5 := by
    unfold log2
    rw [Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    ring
  change thetaCirc noisyPentagon ≤ _ at h
  norm_num [ZMod.card] at h
  rw [hl, hslog] at h
  refine lt_of_le_of_lt (le_trans h ?_) pentagon_expression_lt
  ring_nf
  exact le_rfl

/-- The certified pentagon converse is more than 0.08 bits below the
blocked-rank comparison expression. -/
theorem noisyPentagon_rank_expression_gap :
    thetaCirc noisyPentagon + 8/100 <
      log2 (5/2) - binaryEntropy (1/100) - (1/100 : ℝ) * log2 (3/2) := by
  linarith [noisyPentagon_thetaCirc_lt, pentagon_rank_expression_gt]

end InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse
