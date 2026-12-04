import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.FisherEquality
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace InfoTheory.PaperProofs.RdpFisherWassersteinLaw

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def coordinateVector (i : ι) : ι → ℝ := Pi.single i 1

/-- The distributional integration-by-parts definition of a score.
The test functions are arbitrary smooth compactly supported scalar functions. -/
def HasWeakScore (μ : Measure (ι → ℝ)) (s : (ι → ℝ) → ι → ℝ) : Prop :=
  ∀ i, ∀ φ : (ι → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∫ x, s x i * φ x ∂μ) = -(∫ x, fderiv ℝ φ x (coordinateVector i) ∂μ)

private def cutoffRadius (n : ℕ) : ℝ := (n : ℝ) + 1

private theorem cutoffRadius_pos (n : ℕ) : 0 < cutoffRadius n := by
  unfold cutoffRadius
  positivity

/-- A smooth cutoff equal to one on the ball of radius `n + 1`. -/
def scoreCutoff (ι : Type*) (n : ℕ) : ContDiffBump (0 : ι → ℝ) :=
  ⟨cutoffRadius n, 2 * cutoffRadius n, cutoffRadius_pos n, by
    linarith [cutoffRadius_pos n]⟩

private theorem scoreCutoff_scaled (n : ℕ) :
    (scoreCutoff ι n : (ι → ℝ) → ℝ) =
      (fun x => scoreCutoff ι 0 ((cutoffRadius n)⁻¹ • x)) := by
  funext x
  rw [(scoreCutoff ι n).apply, (scoreCutoff ι 0).apply]
  have hR : 2 * cutoffRadius n / cutoffRadius n = 2 :=
    mul_div_cancel_right₀ _ (cutoffRadius_pos n).ne'
  simp [scoreCutoff, hR, show cutoffRadius 0 = 1 by simp [cutoffRadius]]

/-- At each point the spatial cutoffs eventually have value one and zero derivative. -/
theorem scoreCutoff_eventually (x : ι → ℝ) :
    ∀ᶠ n : ℕ in atTop,
      scoreCutoff ι n x = 1 ∧ fderiv ℝ (scoreCutoff ι n : (ι → ℝ) → ℝ) x = 0 := by
  obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
  filter_upwards [eventually_ge_atTop N] with n hn
  have hNn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hx : x ∈ Metric.ball (0 : ι → ℝ) (scoreCutoff ι n).rIn := by
    rw [Metric.mem_ball, dist_zero_right]
    change ‖x‖ < (n : ℝ) + 1
    linarith
  have hconst := (scoreCutoff ι n).eventuallyEq_one_of_mem_ball hx
  exact ⟨(scoreCutoff ι n).one_of_mem_closedBall (Metric.ball_subset_closedBall hx),
    by rw [hconst.fderiv_eq]; simp⟩

/-- A uniform bound for a coordinate derivative of the spatial cutoffs. -/
theorem scoreCutoff_derivative_bound (i : ι) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n x,
      ‖fderiv ℝ (scoreCutoff ι n : (ι → ℝ) → ℝ) x (coordinateVector i)‖ ≤ C := by
  let f : (ι → ℝ) → ℝ := scoreCutoff ι 0
  have hs : HasCompactSupport (fun x => fderiv ℝ f x (coordinateVector i)) :=
    (scoreCutoff ι 0).hasCompactSupport.fderiv_apply ℝ _
  have hd : Continuous (fun x => fderiv ℝ f x (coordinateVector i)) :=
    ((scoreCutoff ι 0).contDiff (n := 1)).continuous_fderiv (by simp) |>.clm_apply continuous_const
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous hd
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro n x
  rw [scoreCutoff_scaled, fderiv_comp_smul]
  simp only [smul_apply, norm_smul]
  have hRn : 1 ≤ cutoffRadius n := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hinv : ‖(cutoffRadius n)⁻¹‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (cutoffRadius_pos n).le)]
    exact inv_le_one_of_one_le₀ hRn
  exact (mul_le_mul_of_nonneg_right hinv (norm_nonneg _)).trans
    (by simpa only [one_mul] using (hC ((cutoffRadius n)⁻¹ • x)).trans (le_max_left C 0))

private def scoreTest (m : ι → ℝ) (j : ι) (n : ℕ) (x : ι → ℝ) : ℝ :=
  scoreCutoff ι n x * (x j - m j)

private theorem scoreTest_contDiff (m : ι → ℝ) (j : ι) (n : ℕ) :
    ContDiff ℝ ∞ (scoreTest m j n) :=
  (scoreCutoff ι n).contDiff.mul ((contDiff_apply ℝ (fun _ : ι => ℝ) j).sub contDiff_const)

private theorem scoreTest_derivative (m : ι → ℝ) (i j : ι) (n : ℕ) (x : ι → ℝ) :
    fderiv ℝ (scoreTest m j n) x (coordinateVector i) =
      scoreCutoff ι n x * coordinateVector i j +
        (x j - m j) * fderiv ℝ (scoreCutoff ι n : (ι → ℝ) → ℝ) x (coordinateVector i) := by
  have hcoord := (hasFDerivAt_apply (𝕜 := ℝ) j x).sub_const (m j)
  have hχ : DifferentiableAt ℝ (scoreCutoff ι n : (ι → ℝ) → ℝ) x :=
    (scoreCutoff ι n).contDiffAt.differentiableAt (n := ∞) (by simp)
  unfold scoreTest
  rw [fderiv_fun_mul hχ hcoord.differentiableAt, hcoord.fderiv]
  rfl

/-- The covariance-score mixed moment for all coordinates and all centers on
a finite-dimensional real probability space, using only square integrability
and the distributional score identity on compact test functions. -/
theorem weak_score_mixed_moment (μ : Measure (ι → ℝ)) [IsProbabilityMeasure μ]
    (s : (ι → ℝ) → ι → ℝ) (hweak : HasWeakScore μ s) (m : ι → ℝ)
    (hx : ∀ j, MemLp (fun x : ι → ℝ => x j - m j) 2 μ)
    (hs : ∀ i, MemLp (fun x => s x i) 2 μ) (i j : ι) :
    (∫ x, s x i * (x j - m j) ∂μ) = -(1 : Matrix ι ι ℝ) i j := by
  let e := coordinateVector i
  let δ := e j
  let L : ℕ → (ι → ℝ) → ℝ := fun n x => s x i * scoreTest m j n x
  let D : ℕ → (ι → ℝ) → ℝ := fun n x => fderiv ℝ (scoreTest m j n) x e
  obtain ⟨C, hC, hCb⟩ := scoreCutoff_derivative_bound i
  have hδ : ‖δ‖ ≤ 1 := by
    by_cases hij : i = j <;> simp [δ, e, coordinateVector, hij, Ne.symm]
  have hL : Tendsto (fun n => ∫ x, L n x ∂μ) atTop
      (𝓝 (∫ x, s x i * (x j - m j) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖s x i * (x j - m j)‖)
      (fun n => (hs i).aestronglyMeasurable.mul (scoreTest_contDiff m j n).continuous.aestronglyMeasurable)
      ((hs i).integrable_mul (hx j)).norm ?_ ?_
    · intro n
      exact Eventually.of_forall fun x => by
        have hχ : ‖scoreCutoff ι n x‖ ≤ 1 :=
          by simpa only [Real.norm_eq_abs, abs_of_nonneg (scoreCutoff ι n).nonneg] using
            ((scoreCutoff ι n).le_one (x := x))
        rw [show L n x = scoreCutoff ι n x * (s x i * (x j - m j)) by simp [L, scoreTest]; ring,
          norm_mul]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hχ (norm_nonneg _)
    · exact Eventually.of_forall fun x => tendsto_const_nhds.congr' <|
        (scoreCutoff_eventually x).mono fun n hn => by simp [L, scoreTest, hn.1]
  have hb : Integrable (fun x : ι → ℝ => 1 + C * ‖x j - m j‖) μ :=
    (integrable_const (1 : ℝ)).add (((hx j).integrable (by norm_num)).norm.const_mul C)
  have hD : Tendsto (fun n => ∫ x, D n x ∂μ) atTop (𝓝 (∫ _ : ι → ℝ, δ ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence _
      (fun n => ((scoreTest_contDiff m j n).continuous_fderiv (by simp) |>.clm_apply
        continuous_const).aestronglyMeasurable) hb ?_ ?_
    · intro n
      refine Eventually.of_forall fun x => ?_
      change ‖fderiv ℝ (scoreTest m j n) x (coordinateVector i)‖ ≤ _
      rw [scoreTest_derivative]
      refine (norm_add_le _ _).trans ?_
      simp only [norm_mul]
      have hχ : ‖scoreCutoff ι n x‖ ≤ 1 :=
        by simpa only [Real.norm_eq_abs, abs_of_nonneg (scoreCutoff ι n).nonneg] using
          ((scoreCutoff ι n).le_one (x := x))
      have h₁ := mul_le_mul hχ hδ (norm_nonneg δ) zero_le_one
      have h₂ := mul_le_mul_of_nonneg_left (hCb n x) (norm_nonneg (x j - m j))
      calc
        ‖scoreCutoff ι n x‖ * ‖δ‖ +
            ‖x j - m j‖ * ‖fderiv ℝ (scoreCutoff ι n : (ι → ℝ) → ℝ) x (coordinateVector i)‖
            ≤ 1 * 1 + ‖x j - m j‖ * C := add_le_add h₁ h₂
        _ = _ := by ring
    · exact Eventually.of_forall fun x => tendsto_const_nhds.congr' <|
        (scoreCutoff_eventually x).mono fun n hn => by
          change δ = fderiv ℝ (scoreTest m j n) x (coordinateVector i)
          simp [scoreTest_derivative, δ, e, hn.1, hn.2]
  have hweak' (n : ℕ) : (∫ x, L n x ∂μ) = -(∫ x, D n x ∂μ) :=
    hweak i _ (scoreTest_contDiff m j n) (scoreCutoff ι n).hasCompactSupport.mul_right
  have h := tendsto_nhds_unique hL (hD.neg.congr' (Eventually.of_forall fun n => (hweak' n).symm))
  rw [h, integral_const]
  simp [δ, e, coordinateVector, Pi.single_apply, Matrix.one_apply, eq_comm]

/-- The integrated square and its equality condition for a distributional
score, with the covariance matrix supplied by its actual centered moments. -/
theorem fisher_trace_square_of_weak_score (μ : Measure (ι → ℝ)) [IsProbabilityMeasure μ]
    (A C : Matrix ι ι ℝ) (s : (ι → ℝ) → ι → ℝ) (hweak : HasWeakScore μ s) (m : ι → ℝ)
    (hx : ∀ i, MemLp (fun x : ι → ℝ => x i - m i) 2 μ)
    (hs : ∀ i, MemLp (fun x => s x i) 2 μ)
    (hcov : ∀ i j, (∫ x, (x i - m i) * (x j - m j) ∂μ) = C i j)
    (hAC : A * C = 1) :
    (∑ i, ∫ x, (s x i + precisionApply A (fun x j => x j - m j) i x) ^ 2 ∂μ) =
        (∑ i, ∫ x, s x i ^ 2 ∂μ) - A.trace ∧
    A.trace ≤ (∑ i, ∫ x, s x i ^ 2 ∂μ) ∧
    (A.trace = (∑ i, ∫ x, s x i ^ 2 ∂μ) ↔
      ∀ᵐ x ∂μ, ∀ i, s x i = -precisionApply A (fun x j => x j - m j) i x) :=
  fisher_trace_square μ A C (fun x j => x j - m j) s hx hs hcov hAC
    (weak_score_mixed_moment μ s hweak m hx hs)

end

end InfoTheory.PaperProofs.RdpFisherWassersteinLaw
