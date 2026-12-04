module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.OneEpochMaximal
public import Mathlib.Probability.Moments.MGFAnalytic

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ProbabilityTheory Topology

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- A positive mean gives a negative exponential tilt with MGF
strictly below one whenever the MGF is finite near zero. -/
theorem exists_cleanup_tilt [IsProbabilityMeasure μ] (X : Ω → ℝ)
    (hExp : 0 ∈ interior (integrableExpSet X μ)) (hMean : 0 < ∫ ω, X ω ∂μ) :
    ∃ t < (0 : ℝ), Integrable (fun ω => Real.exp (t * X ω)) μ ∧
      0 < mgf X μ t ∧ mgf X μ t < 1 := by
  have hDeriv : HasDerivAt (mgf X μ) (∫ ω, X ω ∂μ) 0 := by
    simpa using hasDerivAt_mgf hExp
  have hs := hDeriv.tendsto_slope_zero_left.eventually (lt_mem_nhds hMean)
  have ht : ∀ᶠ t : ℝ in 𝓝[<] 0, t < 0 := self_mem_nhdsWithin
  have he : ∀ᶠ t : ℝ in 𝓝[<] 0, t ∈ interior (integrableExpSet X μ) :=
    (isOpen_interior.eventually_mem hExp).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, hSlope, hNeg, hMem⟩ := (hs.and (ht.and he)).exists
  have hInt : Integrable (fun ω => Real.exp (t * X ω)) μ := interior_subset hMem
  refine ⟨t, hNeg, hInt, mgf_pos hInt, ?_⟩
  change 0 < t⁻¹ * (mgf X μ (0 + t) - mgf X μ 0) at hSlope
  rw [zero_add, mgf_zero] at hSlope
  exact sub_neg.mp ((mul_pos_iff.mp hSlope).resolve_left
    (fun h => (not_lt_of_ge (inv_nonpos.mpr hNeg.le)) h.1) |>.2)

/-- One negative tilt bounds lower tails of every deterministic tail
block, with constants independent of the starting index. -/
theorem cleanup_walk_chernoff [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (hX : ∀ k, Measurable (X k)) (hInd : iIndepFun X μ)
    (hIdent : ∀ k, IdentDistrib (X k) (X 0) μ μ)
    (hExp : 0 ∈ interior (integrableExpSet (X 0) μ))
    (hMean : 0 < ∫ ω, X 0 ω ∂μ) :
    ∃ t < (0 : ℝ), ∃ q ∈ Ioo (0 : ℝ) 1, ∀ (k n : ℕ) (b : ℝ),
      μ.real {ω | epochWalk (fun j => X (k+j)) n ω ≤ b} ≤ Real.exp (-t*b) * q^n := by
  obtain ⟨t, ht, hInt, hqPos, hqLt⟩ := exists_cleanup_tilt (X 0) hExp hMean
  refine ⟨t, ht, mgf (X 0) μ t, ⟨hqPos, hqLt⟩, ?_⟩
  intro k n b
  let Y (j : ℕ) := X (k+j)
  have hY j : Measurable (Y j) := hX _
  have hYInd : iIndepFun Y μ := hInd.precomp (g := fun j => k+j) (fun _ _ h => Nat.add_left_cancel h)
  have hYInt (j : ℕ) : Integrable (fun ω => Real.exp (t * Y j ω)) μ := by
    exact ((hIdent (k+j)).comp ((measurable_const_mul t).exp)).integrable_iff.mpr hInt
  have he : (fun ω => epochWalk Y n ω) = ∑ j ∈ Finset.range n, Y j := by
    ext ω
    simp [epochWalk, Finset.sum_apply]
  change μ.real {ω | epochWalk Y n ω ≤ b} ≤ _
  simp_rw [congrFun he]
  refine (measure_le_le_exp_mul_mgf b ht.le
    (hYInd.integrable_exp_mul_sum hY fun j _ => hYInt j)).trans_eq ?_
  rw [hYInd.mgf_sum hY]
  simp_rw [show ∀ j, mgf (Y j) μ t = mgf (X 0) μ t from
    fun j => mgf_congr_of_identDistrib _ _ (hIdent (k+j)) t]
  simp

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
