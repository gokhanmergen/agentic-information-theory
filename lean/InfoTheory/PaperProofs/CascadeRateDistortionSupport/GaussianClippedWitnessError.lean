import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianScalarRms

/-!
# Clipping the Gaussian witness reconstruction

The pre-quantization reconstruction is a bounded signal plus half of
the independent auxiliary noise. Its clipping error is controlled by
the Gaussian noise tail at half the source clipping radius.
-/

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set
open scoped NNReal ENNReal

namespace InfoTheory.PaperProofs.CascadeRateDistortion

/-- Exact bound on the squared error of quantizing the limiting
Gaussian reconstruction. -/
theorem cascade_clipped_witness_error_pointwise {Δ : ℝ} (hΔ : 0 < Δ) (M : ℕ)
    (x y : CascadeGridAlphabet M) (w : ℝ) :
    let L := (M : ℝ)*Δ
    let z := (1/2 : ℝ)*(cascadeGridValue Δ M x+w)+(1/4 : ℝ)*cascadeGridValue Δ M y
    (z-cascadeGridValue Δ M (cascadeClippedGrid Δ M z))^2 ≤
      Δ^2/4+(1/4 : ℝ)*({w : ℝ | L/2 < |w|}.indicator (fun t => t^2) w) := by
  intro L z
  obtain ⟨hNear,hFar⟩ := cascade_clipped_grid_error hΔ M z
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hx : |cascadeGridValue Δ M x| ≤ L := cascade_grid_value_abs_le hΔ.le M x
  have hy : |cascadeGridValue Δ M y| ≤ L := cascade_grid_value_abs_le hΔ.le M y
  have hz : |z| ≤ (3/4 : ℝ)*L+(1/2 : ℝ)*|w| := by
    unfold z
    calc
      _ ≤ |(1/2 : ℝ)*(cascadeGridValue Δ M x+w)|+
        |(1/4 : ℝ)*cascadeGridValue Δ M y| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),
          abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/4)]
        have h := abs_add_le (cascadeGridValue Δ M x) w
        linarith only [h,hx,hy]
  have hInd : 0 ≤ ({w : ℝ | L/2 < |w|}.indicator (fun t => t^2) w) :=
    indicator_nonneg (fun _ _ => sq_nonneg _) w
  by_cases h : |z| ≤ L
  · have hi := pow_le_pow_left₀ (abs_nonneg _) (hNear h) 2
    rw [sq_abs] at hi
    nlinarith only [hi,hInd]
  · have h' := lt_of_not_ge h
    have hW : w ∈ {w : ℝ | L/2 < |w|} := by
      change L/2 < |w|
      linarith only [hz,h']
    have hPos : 0 ≤ |z|-L := sub_nonneg.mpr h'.le
    have hUp : |z|-L ≤ (1/2 : ℝ)*|w| := by linarith only [hz,hL]
    have hs := pow_le_pow_left₀ hPos hUp 2
    rw [mul_pow,sq_abs] at hs
    rw [indicator_of_mem hW,← sq_abs (z-cascadeGridValue Δ M (cascadeClippedGrid Δ M z)),hFar h']
    nlinarith only [hs,sq_nonneg Δ]

/-- The same error bound averaged over the independent Gaussian
auxiliary noise, for any measurable pair of finite grid inputs. -/
theorem cascade_clipped_witness_error_rms {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Δ : ℝ} (hΔ : 0 < Δ) (M : ℕ)
    {X Y : Ω → CascadeGridAlphabet M} (hX : Measurable X) (hY : Measurable Y)
    {W : Ω → ℝ} (hW : Measurable W)
    (hLaw : μ.map W = gaussianReal 0 (1/2 : ℝ≥0)) :
    let Z := fun z => (1/2 : ℝ)*(cascadeGridValue Δ M (X z)+W z)+
      (1/4 : ℝ)*cascadeGridValue Δ M (Y z)
    let F := fun z => Z z-cascadeGridValue Δ M (cascadeClippedGrid Δ M (Z z))
    MemLp F 2 μ ∧ cascadeRms μ F ≤
      Real.sqrt (Δ^2/4+(1/4 : ℝ)*cascadeGaussianTailMoment (1/2 : ℝ≥0) ((M : ℝ)*Δ/2)) := by
  intro Z F
  let L := (M : ℝ)*Δ
  let S : Set ℝ := {w | L/2 < |w|}
  let H : ℝ → ℝ := S.indicator (fun w : ℝ => w^2)
  have hS : MeasurableSet S := measurableSet_lt measurable_const continuous_abs.measurable
  have hH : Measurable H := (continuous_id.pow 2).measurable.indicator hS
  have hI : Integrable H (gaussianReal 0 (1/2 : ℝ≥0)) := by
    have h := (cascade_gaussian_scalar_second_moment 0 0 (1/2 : ℝ≥0)).1
    simp only [sub_zero] at h
    exact h.indicator hS
  have hI' : Integrable (fun z => H (W z)) μ := (hLaw.symm ▸ hI).comp_measurable hW
  have hBound : Integrable (fun z => Δ^2/4+(1/4 : ℝ)*H (W z)) μ :=
    (integrable_const _).add (hI'.const_mul _)
  have hVal : Measurable (cascadeGridValue Δ M) := measurable_of_finite _
  have hZ : Measurable Z :=
    (((hVal.comp hX).add hW).const_mul _).add ((hVal.comp hY).const_mul _)
  have hF : Measurable F := hZ.sub (hVal.comp ((cascade_clipped_grid_measurable Δ M).comp hZ))
  have hPoint z : (F z)^2 ≤ Δ^2/4+(1/4 : ℝ)*H (W z) :=
    cascade_clipped_witness_error_pointwise hΔ M (X z) (Y z) (W z)
  have hInt : Integrable (fun z => (F z)^2) μ :=
    hBound.mono' (hF.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact hPoint z)
  refine ⟨(memLp_two_iff_integrable_sq hF.aestronglyMeasurable).2 hInt,Real.sqrt_le_sqrt ?_⟩
  refine (integral_mono hInt hBound hPoint).trans_eq ?_
  have hMap : (∫ w, H w ∂(μ.map W)) = ∫ z, H (W z) ∂μ :=
    integral_map hW.aemeasurable hH.aestronglyMeasurable
  rw [integral_add (integrable_const (μ := μ) (Δ^2/4)) (hI'.const_mul (1/4 : ℝ)),
    integral_const,integral_const_mul,probReal_univ,one_smul, ← hMap,hLaw,integral_indicator hS]
  rfl

end InfoTheory.PaperProofs.CascadeRateDistortion
