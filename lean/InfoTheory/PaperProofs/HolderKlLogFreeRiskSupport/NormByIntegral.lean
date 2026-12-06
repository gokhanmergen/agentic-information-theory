import InfoTheory.PaperProofs.HolderKlLogFreeRiskSupport.SmoothBump
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Analysis.Normed.Module.FiniteDimension

open MeasureTheory Set Metric
open scoped ENNReal BoundedContinuousFunction

namespace InfoTheory.PaperProofs.HolderKlLogFreeRisk

/-- Every relatively open nonempty part of the cube has positive volume,
including neighborhoods of boundary points. -/
theorem cubeMeasure_isOpenPos (d : ℕ) : (cubeMeasure d).IsOpenPosMeasure := by
  constructor
  intro U hU hUn
  obtain ⟨O,hO,rfl⟩ := isOpen_induced_iff.mp hU
  obtain ⟨x,hx⟩ := hUn
  have hClosure : closure (interior (cube d)) = closure (cube d) :=
    (convex_Icc (𝕜 := ℝ) _ _).closure_interior_eq_closure_of_nonempty_interior (cube_interior_nonempty d)
  have hMem : (x : Ambient d) ∈ closure (interior (cube d)) :=
    hClosure ▸ subset_closure x.property
  obtain ⟨y,hy,hyO⟩ := mem_closure_iff.mp hMem O hO hx
  rw [cubeMeasure, (MeasurableEmbedding.subtype_coe (measurableSet_cube d)).comap_apply]
  apply ne_of_gt
  apply lt_of_lt_of_le ((hO.inter isOpen_interior).measure_pos volume ⟨y,hy,hyO⟩)
  apply measure_mono
  rintro z ⟨hz₁,hz₂⟩
  exact ⟨⟨z,interior_subset hz₂⟩,hz₁,rfl⟩

variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
variable [TopologicalSpace Y] {μ : Measure X} [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]

/-- On a finite-dimensional space of continuous functions on the sampling
domain, the supremum norm is controlled by the integral norm. The parametrizing
space may give the underlying domain a finer topology. -/
theorem finiteDimensional_norm_le_integral (j : Y ≃ X)
    (V : Submodule ℝ (Y →ᵇ ℝ)) [FiniteDimensional ℝ V]
    (hContinuous : ∀ f : V, Continuous fun x : X => (f : Y →ᵇ ℝ) (j.symm x)) :
    ∃ K : ℝ, 0 < K ∧ ∀ f : V,
      ‖f‖ ≤ K * ∫ x, |(f : Y →ᵇ ℝ) (j.symm x)| ∂μ := by
  let I (f : V) := ∫ x, |(f : Y →ᵇ ℝ) (j.symm x)| ∂μ
  have hInt (f : V) : Integrable (fun x => |(f : Y →ᵇ ℝ) (j.symm x)|) μ :=
    Integrable.of_bound (hContinuous f).abs.aestronglyMeasurable ‖f‖ (ae_of_all _ fun x => by
      change ‖|(f : Y →ᵇ ℝ) (j.symm x)|‖ ≤ ‖(f : Y →ᵇ ℝ)‖
      simpa only [Real.norm_eq_abs, abs_abs] using (f : Y →ᵇ ℝ).norm_coe_le_norm (j.symm x))
  have hLip : LipschitzWith 1 I := LipschitzWith.of_dist_le_mul fun f g => by
    rw [Real.dist_eq, NNReal.coe_one, one_mul]
    unfold I
    rw [← integral_sub (hInt f) (hInt g)]
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    calc
      _ ≤ ∫ _ : X, ‖f-g‖ ∂μ := integral_mono ((hInt f).sub (hInt g)).norm (integrable_const _)
        (fun x => by
          simp only [Pi.sub_apply, Real.norm_eq_abs]
          exact (abs_abs_sub_abs_le_abs_sub _ _).trans
            (show |((f-g : V) : Y →ᵇ ℝ) (j.symm x)| ≤ ‖f-g‖ from
              (show ‖((f-g : V) : Y →ᵇ ℝ) (j.symm x)‖ ≤ ‖f-g‖ from
                ((f-g : V) : Y →ᵇ ℝ).norm_coe_le_norm _)))
      _ = dist f g := by
        simp only [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]
        change ‖(f : Y →ᵇ ℝ)-(g : Y →ᵇ ℝ)‖ = dist (f : Y →ᵇ ℝ) (g : Y →ᵇ ℝ)
        exact (dist_eq_norm _ _).symm
  have hPos (f : V) (hf : f ≠ 0) : 0 < I f := by
    apply (integral_pos_iff_support_of_nonneg (fun x => abs_nonneg _) (hInt f)).2
    apply ((hContinuous f).abs.isOpen_support).measure_pos μ
    by_contra! he
    apply hf
    apply Subtype.ext
    ext y
    have h : |(f : Y →ᵇ ℝ) (j.symm (j y))| = 0 := by
      by_contra h
      have hh : j y ∈ Function.support (fun x => |(f : Y →ᵇ ℝ) (j.symm x)|) := h
      rw [he] at hh
      exact hh
    simpa using h
  have hScale (a : ℝ) (ha : 0 ≤ a) (f : V) : I (a • f) = a*I f := by
    change (∫ x, |a * (f : Y →ᵇ ℝ) (j.symm x)| ∂μ) = _
    simp_rw [abs_mul, abs_of_nonneg ha, integral_const_mul, I]
  have hSphere (f : V) (hf : f ≠ 0) : 0 < ‖f‖ ∧ ‖f‖⁻¹ • f ∈ sphere (0 : V) 1 := by
    have hn : 0 < ‖(f : Y →ᵇ ℝ)‖ := norm_pos_iff.mpr (fun h => hf (Subtype.ext h))
    refine ⟨hn,?_⟩
    change dist (‖(f : Y →ᵇ ℝ)‖⁻¹ • (f : Y →ᵇ ℝ)) 0 = 1
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le),
      inv_mul_cancel₀ hn.ne']
  by_cases hV : (sphere (0 : V) 1).Nonempty
  · obtain ⟨v,hv,hMin⟩ := (isCompact_sphere (0 : V) 1).exists_isMinOn hV hLip.continuous.continuousOn
    have hv0 : v ≠ 0 := by
      rintro rfl
      simp at hv
    have hi := hPos v hv0
    refine ⟨(I v)⁻¹,inv_pos.mpr hi,fun f => ?_⟩
    by_cases hf : f = 0
    · subst f
      simp [I]
    obtain ⟨hn,hs⟩ := hSphere f hf
    have hh : I v ≤ I (‖f‖⁻¹ • f) := hMin hs
    rw [hScale _ (inv_nonneg.mpr hn.le)] at hh
    exact (le_inv_mul_iff₀ hi).2 (by
      have h' := (le_inv_mul_iff₀ hn).1 hh
      simpa [mul_comm] using h')
  · refine ⟨1,zero_lt_one,fun f => ?_⟩
    have hf : f = 0 := by
      by_contra hf
      exact hV ⟨_,(hSphere f hf).2⟩
    simp [hf,I]

end InfoTheory.PaperProofs.HolderKlLogFreeRisk
