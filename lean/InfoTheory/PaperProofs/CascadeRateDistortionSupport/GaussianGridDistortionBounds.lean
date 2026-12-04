import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianClippedWitnessError
import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianGridLimitLaw

/-!
# The three rms bounds of the finite witness

All terms are computed under the same independent scalar Gaussian
triple, then transferred to the exact finite PMFs.
-/

open MeasureTheory MeasureTheory.Measure ProbabilityTheory
open InfoTheory.Bridge
open scoped NNReal

namespace InfoTheory.PaperProofs.CascadeRateDistortion

/-- The three explicit RMS upper bounds in the manuscript. -/
noncomputable def cascadeGridErrorUpper (Δ L : ℝ) : ℝ × ℝ × ℝ :=
  (Real.sqrt (Δ^2/4+cascadeGaussianTailMoment 1 L),
   Real.sqrt (Δ^2/4+cascadeGaussianTailMoment 2 L),
   Real.sqrt (Δ^2/4+(1/4 : ℝ)*cascadeGaussianTailMoment (1/2 : ℝ≥0) (L/2)))

private theorem rms_perturb {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g h : Ω → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hh : MemLp h 2 μ) (a b : ℝ) :
    MemLp (f+a • g+b • h) 2 μ ∧
      cascadeRms μ (f+a • g+b • h) ≤
        cascadeRms μ f + |a| * cascadeRms μ g + |b| * cascadeRms μ h := by
  have hX := hg.const_smul a
  have hY := hh.const_smul b
  refine ⟨(hf.add hX).add hY,(cascade_rms_add (hf.add hX) hY).trans ?_⟩
  rw [cascade_rms_smul]
  have h := cascade_rms_add hf hX
  rw [cascade_rms_smul] at h
  exact add_le_add h le_rfl

private theorem sq_of_rms {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → ℝ)
    {b : ℝ} (h : cascadeRms μ f ≤ b) : (∫ z, (f z)^2 ∂μ) ≤ b^2 := by
  have he := pow_le_pow_left₀ (cascade_rms_nonneg μ f) h 2
  unfold cascadeRms at he
  rwa [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at he

set_option maxHeartbeats 1800000 in
/-- The exact first and second witness moments, and the limiting
distortion, obey the three manuscript bounds with certified tail
expressions. -/
theorem cascade_gaussian_grid_moment_bounds {Δ : ℝ} (hΔ : 0 < Δ) (M : ℕ) :
    let E := cascadeGridErrorUpper Δ ((M : ℝ)*Δ)
    let P := cascadeGaussianGridSource Δ M
    let Q := jointPrior P (cascadeGaussianGridLimitKernel Δ M)
    let a := cascadeGridValue Δ M
    (∑ z, P.pmf z * (a z.1-(1/2 : ℝ)*a z.2)^2) ≤
        (1/Real.sqrt 2 + E.1+(1/2 : ℝ)*E.2.1)^2 ∧
    (∑ z, P.pmf z * ((1/2 : ℝ)*a z.1+(1/4 : ℝ)*a z.2)^2) ≤
        (Real.sqrt (5/8) +(1/2 : ℝ)*E.1+(1/4 : ℝ)*E.2.1)^2 ∧
    (∑ z, Q.pmf z * (a z.1.1-a z.2)^2) ≤
        ((1/2 : ℝ)+(1/2 : ℝ)*E.1+(1/4 : ℝ)*E.2.1+E.2.2)^2 := by
  intro E P Q a
  let μ := cascadeGaussianScalarTriple
  let Ω := (ℝ × ℝ) × ℝ
  let X : Ω → ℝ := fun z => z.1.1
  let N : Ω → ℝ := fun z => z.1.2
  let Y : Ω → ℝ := fun z => X z+N z
  let W : Ω → ℝ := Prod.snd
  let q := cascadeClippedGrid Δ M
  let Xq := q ∘ X
  let Yq := q ∘ Y
  let Z : Ω → ℝ := fun z => (1/2 : ℝ)*(a (Xq z)+W z)+(1/4 : ℝ)*a (Yq z)
  let Ex : Ω → ℝ := fun z => X z-a (Xq z)
  let Ey : Ω → ℝ := fun z => Y z-a (Yq z)
  let Ez : Ω → ℝ := fun z => Z z-a (q (Z z))
  let A : Ω → ℝ := fun z => (1/2 : ℝ)*X z-(1/2 : ℝ)*N z
  let B : Ω → ℝ := fun z => (3/4 : ℝ)*X z+(1/4 : ℝ)*N z
  let C : Ω → ℝ := fun z => (1/4 : ℝ)*X z-(1/4 : ℝ)*N z-(1/2 : ℝ)*W z
  have hX : Measurable X := measurable_fst.comp measurable_fst
  have hY : Measurable Y := by unfold Y X N; fun_prop
  have hW : Measurable W := measurable_snd
  have hA : Measurable A := by unfold A X N; fun_prop
  have hB : Measurable B := by unfold B X N; fun_prop
  have hC : Measurable C := by unfold C X N W; fun_prop
  have hq : Measurable q := cascade_clipped_grid_measurable Δ M
  have hXq : Measurable Xq := hq.comp hX
  have hYq : Measurable Yq := hq.comp hY
  have hXlaw : μ.map X = gaussianReal 0 1 := by
    have h := cascade_gaussian_scalar_triple_linear 1 0 0
    simpa [X,NNReal.eq] using h
  have hYlaw : μ.map Y = gaussianReal 0 2 := by
    have h := cascade_gaussian_scalar_triple_linear 1 1 0
    have hv : (NNReal.mk ((1:ℝ)^2) (sq_nonneg _) + NNReal.mk ((1:ℝ)^2) (sq_nonneg _) +
        NNReal.mk ((0:ℝ)^2) (sq_nonneg _) * (1/2 : ℝ≥0)) = 2 := by
      apply NNReal.eq
      norm_num
    rw [hv] at h
    simpa [X,N,Y] using h
  have hWlaw : μ.map W = gaussianReal 0 (1/2 : ℝ≥0) := by
    unfold μ W cascadeGaussianScalarTriple
    rw [map_snd_prod,measure_univ,one_smul]
  have hAlaw : μ.map A = gaussianReal 0 (1/2 : ℝ≥0) := by
    have h := cascade_gaussian_scalar_triple_linear (1/2) (-(1/2)) 0
    have hv : (NNReal.mk ((1/2:ℝ)^2) (sq_nonneg _) + NNReal.mk ((-(1/2):ℝ)^2) (sq_nonneg _) +
        NNReal.mk ((0:ℝ)^2) (sq_nonneg _) * (1/2 : ℝ≥0)) = (1/2 : ℝ≥0) := by
      apply NNReal.eq
      norm_num
    rw [hv] at h
    simpa [A,X,N,sub_eq_add_neg] using h
  have hBlaw : μ.map B = gaussianReal 0 (5/8 : ℝ≥0) := by
    have h := cascade_gaussian_scalar_triple_linear (3/4) (1/4) 0
    have hv : (NNReal.mk ((3/4:ℝ)^2) (sq_nonneg _) + NNReal.mk ((1/4:ℝ)^2) (sq_nonneg _) +
        NNReal.mk ((0:ℝ)^2) (sq_nonneg _) * (1/2 : ℝ≥0)) = (5/8 : ℝ≥0) := by
      apply NNReal.eq
      norm_num
    rw [hv] at h
    simpa [B,X,N] using h
  have hClaw : μ.map C = gaussianReal 0 (1/4 : ℝ≥0) := by
    have h := cascade_gaussian_scalar_triple_linear (1/4) (-(1/4)) (-(1/2))
    have hv : (NNReal.mk ((1/4:ℝ)^2) (sq_nonneg _) + NNReal.mk ((-(1/4):ℝ)^2) (sq_nonneg _) +
        NNReal.mk ((-(1/2):ℝ)^2) (sq_nonneg _) * (1/2 : ℝ≥0)) = (1/4 : ℝ≥0) := by
      apply NNReal.eq
      norm_num
    rw [hv] at h
    simpa [C,X,N,W,sub_eq_add_neg] using h
  obtain ⟨hEx,hex⟩ := cascade_rms_gaussian_grid_error hX 1 hXlaw hΔ M
  obtain ⟨hEy,hey⟩ := cascade_rms_gaussian_grid_error hY 2 hYlaw hΔ M
  have hEx' : MemLp Ex 2 μ := hEx
  have hEy' : MemLp Ey 2 μ := hEy
  have hex' : cascadeRms μ Ex ≤ E.1 := hex
  have hey' : cascadeRms μ Ey ≤ E.2.1 := hey
  obtain ⟨hEz,hez⟩ := cascade_clipped_witness_error_rms hΔ M hXq hYq hW hWlaw
  have hEz' : MemLp Ez 2 μ := hEz
  have hez' : cascadeRms μ Ez ≤ E.2.2 := hez
  obtain ⟨hAp,ha⟩ := cascade_rms_gaussian hA (1/2 : ℝ≥0) hAlaw
  obtain ⟨hBp,hb⟩ := cascade_rms_gaussian hB (5/8 : ℝ≥0) hBlaw
  obtain ⟨hCp,hc⟩ := cascade_rms_gaussian hC (1/4 : ℝ≥0) hClaw
  have ha' : cascadeRms μ A = 1/Real.sqrt 2 := by
    rw [ha,show ((1/2 : ℝ≥0) : ℝ) = 1/2 from by norm_num,Real.sqrt_div (by norm_num),
      Real.sqrt_one]
  have hb' : cascadeRms μ B = Real.sqrt (5/8) := by simpa using hb
  have hc' : cascadeRms μ C = 1/2 := by
    rw [hc,show ((1/4 : ℝ≥0) : ℝ) = (1/2)^2 from by norm_num,Real.sqrt_sq (by norm_num)]
  let f₁ := fun z => a (Xq z)-(1/2 : ℝ)*a (Yq z)
  let f₂ := fun z => (1/2 : ℝ)*a (Xq z)+(1/4 : ℝ)*a (Yq z)
  let f₃ := fun z => a (Xq z)-a (q (Z z))
  have hEq₁ : f₁ = A+(-1 : ℝ) • Ex+(1/2 : ℝ) • Ey := by
    funext z
    dsimp [f₁,A,Ex,Ey,X,Y,N]
    ring
  have hEq₂ : f₂ = B+(-1/2 : ℝ) • Ex+(-1/4 : ℝ) • Ey := by
    funext z
    dsimp [f₂,B,Ex,Ey,X,Y,N]
    ring
  have hEq₃ : f₃ = C+(-1/2 : ℝ) • Ex+(1/4 : ℝ) • Ey+Ez := by
    funext z
    dsimp [f₃,C,Ex,Ey,Ez,Z,X,Y,N,W]
    ring
  have h1 : cascadeRms μ f₁ ≤ 1/Real.sqrt 2+E.1+(1/2 : ℝ)*E.2.1 := by
    have h := (rms_perturb hAp hEx' hEy' (-1) (1/2)).2
    rw [← hEq₁,ha'] at h
    simp only [abs_neg,abs_one,one_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/2)] at h
    linarith only [h,hex',hey']
  have h2 : cascadeRms μ f₂ ≤ Real.sqrt (5/8)+(1/2 : ℝ)*E.1+(1/4 : ℝ)*E.2.1 := by
    have h := (rms_perturb hBp hEx' hEy' (-1/2) (-1/4)).2
    rw [← hEq₂,hb'] at h
    rw [abs_of_neg (by norm_num : (-1/2 : ℝ) < 0),abs_of_neg (by norm_num : (-1/4 : ℝ) < 0)] at h
    linarith only [h,hex',hey']
  have h3 : cascadeRms μ f₃ ≤ (1/2 : ℝ)+(1/2 : ℝ)*E.1+(1/4 : ℝ)*E.2.1 + E.2.2 := by
    obtain ⟨hPg,h⟩ := rms_perturb hCp hEx' hEy' (-1/2) (1/4)
    have hs := cascade_rms_add hPg hEz'
    rw [← hEq₃] at hs
    rw [hc'] at h
    rw [abs_of_neg (by norm_num : (-1/2 : ℝ) < 0),abs_of_pos (by norm_num : (0:ℝ) < 1/4)] at h
    linarith only [h,hs,hex',hey',hez']
  have hPair : Measurable (fun z => (Xq z,Yq z)) := hXq.prodMk hYq
  have hPairLaw : μ.map (fun z => (Xq z,Yq z)) = toMeasure P :=
    cascade_gaussian_scalar_triple_quantized_xy Δ M
  have hMap (f : CascadeGridAlphabet M × CascadeGridAlphabet M → ℝ) :
      (∫ z, f (Xq z,Yq z) ∂μ) = ∑ z, P.pmf z * f z := by
    rw [← cascade_integral_toMeasure_fintype, ← hPairLaw]
    exact (integral_map hPair.aemeasurable (measurable_of_finite _).aestronglyMeasurable).symm
  have hEq1 : (∫ z, (f₁ z)^2 ∂μ) = ∑ z, P.pmf z*(a z.1-(1/2 : ℝ)*a z.2)^2 :=
    hMap fun z => (a z.1-(1/2 : ℝ)*a z.2)^2
  have hEq2 : (∫ z, (f₂ z)^2 ∂μ) = ∑ z, P.pmf z*((1/2 : ℝ)*a z.1+(1/4 : ℝ)*a z.2)^2 :=
    hMap fun z => ((1/2 : ℝ)*a z.1+(1/4 : ℝ)*a z.2)^2
  have hEq3 : (∫ z, (f₃ z)^2 ∂μ) = ∑ z, Q.pmf z*(a z.1.1-a z.2)^2 :=
    cascade_gaussian_grid_limiting_expectation Δ M (fun z => (a z.1.1-a z.2)^2)
  exact ⟨hEq1 ▸ sq_of_rms μ f₁ h1,hEq2 ▸ sq_of_rms μ f₂ h2,hEq3 ▸ sq_of_rms μ f₃ h3⟩

end InfoTheory.PaperProofs.CascadeRateDistortion
