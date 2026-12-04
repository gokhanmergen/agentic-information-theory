import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianQuantizedCodeConverse

/-!
# Closing the Gaussian pullback slack

Exponentiating the elementary Gaussian rate bound first yields a
positive lower bound on the distortion slack. Continuity can then
be used without taking a logarithm at a zero denominator.
-/

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Filter Set
open scoped Topology
open InfoTheory.Problems.CascadeRateDistortionSideInfo

namespace InfoTheory.PaperProofs.CascadeRateDistortion

/-- Algebraic form of the converse that stays continuous when the rate and
distortion approach an operational boundary. -/
theorem cascade_gaussian_slack_rate_equiv {v w R D : ℝ} (hv : 0 < v)
    (hw : 0 < w) (hD : w < D) :
    (1/2 : ℝ)*InfoTheory.log2 (w^2/(v*(D-w))) ≤ R ↔
      w^2 / (v*Real.exp (2*R*Real.log 2)) ≤ D-w := by
  have hLog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hδ : 0 < D-w := sub_pos.mpr hD
  have hr : 0 < w^2/(v*(D-w)) := by positivity
  unfold InfoTheory.log2
  constructor
  · intro h
    rw [← mul_div_assoc,div_le_iff₀ hLog2] at h
    have hh : Real.log (w^2/(v*(D-w))) ≤ 2*R*Real.log 2 := by linarith
    have he := Real.exp_le_exp.2 hh
    rw [Real.exp_log hr, div_le_iff₀ (mul_pos hv hδ)] at he
    rw [div_le_iff₀ (mul_pos hv (Real.exp_pos _))]
    convert he using 1 <;> ring
  · intro h
    rw [div_le_iff₀ (mul_pos hv (Real.exp_pos _))] at h
    have he : w^2/(v*(D-w)) ≤ Real.exp (2*R*Real.log 2) := by
      rw [div_le_iff₀ (mul_pos hv hδ)]
      convert h using 1 <;> ring
    have hh := Real.log_le_log hr he
    rw [Real.log_exp] at hh
    rw [← mul_div_assoc,div_le_iff₀ hLog2]
    linarith

/-- The elementary operational pullback bound of manuscript Theorem 3.
It holds for the exact operational region after the rate and distortion
slack are removed, at the same limiting first-hop rate. -/
theorem cascade_gaussian_quantized_pullback_converse {A B C : Type*}
    [Fintype A] [Fintype B] [Fintype C]
    [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace B] [MeasurableSingletonClass B]
    {v : ℝ} (hv : 0 < v) (q₁ : ℝ → A) (q₂ : ℝ → B) (hq₁ : Measurable q₁) (hq₂ : Measurable q₂)
    (a : A → ℝ) (c : C → ℝ) (P : ProbDist (A × B))
    (hP : (cascadeGaussianScalarSource v).map (fun z => (q₁ z.1,q₂ z.2)) =
      InfoTheory.Bridge.toMeasure P)
    {R₁ R₂ D η : ℝ} (hη : 0 ≤ η)
    (hI : Integrable (fun x : ℝ => (x-a (q₁ x))^2) (gaussianReal 0 1))
    (hErr : (∫ x : ℝ, (x-a (q₁ x))^2 ∂(gaussianReal 0 1)) ≤ η^2)
    (hCode : IsCascadeAchievable P (cascadeRealSquaredDistortion a c) R₁ R₂ D) :
    let D' := (Real.sqrt D+η)^2
    let v₀ := (v/(1+v))*(2 : ℝ)^(-2*R₁)
    v₀ < D' ∧ (1/2 : ℝ)*InfoTheory.log2 (v₀^2/(v*(D'-v₀))) ≤ R₂ := by
  intro D' v₀
  let f : ℝ → ℝ := fun ε => (v/(1+v))*(2 : ℝ)^(-2*(R₁+ε))
  let g : ℝ → ℝ := fun ε => (Real.sqrt (D+ε)+η)^2
  let L : ℝ → ℝ := fun ε => (f ε)^2/(v*Real.exp (2*(R₂+ε)*Real.log 2))
  let U : ℝ → ℝ := fun ε => g ε-f ε
  have hfexp (ε : ℝ) : f ε = (v/(1+v))*Real.exp (Real.log 2 * (-2*(R₁+ε))) := by
    simp only [f,Real.rpow_def_of_pos (by norm_num : 0 < (2 : ℝ))]
  have hf : Continuous f := by
    rw [funext hfexp]
    fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  have hL : Continuous L := by
    unfold L
    exact (hf.pow 2).div (by fun_prop) (fun _ => by positivity)
  have hU : Continuous U := hg.sub hf
  have hLe : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), L ε ≤ U ε := by
    filter_upwards [@self_mem_nhdsWithin _ _ (0 : ℝ) (Ioi 0)] with ε hε
    obtain ⟨hs,hRate⟩ := cascade_gaussian_quantized_code_basic hv q₁ q₂ hq₁ hq₂
      a c P hP hη hI hErr hCode (show 0 < ε from hε)
    have hfw : 0 < f ε := by unfold f; positivity
    exact (cascade_gaussian_slack_rate_equiv hv hfw hs).1 hRate
  have hAtZero := le_of_tendsto_of_tendsto
    ((hL.continuousAt.tendsto (x := 0)).mono_left nhdsWithin_le_nhds)
    ((hU.continuousAt.tendsto (x := 0)).mono_left nhdsWithin_le_nhds) hLe
  have hf0 : f 0 = v₀ := by simp [f,v₀]
  have hg0 : g 0 = D' := by simp [g,D']
  have hMain : v₀^2/(v*Real.exp (2*R₂*Real.log 2)) ≤ D'-v₀ := by
    simpa only [L,U,hf0,hg0,add_zero] using hAtZero
  have hw : 0 < v₀ := by unfold v₀; positivity
  have hp : 0 < v₀^2/(v*Real.exp (2*R₂*Real.log 2)) := by positivity
  have hs := sub_pos.1 (hp.trans_le hMain)
  exact ⟨hs,(cascade_gaussian_slack_rate_equiv hv hw hs).2 hMain⟩

/-- The limiting EPI-sharpened bound on an operational quantized
code, with the same exact rates and distortion normalization. -/
theorem cascade_gaussian_quantized_pullback_epi (hEPI : CascadeGaussianVectorEPI) {A B C : Type*}
    [Fintype A] [Fintype B] [Fintype C]
    [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace B] [MeasurableSingletonClass B]
    {v : ℝ} (hv : 0 < v) (q₁ : ℝ → A) (q₂ : ℝ → B) (hq₁ : Measurable q₁) (hq₂ : Measurable q₂)
    (a : A → ℝ) (c : C → ℝ) (P : ProbDist (A × B))
    (hP : (cascadeGaussianScalarSource v).map (fun z => (q₁ z.1,q₂ z.2)) =
      InfoTheory.Bridge.toMeasure P)
    {R₁ R₂ D η : ℝ} (hη : 0 ≤ η)
    (hI : Integrable (fun x : ℝ => (x-a (q₁ x))^2) (gaussianReal 0 1))
    (hErr : (∫ x : ℝ, (x-a (q₁ x))^2 ∂(gaussianReal 0 1)) ≤ η^2)
    (hCode : IsCascadeAchievable P (cascadeRealSquaredDistortion a c) R₁ R₂ D) :
    let D' := (Real.sqrt D+η)^2
    let w := (2 : ℝ)^(-2*R₁)
    let v₀ := (v/(1+v))*w
    v₀ < D' ∧ (1/2 : ℝ)*InfoTheory.log2 ((v+w)*v₀^2/(v^2*(D'-v₀))) ≤ R₂ := by
  intro D' w v₀
  have hPos : v₀ < D' := (cascade_gaussian_quantized_pullback_converse hv q₁ q₂ hq₁ hq₂
    a c P hP hη hI hErr hCode).1
  let F : ℝ → ℝ := fun ε => Real.exp (Real.log 2*(-2*(R₁+ε)))
  let G : ℝ → ℝ := fun ε => (Real.sqrt (D+ε)+η)^2
  let V : ℝ → ℝ := fun ε => (v/(1+v))*F ε
  let Z : ℝ → ℝ := fun ε => (v+F ε)*(V ε)^2/(v^2*(G ε-V ε))
  have hF : ∀ ε, F ε = (2 : ℝ)^(-2*(R₁+ε)) := by
    intro ε
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hF₀ : F 0 = w := by rw [hF,add_zero]
  have hV₀ : V 0 = v₀ := by unfold V v₀; rw [hF₀]
  have hG₀ : G 0 = D' := by simp [G,D']
  have hZ₀ : Z 0 = (v+w)*v₀^2/(v^2*(D'-v₀)) := by unfold Z; rw [hF₀,hV₀,hG₀]
  have hv₀ : 0 < v₀ := by unfold v₀ w; positivity
  have hz : 0 < Z 0 := by rw [hZ₀]; positivity
  have hFc : Continuous F := by unfold F; fun_prop
  have hGc : Continuous G := by unfold G; fun_prop
  have hVc : Continuous V := continuous_const.mul hFc
  have hDen : v^2*(G 0-V 0) ≠ 0 := by rw [hV₀,hG₀]; positivity
  have hZc : ContinuousAt Z 0 :=
    ((continuous_const.add hFc).mul (hVc.pow 2)).continuousAt.div
      (continuous_const.mul (hGc.sub hVc)).continuousAt hDen
  let L : ℝ → ℝ := fun ε => (1/2 : ℝ)*InfoTheory.log2 (Z ε)
  have hLc : ContinuousAt L 0 :=
    continuousAt_const.mul (((Real.continuousAt_log hz.ne').comp hZc).div_const _)
  have hR : Continuous (fun ε : ℝ => R₂+ε) := by fun_prop
  have he : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), L ε ≤ R₂+ε := by
    filter_upwards [@self_mem_nhdsWithin _ _ (0 : ℝ) (Ioi 0)] with ε hε
    have h := (cascade_gaussian_quantized_code_epi hEPI hv q₁ q₂ hq₁ hq₂
      a c P hP hη hI hErr hCode (show 0 < ε from hε)).2
    change (1/2 : ℝ)*InfoTheory.log2 (Z ε) ≤ R₂+ε
    unfold Z V G
    rw [hF]
    exact h
  have he' := le_of_tendsto_of_tendsto (hLc.tendsto.mono_left nhdsWithin_le_nhds)
    ((hR.continuousAt.tendsto (x := 0)).mono_left nhdsWithin_le_nhds) he
  exact ⟨hPos,by simpa only [L,hZ₀,add_zero] using he'⟩

end InfoTheory.PaperProofs.CascadeRateDistortion
