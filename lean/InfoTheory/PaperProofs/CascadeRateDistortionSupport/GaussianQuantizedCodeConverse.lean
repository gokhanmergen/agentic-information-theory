import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianQuantizedDistortion
import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianCriticalOperational
import InfoTheory.Problems.CascadeRateDistortionSideInfo

/-!
# Operational pullback from the quantized Gaussian cascade

The finite and Gaussian codes have the same message sizes. Their
distortions are related by the actual scalar RMS quantization error.
-/

open MeasureTheory MeasureTheory.Measure ProbabilityTheory
open InfoTheory.Problems.CascadeRateDistortionSideInfo

namespace InfoTheory.PaperProofs.CascadeRateDistortion

private abbrev Block (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Squared-error distortion of the finite real-valued source and output
alphabets. -/
def cascadeRealSquaredDistortion {A C : Type*} (a : A → ℝ) (c : C → ℝ) : Distortion A C :=
  ⟨fun x y => (a x-c y)^2,fun x y => sq_nonneg _⟩

set_option maxHeartbeats 1600000 in
/-- An actual finite code for the quantized source is a measurable
Gaussian code with the same cardinality limits and the Minkowski
distortion bound. -/
theorem cascade_gaussian_quantized_code_pullback {A B C : Type*}
    [Fintype A] [Fintype B] [Fintype C]
    [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace B] [MeasurableSingletonClass B]
    {v : ℝ} (hv : 0 < v) (q₁ : ℝ → A) (q₂ : ℝ → B) (hq₁ : Measurable q₁) (hq₂ : Measurable q₂)
    (a : A → ℝ) (c : C → ℝ) (P : ProbDist (A × B))
    (hP : (cascadeGaussianScalarSource v).map (fun z => (q₁ z.1,q₂ z.2)) =
      InfoTheory.Bridge.toMeasure P)
    {R₁ R₂ D η : ℝ} (hη : 0 ≤ η)
    (hI : Integrable (fun x : ℝ => (x-a (q₁ x))^2) (gaussianReal 0 1))
    (hErr : (∫ x : ℝ, (x-a (q₁ x))^2 ∂(gaussianReal 0 1)) ≤ η^2)
    (hCode : IsCascadeAchievable P (cascadeRealSquaredDistortion a c) R₁ R₂ D)
    {ε : ℝ} (hε : 0 < ε) :
    CascadeGaussianFiniteCodeAt v (R₁+ε) (R₂+ε) ((Real.sqrt (D+ε)+η)^2) := by
  obtain ⟨h₁,h₂,h⟩ := hCode
  obtain ⟨n,hn,H⟩ := h ε hε
  let E := Block n
  let m₁ := Nat.max 1 (Nat.floor ((2 : ℝ)^((n : ℝ)*(R₁+ε))))
  let m₂ := Nat.max 1 (Nat.floor ((2 : ℝ)^((n : ℝ)*(R₂+ε))))
  obtain ⟨enc₁,enc₂,dec,hDist⟩ := H n le_rfl
  let μ := gaussianCellJointLaw n Set.univ v
  let e := MeasurableEquiv.toLp 2 (Fin n → ℝ)
  let zip : (Fin n → ℝ × ℝ) → E × E := fun z =>
    (WithLp.toLp 2 (fun i => (z i).1),WithLp.toLp 2 (fun i => (z i).2))
  have hZip : Measurable zip := (e.measurable.prodMap e.measurable).comp
    (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)).measurable
  letI : IsProbabilityMeasure μ := by
    rw [show μ = gaussianCellJointLaw n Set.univ v from rfl, ← cascade_gaussian_joint_law_iid n v]
    exact (Measure.isProbabilityMeasure_map_iff hZip.aemeasurable).2 inferInstance
  haveI : Nonempty (Fin m₁) := ⟨⟨0,lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)⟩⟩
  haveI : Nonempty (Fin m₂) := ⟨⟨0,lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)⟩⟩
  let Aₙ := Fin n → A
  let Bₙ := Fin n → B
  let p₁ : E → Aₙ := fun x i => q₁ (x i)
  let p₂ : E → Bₙ := fun y i => q₂ (y i)
  have hp₁ : Measurable p₁ := measurable_pi_iff.2 fun i =>
    hq₁.comp (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable
  have hp₂ : Measurable p₂ := measurable_pi_iff.2 fun i =>
    hq₂.comp (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable
  let src : Aₙ → E := fun x => WithLp.toLp 2 (fun i => a (x i))
  let out : Fin m₂ → E := fun j => WithLp.toLp 2 (fun i => c (dec j i))
  let rel : Fin m₁ × Bₙ → Fin m₂ := fun z => enc₂ z.1 z.2
  let k : (Fin n → A × B) → ℝ := fun xy =>
    ‖src (fun i => (xy i).1) - out (enc₂ (enc₁ (fun i => (xy i).1)) (fun i => (xy i).2))‖^2
  have hMap := cascade_gaussian_quantized_expectation n v q₁ q₂ hq₁ hq₂ P hP k
  have hCode' : (∫ z : Aₙ × Bₙ, ‖src z.1 - out (rel (enc₁ z.1,z.2))‖ ^ 2
      ∂(μ.map fun z => (p₁ z.1,p₂ z.2))) / (n : ℝ) ≤ D+ε := by
    let f : Aₙ × Bₙ → ℝ := fun z => ‖src z.1 - out (rel (enc₁ z.1,z.2))‖ ^ 2
    change (∫ z, f z ∂(μ.map fun z => (p₁ z.1,p₂ z.2))) / (n : ℝ) ≤ _
    have hq : Measurable (fun z : E × E => (p₁ z.1,p₂ z.2)) :=
      (hp₁.comp measurable_fst).prodMk (hp₂.comp measurable_snd)
    rw [integral_map_of_stronglyMeasurable hq (measurable_of_finite f).stronglyMeasurable]
    change (∫ z, k (fun i => (q₁ (z.1 i),q₂ (z.2 i))) ∂μ) / (n : ℝ) ≤ _
    have hMap' : (∫ z, k (fun i => (q₁ (z.1 i),q₂ (z.2 i))) ∂μ) =
        ∑ z, (∏ i, P.pmf (z i))*k z := hMap
    rw [hMap',div_eq_mul_inv,Finset.sum_mul]
    convert hDist using 1
    refine Finset.sum_congr rfl fun xy _ => ?_
    let t := dec (enc₂ (enc₁ (fun i => (xy i).1)) (fun i => (xy i).2))
    have hk : k xy = ∑ i, (a (xy i).1-c (t i))^2 := by
      change ‖WithLp.toLp 2 (fun i => a (xy i).1) - WithLp.toLp 2 (fun i => c (t i))‖^2 = _
      rw [EuclideanSpace.real_norm_sq_eq]
      rfl
    rw [hk]
    dsimp only [cascadeRealSquaredDistortion,t]
    ring
  obtain ⟨hLp,hEq⟩ := cascade_gaussian_quantization_error hn v q₁ hq₁ a hI
  obtain ⟨f₁,f₂,hf₁,hf₂,_,_,hD⟩ := cascade_quantized_code_pullback μ id src p₁ p₂
    enc₁ rel out hp₁ hp₂ hη hLp (hEq.trans_le hErr) hCode'
  have hCard (r : ℝ) (hr : 0 ≤ r) :
      (Nat.max 1 (Nat.floor ((2 : ℝ)^((n : ℝ)*(r+ε)))) : ℝ) ≤
        (2 : ℝ)^((n : ℝ)*(r+ε)) := by
    rw [Nat.cast_max]
    exact max_le (Real.one_le_rpow (by norm_num) (by positivity)) (Nat.floor_le (by positivity))
  exact ⟨n,m₁,m₂,hn,lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _),
    lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _),f₁,f₂,out,hf₁,hf₂,hCard R₁ h₁,hCard R₂ h₂,hD⟩

/-- The elementary Gaussian cut bound for the quantized-source code
at each strictly positive operational slack. -/
theorem cascade_gaussian_quantized_code_basic {A B C : Type*}
    [Fintype A] [Fintype B] [Fintype C]
    [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace B] [MeasurableSingletonClass B]
    {v : ℝ} (hv : 0 < v) (q₁ : ℝ → A) (q₂ : ℝ → B) (hq₁ : Measurable q₁) (hq₂ : Measurable q₂)
    (a : A → ℝ) (c : C → ℝ) (P : ProbDist (A × B))
    (hP : (cascadeGaussianScalarSource v).map (fun z => (q₁ z.1,q₂ z.2)) =
      InfoTheory.Bridge.toMeasure P)
    {R₁ R₂ D η : ℝ} (hη : 0 ≤ η)
    (hI : Integrable (fun x : ℝ => (x-a (q₁ x))^2) (gaussianReal 0 1))
    (hErr : (∫ x : ℝ, (x-a (q₁ x))^2 ∂(gaussianReal 0 1)) ≤ η^2)
    (hCode : IsCascadeAchievable P (cascadeRealSquaredDistortion a c) R₁ R₂ D)
    {ε : ℝ} (hε : 0 < ε) :
    let D' := (Real.sqrt (D+ε)+η)^2
    let v₀ := (v/(1+v))*(2 : ℝ)^(-2*(R₁+ε))
    v₀ < D' ∧ (1/2 : ℝ)*InfoTheory.log2 (v₀^2/(v*(D'-v₀))) ≤ R₂+ε := by
  intro D' v₀
  obtain ⟨n,m₁,m₂,hn,hm₁,hm₂,f₁,f₂,g,hf₁,hf₂,h₁,h₂,hDist⟩ :=
    cascade_gaussian_quantized_code_pullback hv q₁ q₂ hq₁ hq₂ a c P hP hη hI hErr hCode hε
  letI : Nonempty (Fin m₁) := ⟨⟨0,hm₁⟩⟩
  letI : Nonempty (Fin m₂) := ⟨⟨0,hm₂⟩⟩
  exact cascade_gaussian_elementary_converse hn f₁ hf₁ f₂ hf₂ g hv
    (by simpa only [Fintype.card_fin] using h₁) (by simpa only [Fintype.card_fin] using h₂) hDist

/-- The EPI-sharpened Gaussian cut bound for the same quantized-source
code and Minkowski distortion bound. -/
theorem cascade_gaussian_quantized_code_epi (hEPI : CascadeGaussianVectorEPI) {A B C : Type*}
    [Fintype A] [Fintype B] [Fintype C]
    [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace B] [MeasurableSingletonClass B]
    {v : ℝ} (hv : 0 < v) (q₁ : ℝ → A) (q₂ : ℝ → B) (hq₁ : Measurable q₁) (hq₂ : Measurable q₂)
    (a : A → ℝ) (c : C → ℝ) (P : ProbDist (A × B))
    (hP : (cascadeGaussianScalarSource v).map (fun z => (q₁ z.1,q₂ z.2)) =
      InfoTheory.Bridge.toMeasure P)
    {R₁ R₂ D η : ℝ} (hη : 0 ≤ η)
    (hI : Integrable (fun x : ℝ => (x-a (q₁ x))^2) (gaussianReal 0 1))
    (hErr : (∫ x : ℝ, (x-a (q₁ x))^2 ∂(gaussianReal 0 1)) ≤ η^2)
    (hCode : IsCascadeAchievable P (cascadeRealSquaredDistortion a c) R₁ R₂ D)
    {ε : ℝ} (hε : 0 < ε) :
    let D' := (Real.sqrt (D+ε)+η)^2
    let w := (2 : ℝ)^(-2*(R₁+ε))
    let v₀ := (v/(1+v))*w
    v₀ < D' ∧ (1/2 : ℝ)*InfoTheory.log2 ((v+w)*v₀^2/(v^2*(D'-v₀))) ≤ R₂+ε := by
  intro D' w v₀
  obtain ⟨n,m₁,m₂,hn,hm₁,hm₂,f₁,f₂,g,hf₁,hf₂,h₁,h₂,hDist⟩ :=
    cascade_gaussian_quantized_code_pullback hv q₁ q₂ hq₁ hq₂ a c P hP hη hI hErr hCode hε
  letI : Nonempty (Fin m₁) := ⟨⟨0,hm₁⟩⟩
  letI : Nonempty (Fin m₂) := ⟨⟨0,hm₂⟩⟩
  have h := cascade_gaussian_operational_converse hEPI hn f₁ hf₁ f₂ hf₂ g hv
    (add_nonneg hCode.1 hε.le) (add_nonneg hCode.2.1 hε.le)
    (by simpa only [Fintype.card_fin] using h₁) (by simpa only [Fintype.card_fin] using h₂) hDist
  exact ⟨h.1,h.2.2⟩

end InfoTheory.PaperProofs.CascadeRateDistortion
