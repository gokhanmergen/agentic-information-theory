import InfoTheory.Bridge.ChannelCoding
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Pulling a finite cascade code back along source quantizers

The first encoder and the relay are composed with the two quantizers.
The reconstruction and message alphabets are unchanged. Minkowski's
inequality gives the exact normalized quadratic-distortion transfer.
-/

open MeasureTheory
open scoped BigOperators ENNReal

namespace InfoTheory.PaperProofs.CascadeRateDistortion

private theorem sqrt_integral_norm_sq_eq {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {μ : Measure Ω} {f : Ω → E} (hf : MemLp f 2 μ) :
    Real.sqrt (∫ a, ‖f a‖ ^ 2 ∂μ) = (eLpNorm f 2 μ).toReal := by
  rw [hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num), ENNReal.toReal_ofReal]
  · rw [Real.sqrt_eq_rpow]
    have h : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
    simp_rw [h, show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl, Real.rpow_natCast,
      one_div]
  · positivity

/-- Minkowski's inequality in the square-root second-moment normalization. -/
theorem cascade_root_second_moment_add_le {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {μ : Measure Ω} {f g : Ω → E}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Real.sqrt (∫ a, ‖f a + g a‖ ^ 2 ∂μ) ≤
      Real.sqrt (∫ a, ‖f a‖ ^ 2 ∂μ) + Real.sqrt (∫ a, ‖g a‖ ^ 2 ∂μ) := by
  change Real.sqrt (∫ a, ‖(f+g) a‖ ^ 2 ∂μ) ≤ _
  rw [sqrt_integral_norm_sq_eq (hf.add hg), sqrt_integral_norm_sq_eq hf,
    sqrt_integral_norm_sq_eq hg, ← ENNReal.toReal_add hf.eLpNorm_lt_top.ne hg.eLpNorm_lt_top.ne]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hf.eLpNorm_lt_top.ne, hg.eLpNorm_lt_top.ne⟩)
    (eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2))

/-- A quantized reconstruction at distortion (D) has continuous squared
distortion at most ((\sqrt D+\eta)^2) at the same blocklength, where (eta^2)
is the mean squared source quantization error per coordinate. -/
theorem cascade_quadratic_pullback {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}
    (X Xq Xhat : Ω → EuclideanSpace ℝ (Fin n)) {D η : ℝ} (hη : 0 ≤ η)
    (hq : MemLp (fun z => Xq z - Xhat z) 2 μ)
    (hX : MemLp (fun z => X z - Xq z) 2 μ)
    (hcode : (∫ z, ‖Xq z - Xhat z‖ ^ 2 ∂μ) / n ≤ D)
    (hquant : (∫ z, ‖X z - Xq z‖ ^ 2 ∂μ) / n ≤ η ^ 2) :
    (∫ z, ‖X z - Xhat z‖ ^ 2 ∂μ) / n ≤ (Real.sqrt D + η) ^ 2 := by
  have hroot := cascade_root_second_moment_add_le hq hX
  have hsum (z : Ω) : Xq z - Xhat z + (X z - Xq z) = X z - Xhat z := by abel
  simp only [hsum] at hroot
  have hn : 0 ≤ (n : ℝ)⁻¹ := by positivity
  have hm := mul_le_mul_of_nonneg_left hroot (Real.sqrt_nonneg ((n : ℝ)⁻¹))
  rw [mul_add, ← Real.sqrt_mul hn, ← Real.sqrt_mul hn, ← Real.sqrt_mul hn] at hm
  simp only [← div_eq_inv_mul] at hm
  have hsum' := hm.trans (add_le_add (Real.sqrt_le_sqrt hcode) (Real.sqrt_le_sqrt hquant))
  rw [Real.sqrt_sq hη] at hsum'
  have hn' : 0 ≤ (∫ z, ‖X z - Xhat z‖ ^ 2 ∂μ) / n :=
    div_nonneg (integral_nonneg fun _ => sq_nonneg _) (by positivity)
  rw [← Real.sq_sqrt hn']
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hsum' _

/-- Pulling back the encoders along Borel quantizers produces a Borel code
with the same first-hop and second-hop message alphabets. -/
theorem cascade_quantized_encoders {X Y Xq Yq M₁ M₂ : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Xq] [MeasurableSpace Yq]
    [MeasurableSpace M₁] [MeasurableSpace M₂]
    (q₁ : X → Xq) (q₂ : Y → Yq) (enc₁ : Xq → M₁) (enc₂ : M₁ × Yq → M₂)
    (hq₁ : Measurable q₁) (hq₂ : Measurable q₂)
    (he₁ : Measurable enc₁) (he₂ : Measurable enc₂) :
    ∃ (f₁ : X → M₁) (f₂ : M₁ × Y → M₂),
      Measurable f₁ ∧ Measurable f₂ ∧
      (∀ x, f₁ x = enc₁ (q₁ x)) ∧ (∀ m y, f₂ (m,y) = enc₂ (m,q₂ y)) := by
  exact ⟨enc₁ ∘ q₁, fun z => enc₂ (z.1,q₂ z.2), he₁.comp hq₁,
    he₂.comp (measurable_fst.prodMk (hq₂.comp measurable_snd)), fun _ => rfl, fun _ _ => rfl⟩

/-- A code for the finite pushforward source law gives measurable encoders
with the same alphabets and reconstruction on the original joint law.
The code's finite-law distortion enters without an extra comparison term. -/
theorem cascade_quantized_code_pullback {X Y Xq Yq M₁ M₂ : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Xq] [MeasurableSpace Yq]
    [MeasurableSpace M₁] [MeasurableSpace M₂]
    [Finite Xq] [Finite Yq] [Finite M₁] [MeasurableSingletonClass Xq]
    [MeasurableSingletonClass Yq] [MeasurableSingletonClass M₁]
    {n : ℕ} (μ : Measure (X × Y)) [IsFiniteMeasure μ]
    (x : X → EuclideanSpace ℝ (Fin n)) (xq : Xq → EuclideanSpace ℝ (Fin n))
    (q₁ : X → Xq) (q₂ : Y → Yq) (enc₁ : Xq → M₁) (enc₂ : M₁ × Yq → M₂)
    (dec : M₂ → EuclideanSpace ℝ (Fin n))
    (hq₁ : Measurable q₁) (hq₂ : Measurable q₂)
    {D η : ℝ} (hη : 0 ≤ η)
    (hX : MemLp (fun z : X × Y => x z.1 - xq (q₁ z.1)) 2 μ)
    (hquant : (∫ z : X × Y, ‖x z.1 - xq (q₁ z.1)‖ ^ 2 ∂μ) / n ≤ η ^ 2)
    (hcode : (∫ z : Xq × Yq, ‖xq z.1 - dec (enc₂ (enc₁ z.1, z.2))‖ ^ 2
              ∂(μ.map fun z => (q₁ z.1, q₂ z.2))) / n ≤ D) :
    ∃ (f₁ : X → M₁) (f₂ : M₁ × Y → M₂), Measurable f₁ ∧ Measurable f₂ ∧
      (∀ a, f₁ a = enc₁ (q₁ a)) ∧ (∀ m b, f₂ (m,b) = enc₂ (m,q₂ b)) ∧
      (∫ z : X × Y, ‖x z.1 - dec (f₂ (f₁ z.1, z.2))‖ ^ 2 ∂μ) / n ≤
        (Real.sqrt D + η) ^ 2 := by
  obtain ⟨f₁, f₂, hf₁, hf₂, hf₁q, hf₂q⟩ := cascade_quantized_encoders q₁ q₂ enc₁ enc₂
    hq₁ hq₂ (measurable_of_finite _) (measurable_of_finite _)
  refine ⟨f₁, f₂, hf₁, hf₂, hf₁q, hf₂q, ?_⟩
  let q : X × Y → Xq × Yq := fun z => (q₁ z.1, q₂ z.2)
  let e : Xq × Yq → EuclideanSpace ℝ (Fin n) := fun z => xq z.1 - dec (enc₂ (enc₁ z.1, z.2))
  have hq : Measurable q := (hq₁.comp measurable_fst).prodMk (hq₂.comp measurable_snd)
  have he : StronglyMeasurable e := (measurable_of_finite _).stronglyMeasurable
  obtain ⟨B, hB⟩ : BddAbove (Set.range fun z => ‖e z‖) := (Set.finite_range _).bddAbove
  have hLp : MemLp (e ∘ q) 2 μ := MemLp.of_bound (he.measurable.comp hq).aestronglyMeasurable B
    (Filter.Eventually.of_forall fun z => hB ⟨q z, rfl⟩)
  have hd : (∫ z, ‖e (q z)‖ ^ 2 ∂μ) / n ≤ D := by
    have he' : StronglyMeasurable (fun z => ‖e z‖ ^ 2) := (measurable_of_finite _).stronglyMeasurable
    rw [← integral_map_of_stronglyMeasurable hq he']
    exact hcode
  simpa only [hf₁q, hf₂q] using cascade_quadratic_pullback
    (fun z : X × Y => x z.1) (fun z : X × Y => xq (q₁ z.1))
    (fun z : X × Y => dec (enc₂ (enc₁ (q₁ z.1), q₂ z.2))) hη hLp hX hd hquant

/-- Quantizing each source/side-information pair preserves the iid block
structure and gives the product of the quantized one-letter laws. -/
theorem cascade_quantized_block_law {X Y Xq Yq : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Xq] [MeasurableSpace Yq]
    (P : Measure (X × Y)) [IsFiniteMeasure P] (n : ℕ)
    (q₁ : X → Xq) (q₂ : Y → Yq) (hq₁ : Measurable q₁) (hq₂ : Measurable q₂) :
    (Measure.pi fun _ : Fin n => P).map (fun z i => (q₁ (z i).1, q₂ (z i).2)) =
      Measure.pi fun _ : Fin n => P.map (fun z => (q₁ z.1, q₂ z.2)) :=
  Measure.pi_map_pi fun _ => ((hq₁.comp measurable_fst).prodMk
    (hq₂.comp measurable_snd)).aemeasurable

private theorem cascade_measure_piProdDist {A : Type*} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {n : ℕ} (Q : Fin n → ProbDist A) :
    InfoTheory.Bridge.toMeasure (InfoTheory.Bridge.piProdDist Q) =
      Measure.pi (fun i => InfoTheory.Bridge.toMeasure (Q i)) := by
  apply Measure.ext_of_singleton
  intro z
  simp only [InfoTheory.Bridge.toMeasure_singleton, Measure.pi_singleton]
  change ENNReal.ofReal (∏ i, (Q i).pmf (z i)) = _
  exact ENNReal.ofReal_prod_of_nonneg (s := Finset.univ) (fun i _ => (Q i).nonneg (z i))

/-- A PMF identifying the one-letter quantized law gives the exact original
finite-block expectation, computed by the product PMF on the grid. -/
theorem cascade_quantized_block_expectation {X Y Xq Yq : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Xq] [MeasurableSpace Yq]
    [Fintype Xq] [Fintype Yq] [MeasurableSingletonClass Xq] [MeasurableSingletonClass Yq]
    (P : Measure (X × Y)) [IsFiniteMeasure P] (n : ℕ)
    (q₁ : X → Xq) (q₂ : Y → Yq) (hq₁ : Measurable q₁) (hq₂ : Measurable q₂)
    (Q : ProbDist (Xq × Yq))
    (hQ : P.map (fun z => (q₁ z.1, q₂ z.2)) = InfoTheory.Bridge.toMeasure Q)
    (f : (Fin n → Xq × Yq) → ℝ) :
    (∫ z, f (fun i => (q₁ (z i).1, q₂ (z i).2)) ∂(Measure.pi fun _ : Fin n => P)) =
      ∑ z, (∏ i, Q.pmf (z i)) * f z := by
  have hm : Measurable (fun (z : Fin n → X × Y) i => (q₁ (z i).1, q₂ (z i).2)) := by
    exact measurable_pi_iff.2 fun i =>
      ((hq₁.comp measurable_fst).prodMk (hq₂.comp measurable_snd)).comp (measurable_pi_apply i)
  rw [← integral_map_of_stronglyMeasurable hm (measurable_of_finite f).stronglyMeasurable,
    cascade_quantized_block_law P n q₁ q₂ hq₁ hq₂]
  simp_rw [hQ]
  rw [← cascade_measure_piProdDist (fun _ : Fin n => Q)]
  have hf : Integrable f (InfoTheory.Bridge.toMeasure (InfoTheory.Bridge.piProdDist fun _ : Fin n => Q)) := by
    obtain ⟨B, hB⟩ : BddAbove (Set.range fun z => ‖f z‖) := (Set.finite_range _).bddAbove
    exact Integrable.of_bound (measurable_of_finite f).aestronglyMeasurable B
      (Filter.Eventually.of_forall fun z => hB ⟨z, rfl⟩)
  rw [integral_fintype hf]
  simp only [measureReal_def, InfoTheory.Bridge.toMeasure_singleton, smul_eq_mul,
    ENNReal.toReal_ofReal ((InfoTheory.Bridge.piProdDist fun _ : Fin n => Q).nonneg _)]
  rfl

end InfoTheory.PaperProofs.CascadeRateDistortion
