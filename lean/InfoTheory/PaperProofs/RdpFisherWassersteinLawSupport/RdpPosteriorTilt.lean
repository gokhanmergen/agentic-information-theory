import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.RdpBarycenterStationarity
import Mathlib.Probability.Kernel.CondDistrib

/-!
# Strictly ordered posterior means for a Gibbs likelihood ratio
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace InfoTheory.PaperProofs.RdpFisherWassersteinLaw

noncomputable section

theorem eq_dirac_of_ae_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] {m : ℝ}
    (hm : ∀ᵐ x ∂μ, x = m) : μ = Measure.dirac m := by
  calc
    μ = μ.map (id : ℝ → ℝ) := by simp
    _ = μ.map (fun _ => m) := Measure.map_congr hm
    _ = Measure.dirac m := by simp [Measure.map_const]

/-- Exponential tilting at a strictly positive slope strictly increases
the mean of any non-degenerate reference law when both means are finite. -/
theorem mean_lt_of_strict_exponential_tilt (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ m : ℝ, μ ≠ Measure.dirac m)
    (hμI : Integrable (id : ℝ → ℝ) μ) (hνI : Integrable (id : ℝ → ℝ) ν)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hr : ν = μ.withDensity (fun x => ENNReal.ofReal (b * Real.exp (a*x)))) :
    (∫ x, x ∂μ) < ∫ x, x ∂ν := by
  let m := ∫ x, x ∂μ
  let w (x : ℝ) := b * Real.exp (a*x)
  have hw : Continuous w := by unfold w; fun_prop
  have hwp (x : ℝ) : 0 < w x := mul_pos hb (Real.exp_pos _)
  have hwe : Measurable (fun x => ENNReal.ofReal (w x)) :=
    ENNReal.measurable_ofReal.comp hw.measurable
  have hshift : Integrable (fun x : ℝ => x-m) ν := hνI.sub (integrable_const _)
  have ht : Integrable (fun x => w x * (x-m)) μ := by
    rw [hr] at hshift
    have h := (integrable_withDensity_iff_integrable_smul₀' hwe.aemeasurable
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mp hshift
    simpa only [w, ENNReal.toReal_ofReal (mul_nonneg hb.le (Real.exp_pos _).le), smul_eq_mul] using h
  have hbase : Integrable (fun x : ℝ => x-m) μ := hμI.sub (integrable_const _)
  have hμI' : Integrable (fun x : ℝ => x) μ := hμI
  have hνI' : Integrable (fun x : ℝ => x) ν := hνI
  have hzero : (∫ x, (x-m) ∂μ) = 0 := by
    rw [integral_sub hμI'  (integrable_const _)]
    simp [m]
  have htest : Integrable (fun x => (w x - w m) * (x-m)) μ := by
    exact (ht.sub (hbase.const_mul (w m))).congr (ae_of_all _ fun x => by
      change w x * (x-m) - w m * (x-m) = (w x - w m)*(x-m)
      ring)
  have hmono : StrictMono w := fun x y h => mul_lt_mul_of_pos_left
    (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left h ha)) hb
  have hpoint (x : ℝ) : 0 ≤ (w x - w m) * (x-m) := by
    rcases le_total m x with h | h
    · exact mul_nonneg (sub_nonneg.mpr (hmono.monotone h)) (sub_nonneg.mpr h)
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hmono.monotone h)) (sub_nonpos.mpr h)
  have hstrict : 0 < ∫ x, (w x - w m) * (x-m) ∂μ := by
    refine lt_of_le_of_ne (integral_nonneg hpoint) fun hz => ?_
    have hae := (integral_eq_zero_iff_of_nonneg (show 0 ≤ fun x : ℝ =>
      (w x - w m) * (x-m) from hpoint) htest).mp hz.symm
    apply hμ m
    apply eq_dirac_of_ae_eq μ
    filter_upwards [hae] with x hx
    change (w x - w m) * (x-m) = 0 at hx
    exact (mul_eq_zero.mp hx).elim
      (fun h => hmono.injective (sub_eq_zero.mp h)) sub_eq_zero.mp
  have he : (∫ x, (x-m) ∂ν) = ∫ x, (w x - w m) * (x-m) ∂μ := by
    nth_rw 1 [hr]
    rw [integral_withDensity_eq_integral_toReal_smul₀ hwe.aemeasurable
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    have hpoint' (x : ℝ) : (w x - w m) * (x-m) = w x * (x-m) - w m * (x-m) := by ring
    simp_rw [ENNReal.toReal_ofReal (hwp _).le, smul_eq_mul, hpoint']
    rw [integral_sub ht (hbase.const_mul _), integral_const_mul, hzero, mul_zero, sub_zero]
  rw [← he, integral_sub hνI' (integrable_const _)] at hstrict
  simpa [m, sub_pos] using hstrict

/-- Exponential tilting of a real probability law at the given slope. -/
def IsScalarExponentialTilt (μ ν : Measure ℝ) (a : ℝ) : Prop :=
  ∃ b : ℝ, 0 < b ∧ ν = μ.withDensity (fun x => ENNReal.ofReal (b * Real.exp (a*x)))

theorem IsScalarExponentialTilt.refl (μ : Measure ℝ) : IsScalarExponentialTilt μ μ 0 := by
  use 1, zero_lt_one
  simp

theorem IsScalarExponentialTilt.symm {μ ν : Measure ℝ} {a : ℝ}
    (h : IsScalarExponentialTilt μ ν a) : IsScalarExponentialTilt ν μ (-a) := by
  obtain ⟨b,hb,hν⟩ := h
  let w (x : ℝ) := ENNReal.ofReal (b * Real.exp (a*x))
  let wInv (x : ℝ) := ENNReal.ofReal (b⁻¹ * Real.exp ((-a)*x))
  have hw : Measurable w := by unfold w; fun_prop
  have hwInv : Measurable wInv := by unfold wInv; fun_prop
  refine ⟨b⁻¹,inv_pos.mpr hb,?_⟩
  change μ = ν.withDensity wInv
  change ν = μ.withDensity w at hν
  rw [hν, ← withDensity_mul μ hw hwInv]
  have hp : w * wInv = (1 : ℝ → ℝ≥0∞) := by
    funext x
    unfold w wInv
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (mul_nonneg hb.le (Real.exp_pos _).le)]
    have he : (b * Real.exp (a*x)) * (b⁻¹ * Real.exp ((-a)*x)) = 1 := by
      calc
        _ = (b*b⁻¹) * (Real.exp (a*x)*Real.exp ((-a)*x)) := by ring
        _ = _ := by rw [mul_inv_cancel₀ hb.ne', ← Real.exp_add, show a*x + -a*x = 0 by ring]; simp
    simp only [he, ENNReal.ofReal_one, Pi.one_apply]
  rw [hp,withDensity_one]

theorem IsScalarExponentialTilt.trans {μ ν ρ : Measure ℝ} {a b : ℝ}
    (hν : IsScalarExponentialTilt μ ν a) (hρ : IsScalarExponentialTilt ν ρ b) :
    IsScalarExponentialTilt μ ρ (a+b) := by
  obtain ⟨c,hc,h₁⟩ := hν
  obtain ⟨k,hk,h₂⟩ := hρ
  let w (x : ℝ) := ENNReal.ofReal (c * Real.exp (a*x))
  let r (x : ℝ) := ENNReal.ofReal (k * Real.exp (b*x))
  have hw : Measurable w := by unfold w; fun_prop
  have hr : Measurable r := by unfold r; fun_prop
  change ν = μ.withDensity w at h₁
  change ρ = ν.withDensity r at h₂
  refine ⟨c*k,mul_pos hc hk,?_⟩
  rw [h₂,h₁, ← withDensity_mul μ hw hr]
  apply withDensity_congr_ae
  refine ae_of_all _ fun x => ?_
  unfold w r
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (mul_nonneg hc.le (Real.exp_pos _).le)]
  change _ = ENNReal.ofReal (c*k * Real.exp ((a+b)*x))
  rw [add_mul, Real.exp_add]
  congr 1
  ring

/-- One reference row suffices for a family given by almost-everywhere
pairwise likelihood ratios. The reverse ratios follow by positive
density inversion and the two null sets are handled by Fubini. -/
theorem exponential_tilt_family_reference
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (k : Ω → Measure ℝ) (g : Ω → ℝ) (hg : Function.Injective g)
    (lam : ℝ)
    (h : ∀ᵐ z : Ω × Ω ∂μ.prod μ, g z.1 < g z.2 →
      IsScalarExponentialTilt (k z.1) (k z.2) (2*lam*(g z.2-g z.1))) :
    ∃ y₀, ∀ᵐ y ∂μ, IsScalarExponentialTilt (k y₀) (k y) (2*lam*(g y-g y₀)) := by
  have hswap : Tendsto (Prod.swap : Ω × Ω → Ω × Ω) (ae (μ.prod μ)) (ae (μ.prod μ)) :=
    (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.tendsto_ae
  obtain ⟨y₀,h₀⟩ := (Measure.ae_ae_of_ae_prod (h.and (hswap.eventually h))).exists
  refine ⟨y₀,h₀.mono fun y hy => ?_⟩
  rcases lt_trichotomy (g y₀) (g y) with ht | he | ht
  · exact hy.1 ht
  · rw [hg he, sub_self, mul_zero]
    exact IsScalarExponentialTilt.refl _
  · have ht' := (hy.2 ht).symm
    change IsScalarExponentialTilt (k y₀) (k y) (-(2*lam*(g y₀-g y))) at ht'
    rwa [show -(2*lam*(g y₀-g y)) = 2*lam*(g y-g y₀) by ring] at ht'

end
end InfoTheory.PaperProofs.RdpFisherWassersteinLaw
