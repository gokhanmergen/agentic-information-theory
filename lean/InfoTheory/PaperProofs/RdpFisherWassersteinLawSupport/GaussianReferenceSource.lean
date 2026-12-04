import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.ForwardGaussianPointwiseRate
import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.GaussianScoreEquality
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Pi

/-!
# The Gaussian reference in the fixed-covariance comparison

For a positive definite precision, the normalized quadratic density has
the actual covariance inverse, finite entropy and a Sobolev square root.
-/

open MeasureTheory Matrix Filter
open scoped ENNReal ContDiff Topology

namespace InfoTheory.PaperProofs.RdpFisherWassersteinLaw

noncomputable section

variable {d : ℕ}

private abbrev Coordinates (d : ℕ) := Fin d → ℝ

private theorem quadratic_center (A : Matrix (Fin d) (Fin d) ℝ) (m x : Coordinates d) :
    gaussianScorePotential A m x = gaussianScorePotential A 0 (x - m) := by
  simp only [gaussianScorePotential, Pi.sub_apply, Pi.zero_apply, sub_zero]

private theorem quadratic_smul (A : Matrix (Fin d) (Fin d) ℝ) (a : ℝ) (x : Coordinates d) :
    gaussianScorePotential A 0 (a • x) = a ^ 2 * gaussianScorePotential A 0 x := by
  simp only [gaussianScorePotential, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, sub_zero]
  rw [mul_left_comm (a^2) (1/2)]
  apply congrArg ((1/2 : ℝ) * ·)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

private theorem quadratic_pos
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) {x : Coordinates d} (hx : x ≠ 0) :
    0 < gaussianScorePotential A 0 x := by
  have h := hA.dotProduct_mulVec_pos hx
  apply mul_pos (by norm_num : (0 : ℝ) < 1 / 2)
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum] at h
  simp only [Pi.zero_apply, sub_zero]
  convert h using 1
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  simp only [Pi.star_apply, star_trivial]
  ring

private theorem quadratic_coercive [Nonempty (Fin d)]
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, c * (∑ i, x i ^ 2) ≤ gaussianScorePotential A 0 x := by
  have hnonempty : (Metric.sphere (0 : Coordinates d) 1).Nonempty := by
    refine ⟨fun _ => 1, ?_⟩
    simp [Metric.mem_sphere, dist_zero_right]
  have hc : Continuous (gaussianScorePotential A 0) := by
    unfold gaussianScorePotential
    fun_prop
  obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : Coordinates d) 1).exists_isMinOn
    hnonempty hc.continuousOn
  have hu' : ‖u‖ = 1 := by simpa [Metric.mem_sphere,dist_zero_right] using hu
  have hu0 : u ≠ 0 := by intro h; rw [h, norm_zero] at hu'; norm_num at hu'
  have hpos := quadratic_pos hA hu0
  have hd : 0 < (d : ℝ) := by
    obtain ⟨i⟩ := ‹Nonempty (Fin d)›
    exact_mod_cast Nat.zero_lt_of_lt i.isLt
  refine ⟨gaussianScorePotential A 0 u / (d : ℝ), div_pos hpos hd, ?_⟩
  intro x
  by_cases hx : x = 0
  · simp [hx, gaussianScorePotential]
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hnorm : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']
  have hmin' := hmin (show ‖x‖⁻¹ • x ∈ Metric.sphere (0 : Coordinates d) 1 by
    simpa only [Metric.mem_sphere, dist_zero_right] using hnorm)
  change gaussianScorePotential A 0 u ≤ gaussianScorePotential A 0 (‖x‖⁻¹ • x) at hmin'
  rw [quadratic_smul, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (sq_pos_of_pos hn)] at hmin'
  have hsum : (∑ i, x i ^ 2) ≤ (d : ℝ) * ‖x‖ ^ 2 := by
    calc
      _ ≤ ∑ _i : Fin d, ‖x‖ ^ 2 := Finset.sum_le_sum fun i _ => by
        rw [← sq_abs (x i)]
        exact (sq_le_sq₀ (abs_nonneg _) hn.le).mpr (by
          simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i)
      _ = _ := by simp
  calc
    _ ≤ (gaussianScorePotential A 0 u / (d : ℝ)) * ((d : ℝ) * ‖x‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hsum (div_nonneg hpos.le hd.le)
    _ = gaussianScorePotential A 0 u * ‖x‖ ^ 2 := by field_simp
    _ ≤ _ := hmin'

/-- The weighted envelope includes the first and second moments and is
integrable for every positive definite precision. -/
private theorem quadratic_moment_envelope [Nonempty (Fin d)]
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) (m : Coordinates d) :
    Integrable (fun x => (1 + ∑ i, (x i - m i) ^ 2) *
      Real.exp (- gaussianScorePotential A m x)) := by
  obtain ⟨c,hc,hbound⟩ := quadratic_coercive hA
  have hc2 : 0 < c / 2 := by positivity
  have hg : Integrable (fun x : Coordinates d => Real.exp (-(c/2) * ∑ i, (x i - m i)^2)) := by
    have hp : ∀ i : Fin d, Integrable (fun y : ℝ => Real.exp (-(c/2) * (y - m i)^2)) := by
      intro i
      have h := (measurePreserving_add_right (volume : Measure ℝ) (- m i)).integrable_comp_of_integrable
        (integrable_exp_neg_mul_sq hc2)
      convert h using 1
      ext y
      simp only [Function.comp_apply, sub_eq_add_neg]
    have h := Integrable.fintype_prod hp
    change Integrable (fun x : Coordinates d => ∏ i, Real.exp (-(c/2) * (x i - m i)^2)) at h
    simpa only [← Real.exp_sum, ← Finset.mul_sum] using h
  have hcont : Continuous (fun x : Coordinates d => (1 + ∑ i, (x i - m i) ^ 2) *
      Real.exp (- gaussianScorePotential A m x)) := by unfold gaussianScorePotential; fun_prop
  refine (hg.const_mul (1 + (2/c))).mono' hcont.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  let r := ∑ i, (x i - m i)^2
  have hr : 0 ≤ r := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hq : c*r ≤ gaussianScorePotential A m x := by
    rw [quadratic_center]
    exact hbound (x - m)
  have hcap : 1 + r ≤ (1 + 2/c) * Real.exp ((c/2)*r) := by
    have ha := Real.add_one_le_exp ((c/2)*r)
    have hb : 1 ≤ Real.exp ((c/2)*r) := by linarith [mul_nonneg hc2.le hr]
    have hrc : r ≤ (2/c) * Real.exp ((c/2)*r) := by
      calc
        r = (2/c)*((c/2)*r) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [ha]) (by positivity)
    linarith only [hb, hrc, add_mul (1:ℝ) (2/c) (Real.exp ((c/2)*r))]
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith only [hr]) (Real.exp_pos _).le)]
  change (1+r)*Real.exp (- gaussianScorePotential A m x) ≤ (1+2/c)*Real.exp (-(c/2)*r)
  calc
    _ ≤ (1+r)*Real.exp (-(c*r)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hq)) (by linarith only [hr])
    _ ≤ ((1+2/c)*Real.exp ((c/2)*r))*Real.exp (-(c*r)) :=
      mul_le_mul_of_nonneg_right hcap (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2 <;> ring

/-- The normalized quadratic density with covariance matrix `C`,
written using its inverse as the precision. -/
def gaussianReferenceDensity (C : Matrix (Fin d) (Fin d) ℝ) (m : Coordinates d)
    (x : Coordinates d) : ℝ :=
  (∫ y, Real.exp (-gaussianScorePotential C⁻¹ m y))⁻¹ *
    Real.exp (-gaussianScorePotential C⁻¹ m x)

/-- The actual normalized Gaussian measure used in Corollary 1. -/
def gaussianReferenceLaw (C : Matrix (Fin d) (Fin d) ℝ) (m : Coordinates d) :
    Measure (Coordinates d) :=
  volume.withDensity (fun x => ENNReal.ofReal (gaussianReferenceDensity C m x))

private theorem weak_gradient_of_smooth (u : Coordinates d → ℝ) (hu : ContDiff ℝ ∞ u) :
    HasWeakGradient u (fun x i => fderiv ℝ u x (Pi.single i 1)) := by
  intro i φ hφ hc
  let e : Coordinates d := Pi.single i 1
  have hderu : Continuous (fun x => fderiv ℝ u x e) :=
    (hu.continuous_fderiv (by simp)).clm_apply continuous_const
  have hderφ : Continuous (fun x => fderiv ℝ φ x e) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (v := e)
    ((hderu.mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left)
    ((hu.continuous.mul hderφ).integrable_of_hasCompactSupport (hc.fderiv_apply ℝ e).mul_left)
    ((hu.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left)
    (fun x _ => hu.differentiable (by simp) x)
    (fun x _ => hφ.differentiable (by simp) x)
  rw [h, neg_neg]

theorem quadratic_isSymm {C : Matrix (Fin d) (Fin d) ℝ} (hC : C.PosDef) (i j : Fin d) :
    C⁻¹ i j = C⁻¹ j i := by
  have hs := (Matrix.posDef_inv_iff.mpr hC).1
  have hh := congrFun (congrFun hs.eq j) i
  simpa only [Matrix.conjTranspose_apply, star_trivial] using hh

/-- Construction of the exact Gaussian reference with (A1)–(A3),
including the centered second moments defining its covariance. -/
theorem gaussianReference_regular [Nonempty (Fin d)]
    (hF : FriedrichsApproximationL2 (Fin d))
    (C : Matrix (Fin d) (Fin d) ℝ) (hC : C.PosDef) (m : Coordinates d) :
    let ξ := gaussianReferenceLaw C m
    IsProbabilityMeasure ξ ∧
    ∃ S : ForwardSobolevSource ξ,
      (∀ x, S.u x ^ 2 = gaussianReferenceDensity C m x) ∧
      (∀ i, (∫ x, x i ∂ξ) = m i) ∧
      (∀ i j, (∫ x, (x i-m i)*(x j-m j) ∂ξ) = C i j) ∧
      posteriorFisherEnergy ξ S.score = C⁻¹.trace := by
  let A := C⁻¹
  let q := gaussianScorePotential A m
  let e (x : Coordinates d) := Real.exp (-q x)
  let Z := ∫ x, e x
  let p := gaussianReferenceDensity C m
  let ξ := gaussianReferenceLaw C m
  have hA : A.PosDef := Matrix.posDef_inv_iff.mpr hC
  have hec : Continuous e := Real.continuous_exp.comp (gaussianScorePotential_contDiff A m).continuous.neg
  have hepos (x : Coordinates d) : 0 < e x := Real.exp_pos _
  have henv := quadratic_moment_envelope hA m
  have hep : Integrable e := by
    refine henv.mono' hec.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (hepos x)]
    exact le_mul_of_one_le_left (hepos x).le (by
      linarith only [show 0 ≤ ∑ i, (x i-m i)^2 from Finset.sum_nonneg fun _ _ => sq_nonneg _])
  have hZ : 0 < Z := by
    refine lt_of_le_of_ne (integral_nonneg fun x => (hepos x).le) fun hz => ?_
    have hh := (integral_eq_zero_iff_of_nonneg (show 0 ≤ e from fun x => (hepos x).le) hep).mp hz.symm
    exact (Eventually.exists hh).elim fun x hx => (hepos x).ne' hx
  have hpe (x : Coordinates d) : p x = Z⁻¹ * e x := rfl
  have hp0 (x : Coordinates d) : 0 < p x := mul_pos (inv_pos.mpr hZ) (hepos x)
  have hpc : Continuous p := hec.const_mul _
  have hpI : Integrable p := hep.const_mul _
  have hpd : Measurable (fun x => ENNReal.ofReal (p x)) :=
    ENNReal.measurable_ofReal.comp hpc.measurable
  have hξ : ξ = volume.withDensity (fun x => ENNReal.ofReal (p x)) := rfl
  have hpn : (∫ x, p x) = 1 := by
    simp_rw [hpe]
    rw [integral_const_mul, inv_mul_cancel₀ hZ.ne']
  haveI hprob : IsProbabilityMeasure ξ := by
    constructor
    rw [hξ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hpI (ae_of_all _ fun x => (hp0 x).le), hpn]
    simp
  have hcentred (i : Fin d) : MemLp (fun x : Coordinates d => x i - m i) 2 ξ := by
    have hm : Continuous (fun x : Coordinates d => x i - m i) := (continuous_apply i).sub continuous_const
    apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
    rw [hξ]
    apply (integrable_withDensity_iff_integrable_smul₀' hpd.aemeasurable
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mpr
    have hi : Integrable (fun x : Coordinates d => p x * (x i-m i)^2) := by
      refine (henv.const_mul Z⁻¹).mono' (hpc.mul (hm.pow 2)).aestronglyMeasurable
        (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hp0 x).le (sq_nonneg _)), hpe, mul_assoc,
        mul_comm (e x), ← mul_assoc]
      have h := Finset.single_le_sum (fun j _ => sq_nonneg (x j-m j))
        (Finset.mem_univ i)
      nlinarith only [mul_le_mul_of_nonneg_right h (mul_nonneg (inv_pos.mpr hZ).le (hepos x).le),
        (mul_nonneg (inv_pos.mpr hZ).le (hepos x).le)]
    simpa only [ENNReal.toReal_ofReal (hp0 _).le, smul_eq_mul] using hi
  have hx (i : Fin d) : MemLp (fun x : Coordinates d => x i) 2 ξ := by
    convert (hcentred i).add (memLp_const (m i)) using 1
    funext x
    exact (sub_add_cancel (x i) (m i)).symm
  let u (x : Coordinates d) := Real.sqrt Z⁻¹ * Real.exp (-q x / 2)
  have hu0 (x : Coordinates d) : 0 < u x :=
    mul_pos (Real.sqrt_pos.2 (inv_pos.mpr hZ)) (Real.exp_pos _)
  have hu2 (x : Coordinates d) : u x ^ 2 = p x := by
    change (Real.sqrt Z⁻¹ * Real.exp (-q x / 2)) ^ 2 = Z⁻¹ * Real.exp (-q x)
    rw [mul_pow, Real.sq_sqrt (inv_pos.mpr hZ).le, ← Real.exp_nat_mul]
    congr 2
    ring
  have hq : ContDiff ℝ ∞ q := gaussianScorePotential_contDiff A m
  have harg : ContDiff ℝ ∞ (fun x => -q x / 2) := hq.neg.div_const 2
  have huc : ContDiff ℝ ∞ u := contDiff_const.mul harg.exp
  have hu : MemLp u 2 volume := by
    apply (memLp_two_iff_integrable_sq huc.continuous.aestronglyMeasurable).mpr
    simpa only [hu2] using hpI
  let g (x : Coordinates d) (i : Fin d) := fderiv ℝ u x (Pi.single i 1)
  let l (x : Coordinates d) (i : Fin d) := precisionApply A (fun y j => y j - m j) i x
  have hgval (x : Coordinates d) (i : Fin d) : g x i = -(u x * l x i / 2) := by
    have hq' := (hq.differentiable (by simp) x).hasFDerivAt
    have ha : HasFDerivAt (fun x => -q x / 2) ((-1/2 : ℝ) • fderiv ℝ q x) x := by
      convert hq'.const_mul (-1/2 : ℝ) using 1
      funext y
      ring
    have he := ha.exp.const_mul (Real.sqrt Z⁻¹)
    change fderiv ℝ u x _ = _
    rw [show fderiv ℝ u x = _ from he.fderiv]
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
    have hpartial : fderiv ℝ q x (Pi.single i 1) = l x i :=
      gaussianScorePotential_partial A (quadratic_isSymm hC) m x i
    rw [hpartial]
    dsimp only [l,u]
    ring
  have hlin (i : Fin d) : MemLp (fun x => l x i) 2 ξ := by
    unfold l precisionApply
    exact memLp_finsetSum _ fun j _ => (hcentred j).const_mul (A i j)
  have hg (i : Fin d) : MemLp (fun x => g x i) 2 volume := by
    have hgm : Continuous (fun x => g x i) :=
      (huc.continuous_fderiv (by simp)).clm_apply continuous_const
    apply (memLp_two_iff_integrable_sq hgm.aestronglyMeasurable).mpr
    have h := (hlin i).integrable_sq
    rw [hξ] at h
    have hh := (integrable_withDensity_iff_integrable_smul₀' hpd.aemeasurable
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mp h
    refine (hh.const_mul (1/4)).congr (ae_of_all _ fun x => ?_)
    simp only [ENNReal.toReal_ofReal (hp0 _).le, smul_eq_mul, hgval, neg_sq, div_pow, mul_pow, hu2]
    ring
  have hlog : llr ξ volume =ᵐ[ξ] (fun x => Real.log (Z⁻¹) - q x) := by
    have ha : ξ ≪ volume := hξ ▸ withDensity_absolutelyContinuous volume _
    have hh := ha (llr_withDensity volume hpd)
    rw [← hξ] at hh
    filter_upwards [hh] with x hx
    rw [hx, ENNReal.toReal_ofReal (hp0 x).le, hpe]
    rw [Real.log_mul (inv_pos.mpr hZ).ne' (hepos x).ne', show Real.log (e x) = -q x from Real.log_exp _]
    ring
  have hqI : Integrable q ξ := by
    unfold q gaussianScorePotential
    exact (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      ((hcentred i).integrable_mul (hcentred j)).const_mul (A i j)).const_mul _
  let S : ForwardSobolevSource ξ := ⟨u, g, by simpa only [hu2] using hξ,
    ae_of_all _ fun x => (hu0 x).le, hu, hg, weak_gradient_of_smooth u huc, hx,
    ((integrable_const (Real.log (Z⁻¹))).sub hqI).congr hlog.symm⟩
  have hscore (x : Coordinates d) (i : Fin d) : S.score x i = -l x i := by
    change 2 * g x i / u x = _
    rw [hgval]
    field_simp [(hu0 x).ne']
  have hw := S.hasWeakScore hF
  let C' : Matrix (Fin d) (Fin d) ℝ := fun i j => ∫ x, (x i-m i)*(x j-m j) ∂ξ
  have hAC : A * C' = 1 := by
    ext i j
    have hm := weak_score_mixed_moment ξ S.score hw m hcentred S.score_memLp i j
    simp_rw [hscore] at hm
    change (∫ x, -l x i * (x j - m j) ∂ξ) = _ at hm
    simp only [neg_mul, integral_neg] at hm
    rw [Matrix.mul_apply]
    unfold l precisionApply at hm
    simp_rw [Finset.sum_mul, mul_assoc] at hm
    have hIk (k : Fin d) : Integrable (fun x : Coordinates d =>
        A i k * ((x k-m k)*(x j-m j))) ξ :=
      ((hcentred k).integrable_mul (hcentred j)).const_mul (A i k)
    rw [integral_finsetSum _ fun k _ => hIk k] at hm
    simp_rw [integral_const_mul] at hm
    simpa [C', Matrix.one_apply, neg_inj] using hm
  have hrev : C * A = 1 := Matrix.mul_nonsing_inv C ((Matrix.isUnit_iff_isUnit_det C).mp hC.isUnit)
  have hCeq : C' = C := by
    calc
      C' = (C * A) * C' := by rw [hrev, one_mul]
      _ = C := by rw [Matrix.mul_assoc, hAC, mul_one]
  refine ⟨hprob, S, hu2, ?_, (fun i j => congrFun (congrFun hCeq i) j), ?_⟩
  · intro i
    let R (x : Coordinates d) := m + -(x + -m)
    have hneg : MeasurePreserving R volume volume :=
      (measurePreserving_add_left volume m).comp ((Measure.measurePreserving_neg volume).comp
        (measurePreserving_add_right volume (-m)))
    let f (x : Coordinates d) := p x * (x i - m i)
    have hf : Continuous f := hpc.mul ((continuous_apply i).sub continuous_const)
    have hpoint (x : Coordinates d) : f (R x) = -f x := by
      have hr : R x - m = (-1 : ℝ) • (x - m) := by
        ext j
        simp only [R, Pi.add_apply, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      have hp : p (R x) = p x := by
        simp only [hpe,e,q,quadratic_center A m]
        rw [hr, quadratic_smul]
        simp
      have hcoord : R x i - m i = -(x i-m i) := by
        have hh := congrFun hr i
        simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, neg_one_mul] using hh
      simp only [f, hp, hcoord, mul_neg]
    have he := integral_map (μ := (volume : Measure (Coordinates d)))
      hneg.measurable.aemeasurable hf.aestronglyMeasurable
    rw [hneg.map_eq] at he
    simp_rw [hpoint, integral_neg] at he
    have hmean : (∫ x : Coordinates d, (x i - m i) ∂ξ) = 0 := by
      rw [hξ, integral_withDensity_eq_integral_toReal_smul₀ hpd.aemeasurable
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      simp only [ENNReal.toReal_ofReal (hp0 _).le, smul_eq_mul]
      change (∫ x, f x) = 0
      linarith only [he]
    rw [integral_sub ((hx i).integrable (by norm_num)) (integrable_const _)] at hmean
    simpa only [integral_const, probReal_univ, one_smul, sub_eq_zero] using hmean
  · have heq := (fisher_trace_square_of_weak_score ξ A C' S.score hw m hcentred
      S.score_memLp (fun _ _ => rfl) hAC).2.2.mpr (ae_of_all _ hscore)
    unfold posteriorFisherEnergy squaredError
    rw [integral_finsetSum _ fun i _ => by simpa only [Pi.zero_apply, sub_zero] using
      (S.score_memLp i).integrable_sq]
    simpa only [Pi.zero_apply, sub_zero] using heq.symm

end
end InfoTheory.PaperProofs.RdpFisherWassersteinLaw
