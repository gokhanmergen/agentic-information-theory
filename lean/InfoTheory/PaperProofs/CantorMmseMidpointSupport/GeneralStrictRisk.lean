import InfoTheory.PaperProofs.CantorMmseMidpointSupport.Faithfulness
import InfoTheory.PaperProofs.CantorMmseMidpointSupport.Rademacher
import InfoTheory.PaperProofs.CantorMmseMidpointSupport.SingleCrossing

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.CantorMmseMidpoint

noncomputable section

private theorem measurable_section {α : Type*} [MeasurableSpace α]
    {F : ℝ × α → ℝ≥0∞} (hf : Measurable F) (y : ℝ) :
    Measurable (fun p : α => F (y,p)) :=
  hf.comp (show Measurable (fun p : α => (y,p)) from
    measurable_const.prodMk measurable_id)

set_option maxHeartbeats 1600000 in
/-- A nonconstant input has positive Gaussian MMSE. A pair of independent
input draws supplies an estimator-independent positive integrated risk. -/
theorem mmse_pos_of_variance_pos (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hvar : 0 < Var[id; μ]) (γ : ℝ) : 0 < mmse μ γ := by
  let s := √γ
  let W (y x : ℝ) := ENNReal.ofReal (gaussianPDFReal (s*x) 1 y)
  let U (y x : ℝ) := min 1 (W y x)
  let P (y : ℝ) (p : ℝ × ℝ) := U y p.1 * U y p.2 * ENNReal.ofReal ((p.1-p.2)^2)
  let Q (y : ℝ) := ∫⁻ p, P y p ∂(μ.prod μ)
  have hW : Measurable (fun p : ℝ × ℝ => W p.1 p.2) := by
    unfold W gaussianPDFReal
    fun_prop
  have hU : Measurable (fun p : ℝ × ℝ => U p.1 p.2) := measurable_const.min hW
  have hP : Measurable (fun yp : ℝ × (ℝ × ℝ) => P yp.1 yp.2) := by
    unfold P
    exact ((hU.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
      (hU.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))).mul (by fun_prop)
  have hpos (y x : ℝ) : 0 < U y x :=
    lt_min (by norm_num) (ENNReal.ofReal_pos.mpr (gaussianPDFReal_pos _ _ _ one_ne_zero))
  have hnot : ¬ (∀ᵐ p ∂μ.prod μ, p.1 = p.2) := by
    intro h
    obtain ⟨x,hx⟩ := (Measure.ae_ae_of_ae_prod h).exists
    have hh : (id : ℝ → ℝ) =ᵐ[μ] (fun _ => x) := hx.mono fun _ hy => hy.symm
    rw [variance_congr hh, variance_eq_integral (by fun_prop)] at hvar
    simp at hvar
  have hq (y : ℝ) : 0 < Q y := by
    apply pos_iff_ne_zero.mpr
    intro h
    have hm := measurable_section hP y
    change Measurable (P y) at hm
    have he := (lintegral_eq_zero_iff (μ := μ.prod μ) (f := P y) hm).mp h
    apply hnot
    refine he.mono fun (p : ℝ × ℝ) hp => ?_
    change U y p.1 * U y p.2 * ENNReal.ofReal ((p.1-p.2)^2) = 0 at hp
    have hn₁ : U y p.1 ≠ 0 := (hpos y p.1).ne'
    have hn₂ : U y p.2 ≠ 0 := (hpos y p.2).ne'
    have hz := (mul_eq_zero.mp hp).resolve_left (mul_ne_zero hn₁ hn₂)
    have hsq : (p.1-p.2)^2 = 0 := le_antisymm
      (ENNReal.ofReal_eq_zero.mp hz) (sq_nonneg _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hmQ : Measurable Q := hP.lintegral_prod_right'
  have hlim : 0 < ∫⁻ y, Q y := by
    rw [lintegral_pos_iff_support hmQ]
    have hsupp : Function.support Q = univ := by ext y; simp [Function.support, (hq y).ne']
    simp [hsupp]
  have hc : 0 < (4 : ℝ≥0∞)⁻¹ * ∫⁻ y, Q y :=
    pos_iff_ne_zero.mpr (mul_ne_zero (by norm_num) hlim.ne')
  refine hc.trans_le (le_iInf fun g => le_iInf fun hg => ?_)
  let G (y x : ℝ) := W y x * ENNReal.ofReal ((x-g y)^2)
  have hE : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal ((p.2-g p.1)^2)) := by
    fun_prop
  have hG : Measurable (fun p : ℝ × ℝ => G p.1 p.2) := hW.mul hE
  have hrisk :
      (∫⁻ p : ℝ × ℝ, ENNReal.ofReal ((p.1-g (s*p.1+p.2))^2)
        ∂(μ.prod (gaussianReal 0 1))) = ∫⁻ y, ∫⁻ x, G y x ∂μ := by
    rw [lintegral_prod _ (by fun_prop : Measurable
      (fun p : ℝ × ℝ => ENNReal.ofReal ((p.1-g (s*p.1+p.2))^2))).aemeasurable]
    have hterm (x : ℝ) :
        (∫⁻ z, ENNReal.ofReal ((x-g (s*x+z))^2) ∂gaussianReal 0 1) = ∫⁻ y, G y x := by
      exact lintegral_gaussian_translate (G := fun y => ENNReal.ofReal ((x-g y)^2)) (by fun_prop) (s*x)
    simp_rw [hterm]
    exact (lintegral_lintegral_swap (hG.comp measurable_swap).aemeasurable)
  have hbound (y : ℝ) : Q y ≤ 4*∫⁻ x, G y x ∂μ := by
    let E (x : ℝ) := ENNReal.ofReal ((x-g y)^2)
    have hm := measurable_section hG y
    change Measurable (G y) at hm
    have hp (p : ℝ × ℝ) : P y p ≤ 2*G y p.1 + 2*G y p.2 := by
      have he : ENNReal.ofReal ((p.1-p.2)^2) ≤ 2*(E p.1+E p.2) := by
        rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ENNReal.ofReal_ofNat 2,
          ← ENNReal.ofReal_mul (by norm_num)]
        exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (p.1+p.2-2*g y)])
      have hU₁ : U y p.1 * U y p.2 ≤ W y p.1 := by
        exact (mul_le_mul' (min_le_right _ _) (min_le_left _ _)).trans_eq (mul_one _)
      have hU₂ : U y p.1 * U y p.2 ≤ W y p.2 := by
        exact (mul_le_mul' (min_le_left _ _) (min_le_right _ _)).trans_eq (one_mul _)
      calc
        _ ≤ (U y p.1 * U y p.2) * (2*(E p.1+E p.2)) := mul_le_mul' le_rfl he
        _ = 2*((U y p.1 * U y p.2)*E p.1) + 2*((U y p.1 * U y p.2)*E p.2) := by ring
        _ ≤ _ := by
          exact add_le_add (mul_le_mul' le_rfl (mul_le_mul' hU₁ le_rfl))
            (mul_le_mul' le_rfl (mul_le_mul' hU₂ le_rfl))
    calc
      _ ≤ ∫⁻ p : ℝ × ℝ, 2*G y p.1 + 2*G y p.2 ∂μ.prod μ := lintegral_mono hp
      _ = _ := by
        have hfst : (∫⁻ p : ℝ × ℝ, G y p.1 ∂μ.prod μ) = ∫⁻ x, G y x ∂μ :=
          (measurePreserving_fst (μ := μ) (ν := μ)).lintegral_comp hm
        have hsnd : (∫⁻ p : ℝ × ℝ, G y p.2 ∂μ.prod μ) = ∫⁻ x, G y x ∂μ :=
          (measurePreserving_snd (μ := μ) (ν := μ)).lintegral_comp hm
        have hm₁ : Measurable (fun p : ℝ × ℝ => G y p.1) := hm.comp measurable_fst
        have hm₂ : Measurable (fun p : ℝ × ℝ => G y p.2) := hm.comp measurable_snd
        rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ hm₁,
          lintegral_const_mul _ hm₂, hfst, hsnd]
        ring
  have hmG : Measurable (fun y => ∫⁻ x, G y x ∂μ) := hG.lintegral_prod_right'
  change (4 : ℝ≥0∞)⁻¹ * (∫⁻ y, Q y) ≤
    ∫⁻ p : ℝ × ℝ, ENNReal.ofReal ((p.1-g (s*p.1+p.2))^2) ∂(μ.prod (gaussianReal 0 1))
  rw [hrisk]
  calc
    _ ≤ (4:ℝ≥0∞)⁻¹ * ∫⁻ y, 4*∫⁻ x, G y x ∂μ := mul_le_mul' le_rfl (lintegral_mono hbound)
    _ = _ := by
      rw [lintegral_const_mul _ hmG, ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by simp),
        one_mul]


/-- A linear estimator gives a strictly subunit normalized risk whenever
the second moment is finite, including for an uncentered input. -/
theorem mmse_lt_inv_of_memLp (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : MemLp (id : ℝ → ℝ) 2 μ) {γ : ℝ} (hγ : 0 < γ) :
    mmse μ γ < ENNReal.ofReal γ⁻¹ := by
  let Z := gaussianReal 0 1
  let P := μ.prod Z
  let s := √γ
  let q := ∫ x, x^2 ∂μ
  let v := s*q/(1+γ*q)
  let u := 1-v*s
  have hq : 0 ≤ q := integral_nonneg fun _ => sq_nonneg _
  have hd : 0 < 1+γ*q := by positivity
  have hss : s^2 = γ := Real.sq_sqrt hγ.le
  have hnum : u^2*q+v^2 = q/(1+γ*q) := by
    dsimp only [u,v]
    field_simp [hd.ne']
    rw [hss]
    ring
  have hZ : MemLp (id : ℝ → ℝ) 2 Z := memLp_id_gaussianReal 2
  have h1 : MemLp (fun p : ℝ × ℝ => p.1) 2 P :=
    hμ.comp_measurePreserving measurePreserving_fst
  have h2 : MemLp (fun p : ℝ × ℝ => p.2) 2 P :=
    hZ.comp_measurePreserving measurePreserving_snd
  have hA : Integrable (fun p : ℝ × ℝ => u^2*p.1^2) P := h1.integrable_sq.const_mul _
  have hB : Integrable (fun p : ℝ × ℝ => (-2*u*v)*(p.1*p.2)) P :=
    (h1.integrable_mul h2).const_mul _
  have hC : Integrable (fun p : ℝ × ℝ => v^2*p.2^2) P := h2.integrable_sq.const_mul _
  have hz₂ : (∫ z, z^2 ∂Z) = 1 := by
    have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral (by fun_prop : AEMeasurable (fun z : ℝ => z) Z)] at h
    simpa only [Z, integral_id_gaussianReal, sub_zero, NNReal.coe_one] using h
  have hprod₁ : (∫ p : ℝ × ℝ, p.1^2 ∂P) = q := by
    simpa [q] using (integral_prod_mul (μ := μ) (ν := Z) (fun x : ℝ => x^2) (fun _ : ℝ => (1:ℝ)))
  have hprod₂ : (∫ p : ℝ × ℝ, p.2^2 ∂P) = 1 := by
    have hh := integral_prod_mul (μ := μ) (ν := Z) (fun _ : ℝ => (1:ℝ)) (fun z : ℝ => z^2)
    rw [hz₂] at hh
    simpa using hh
  have hprod₀ : (∫ p : ℝ × ℝ, p.1*p.2 ∂P) = 0 := by
    calc
      _ = (∫ x : ℝ, x ∂μ)*(∫ z : ℝ, z ∂Z) :=
        integral_prod_mul (μ := μ) (ν := Z) id id
      _ = _ := by rw [show Z = gaussianReal 0 1 from rfl, integral_id_gaussianReal, mul_zero]
  have hr (p : ℝ × ℝ) :
      (p.1-v*(s*p.1+p.2))^2 = u^2*p.1^2 + (-2*u*v)*(p.1*p.2)+v^2*p.2^2 := by
    dsimp only [u]
    ring
  let f : ℝ × ℝ → ℝ := fun p => (p.1-v*(s*p.1+p.2))^2
  have he : f = (fun p : ℝ × ℝ => u^2*p.1^2) +
      (fun p : ℝ × ℝ => (-2*u*v)*(p.1*p.2)) + (fun p : ℝ × ℝ => v^2*p.2^2) := funext hr
  have hf : Integrable f P := he ▸ (hA.add hB).add hC
  refine (mmse_le_lintegral μ γ (f := fun y => v*y) (by fun_prop)).trans_lt ?_
  change (∫⁻ p, ENNReal.ofReal (f p) ∂P) < _
  have hsum := integral_add (hA.add hB) hC
  have hsum' := integral_add hA hB
  simp only [Pi.add_apply] at hsum
  rw [← ofReal_integral_eq_lintegral_ofReal hf (Eventually.of_forall fun _ => sq_nonneg _),
    he]
  simp only [Pi.add_apply]
  rw [hsum, hsum', integral_const_mul, integral_const_mul, integral_const_mul,
    hprod₁, hprod₀, hprod₂, mul_zero, add_zero, mul_one, hnum]
  apply (ENNReal.ofReal_lt_ofReal_iff (inv_pos.mpr hγ)).mpr
  apply (div_lt_iff₀ hd).mpr
  rw [mul_add, mul_one, ← mul_assoc, inv_mul_cancel₀ hγ.ne', one_mul]
  linarith [inv_pos.mpr hγ]

/-- The manuscript's scalar single-crossing interval lemma for every
nonconstant square-integrable input. The comparison premise is Guo, Wu,
Shamai and Verdú, IEEE Trans. Inf. Theory 57(4), 2011, Proposition 16(2),
Equation (82) and the following extension to arbitrary positive comparator
variance, p. 2378. -/
theorem single_crossing_interval_of_variance_pos (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h₂ : MemLp (id : ℝ → ℝ) 2 μ) (hvar : 0 < Var[id; μ])
    (hcross : GaussianSingleCrossing (fun γ => (mmse μ γ).toReal))
    {a b γ v : ℝ} (ha : 0 < a) (hγa : a ≤ γ) (hγb : γ ≤ b)
    (hv : 0 < v) (hvvb : v ≤ b*(mmse μ b).toReal) :
    let vb := b*(mmse μ b).toReal
    vb ∈ Ioo (0 : ℝ) 1 ∧ vb/(vb+(b/a)*(1-vb)) ≤ γ*(mmse μ γ).toReal ∧
      v/(v+(b/a)*(1-v)) ≤ vb/(vb+(b/a)*(1-vb)) := by
  apply single_crossing_interval_bound hcross (fun x hx => ?_) ha hγa hγb hv hvvb
  have hb := mmse_lt_inv_of_memLp μ h₂ hx
  have hf := ne_top_of_lt hb
  have hp : 0 < (mmse μ x).toReal :=
    ENNReal.toReal_pos (mmse_pos_of_variance_pos μ hvar x).ne' hf
  have hi := (ENNReal.toReal_lt_toReal hf ENNReal.ofReal_ne_top).mpr hb
  rw [ENNReal.toReal_ofReal (inv_nonneg.mpr hx.le)] at hi
  refine ⟨mul_pos hx hp,?_⟩
  simpa only [mul_inv_cancel₀ hx.ne'] using mul_lt_mul_of_pos_left hi hx

end
end InfoTheory.PaperProofs.CantorMmseMidpoint
