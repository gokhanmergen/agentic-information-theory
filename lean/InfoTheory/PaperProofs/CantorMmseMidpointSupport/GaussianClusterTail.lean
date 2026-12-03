import InfoTheory.PaperProofs.CantorMmseMidpointSupport.ClusterProfile
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Topology

namespace InfoTheory.PaperProofs.CantorMmseMidpoint

noncomputable section

private def phi (x : ℝ) := gaussianPDFReal 0 1 x

private theorem phi_eq (x : ℝ) :
    phi x = (√(2*Real.pi))⁻¹ * Real.exp (-(1/2)*x^2) := by
  simp only [phi, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  congr 1
  ring

private theorem phi_nonneg (x : ℝ) : 0 ≤ phi x := gaussianPDFReal_nonneg _ _ _

private theorem phi_deriv (x : ℝ) : HasDerivAt phi (-x*phi x) x := by
  have hd := (((hasDerivAt_id x).pow 2).const_mul (-(1/2) : ℝ)).exp.const_mul
    ((√(2*Real.pi))⁻¹)
  convert hd using 1
  · funext y
    exact phi_eq y
  · rw [phi_eq]
    simp only [id_eq, Pi.pow_apply]
    ring

private theorem phi_tendsto : Tendsto phi atTop (𝓝 0) := by
  have hh := (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg
    (b := (1/2 : ℝ)) (by norm_num) 0).tendsto_zero_of_tendsto
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
        (show -(1/2 : ℝ) < 0 by norm_num)))
  convert hh.const_mul ((√(2*Real.pi))⁻¹) using 1
  · funext x
    rw [phi_eq, Real.rpow_zero, one_mul]
  · simp

private theorem mul_phi_tendsto : Tendsto (fun x => x*phi x) atTop (𝓝 0) := by
  have hh := (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg
    (b := (1/2 : ℝ)) (by norm_num) 1).tendsto_zero_of_tendsto
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
        (show -(1/2 : ℝ) < 0 by norm_num)))
  convert hh.const_mul ((√(2*Real.pi))⁻¹) using 1
  · funext x
    rw [phi_eq, Real.rpow_one]
    ring
  · simp

private theorem phi_integrable : Integrable phi := integrable_gaussianPDFReal _ _

private theorem mul_phi_integrable : Integrable (fun x => x*phi x) := by
  convert (integrable_mul_exp_neg_mul_sq (b := (1/2 : ℝ)) (by norm_num)).const_mul
    ((√(2*Real.pi))⁻¹) using 1
  funext x
  rw [phi_eq]
  ring

private theorem sq_phi_integrable : Integrable (fun x => x^2*phi x) := by
  have hh := (integrable_rpow_mul_exp_neg_mul_sq (b := (1/2 : ℝ)) (s := 2)
    (by norm_num) (by norm_num)).const_mul ((√(2*Real.pi))⁻¹)
  convert hh using 1
  funext x
  rw [phi_eq, Real.rpow_two]
  ring

private theorem gaussian_tail_first (a : ℝ) :
    (∫ x in Ioi a, x*phi x) = phi a := by
  have hh := integral_Ioi_of_hasDerivAt_of_tendsto'
    (a := a) (f := fun x => -phi x) (f' := fun x => x*phi x) (m := 0)
    (fun x _ => by convert (phi_deriv x).neg using 1; ring)
    mul_phi_integrable.integrableOn (by convert phi_tendsto.neg using 1; simp)
  simpa using hh

private theorem gaussian_tail_second (a : ℝ) :
    (∫ x in Ioi a, x^2*phi x) = (∫ x in Ioi a, phi x) + a*phi a := by
  have hh := integral_Ioi_of_hasDerivAt_of_tendsto'
    (a := a) (f := fun x => -(x*phi x)) (f' := fun x => x^2*phi x-phi x) (m := 0)
    (fun x _ => by
      have hd := ((hasDerivAt_id x).mul (phi_deriv x)).neg
      change HasDerivAt (fun y => -(y*phi y)) _ x at hd
      convert hd using 1
      simp only [id_eq]
      ring)
    (sq_phi_integrable.sub phi_integrable).integrableOn
    (by convert mul_phi_tendsto.neg using 1; simp)
  rw [integral_sub sq_phi_integrable.integrableOn phi_integrable.integrableOn] at hh
  linarith

private theorem phi_tail_upper (a : ℝ) (ha : 0 ≤ a) :
    2*(∫ x in Ioi a, phi x) ≤ Real.exp (-a^2/2) := by
  have hs := integral_comp_neg_Ioi (f := phi) a
  have he (x : ℝ) : phi (-x) = phi x := by simp [phi_eq]
  simp_rw [he] at hs
  rw [hs]
  have hh := standard_gaussian_pdf_Iic_le a ha
  change (∫ x in Iic (-a), phi x) ≤ _ at hh
  linarith only [hh]

/-- The Gaussian tail bound for the scaled cluster estimator. The three
terms are the zeroth, first, and second absolute tail moments with the
zeroth moment bounded by exp(-a²/2). -/
theorem scaled_clusterRiskTail_le (γ W gap : ℝ) (hγ : 0 < γ) (hW : 0 ≤ W)
    (hgap : 0 < gap) :
    let a := √γ*gap/2
    let c := √γ*W
    let p := Real.exp (-a^2/2)
    let m₁ := √(2/Real.pi)*p
    ENNReal.ofReal γ * clusterRiskTail W gap (√γ) ≤
      ENNReal.ofReal (4*(p+a*m₁)+4*c*m₁+c^2*p) := by
  dsimp only
  let s := √γ
  let a := s*gap/2
  let c := s*W
  let P : Set ℝ := {z | a ≤ |z|}
  let f : ℝ → ℝ := fun z => (2*|z|+c)^2*phi z
  have hs : 0 < s := Real.sqrt_pos.mpr hγ
  have ha : 0 < a := by positivity
  have hc : 0 ≤ c := by positivity
  have hP : MeasurableSet P := isClosed_le continuous_const continuous_abs |>.measurableSet
  have hcond (z : ℝ) : gap ≤ 2*|z|/s ↔ z ∈ P := by
    change gap ≤ 2*|z|/s ↔ s*gap/2 ≤ |z|
    rw [le_div_iff₀ hs, div_le_iff₀ two_pos]
    rw [mul_comm gap, mul_comm |z|]
  have hscale (z : ℝ) : γ*(W+2*|z|/s)^2 = (2*|z|+c)^2 := by
    rw [← Real.sq_sqrt hγ.le]
    change s^2*(W+2*|z|/s)^2 = _
    dsimp only [c]
    field_simp
    ring
  have hrisk : ENNReal.ofReal γ * clusterRiskTail W gap s =
      ∫⁻ z in P, ENNReal.ofReal ((2*|z|+c)^2) ∂gaussianReal 0 1 := by
    unfold clusterRiskTail
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_indicator hP]
    congr 1
    funext z
    by_cases hz : z ∈ P
    · rw [ite_eq_left ((hcond z).mpr hz), Set.indicator_of_mem hz,
        ← ENNReal.ofReal_mul hγ.le, hscale]
    · rw [ite_eq_right (fun h => hz ((hcond z).mp h)), mul_zero, Set.indicator_of_notMem hz]
  have hi : Integrable f := by
    refine ((sq_phi_integrable.const_mul 8).add
      (phi_integrable.const_mul (2*c^2))).mono'
      (by unfold f phi; fun_prop) (Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (phi_nonneg z))]
    have h1 : (2*|z|+c)^2 ≤ 8*z^2 + 2*c^2 := by
      nlinarith [sq_nonneg (2*|z|-c), sq_abs z]
    convert mul_le_mul_of_nonneg_right h1 (phi_nonneg z) using 1
    change 8*(z^2*phi z)+(2*c^2)*phi z = _
    ring
  have hconv : (∫⁻ z in P, ENNReal.ofReal ((2*|z|+c)^2) ∂gaussianReal 0 1) =
      ENNReal.ofReal (∫ z in P, f z) := by
    rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
      setLIntegral_withDensity_eq_setLIntegral_mul _ (measurable_gaussianPDF _ _) (by fun_prop)
        hP, ofReal_integral_eq_lintegral_ofReal hi.integrableOn
        (Eventually.of_forall fun z => mul_nonneg (sq_nonneg _) (phi_nonneg z))]
    congr 1
    funext z
    simp only [Pi.mul_apply, gaussianPDF_def, f, phi]
    rw [mul_comm, ← ENNReal.ofReal_mul (sq_nonneg _)]
  have hset : P = Iic (-a) ∪ Ici a := by
    ext z
    simp only [P, Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iic, Set.mem_Ici, le_abs]
    constructor <;> rintro (h | h)
    · exact Or.inr h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
    · exact Or.inl h
  have hdis : Disjoint (Iic (-a)) (Ici a) := by
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    exact (not_le_of_gt (show -a < a by linarith)) (hy.trans hx)
  have hsym (z : ℝ) : f (-z) = f z := by simp [f, phi_eq]
  have hhalf : (∫ z in Iic (-a), f z) = ∫ z in Ioi a, f z := by
    rw [← integral_comp_neg_Ioi (f := f) a]
    simp [hsym]
  have hhalf' :
      (∫ z in Ioi a, f z) = ∫ z in Ioi a, (4*(z^2*phi z)+4*c*(z*phi z)+c^2*phi z) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro z hz
    unfold f
    rw [abs_of_nonneg (ha.le.trans (mem_Ioi.mp hz).le)]
    ring
  have hsq := (sq_phi_integrable.const_mul 4).integrableOn (s := Ioi a)
  have hlin := (mul_phi_integrable.const_mul (4*c)).integrableOn (s := Ioi a)
  have hconst := (phi_integrable.const_mul (c^2)).integrableOn (s := Ioi a)
  have hadd : (∫ z in Ioi a, f z) =
      4*(∫ z in Ioi a, z^2*phi z)+4*c*(∫ z in Ioi a, z*phi z)+
        c^2*(∫ z in Ioi a, phi z) := by
    rw [hhalf']
    let f₂ : ℝ → ℝ := fun x => 4*(x^2*phi x)
    let f₁ : ℝ → ℝ := fun x => 4*c*(x*phi x)
    let f₀ : ℝ → ℝ := fun x => c^2*phi x
    change (∫ z in Ioi a, (f₂+f₁+f₀) z) = _
    have h₂ : Integrable f₂ (volume.restrict (Ioi a)) := hsq
    have h₁ : Integrable f₁ (volume.restrict (Ioi a)) := hlin
    have h₀ : Integrable f₀ (volume.restrict (Ioi a)) := hconst
    have hsum := integral_add (h₂.add h₁) h₀
    have hsum' := integral_add h₂ h₁
    simp only [Pi.add_apply] at hsum
    simp only [Pi.add_apply]
    rw [hsum, hsum']
    dsimp only [f₂,f₁,f₀]
    rw [integral_const_mul, integral_const_mul, integral_const_mul]
  rw [hrisk, hconv, hset, setIntegral_union hdis measurableSet_Ici hi.integrableOn hi.integrableOn,
    hhalf, integral_Ici_eq_integral_Ioi, hadd, gaussian_tail_first, gaussian_tail_second]
  apply ENNReal.ofReal_le_ofReal
  have hcoef : 2*(√(2*Real.pi))⁻¹ = √(2/Real.pi) := by
    rw [Real.sqrt_div (by norm_num), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have h0 : √(2 : ℝ) ≠ 0 := by positivity
    have h1 : √Real.pi ≠ 0 := by positivity
    field_simp
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hmoment : 2*phi a = √(2/Real.pi)*Real.exp (-a^2/2) := by
    rw [phi_eq, ← mul_assoc, hcoef]
    congr 1
    ring_nf
  change _ ≤ 4*(Real.exp (-a^2/2)+a*(√(2/Real.pi)*Real.exp (-a^2/2))) +
    4*c*(√(2/Real.pi)*Real.exp (-a^2/2))+c^2*Real.exp (-a^2/2)
  have htail := phi_tail_upper a ha.le
  calc
    _ = (4+c^2)*(2*∫ x in Ioi a, phi x) + (4*a+4*c)*(2*phi a) := by ring
    _ ≤ (4+c^2)*Real.exp (-a^2/2) + (4*a+4*c)*(2*phi a) :=
      add_le_add (mul_le_mul_of_nonneg_left htail (by positivity)) le_rfl
    _ = _ := by rw [hmoment]; ring

end
end InfoTheory.PaperProofs.CantorMmseMidpoint
