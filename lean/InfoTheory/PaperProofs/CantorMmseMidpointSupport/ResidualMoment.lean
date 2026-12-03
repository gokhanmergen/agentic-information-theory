import InfoTheory.PaperProofs.CantorMmseMidpointSupport.CantorTruncationLaw

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace InfoTheory.PaperProofs.CantorMmseMidpoint

noncomputable section

/-- The Cantor series lies in the unit interval, including at the two
constant digit sequences. -/
theorem cantorMap_mem_Icc {M : ℕ} (hM : 2 ≤ M) (b : ℕ → Bool) :
    cantorMap M b ∈ Icc (0 : ℝ) 1 := by
  have hm : (1 : ℝ) < M := by exact_mod_cast (show 1 < M by omega)
  have hpos : (0 : ℝ) < M := zero_lt_one.trans hm
  have hd : (M : ℝ) ≠ 0 := hpos.ne'
  have hsum : (∑' k : ℕ, ((M : ℝ)-1)/(M : ℝ)^(k+1)) = 1 := by
    have hterm (k : ℕ) :
        ((M : ℝ)-1)/(M : ℝ)^(k+1) = (((M : ℝ)-1)/M) * ((M : ℝ)⁻¹)^k := by
      rw [pow_succ, inv_pow]
      field_simp
    simp_rw [hterm]
    rw [tsum_mul_left, tsum_geometric_of_lt_one (inv_nonneg.mpr hpos.le)
      (inv_lt_one_of_one_lt₀ hm)]
    have hdiff : (1 : ℝ) - (M : ℝ)⁻¹ ≠ 0 :=
      (sub_pos.mpr (inv_lt_one_of_one_lt₀ hm)).ne'
    field_simp [hd, hdiff]
  refine ⟨tsum_nonneg (cantorTerm_nonneg (by omega) b), ?_⟩
  unfold cantorMap
  calc
    _ ≤ ∑' k : ℕ, ((M : ℝ)-1)/(M : ℝ)^(k+1) :=
      (summable_cantorTerm hM b).tsum_le_tsum (cantorTerm_le (by omega) b) (summable_geom_cantor hM)
    _ = _ := hsum

theorem cantorLaw_ae_mem_Icc {M : ℕ} (hM : 2 ≤ M) :
    ∀ᵐ x ∂cantorLaw M, x ∈ Icc (0 : ℝ) 1 := by
  unfold cantorLaw
  exact (ae_map_iff (measurable_cantorMap hM).aemeasurable
    (measurableSet_Icc : MeasurableSet (Icc (0 : ℝ) 1))).mpr
      (Filter.Eventually.of_forall (cantorMap_mem_Icc hM))

/-- The first fair digit and fresh Cantor tail generate the original law. -/
theorem cantorLaw_eq_coin_prod {M : ℕ} (hM : 2 ≤ M) :
    cantorLaw M = (coin.prod (cantorLaw M)).map
      (fun p : Bool × ℝ =>
        ((M : ℝ)-1) * (if p.1 then 1 else 0) / M + (M : ℝ)⁻¹ * p.2) := by
  let ν := cantorLaw M
  let P := Measure.pi (fun _ : Fin 1 => coin)
  let f : (Fin 1 → Bool) → Bool := fun b => b 0
  let X : Bool × ℝ → ℝ := fun p =>
    ((M : ℝ)-1) * (if p.1 then 1 else 0) / M + (M : ℝ)⁻¹ * p.2
  have hν : IsProbabilityMeasure ν := by dsimp only [ν,cantorLaw]; infer_instance
  have hf : Measurable f := measurable_pi_apply _
  have hP : P.map f = coin := (measurePreserving_funUnique coin (Fin 1)).map_eq
  have hX : Measurable X := by
    apply Measurable.add _ (measurable_const.mul measurable_snd)
    exact ((Measurable.of_discrete : Measurable (fun b : Bool =>
      ((M : ℝ)-1) * (if b then 1 else 0) / M)).comp measurable_fst)
  change ν = (coin.prod ν).map X
  rw [← hP, show (P.map f).prod ν = (P.prod ν).map (Prod.map f id) by
    simpa only [Measure.map_id] using Measure.map_prod_map P ν hf measurable_id,
    Measure.map_map hX (by fun_prop)]
  simpa [X, f, P, ν, Function.comp_def, Fin.sum_univ_one] using cantorLaw_eq_fine_prefix_prod hM 1

private theorem integral_coin (f : Bool → ℝ) :
    (∫ x, f x ∂coin) = (f true + f false)/2 := by
  rw [coin, integral_smul_measure, integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
    integral_dirac, integral_dirac]
  simp only [smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  ring

private theorem cantorLaw_integral_first_digit {M : ℕ} (hM : 2 ≤ M)
    {f : ℝ → ℝ} (hf : Measurable f) (hi : Integrable f (cantorLaw M)) :
    (∫ x, f x ∂cantorLaw M) =
      ∫ x, (f (((M : ℝ)-1)/M + (M : ℝ)⁻¹*x) + f ((M : ℝ)⁻¹*x))/2 ∂cantorLaw M := by
  let ν := cantorLaw M
  let X : Bool × ℝ → ℝ := fun p =>
    ((M : ℝ)-1) * (if p.1 then 1 else 0) / M + (M : ℝ)⁻¹ * p.2
  have hν : IsProbabilityMeasure ν := by dsimp only [ν,cantorLaw]; infer_instance
  have hX : Measurable X := by
    apply Measurable.add _ (measurable_const.mul measurable_snd)
    exact ((Measurable.of_discrete : Measurable (fun b : Bool =>
      ((M : ℝ)-1) * (if b then 1 else 0) / M)).comp measurable_fst)
  have hmap : ν = (coin.prod ν).map X := cantorLaw_eq_coin_prod hM
  have hint : Integrable (f ∘ X) (coin.prod ν) := by
    apply (integrable_map_measure hf.aestronglyMeasurable hX.aemeasurable).mp
    rwa [← hmap]
  change (∫ x, f x ∂ν) = ∫ x, _ ∂ν
  conv_lhs =>
    rw [hmap, integral_map hX.aemeasurable hf.aestronglyMeasurable]
    change ∫ x, (f ∘ X) x ∂(coin.prod ν)
    rw [integral_prod_symm _ hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [integral_coin, Function.comp_apply, X, ite_true, Bool.false_eq_true, ite_false, mul_one, mul_zero,
    zero_div, zero_add]

private theorem cantor_centered_power_integrable {M : ℕ} (hM : 2 ≤ M) (n : ℕ) :
    Integrable (fun x : ℝ => (x-1/2)^n) (cantorLaw M) := by
  have hν : IsProbabilityMeasure (cantorLaw M) := by unfold cantorLaw; infer_instance
  refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
  filter_upwards [cantorLaw_ae_mem_Icc hM] with x hx
  rw [Real.norm_eq_abs, abs_pow]
  apply pow_le_one₀ (abs_nonneg _)
  rw [abs_le]
  exact ⟨by linarith only [hx.1], by linarith only [hx.2]⟩

/-- The mean of the Cantor series is exactly one half. -/
theorem cantorLaw_centered_mean {M : ℕ} (hM : 2 ≤ M) :
    (∫ x, (x-1/2) ∂cantorLaw M) = 0 := by
  let m : ℝ := M
  have hm : 1 < m := by dsimp [m]; exact_mod_cast (show 1 < M by omega)
  have hrec := cantorLaw_integral_first_digit hM
    (f := fun x => x-1/2) (by fun_prop) (by simpa using cantor_centered_power_integrable hM 1)
  have hp (x : ℝ) :
      (((m-1)/m + m⁻¹*x-1/2) + (m⁻¹*x-1/2))/2 = m⁻¹*(x-1/2) := by
    field_simp [show m ≠ 0 by linarith]
    ring
  change (∫ x, x-1/2 ∂cantorLaw M) =
    ∫ x, (((m-1)/m + m⁻¹*x-1/2) + (m⁻¹*x-1/2))/2 ∂cantorLaw M at hrec
  simp_rw [hp, integral_const_mul] at hrec
  let a := ∫ x, x-1/2 ∂cantorLaw M
  change a = m⁻¹*a at hrec
  field_simp [show m ≠ 0 by linarith] at hrec
  exact (mul_eq_zero.mp (show (m-1)*a = 0 by
    linear_combination hrec)).resolve_left (sub_pos.mpr hm).ne'

/-- The centered second moment, hence the variance, of the fair Cantor law. -/
theorem cantorLaw_centered_secondMoment {M : ℕ} (hM : 2 ≤ M) :
    (∫ x, (x-1/2)^2 ∂cantorLaw M) = ((M : ℝ)-1)/(4*((M : ℝ)+1)) := by
  let m : ℝ := M
  have hm : 1 < m := by dsimp [m]; exact_mod_cast (show 1 < M by omega)
  have hm₀ : m ≠ 0 := (zero_lt_one.trans hm).ne'
  have hν : IsProbabilityMeasure (cantorLaw M) := by unfold cantorLaw; infer_instance
  have hrec := cantorLaw_integral_first_digit hM (f := fun x => (x-1/2)^2)
    (by fun_prop) (cantor_centered_power_integrable hM 2)
  have hp (x : ℝ) :
      (((m-1)/m + m⁻¹*x-1/2)^2 + (m⁻¹*x-1/2)^2)/2 =
        (m⁻¹)^2*(x-1/2)^2+((m-1)/(2*m))^2 := by
    field_simp [hm₀]
    ring
  change (∫ x, (x-1/2)^2 ∂cantorLaw M) =
    ∫ x, (((m-1)/m + m⁻¹*x-1/2)^2 + (m⁻¹*x-1/2)^2)/2 ∂cantorLaw M at hrec
  simp_rw [hp] at hrec
  rw [integral_add ((cantor_centered_power_integrable hM 2).const_mul _)
    (integrable_const _), integral_const_mul, integral_const] at hrec
  simp only [probReal_univ, one_smul] at hrec
  let a := ∫ x, (x-1/2)^2 ∂cantorLaw M
  change a = (m⁻¹)^2*a + ((m-1)/(2*m))^2 at hrec
  field_simp [hm₀] at hrec
  change a = (m-1)/(4*(m+1))
  apply (eq_div_iff (show 4*(m+1) ≠ 0 by positivity)).mpr
  apply mul_left_cancel₀ (sub_pos.mpr hm).ne'
  linear_combination hrec

/-- Closed-form second moment of the independent fine-tail residual. -/
theorem cantorCenteredResidual_secondMoment {M : ℕ} (hM : 2 ≤ M) (r : ℕ) :
    (∫⁻ x, ENNReal.ofReal (x^2) ∂cantorCenteredResidual M r) =
      ENNReal.ofReal (((M : ℝ)-1)/(4*((M : ℝ)+1)) * (((M : ℝ)^r)⁻¹)^2) := by
  unfold cantorCenteredResidual
  rw [lintegral_map (by fun_prop) (by fun_prop)]
  simp_rw [mul_pow]
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((cantor_centered_power_integrable hM 2).const_mul ((((M : ℝ)^r)⁻¹)^2))
    (Filter.Eventually.of_forall fun _ => by positivity), integral_const_mul,
    cantorLaw_centered_secondMoment hM, mul_comm]

/-- Both endpoints of the support interval of the finite approximation
are actual atoms of positive mass. -/
theorem finiteCantorAtom_attains_support_endpoints {M : ℕ} (hM : 1 ≤ M) (m r : ℕ) :
    ∃ l u : CantorDigitBlocks m r,
      finiteCantorAtom M m r l = ((M : ℝ)^r)⁻¹/2 ∧
      finiteCantorAtom M m r u = (M : ℝ)^m-((M : ℝ)^r)⁻¹/2 := by
  let z : CantorDigitBlocks m r := (fun _ => false, fun _ => false)
  have hz : finiteCantorAtom M m r z = ((M : ℝ)^r)⁻¹/2 := by
    change (∑ j : Fin m, ((M : ℝ)-1) * (if false then 1 else 0) * (M : ℝ)^j.val) +
      (∑ i : Fin r, ((M : ℝ)-1) * (if false then 1 else 0) / (M : ℝ)^(i.val+1)) +
        ((M : ℝ)^r)⁻¹/2 = _
    simp
  obtain ⟨e,he,_⟩ := finiteCantorAtom_reflect M m r hM
  exact ⟨z,e z,hz,(he z).trans (by rw [hz])⟩

/-- The paper's fine-tail upper and lower bounds with their exact variance
factor and the closed-form second moment. The additive upper bound is
equivalent to the difference form whenever the finite risk is finite. -/
theorem cantorClusterLaw_scaled_mmse_fineTail {M : ℕ} (hM : 2 ≤ M) (m r : ℕ)
    (γ : ℝ) (hγ : 0 < γ) :
    let V := ⨆ y, posteriorVariance (fun n =>
      gaussianPosteriorMoment (finiteCantorAtom M m r)
        (finiteGaussianWeights (finiteCantorMass m r)) (√γ) n y)
    V ≤ ((M : ℝ)^m-((M : ℝ)^r)⁻¹)^2/4 ∧ V < ((M : ℝ)^m)^2/4 ∧
    ENNReal.ofReal γ * mmse (finiteCantorLaw M m r) γ ≤
      ENNReal.ofReal γ * mmse (cantorClusterLaw M m) γ ∧
    ENNReal.ofReal γ * mmse (cantorClusterLaw M m) γ ≤
      ENNReal.ofReal γ * mmse (finiteCantorLaw M m r) γ +
      ENNReal.ofReal (γ * (((M : ℝ)-1)/(4*((M : ℝ)+1))) * (((M : ℝ)^r)⁻¹)^2) *
        ENNReal.ofReal (max 1 ((γ*V-1)^2)) := by
  dsimp only
  let A := (M : ℝ)^m
  let b := ((M : ℝ)^r)⁻¹
  have hmpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hb : 0 < b := inv_pos.mpr (pow_pos hmpos _)
  have hA : 0 < A := pow_pos hmpos _
  obtain ⟨hV,hlo,hhi⟩ := cantorClusterLaw_mmse_fineTail_bounds hM m r γ hγ.le
  have hwidth : 0 ≤ A-b := by
    let x : CantorDigitBlocks m r := (fun _ => false, fun _ => false)
    have h := fine_cantorAtom_mem_Icc M m r (by omega) x
    change 0 ≤ (M : ℝ)^m-((M : ℝ)^r)⁻¹
    linarith only [h.1,h.2]
  have hstrict : (A-b)^2/4 < A^2/4 := by
    have h := mul_pos hb (by linarith only [hA,hwidth] : 0 < A+(A-b))
    nlinarith only [h]
  refine ⟨hV,hV.trans_lt hstrict,mul_le_mul' le_rfl hlo,?_⟩
  rw [cantorCenteredResidual_secondMoment hM r] at hhi
  refine (mul_le_mul' (a := ENNReal.ofReal γ) le_rfl hhi).trans_eq ?_
  rw [mul_add]
  congr 1
  rw [show γ * (((M : ℝ)-1)/(4*((M : ℝ)+1))) * (((M : ℝ)^r)⁻¹)^2 =
    γ * ((((M : ℝ)-1)/(4*((M : ℝ)+1))) * (((M : ℝ)^r)⁻¹)^2) by ring,
    ENNReal.ofReal_mul hγ.le]
  ac_rfl

end

end InfoTheory.PaperProofs.CantorMmseMidpoint
