import InfoTheory.Problems.NonparametricHolderKlRiskLogGap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Certificate for `InfoTheory.Problems.NonparametricHolderKlRiskLogGap`

The frozen statement asks whether the minimax expected KL risk `minimaxKlRiskLipschitz n`
for estimating an unknown `1`-Lipschitz probability density on `[0, 1]` (without a uniform
positive lower bound) achieves the Birgé lower-bound rate `O(n^{-1/2})` without the extra
`(log n)^{1/2}` factor of Polyanskiy & Wu (2024, Ch. 32, §32.4, eq. (32.57), pp. 624–625).

Certified here, about the exact objects of `Statement`:
* `unif_isLipschitzDensity`, `unifEst_isValidDensityEstimator` — the uniform density `1` on `[0, 1]`
  belongs to `F_1(1, 1)` and the constant uniform estimator `fun _ _ => 1` is admissible;
* `lipschitzDensity_le_three_halves` — every `1`-Lipschitz probability density `f` on `[0, 1]`
  satisfies the sharp uniform upper bound `f x ≤ 3 / 2` for all `x ∈ [0, 1]`;
* `klIntegrand_self_eq_zero`, `klDivDensity_self_eq_zero` — KL divergence vanishes on equal
  nonnegative densities (`klDivDensity (fun _ => 1) (fun _ => 1) = 0`);
* `klDivDensity_unif_zero_eq_top` — outputting the zero density against a positive target incurs
  exact `+∞` KL divergence (no cheating by outputting zero);
* `klDivDensity_unif_le_log_three_halves` — for every `f` with `IsLipschitzDensity f`,
  `klDivDensity f (fun _ => 1) ≤ ENNReal.ofReal (Real.log (3 / 2))`;
* `minimaxKlRiskLipschitz_le_log_three_halves`, `minimaxKlRiskLipschitz_lt_top` — for every `n`,
  `minimaxKlRiskLipschitz n ≤ ENNReal.ofReal (Real.log (3 / 2)) < ⊤`, certifying non-vacuity and
  finiteness of the minimax risk.

Not certified: Birgé's `Ω(n^{-1/2})` lower bound, Yang–Barron's `O(n^{-1/2} (log n)^{1/2})`
upper bound, or resolution of the logarithmic gap (the open problem).
-/

open scoped BigOperators ENNReal
open MeasureTheory

namespace InfoTheory.Known.Certificates.NonparametricHolderKlRiskLogGap

open InfoTheory InfoTheory.Problems.NonparametricHolderKlRiskLogGap

/-! ### 1. Admissibility of the uniform density and constant uniform estimator -/

theorem unif_isLipschitzDensity : IsLipschitzDensity (fun _ : ℝ => (1 : ℝ)) := by
  refine ⟨fun _ _ => zero_le_one, fun _ _ _ _ => ?_, ?_⟩
  · simp [abs_nonneg]
  · simp

theorem unifEst_isValidDensityEstimator (n : ℕ) :
    IsValidDensityEstimator n (fun (_ : Fin n → ℝ) (_ : ℝ) => (1 : ℝ)) := by
  refine ⟨measurable_const, fun _ => ⟨fun _ _ => zero_le_one, ?_⟩⟩
  simp

/-! ### 2. Sharp uniform upper bound `f(x) ≤ 3/2` for 1-Lipschitz densities on `[0, 1]` -/

theorem lipschitzDensity_continuousOn {f : ℝ → ℝ} (hf : IsLipschitzDensity f) :
    ContinuousOn f (Set.Icc (0 : ℝ) 1) := by
  have hlip : LipschitzOnWith 1 f (Set.Icc (0 : ℝ) 1) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    simpa [Real.dist_eq] using hf.2.1 x hx y hy
  exact hlip.continuousOn

theorem lipschitzDensity_integrableOn {f : ℝ → ℝ} (hf : IsLipschitzDensity f) :
    IntegrableOn f (Set.Icc (0 : ℝ) 1) volume :=
  (lipschitzDensity_continuousOn hf).integrableOn_Icc

private lemma integral_id_interval (a b : ℝ) : ∫ y in a..b, y = (b ^ 2 - a ^ 2) / 2 := by
  have hderiv : ∀ y ∈ Set.uIcc a b, HasDerivAt (fun t : ℝ => t ^ 2) ((2 : ℝ) * y) y := fun y _ => by
    simpa using hasDerivAt_pow 2 y
  have hint : IntervalIntegrable (fun y : ℝ => (2 : ℝ) * y) volume a b :=
    (continuous_const.mul continuous_id).intervalIntegrable a b
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [intervalIntegral.integral_const_mul] at h2
  linarith

private lemma integral_abs_sub_unit (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∫ y in (0 : ℝ)..1, |x - y| = (x ^ 2 + (1 - x) ^ 2) / 2 := by
  have hcont : Continuous (fun y : ℝ => |x - y|) :=
    continuous_abs.comp (continuous_const.sub continuous_id)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (μ := volume) (a := (0 : ℝ)) (b := x) (c := 1)
    (hcont.intervalIntegrable 0 x) (hcont.intervalIntegrable x 1)
  rw [← hsplit]
  have hleft : ∫ y in (0 : ℝ)..x, |x - y| = x ^ 2 / 2 := by
    have heq : Set.EqOn (fun y : ℝ => |x - y|) (fun y : ℝ => x - y) (Set.uIcc 0 x) := by
      intro y hy
      rw [Set.uIcc_of_le hx0] at hy
      exact abs_of_nonneg (sub_nonneg.mpr hy.2)
    have hid : IntervalIntegrable (fun y : ℝ => y) volume 0 x :=
      (continuous_id : Continuous fun y : ℝ => y).intervalIntegrable 0 x
    rw [intervalIntegral.integral_congr heq,
      intervalIntegral.integral_sub intervalIntegrable_const hid,
      intervalIntegral.integral_const, integral_id_interval]
    simp only [sub_zero, smul_eq_mul]
    ring
  have hright : ∫ y in x..1, |x - y| = (1 - x) ^ 2 / 2 := by
    have heq : Set.EqOn (fun y : ℝ => |x - y|) (fun y : ℝ => y - x) (Set.uIcc x 1) := by
      intro y hy
      rw [Set.uIcc_of_le hx1] at hy
      dsimp only
      rw [abs_sub_comm]
      exact abs_of_nonneg (sub_nonneg.mpr hy.1)
    have hid : IntervalIntegrable (fun y : ℝ => y) volume x 1 :=
      (continuous_id : Continuous fun y : ℝ => y).intervalIntegrable x 1
    rw [intervalIntegral.integral_congr heq,
      intervalIntegral.integral_sub hid intervalIntegrable_const,
      integral_id_interval, intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    ring
  rw [hleft, hright]
  ring

theorem lipschitzDensity_le_three_halves {f : ℝ → ℝ} (hf : IsLipschitzDensity f)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : f x ≤ 3 / 2 := by
  have hf_int : IntervalIntegrable f volume 0 1 :=
    (lipschitzDensity_continuousOn hf).intervalIntegrable_of_Icc zero_le_one
  have habs_int : IntervalIntegrable (fun y : ℝ => |x - y|) volume 0 1 :=
    (continuous_abs.comp (continuous_const.sub continuous_id)).intervalIntegrable 0 1
  have hle : ∫ _ in (0 : ℝ)..1, f x ≤ ∫ y in (0 : ℝ)..1, (f y + |x - y|) := by
    refine intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
      (hf_int.add habs_int) fun y hy => ?_
    have hlip := hf.2.1 x hx y hy
    have := le_abs_self (f x - f y)
    linarith
  have hconst : ∫ _ in (0 : ℝ)..1, f x = f x := by
    rw [intervalIntegral.integral_const]
    simp
  have hf_eq : ∫ y in (0 : ℝ)..1, f y = 1 := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    exact hf.2.2
  rw [hconst, intervalIntegral.integral_add hf_int habs_int, hf_eq,
    integral_abs_sub_unit x hx.1 hx.2] at hle
  have hquad : (x ^ 2 + (1 - x) ^ 2) / 2 ≤ 1 / 2 := by
    have hprod : 0 ≤ x * (1 - x) := mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
    nlinarith
  linarith

/-! ### 3. Pointwise KL integrand properties and divergence bounds -/

theorem klIntegrand_self_eq_zero {a : ℝ} (ha : 0 ≤ a) : klIntegrand a a = 0 := by
  unfold klIntegrand
  by_cases h1 : a ≤ 0
  · have ha0 : a = 0 := le_antisymm h1 ha
    simp [ha0]
  · have hpos : 0 < a := lt_of_not_ge h1
    simp only [h1, ↓reduceIte, div_self hpos.ne', Real.log_one, mul_zero, zero_add, sub_self,
      ENNReal.ofReal_zero]

theorem klDivDensity_self_eq_zero {f : ℝ → ℝ} (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f t) :
    klDivDensity f f = 0 := by
  unfold klDivDensity
  have hzero : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), klIntegrand (f t) (f t) = 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact klIntegrand_self_eq_zero (hf t ht)
  rw [lintegral_congr_ae hzero, lintegral_zero]

theorem klDivDensity_unif_self_eq_zero :
    klDivDensity (fun _ : ℝ => (1 : ℝ)) (fun _ : ℝ => (1 : ℝ)) = 0 :=
  klDivDensity_self_eq_zero (fun _ _ => zero_le_one)

theorem klDivDensity_unif_zero_eq_top :
    klDivDensity (fun _ : ℝ => (1 : ℝ)) (fun _ : ℝ => (0 : ℝ)) = ⊤ := by
  unfold klDivDensity
  have htop : klIntegrand 1 0 = ⊤ := by
    unfold klIntegrand
    norm_num
  change ∫⁻ _ in Set.Icc (0 : ℝ) 1, klIntegrand 1 0 = ⊤
  rw [htop, lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc]
  simp

private lemma klIntegrand_one_le {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 3 / 2) :
    klIntegrand a 1 ≤ ENNReal.ofReal (a * Real.log (3 / 2) + 1 - a) := by
  unfold klIntegrand
  split_ifs with h1 h2
  · have ha : a = 0 := le_antisymm h1 ha0
    simp [ha]
  · norm_num at h2
  · have hpos : 0 < a := lt_of_not_ge h1
    apply ENNReal.ofReal_le_ofReal
    rw [div_one]
    have hlog : Real.log a ≤ Real.log (3 / 2) := Real.log_le_log hpos ha1
    nlinarith

private lemma linear_upper_nonneg {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 3 / 2) :
    0 ≤ a * Real.log (3 / 2) + 1 - a := by
  have hlog_ge : (1 / 3 : ℝ) ≤ Real.log (3 / 2) := by
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 / 3 by norm_num)
    have h2 : Real.log (2 / 3 : ℝ) = -Real.log (3 / 2 : ℝ) := by
      rw [show (2 / 3 : ℝ) = (3 / 2 : ℝ)⁻¹ by norm_num, Real.log_inv]
    linarith
  have hlog_le : Real.log (3 / 2 : ℝ) ≤ 1 / 2 := by
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)
    linarith
  nlinarith

theorem klDivDensity_unif_le_log_three_halves {f : ℝ → ℝ} (hf : IsLipschitzDensity f) :
    klDivDensity f (fun _ => 1) ≤ ENNReal.ofReal (Real.log (3 / 2)) := by
  unfold klDivDensity
  let g : ℝ → ℝ := fun t => f t * Real.log (3 / 2) + 1 - f t
  have hg_ae_le : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      klIntegrand (f t) 1 ≤ ENNReal.ofReal (g t) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact klIntegrand_one_le (hf.1 t ht) (lipschitzDensity_le_three_halves hf ht)
  have hg_nonneg : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), 0 ≤ g t := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact linear_upper_nonneg (hf.1 t ht) (lipschitzDensity_le_three_halves hf ht)
  have hf_int : IntegrableOn f (Set.Icc (0 : ℝ) 1) volume := lipschitzDensity_integrableOn hf
  have hmul_int : IntegrableOn (fun t => f t * Real.log (3 / 2)) (Set.Icc (0 : ℝ) 1) volume :=
    hf_int.mul_const (Real.log (3 / 2))
  have h1_int : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Icc (0 : ℝ) 1) volume :=
    integrableOn_const (by simp [Real.volume_Icc])
  have hadd_int : IntegrableOn (fun t => f t * Real.log (3 / 2) + 1) (Set.Icc (0 : ℝ) 1) volume :=
    hmul_int.add h1_int
  have hg_int : IntegrableOn g (Set.Icc (0 : ℝ) 1) volume := hadd_int.sub hf_int
  calc ∫⁻ t in Set.Icc (0 : ℝ) 1, klIntegrand (f t) 1
      ≤ ∫⁻ t in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (g t) := lintegral_mono_ae hg_ae_le
    _ = ENNReal.ofReal (∫ t in Set.Icc (0 : ℝ) 1, g t) :=
        (ofReal_integral_eq_lintegral_ofReal hg_int hg_nonneg).symm
    _ = ENNReal.ofReal (Real.log (3 / 2)) := by
        congr 1
        have hmul : ∫ t in Set.Icc (0 : ℝ) 1, f t * Real.log (3 / 2) = Real.log (3 / 2) := by
          rw [integral_mul_const, hf.2.2, one_mul]
        have hone : ∫ _ in Set.Icc (0 : ℝ) 1, (1 : ℝ) = 1 := by simp
        show ∫ t in Set.Icc (0 : ℝ) 1, ((f t * Real.log (3 / 2) + 1) - f t) = Real.log (3 / 2)
        rw [integral_sub hadd_int hf_int, integral_add hmul_int h1_int, hmul, hone, hf.2.2]
        ring

/-! ### 4. Product integral and finite minimax risk bound -/

private lemma lintegral_pi_fin_prod (h : ℝ → ℝ≥0∞) (hm : Measurable h) :
    ∀ n : ℕ, (∫⁻ x : Fin n → ℝ, ∏ i : Fin n, h (x i)) = (∫⁻ t : ℝ, h t) ^ n
  | 0 => by
      simp only [Finset.univ_eq_empty, Finset.prod_empty, pow_zero, lintegral_const, one_mul]
      change Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ)) Set.univ = 1
      have huniv : (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi (fun _ => Set.univ) := by
        ext x; simp
      rw [huniv, Measure.pi_pi]
      simp
  | n + 1 => by
      have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
      let F : ℝ × (Fin n → ℝ) → ℝ≥0∞ := fun p => h p.1 * ∏ j : Fin n, h (p.2 j)
      have hrew : (fun x : Fin (n + 1) → ℝ => ∏ i : Fin (n + 1), h (x i)) = fun x => F (e x) := by
        funext x
        change ∏ i : Fin (n + 1), h (x i) = h (x 0) * ∏ j : Fin n, h (Fin.removeNth 0 x j)
        rw [Fin.prod_univ_succ]
        rfl
      rw [hrew, hmp.lintegral_comp_emb e.measurableEmbedding]
      have hprod_meas : Measurable (fun y : Fin n → ℝ => ∏ j : Fin n, h (y j)) :=
        Finset.measurable_prod Finset.univ fun j _ => hm.comp (measurable_pi_apply j)
      change ∫⁻ p : ℝ × (Fin n → ℝ), h p.1 * ∏ j : Fin n, h (p.2 j) ∂(volume.prod volume) = _
      rw [lintegral_prod_mul hm.aemeasurable hprod_meas.aemeasurable,
        lintegral_pi_fin_prod h hm n, pow_succ']

private lemma lintegral_prod_unit_cube {f : ℝ → ℝ} (hf : IsLipschitzDensity f) (n : ℕ) :
    ∫⁻ x in Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) 1),
      ENNReal.ofReal (∏ i : Fin n, f (x i)) = 1 := by
  let h : ℝ → ℝ≥0∞ := (Set.Icc (0 : ℝ) 1).indicator (fun t => ENNReal.ofReal (f t))
  have hh_meas : Measurable h := by
    classical
    have hcont : Continuous ((Set.Icc (0 : ℝ) 1).domRestrict (fun t => ENNReal.ofReal (f t))) :=
      (ENNReal.continuous_ofReal.comp_continuousOn (lipschitzDensity_continuousOn hf)).domRestrict
    intro U hU
    have hsub : MeasurableSet ((Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) ''
        (((Set.Icc (0 : ℝ) 1).domRestrict (fun t => ENNReal.ofReal (f t))) ⁻¹' U)) :=
      (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image.mpr
        (hcont.measurable hU)
    have heq : h ⁻¹' U =
        ((Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) ''
          (((Set.Icc (0 : ℝ) 1).domRestrict (fun t => ENNReal.ofReal (f t))) ⁻¹' U)) ∪
        (if (0 : ℝ≥0∞) ∈ U then (Set.Icc (0 : ℝ) 1)ᶜ else ∅) := by
      ext t
      by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
      · by_cases h0 : (0 : ℝ≥0∞) ∈ U <;> simp [h, ht, h0, ht.1, ht.2]
      · by_cases h0 : (0 : ℝ≥0∞) ∈ U
        · simp [h, ht, h0]
        · simp only [h, Set.mem_preimage, Set.indicator_of_notMem ht, h0, false_iff,
            Set.mem_union, Set.mem_image, Set.domRestrict_apply, Subtype.exists,
            exists_and_right, exists_eq_right, ↓reduceIte, Set.mem_empty_iff_false, or_false,
            not_exists]
          intro hmem
          exact absurd hmem ht
    rw [heq]
    exact hsub.union (by split_ifs; exact measurableSet_Icc.compl; exact MeasurableSet.empty)
  have h1d : ∫⁻ t : ℝ, h t = 1 := by
    rw [lintegral_indicator measurableSet_Icc]
    have hnonneg : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), 0 ≤ f t := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact hf.1 t ht
    rw [← ofReal_integral_eq_lintegral_ofReal (lipschitzDensity_integrableOn hf) hnonneg,
      hf.2.2, ENNReal.ofReal_one]
  have hcube : MeasurableSet (Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) 1)) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Icc
  rw [← lintegral_indicator hcube]
  have hind : (Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) 1)).indicator
      (fun x : Fin n → ℝ => ENNReal.ofReal (∏ i : Fin n, f (x i))) =
      fun x : Fin n → ℝ => ∏ i : Fin n, h (x i) := by
    funext x
    by_cases hx : x ∈ Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) 1)
    · rw [Set.indicator_of_mem hx,
        ENNReal.ofReal_prod_of_nonneg (fun i _ => hf.1 (x i) (hx i trivial))]
      refine Finset.prod_congr rfl fun i _ => ?_
      exact (Set.indicator_of_mem (hx i trivial) (fun t => ENNReal.ofReal (f t))).symm
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_univ_pi, not_forall] at hx
      rcases hx with ⟨i₀, hi₀⟩
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i₀)
        (Set.indicator_of_notMem hi₀ (fun t => ENNReal.ofReal (f t)))
  rw [hind, lintegral_pi_fin_prod h hh_meas n, h1d, one_pow]

theorem expectedKlRisk_unif_le_log_three_halves (n : ℕ) {f : ℝ → ℝ} (hf : IsLipschitzDensity f) :
    expectedKlRisk n f (fun _ _ => 1) ≤ ENNReal.ofReal (Real.log (3 / 2)) := by
  unfold expectedKlRisk
  calc ∫⁻ x in Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) 1),
        ENNReal.ofReal (∏ i : Fin n, f (x i)) * klDivDensity f (fun _ => 1)
      ≤ ∫⁻ x in Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) 1),
        ENNReal.ofReal (∏ i : Fin n, f (x i)) * ENNReal.ofReal (Real.log (3 / 2)) := by
          refine lintegral_mono fun x => ?_
          gcongr
          exact klDivDensity_unif_le_log_three_halves hf
    _ = (∫⁻ x in Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) 1),
        ENNReal.ofReal (∏ i : Fin n, f (x i))) * ENNReal.ofReal (Real.log (3 / 2)) :=
          lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (Real.log (3 / 2)) := by
          rw [lintegral_prod_unit_cube hf n, one_mul]

theorem minimaxKlRiskLipschitz_le_log_three_halves (n : ℕ) :
    minimaxKlRiskLipschitz n ≤ ENNReal.ofReal (Real.log (3 / 2)) := by
  unfold minimaxKlRiskLipschitz
  refine iInf₂_le_of_le (fun _ _ => 1) (unifEst_isValidDensityEstimator n) ?_
  exact iSup₂_le fun f hf => expectedKlRisk_unif_le_log_three_halves n hf

theorem minimaxKlRiskLipschitz_lt_top (n : ℕ) :
    minimaxKlRiskLipschitz n < ⊤ :=
  lt_of_le_of_lt (minimaxKlRiskLipschitz_le_log_three_halves n) ENNReal.ofReal_lt_top

end InfoTheory.Known.Certificates.NonparametricHolderKlRiskLogGap
