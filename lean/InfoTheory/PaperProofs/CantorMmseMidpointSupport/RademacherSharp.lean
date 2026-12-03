import InfoTheory.PaperProofs.CantorMmseMidpointSupport.Rademacher

/-!
# The `sech` form of the Rademacher bound and a Riemann lower bound

* `mmse_rademacher_eq_lintegral_sech`: `mmse(R, s) = e^{-s/2} ∫ φ(y) sech(√s y) dy`
  (the identity in paper eq. `(rad-lb)`).
* `lintegral_ge_riemann`: for `G ≥ 0` even, continuous and antitone on `[0, ∞)`,
  `∫ G ≥ 2h ∑_{k=1}^{N} G(kh)` (right-endpoint Riemann sums on both half-lines).
* `mmse_rademacher_ge_riemann`: the combination, used for the `M ≥ 19` extension
  (paper, proof of Theorem 1, last paragraph).
-/

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace InfoTheory.PaperProofs.CantorMmseMidpoint

/-- The Gaussian–`sech` integrand `(2π)^{-1/2} e^{-y²/2 - s/2} / cosh(√s y)`. -/
noncomputable def sechDensity (s y : ℝ) : ℝ :=
  (√(2 * π))⁻¹ * rexp (-y ^ 2 / 2 - s / 2) / Real.cosh (√s * y)

/-- Posterior mean of an equally likely sign for the standard Gaussian channel. -/
noncomputable def rademacherPosteriorMean (s y : ℝ) : ℝ :=
  (rexp (√s * y) - rexp (-(√s * y))) / (rexp (√s * y) + rexp (-(√s * y)))

/-- The pointwise two-atom squared error splits into the optimal risk and a nonnegative square. -/
lemma rademacher_risk_decomposition (s y g : ℝ) (hs : 0 ≤ s) :
    2⁻¹ * (gaussianPDFReal (√s) 1 y * (1 - g) ^ 2 +
      gaussianPDFReal (-√s) 1 y * (-1 - g) ^ 2) =
      sechDensity s y +
        (gaussianPDFReal (√s) 1 y + gaussianPDFReal (-√s) 1 y) / 2 *
          (g - rademacherPosteriorMean s y) ^ 2 := by
  set a := √s with ha
  have ha2 : a ^ 2 = s := Real.sq_sqrt hs
  set u := a * y with hu
  set C := (√(2 * π))⁻¹ * rexp (-y ^ 2 / 2 - s / 2) with hC
  have e1 : gaussianPDFReal a 1 y = C * rexp u := by
    rw [gaussianPDFReal]
    simp only [NNReal.coe_one, mul_one]
    rw [hC, mul_assoc, ← Real.exp_add]
    congr 2
    rw [← ha2]; ring
  have e2 : gaussianPDFReal (-a) 1 y = C * rexp (-u) := by
    rw [gaussianPDFReal]
    simp only [NNReal.coe_one, mul_one]
    rw [hC, mul_assoc, ← Real.exp_add]
    congr 2
    rw [← ha2]; ring
  rw [e1, e2, sechDensity, ← hC, rademacherPosteriorMean, ← ha, ← hu, Real.cosh_eq]
  set P := rexp u
  set Q := rexp (-u)
  have hPQ : P * Q = 1 := by rw [← Real.exp_add]; simp
  have hsum : 0 < P + Q := add_pos (Real.exp_pos _) (Real.exp_pos _)
  field_simp [hsum.ne']
  linear_combination (4 * C) * hPQ

lemma rademacher_pointwise_sech (s y g : ℝ) (hs : 0 ≤ s) :
    sechDensity s y ≤
      2⁻¹ * (gaussianPDFReal (√s) 1 y * (1 - g) ^ 2 +
        gaussianPDFReal (-√s) 1 y * (-1 - g) ^ 2) := by
  rw [rademacher_risk_decomposition s y g hs]
  have hp := gaussianPDFReal_nonneg (√s) 1 y
  have hq := gaussianPDFReal_nonneg (-√s) 1 y
  linarith [mul_nonneg (div_nonneg (add_nonneg hp hq) (by norm_num : (0 : ℝ) ≤ 2))
    (sq_nonneg (g - rademacherPosteriorMean s y))]

lemma sechDensity_nonneg (s y : ℝ) : 0 ≤ sechDensity s y := by
  unfold sechDensity
  have := Real.cosh_pos (√s * y)
  positivity

lemma rademacher_risk_eq_lintegral (s : ℝ) {f : ℝ → ℝ} (hf : Measurable f) :
    ∫⁻ p : ℝ × ℝ, ENNReal.ofReal ((p.1 - f (√s * p.1 + p.2)) ^ 2)
        ∂(rademacher.prod (gaussianReal 0 1)) =
      ∫⁻ y, ENNReal.ofReal (2⁻¹ * (gaussianPDFReal (√s) 1 y * (1 - f y) ^ 2 +
        gaussianPDFReal (-√s) 1 y * (-1 - f y) ^ 2)) := by
  have hF : Measurable fun p : ℝ × ℝ => ENNReal.ofReal ((p.1 - f (√s * p.1 + p.2)) ^ 2) := by
    fun_prop
  rw [lintegral_rademacher_prod hF]
  simp only [mul_one, mul_neg]
  have hG1 : Measurable fun y : ℝ => ENNReal.ofReal ((1 - f y) ^ 2) := by fun_prop
  have hG2 : Measurable fun y : ℝ => ENNReal.ofReal ((-1 - f y) ^ 2) := by fun_prop
  rw [lintegral_gaussian_translate hG1, lintegral_gaussian_translate hG2,
    ← lintegral_add_left (by fun_prop), ← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_congr fun y => ?_
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
    ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
    ← ENNReal.ofReal_add (mul_nonneg (gaussianPDFReal_nonneg _ _ _) (sq_nonneg _))
      (mul_nonneg (gaussianPDFReal_nonneg _ _ _) (sq_nonneg _))]
  have h2 : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal 2⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos two_pos]; simp
  rw [h2, ← ENNReal.ofReal_mul (by norm_num)]

/-- `mmse(R, s) ≥ ∫ (2π)^{-1/2} e^{-y²/2 - s/2} sech(√s y) dy`. -/
theorem mmse_rademacher_ge_lintegral_sech (s : ℝ) (hs : 0 ≤ s) :
    ∫⁻ y, ENNReal.ofReal (sechDensity s y) ≤ mmse rademacher s := by
  refine le_iInf₂ fun f hf => ?_
  rw [rademacher_risk_eq_lintegral s hf]
  exact lintegral_mono fun y => ENNReal.ofReal_le_ofReal (rademacher_pointwise_sech s y (f y) hs)

/-- Exact Rademacher MMSE, in density form. The closed-form posterior mean attains the infimum. -/
theorem mmse_rademacher_eq_lintegral_sech (s : ℝ) (hs : 0 ≤ s) :
    mmse rademacher s = ∫⁻ y, ENNReal.ofReal (sechDensity s y) := by
  refine le_antisymm ?_ (mmse_rademacher_ge_lintegral_sech s hs)
  have hf : Measurable (rademacherPosteriorMean s) := by
    unfold rademacherPosteriorMean
    fun_prop
  refine (mmse_le_lintegral _ _ hf).trans_eq ?_
  rw [rademacher_risk_eq_lintegral s hf]
  refine lintegral_congr fun y => ?_
  rw [rademacher_risk_decomposition s y _ hs]
  simp

/-- The exact identity written as the expectation of `sech` under standard Gaussian noise. -/
theorem mmse_rademacher_eq_gaussian_sech (s : ℝ) (hs : 0 ≤ s) :
    mmse rademacher s =
      ENNReal.ofReal (rexp (-s / 2) *
        ∫ z, (Real.cosh (√s * z))⁻¹ ∂(gaussianReal 0 1)) := by
  let sech : ℝ → ℝ := fun y => (Real.cosh (√s * y))⁻¹
  have hm : Measurable sech := by dsimp [sech]; fun_prop
  have hnonneg (y : ℝ) : 0 ≤ sech y := inv_nonneg.mpr (Real.cosh_pos _).le
  have hint : Integrable sech (gaussianReal 0 1) := by
    refine (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg y)]
      exact inv_le_one_of_one_le₀ (Real.one_le_cosh _)
  change mmse rademacher s =
    ENNReal.ofReal (rexp (-s / 2) * ∫ z, sech z ∂(gaussianReal 0 1))
  rw [mmse_rademacher_eq_lintegral_sech s hs, ENNReal.ofReal_mul (Real.exp_nonneg _),
    ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnonneg)]
  have htranslate := lintegral_gaussian_translate hm.ennreal_ofReal 0
  simp only [zero_add] at htranslate
  rw [htranslate, ← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_congr fun y => ?_
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
    ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  congr 1
  simp only [sechDensity, sech, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero,
    div_eq_mul_inv, Real.exp_sub]
  rw [← Real.exp_neg, neg_mul]
  ring

/-! ### Riemann lower bound -/

lemma setLIntegral_Ioc_ge {G : ℝ → ℝ} (hG : Measurable G) {a b c w : ℝ} (hw : b - a = w)
    (hw0 : 0 ≤ w) (hc : ∀ y ∈ Ioc a b, c ≤ G y) :
    ENNReal.ofReal (w * c) ≤ ∫⁻ y in Ioc a b, ENNReal.ofReal (G y) := by
  calc ENNReal.ofReal (w * c) ≤ ENNReal.ofReal c * volume (Ioc a b) := by
        rw [Real.volume_Ioc, hw, mul_comm, ENNReal.ofReal_mul' hw0]
    _ = ∫⁻ _ in Ioc a b, ENNReal.ofReal c := (setLIntegral_const _ _).symm
    _ ≤ _ := setLIntegral_mono hG.ennreal_ofReal fun y hy => ENNReal.ofReal_le_ofReal (hc y hy)

/-- Symmetric right-endpoint Riemann lower bound on `[-Nh, Nh]`. -/
lemma setLIntegral_ge_riemann {G : ℝ → ℝ} (hG : Measurable G) (hG0 : ∀ y, 0 ≤ G y)
    (heven : ∀ y, G (-y) = G y) (hanti : AntitoneOn G (Ici 0)) {h : ℝ} (hh : 0 < h) (N : ℕ) :
    ENNReal.ofReal (2 * h * ∑ k ∈ Finset.range N, G ((k + 1) * h)) ≤
      ∫⁻ y in Ioc (-(N * h)) (N * h), ENNReal.ofReal (G y) := by
  induction N with
  | zero => simp
  | succ n ih =>
    have hn : (0 : ℝ) ≤ n * h := by positivity
    have hcell : ∀ y ∈ Ioc ((n : ℝ) * h) ((n + 1) * h), G ((n + 1) * h) ≤ G y := by
      intro y hy
      exact hanti (show 0 ≤ y by linarith [hy.1]) (show (0 : ℝ) ≤ (n + 1) * h by positivity)
        hy.2
    have hcell' : ∀ y ∈ Ioc (-((n + 1 : ℝ) * h)) (-(n * h)), G ((n + 1) * h) ≤ G y := by
      intro y hy
      rw [← heven y]
      exact hanti (show 0 ≤ -y by linarith [hy.2]) (show (0 : ℝ) ≤ (n + 1) * h by positivity)
        (by linarith [hy.1])
    have hsplit : Ioc (-((n + 1 : ℕ) * h)) ((n + 1 : ℕ) * h) =
        Ioc (-((n + 1 : ℝ) * h)) (-(n * h)) ∪
          (Ioc (-(n * h)) (n * h) ∪ Ioc ((n : ℝ) * h) ((n + 1) * h)) := by
      push_cast
      rw [Ioc_union_Ioc_eq_Ioc (by linarith) (by nlinarith), Ioc_union_Ioc_eq_Ioc
        (by nlinarith) (by linarith)]
    rw [hsplit, lintegral_union (measurableSet_Ioc.union measurableSet_Ioc)
      (by
        rw [Set.disjoint_union_right]
        constructor
        · exact Set.Ioc_disjoint_Ioc_of_le le_rfl
        · exact Set.Ioc_disjoint_Ioc_of_le (by linarith)),
      lintegral_union measurableSet_Ioc (Set.Ioc_disjoint_Ioc_of_le le_rfl)]
    have h1 := setLIntegral_Ioc_ge (w := h) hG (by ring) hh.le hcell'
    have h2 := setLIntegral_Ioc_ge (w := h) hG (by ring) hh.le hcell
    have hGn : 0 ≤ G ((n + 1) * h) := hG0 _
    have hS : 0 ≤ ∑ k ∈ Finset.range n, G ((k + 1) * h) := Finset.sum_nonneg fun k _ => hG0 _
    calc ENNReal.ofReal (2 * h * ∑ k ∈ Finset.range (n + 1), G ((k + 1) * h))
        = ENNReal.ofReal (h * G ((n + 1) * h)) +
            (ENNReal.ofReal (2 * h * ∑ k ∈ Finset.range n, G ((k + 1) * h)) +
              ENNReal.ofReal (h * G ((n + 1) * h))) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity), Finset.sum_range_succ]
          congr 1; ring
      _ ≤ _ := add_le_add h1 (add_le_add ih h2)

/-- Riemann lower bound on the whole line. -/
lemma lintegral_ge_riemann {G : ℝ → ℝ} (hG : Measurable G) (hG0 : ∀ y, 0 ≤ G y)
    (heven : ∀ y, G (-y) = G y) (hanti : AntitoneOn G (Ici 0)) {h : ℝ} (hh : 0 < h) (N : ℕ) :
    ENNReal.ofReal (2 * h * ∑ k ∈ Finset.range N, G ((k + 1) * h)) ≤
      ∫⁻ y, ENNReal.ofReal (G y) :=
  (setLIntegral_ge_riemann hG hG0 heven hanti hh N).trans (setLIntegral_le_lintegral _ _)

lemma sechDensity_even (s y : ℝ) : sechDensity s (-y) = sechDensity s y := by
  simp [sechDensity, mul_neg, Real.cosh_neg]

lemma sechDensity_antitone (s : ℝ) : AntitoneOn (sechDensity s) (Ici 0) := by
  intro x hx y hy hxy
  simp only [mem_Ici] at hx hy
  unfold sechDensity
  have hcx := Real.cosh_pos (√s * x)
  have hcy := Real.cosh_pos (√s * y)
  have hcosh : Real.cosh (√s * x) ≤ Real.cosh (√s * y) := by
    rw [Real.cosh_le_cosh, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left hxy (Real.sqrt_nonneg _)
  have hexp : rexp (-y ^ 2 / 2 - s / 2) ≤ rexp (-x ^ 2 / 2 - s / 2) := by
    gcongr
  have hk : (0 : ℝ) ≤ (√(2 * π))⁻¹ := by positivity
  apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hexp hk) hcx hcosh

/-- **Riemann form of Lemma 3**: `mmse(R, s) ≥ 2h ∑_{k=1}^{N} (2π)^{-1/2} e^{-s/2}
e^{-(kh)²/2} sech(√s kh)`. -/
theorem mmse_rademacher_ge_riemann (s : ℝ) (hs : 0 ≤ s) {h : ℝ} (hh : 0 < h) (N : ℕ) :
    ENNReal.ofReal (2 * h * ∑ k ∈ Finset.range N, sechDensity s ((k + 1) * h)) ≤
      mmse rademacher s :=
  (lintegral_ge_riemann (by unfold sechDensity; fun_prop) (sechDensity_nonneg s)
    (sechDensity_even s) (sechDensity_antitone s) hh N).trans
    (mmse_rademacher_ge_lintegral_sech s hs)

end InfoTheory.PaperProofs.CantorMmseMidpoint
