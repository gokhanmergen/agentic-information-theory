import InfoTheory.Problems.GaussianErasureChannelDispersion
import InfoTheory.Known
import InfoTheory.Bridge.GaussianConverse

/-!
# Certificate for `InfoTheory.Problems.GaussianErasureChannelDispersion`

The frozen statement asks whether, for the memoryless Gaussian erasure channel
`Yᵢ = Hᵢ · (Xᵢ + Zᵢ)` (`Zᵢ ~ N(0, 1)`, `Hᵢ ~ Ber(1/2)` i.i.d.) under the quadratic block
power constraint `∑ᵢ x(m)ᵢ² ≤ n P` (`P > 0`) without peak-amplitude constraints, the
second-order backoff `(n C(P) - ln M*(n, P, ε)) / (√n · Q⁻¹(ε))` converges to
`√(V_shell(P))` for every `ε ∈ (0, 1/2)`.

## Certified (about exactly these objects)
* **Formula sanity.** `gecCapacity_pos` (`0 < C(P)` for `P > 0`) and `gecShellDispersion_pos`
  (`0 < V_shell(P)` for `P > 0`).
* **Error probability sanity.** `gecAvgError_nonneg`, `gecAvgError_le_one`, and
  `gecAvgError_one_eq_zero` (`M = 1` achieves zero error for every `n`, so the defining set of
  `gecLogMaxM n P ε` is nonempty).
* **Exact finite-blocklength converse.** `gec_code_converse`: every `(n, M)` code (`M ≥ 1`)
  with measurable decoder and per-codeword power `∑ᵢ x(m)ᵢ² ≤ n P` satisfies
  `(1 - gecAvgError n M enc dec) * Real.log M ≤ (n : ℝ) * gecCapacity P + 1`,
  proved by applying `Bridge.meta_converse_message_bound` conditioned on each erasure pattern
  `h : Fin n → Bool` against the matched product Gaussian reference law
  `⊗ᵢ N(0, 1 + P · 1_{h i})` and averaging over `h`.
* **Non-vacuity and capacity normalization of `gecLogMaxM`.** `gecLogMaxM_bddAbove`,
  `gecLogMaxM_nonneg`, and `gecLogMaxM_le`: for `P ≥ 0` and `0 ≤ ε < 1`,
  `0 ≤ gecLogMaxM n P ε ≤ (n * gecCapacity P + 1) / (1 - ε)`.
* **Quantile denominator positivity.** `stdNormalCDF_zero` (`Φ(0) = 1/2`) and `gaussQinv_pos`
  (`0 < Q⁻¹(ε)` for `0 < ε < 1/2`), confirming the denominator `√n · Q⁻¹(ε)` in `Statement`
  is strictly positive for all `n ≥ 1`.

## Not certified
* Second-order achievability (`limsup ≤ √V_shell(P)` via shell coding) and the open converse
  without peak-amplitude constraints (`Statement`).
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal NNReal

namespace InfoTheory.Known.Certificates.GaussianErasureChannelDispersion

open InfoTheory InfoTheory.Problems.GaussianErasureChannelDispersion

/-! ### 1. Capacity and shell dispersion positivity -/

theorem gecCapacity_pos {P : ℝ} (hP : 0 < P) : 0 < gecCapacity P := by
  unfold gecCapacity
  have hlog : 0 < Real.log (1 + P) := Real.log_pos (by linarith)
  positivity

theorem gecShellDispersion_pos {P : ℝ} (hP : 0 < P) : 0 < gecShellDispersion P := by
  unfold gecShellDispersion
  have h1 : 0 ≤ (Real.log (1 + P)) ^ 2 / 16 := by positivity
  have h2 : 0 < P * (P + 2) / (4 * (1 + P) ^ 2) := by positivity
  linarith

/-! ### 2. Error probability bounds and single-message feasibility -/

local instance (n : ℕ) : IsProbabilityMeasure (stdGaussN n) := by
  unfold stdGaussN; infer_instance

lemma stdGaussN_toReal_le_one (n : ℕ) (S : Set (Fin n → ℝ)) :
    (stdGaussN n S).toReal ≤ 1 := by
  calc (stdGaussN n S).toReal
      ≤ (stdGaussN n Set.univ).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ S))
    _ = 1 := by simp

theorem gecAvgError_nonneg (n M : ℕ) (enc : Fin M → Fin n → ℝ)
    (dec : (Fin n → ℝ) → Fin M) : 0 ≤ gecAvgError n M enc dec := by
  unfold gecAvgError
  split_ifs with hM
  · exact le_rfl
  · refine mul_nonneg (by positivity) ?_
    refine Finset.sum_nonneg (fun m _ => mul_nonneg (by positivity) ?_)
    exact Finset.sum_nonneg (fun h _ => ENNReal.toReal_nonneg)

theorem gecAvgError_le_one (n M : ℕ) (enc : Fin M → Fin n → ℝ)
    (dec : (Fin n → ℝ) → Fin M) : gecAvgError n M enc dec ≤ 1 := by
  unfold gecAvgError
  split_ifs with hM
  · exact zero_le_one
  · have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hM
    have hcardH : (Fintype.card (Fin n → Bool) : ℝ) = (2 : ℝ) ^ n := by
      simp [Fintype.card_pi]
    have hinner : ∀ m : Fin M,
        ((1 : ℝ) / (2 : ℝ) ^ n) *
          ∑ h : Fin n → Bool,
            (stdGaussN n { z : Fin n → ℝ | dec (gecOut (enc m) h z) ≠ m }).toReal ≤ 1 := by
      intro m
      calc ((1 : ℝ) / (2 : ℝ) ^ n) *
            ∑ h : Fin n → Bool,
              (stdGaussN n { z : Fin n → ℝ | dec (gecOut (enc m) h z) ≠ m }).toReal
          ≤ ((1 : ℝ) / (2 : ℝ) ^ n) * ∑ _h : Fin n → Bool, (1 : ℝ) := by
            gcongr with h
            exact stdGaussN_toReal_le_one n _
        _ = ((1 : ℝ) / (2 : ℝ) ^ n) * (2 : ℝ) ^ n := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcardH]
        _ = 1 := by
            rw [one_div_mul_cancel (by positivity)]
    calc ((1 : ℝ) / (M : ℝ)) *
          ∑ m : Fin M,
            ((1 : ℝ) / (2 : ℝ) ^ n) *
              ∑ h : Fin n → Bool,
                (stdGaussN n { z : Fin n → ℝ | dec (gecOut (enc m) h z) ≠ m }).toReal
        ≤ ((1 : ℝ) / (M : ℝ)) * ∑ _m : Fin M, (1 : ℝ) := by
          gcongr with m
          exact hinner m
      _ = ((1 : ℝ) / (M : ℝ)) * (M : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      _ = 1 := one_div_mul_cancel hMpos.ne'

theorem gecAvgError_one_eq_zero (n : ℕ) (enc : Fin 1 → Fin n → ℝ)
    (dec : (Fin n → ℝ) → Fin 1) : gecAvgError n 1 enc dec = 0 := by
  unfold gecAvgError
  simp only [one_ne_zero, ↓reduceIte]
  have hempty : ∀ (m : Fin 1) (h : Fin n → Bool),
      { z : Fin n → ℝ | dec (gecOut (enc m) h z) ≠ m } = ∅ := by
    intro m h
    ext z
    simp [Subsingleton.elim (dec (gecOut (enc m) h z)) m]
  simp [hempty]

theorem isGecCodeAchievable_one {n : ℕ} {P ε : ℝ} (hP : 0 ≤ P) (hε : 0 ≤ ε) :
    IsGecCodeAchievable n 1 P ε := by
  refine ⟨fun _ _ => 0, fun _ => 0, measurable_const, ?_, ?_⟩
  · intro m
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero]
    positivity
  · rw [gecAvgError_one_eq_zero]
    exact hε

/-! ### 3. Sharp finite-blocklength converse for the Gaussian erasure channel -/

/-- Exact indicator-sum involution over all binary erasure patterns `h : Fin n → Bool`:
    for every coordinate `i : Fin n` and weight `a : ℝ`,
    `∑ h : Fin n → Bool, (if h i then a else 0) = (2 : ℝ) ^ n / 2 * a`. -/
lemma sum_bool_indicator {n : ℕ} (i : Fin n) (a : ℝ) :
    ∑ h : Fin n → Bool, (if h i then a else 0) = ((2 : ℝ) ^ n / 2) * a := by
  classical
  let flip : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun h => Function.update h i (!h i)
      invFun := fun h => Function.update h i (!h i)
      left_inv := fun h => by
        ext j
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj]
      right_inv := fun h => by
        ext j
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj] }
  have hflip : ∑ h : Fin n → Bool, (if h i then a else 0) =
      ∑ h : Fin n → Bool, (if !h i then a else 0) := by
    conv_lhs => rw [← Equiv.sum_comp flip]
    refine Finset.sum_congr rfl (fun h _ => ?_)
    simp [flip]
  have hadd : (∑ h : Fin n → Bool, (if h i then a else 0)) +
      (∑ h : Fin n → Bool, (if !h i then a else 0)) = (2 : ℝ) ^ n * a := by
    rw [← Finset.sum_add_distrib]
    have hpt : ∀ h : Fin n → Bool,
        (if h i then a else 0) + (if !h i then a else 0) = a := by
      intro h; cases h i <;> simp
    simp_rw [hpt, Finset.sum_const, Finset.card_univ, Fintype.card_pi]
    simp [nsmul_eq_mul]
  linarith

/-- Per-erasure-pattern reference law `Q_h = ⊗ᵢ N(0, 1 + P · 1_{h i})` on `ℝⁿ`. -/
noncomputable def gecRefLaw {n : ℕ} (P : ℝ) (h : Fin n → Bool) : Measure (Fin n → ℝ) :=
  Measure.pi (fun i : Fin n => gaussianReal 0 (if h i then (1 + P).toNNReal else 1))

local instance {n : ℕ} (P : ℝ) (h : Fin n → Bool) : IsProbabilityMeasure (gecRefLaw P h) := by
  unfold gecRefLaw; infer_instance

/-- Per-erasure-pattern block log-likelihood ratio against `gecRefLaw P h`. -/
noncomputable def gecBlockLLR {n : ℕ} (P : ℝ) (h : Fin n → Bool)
    (x y : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, if h i then Known.GaussianChannel.awgnLetterLLR 1 (1 + P) (x i) (y i) else 0

lemma measurable_gecBlockLLR {n : ℕ} (P : ℝ) (h : Fin n → Bool) (x : Fin n → ℝ) :
    Measurable (gecBlockLLR P h x) := by
  unfold gecBlockLLR
  refine Finset.measurable_sum _ (fun i _ => ?_)
  by_cases hi : h i
  · simp only [hi]
    exact (Known.GaussianChannel.measurable_awgnLetterLLR 1 (1 + P) (x i)).comp
      (measurable_pi_apply i)
  · simp only [hi]
    exact measurable_const

/-- Block change of measure conditioned on erasure pattern `h`:
    `Q_h = P_{x_h}.withDensity (exp (-L_{P, h, x}))` where `x_h i = if h i then x i else 0`. -/
lemma gecRefLaw_eq_withDensity {n : ℕ} {P : ℝ} (hP : 0 ≤ P) (h : Fin n → Bool)
    (x : Fin n → ℝ) :
    gecRefLaw P h =
      (awgnBlockLaw n 1 (fun i => if h i then x i else 0)).withDensity
        (fun y => ENNReal.ofReal (Real.exp (-gecBlockLLR P h x y))) := by
  have hS : 0 < 1 + P := by linarith
  unfold gecRefLaw
  refine Measure.pi_eq (fun s hs => ?_)
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  let g1 : Fin n → ℝ → ℝ≥0∞ := fun i t =>
    if h i then ENNReal.ofReal (Real.exp (-Known.GaussianChannel.awgnLetterLLR 1 (1 + P) (x i) t))
    else 1
  have hpt : ∀ y : Fin n → ℝ,
      (Set.univ.pi s).indicator (fun y => ENNReal.ofReal (Real.exp (-gecBlockLLR P h x y))) y =
        ∏ i : Fin n, (s i).indicator (g1 i) (y i) := by
    intro y
    by_cases hy : y ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hy]
      have hy' : ∀ i, y i ∈ s i := fun i => hy i (Set.mem_univ i)
      simp only [Set.indicator_of_mem (hy' _)]
      unfold gecBlockLLR
      rw [← Finset.sum_neg_distrib, Real.exp_sum,
        ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le)]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      dsimp only [g1]
      by_cases hi : h i
      · simp [hi]
      · simp [hi]
    · rw [Set.indicator_of_notMem hy]
      simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hy
      obtain ⟨i, hi⟩ := hy
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
  simp_rw [hpt]
  let g : Fin n → ℝ → ℝ≥0∞ := fun i => (s i).indicator (g1 i)
  have hmeas : ∀ i, Measurable (g i) := by
    intro i
    refine Measurable.indicator ?_ (hs i)
    dsimp only [g1]
    by_cases hi : h i
    · simp only [hi]
      exact (Known.GaussianChannel.measurable_awgnLetterLLR 1 (1 + P) (x i)).neg.exp.ennreal_ofReal
    · simp only [hi]
      exact measurable_const
  let μ : Fin n → Measure ℝ := fun i => gaussianReal (if h i then x i else 0) (1 : ℝ).toNNReal
  have hP_eq : awgnBlockLaw n 1 (fun i => if h i then x i else 0) = Measure.pi μ := rfl
  rw [hP_eq]
  have : ∀ i, IsProbabilityMeasure (μ i) := fun i => by dsimp only [μ]; infer_instance
  have hind : iIndepFun (fun i (ω : Fin n → ℝ) => g i (ω i)) (Measure.pi μ) :=
    iIndepFun_pi (μ := μ) (X := g) (fun i => (hmeas i).aemeasurable)
  have key := lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hind
    (fun i => (hmeas i).comp (measurable_pi_apply i))
  refine key.trans ?_
  refine Finset.prod_congr rfl (fun i _ => ?_)
  have hmp : MeasurePreserving (fun ω : Fin n → ℝ => ω i) (Measure.pi μ) (μ i) :=
    measurePreserving_eval μ i
  rw [hmp.lintegral_comp (hmeas i)]
  dsimp only [g, g1, μ]
  rw [lintegral_indicator (hs i)]
  by_cases hi : h i
  · simp only [hi, ↓reduceIte]
    exact Known.GaussianChannel.setLIntegral_exp_neg_awgnLetterLLR one_pos hS (x i) (hs i)
  · simp [hi]

lemma integrable_gecBlockLLR {n : ℕ} {P : ℝ} (hP : 0 ≤ P) (h : Fin n → Bool) (x : Fin n → ℝ) :
    Integrable (gecBlockLLR P h x)
      (awgnBlockLaw n 1 (fun i => if h i then x i else 0)) := by
  have hS : 0 < 1 + P := by linarith
  let μ : Fin n → Measure ℝ := fun i => gaussianReal (if h i then x i else 0) (1 : ℝ).toNNReal
  have : ∀ i, IsProbabilityMeasure (μ i) := fun i => by dsimp only [μ]; infer_instance
  change Integrable (gecBlockLLR P h x) (Measure.pi μ)
  unfold gecBlockLLR
  refine integrable_finsetSum _ (fun i _ => ?_)
  by_cases hi : h i
  · simp only [hi]
    have hmp : MeasurePreserving (fun y : Fin n → ℝ => y i) (Measure.pi μ) (μ i) :=
      measurePreserving_eval μ i
    have hint1 : Integrable (Known.GaussianChannel.awgnLetterLLR 1 (1 + P) (x i)) (μ i) := by
      dsimp only [μ]; simp only [hi]
      exact Known.GaussianChannel.integrable_awgnLetterLLR one_pos hS (x i)
    exact hmp.integrable_comp_of_integrable hint1
  · simp only [hi]
    exact integrable_zero _ _ _

lemma integral_gecBlockLLR {n : ℕ} {P : ℝ} (hP : 0 ≤ P) (h : Fin n → Bool) (x : Fin n → ℝ) :
    ∫ y, gecBlockLLR P h x y ∂(awgnBlockLaw n 1 (fun i => if h i then x i else 0)) =
      ∑ i : Fin n,
        if h i then (1 / 2 : ℝ) * Real.log (1 + P) + ((x i) ^ 2 - P) / (2 * (1 + P)) else 0 := by
  have hS : 0 < 1 + P := by linarith
  let μ : Fin n → Measure ℝ := fun i => gaussianReal (if h i then x i else 0) (1 : ℝ).toNNReal
  have : ∀ i, IsProbabilityMeasure (μ i) := fun i => by dsimp only [μ]; infer_instance
  change ∫ y, gecBlockLLR P h x y ∂(Measure.pi μ) = _
  unfold gecBlockLLR
  rw [integral_finsetSum _ (fun i _ => ?_)]
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases hi : h i
    · simp only [hi, ↓reduceIte]
      rw [integral_comp_eval (μ := μ)
        (Known.GaussianChannel.measurable_awgnLetterLLR 1 (1 + P) (x i)).aestronglyMeasurable]
      have hμi : μ i = gaussianReal (x i) (1 : ℝ).toNNReal := by simp [μ, hi]
      rw [hμi, Known.GaussianChannel.integral_awgnLetterLLR one_pos hS (x i), div_one]
      have hden : (2 : ℝ) * (1 + P) ≠ 0 := by linarith
      rw [show (1 / 2 : ℝ) * Real.log (1 + P) - 1 / 2 + ((x i) ^ 2 + 1) / (2 * (1 + P)) =
          (1 / 2 : ℝ) * Real.log (1 + P) + ((x i) ^ 2 - P) / (2 * (1 + P)) by
        have hsub : ((x i) ^ 2 + 1) / (2 * (1 + P)) - 1 / 2 =
            ((x i) ^ 2 - P) / (2 * (1 + P)) := by
          rw [div_sub_div _ _ hden two_ne_zero]
          have h1 : ((x i) ^ 2 + 1) * 2 - 2 * (1 + P) * 1 = ((x i) ^ 2 - P) * 2 := by ring
          rw [h1, mul_div_mul_right _ _ two_ne_zero]
        linarith]
    · simp only [hi, Bool.false_eq_true, ↓reduceIte, integral_zero]
  · by_cases hi : h i
    · simp only [hi]
      have hmp : MeasurePreserving (fun y : Fin n → ℝ => y i) (Measure.pi μ) (μ i) :=
        measurePreserving_eval μ i
      have hint1 : Integrable (Known.GaussianChannel.awgnLetterLLR 1 (1 + P) (x i)) (μ i) := by
        dsimp only [μ]; simp only [hi]
        exact Known.GaussianChannel.integrable_awgnLetterLLR one_pos hS (x i)
      exact hmp.integrable_comp_of_integrable hint1
    · simp only [hi]
      exact integrable_zero _ _ _

/-- **Sharp finite-blocklength converse for the Gaussian erasure channel**:
    for every `P ≥ 0`, `M ≥ 1`, measurable decoder `dec`, and encoder `enc` satisfying
    `∑ᵢ x(m)ᵢ² ≤ n P`,
    `(1 - gecAvgError n M enc dec) * Real.log M ≤ (n : ℝ) * gecCapacity P + 1`. -/
theorem gec_code_converse {n M : ℕ} {P : ℝ} (hP : 0 ≤ P) (hM : 1 ≤ M)
    (enc : Fin M → Fin n → ℝ) (dec : (Fin n → ℝ) → Fin M)
    (hdec : Measurable dec)
    (hpow : ∀ m : Fin M, ∑ i : Fin n, (enc m i) ^ 2 ≤ (n : ℝ) * P) :
    (1 - gecAvgError n M enc dec) * Real.log (M : ℝ) ≤
      (n : ℝ) * gecCapacity P + 1 := by
  have hM0 : M ≠ 0 := by omega
  have hMr : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hMpos : (0 : ℝ) < (M : ℝ) := by linarith
  -- Per erasure pattern `h`, apply meta-converse to the masked AWGN code `C_h`.
  have hpattern : ∀ h : Fin n → Bool,
      ((1 : ℝ) / (M : ℝ)) *
        ∑ m : Fin M,
          (1 - (stdGaussN n { z : Fin n → ℝ | dec (gecOut (enc m) h z) ≠ m }).toReal) *
            Real.log (M : ℝ) - 1 ≤
      ((1 : ℝ) / (M : ℝ)) *
        ∑ m : Fin M,
          ∑ i : Fin n,
            if h i then (1 / 2 : ℝ) * Real.log (1 + P) + ((enc m i) ^ 2 - P) / (2 * (1 + P))
            else 0 := by
    intro h
    let C : AwgnCode n M :=
      { encoder := fun m i => if h i then enc m i else 0
        decoder := fun y => dec (fun i => if h i then y i else 0)
        measurable_decoder := hdec.comp (measurable_pi_iff.mpr (fun i => by
          by_cases hi : h i
          · simp only [hi]; exact measurable_pi_apply i
          · simp only [hi]; exact measurable_const)) }
    set Q := gecRefLaw P h with hQdef
    have hmsg : ∀ m : Fin M,
        (1 - (stdGaussN n { z : Fin n → ℝ | dec (gecOut (enc m) h z) ≠ m }).toReal) *
            Real.log (M : ℝ) -
          ((M : ℝ) - 1) * Q.real (C.decoder ⁻¹' {m}) ≤
        ∑ i : Fin n,
          if h i then (1 / 2 : ℝ) * Real.log (1 + P) + ((enc m i) ^ 2 - P) / (2 * (1 + P))
          else 0 := by
      intro m
      have hA : MeasurableSet (C.decoder ⁻¹' {m}) :=
        Known.GaussianChannel.measurableSet_decoder_preimage C m
      have hPm : awgnBlockLaw n 1 (C.encoder m) =
          awgnBlockLaw n 1 (fun i => if h i then enc m i else 0) := rfl
      have hmeta := Bridge.meta_converse_message_bound
        (awgnBlockLaw n 1 (C.encoder m)) Q (gecBlockLLR P h (enc m))
        (measurable_gecBlockLLR P h (enc m))
        (integrable_gecBlockLLR hP h (enc m))
        (gecRefLaw_eq_withDensity hP h (enc m)) hA hMr
      rw [integral_gecBlockLLR hP h (enc m)] at hmeta
      have herr_eq : stdGaussN n { z : Fin n → ℝ | dec (gecOut (enc m) h z) ≠ m } =
          awgnErrorProb C 1 m := by
        have hnoise : stdGaussN n = awgnNoise n 1 := by
          unfold stdGaussN awgnNoise
          simp
        rw [hnoise, awgnErrorProb]
        congr 1
        ext z
        have hout : gecOut (enc m) h z = fun i => if h i then (C.encoder m + z) i else 0 := by
          ext i; dsimp only [gecOut, C, Pi.add_apply]; by_cases hi : h i <;> simp [hi]
        simp only [Set.mem_ofPred_eq, C, hout]
      have hsucc : (awgnBlockLaw n 1 (C.encoder m)).real (C.decoder ⁻¹' {m}) =
          1 - (awgnErrorProb C 1 m).toReal := by
        have hadd := Known.GaussianChannel.awgnErrorProb_add_success C 1 m
        have hne : awgnErrorProb C 1 m ≠ ⊤ :=
          ne_top_of_le_ne_top ENNReal.one_ne_top (Known.GaussianChannel.awgnErrorProb_le_one C 1 m)
        rw [measureReal_def]
        have h' := congrArg ENNReal.toReal hadd
        rw [ENNReal.toReal_add hne (measure_ne_top _ _), ENNReal.toReal_one] at h'
        linarith
      rw [hsucc, ← herr_eq] at hmeta
      exact hmeta
    have hsumQ : ∑ m : Fin M, Q.real (C.decoder ⁻¹' {m}) = 1 := by
      simp only [measureReal_def]
      rw [← ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _),
        Known.GaussianChannel.sum_measure_decoder_preimage C Q, ENNReal.toReal_one]
    have hsum := Finset.sum_le_sum (fun m (_ : m ∈ Finset.univ) => hmsg m)
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsumQ, mul_one] at hsum
    have hdiv := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (M : ℝ))
    have hM1 : ((1 : ℝ) / (M : ℝ)) * ((M : ℝ) - 1) ≤ 1 := by
      rw [one_div_mul_eq_div, div_le_one hMpos]
      linarith
    have hsub_mul :
        ((1 : ℝ) / (M : ℝ)) *
          ((∑ m : Fin M,
            (1 - (stdGaussN n { z : Fin n → ℝ | dec (gecOut (enc m) h z) ≠ m }).toReal) *
              Real.log (M : ℝ)) - ((M : ℝ) - 1)) =
        ((1 : ℝ) / (M : ℝ)) *
          (∑ m : Fin M,
            (1 - (stdGaussN n { z : Fin n → ℝ | dec (gecOut (enc m) h z) ≠ m }).toReal) *
              Real.log (M : ℝ)) - ((1 : ℝ) / (M : ℝ)) * ((M : ℝ) - 1) := by ring
    linarith
  -- Average `hpattern` uniformly over all `2^n` erasure patterns `h : Fin n → Bool`.
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hcardH : (Fintype.card (Fin n → Bool) : ℝ) = (2 : ℝ) ^ n := by
    simp [Fintype.card_pi]
  have havg := mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (fun h (_ : h ∈ Finset.univ) => hpattern h))
    (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (2 : ℝ) ^ n)
  -- Simplify LHS to `(1 - gecAvgError n M enc dec) * Real.log M - 1`
  have hlhs :
      ((1 : ℝ) / (2 : ℝ) ^ n) *
        ∑ h : Fin n → Bool,
          (((1 : ℝ) / (M : ℝ)) *
            ∑ m : Fin M,
              (1 - (stdGaussN n { z : Fin n → ℝ | dec (gecOut (enc m) h z) ≠ m }).toReal) *
                Real.log (M : ℝ) - 1) =
      (1 - gecAvgError n M enc dec) * Real.log (M : ℝ) - 1 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      hcardH, mul_sub, one_div_mul_cancel h2n.ne']
    congr 1
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hinner : ∀ m : Fin M,
        ∑ h : Fin n → Bool,
          (1 - (stdGaussN n { z : Fin n → ℝ | dec (gecOut (enc m) h z) ≠ m }).toReal) *
            Real.log (M : ℝ) =
        ((2 : ℝ) ^ n -
          ∑ h : Fin n → Bool,
            (stdGaussN n { z : Fin n → ℝ | dec (gecOut (enc m) h z) ≠ m }).toReal) *
          Real.log (M : ℝ) := by
      intro m
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one, hcardH]
    simp_rw [hinner, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    unfold gecAvgError
    simp only [hM0, ↓reduceIte]
    simp_rw [← Finset.mul_sum]
    set S : ℝ := ∑ m : Fin M, ∑ h : Fin n → Bool,
      (stdGaussN n { z : Fin n → ℝ | dec (gecOut (enc m) h z) ≠ m }).toReal
    have h1 : (1 : ℝ) / (2 : ℝ) ^ n * ((1 : ℝ) / (M : ℝ) * ((M : ℝ) * (2 : ℝ) ^ n)) = 1 := by
      rw [show (1 : ℝ) / (M : ℝ) * ((M : ℝ) * (2 : ℝ) ^ n) =
        ((1 : ℝ) / (M : ℝ) * (M : ℝ)) * (2 : ℝ) ^ n by ring,
        one_div_mul_cancel hMpos.ne', one_mul, one_div_mul_cancel h2n.ne']
    have h2 : (1 : ℝ) / (2 : ℝ) ^ n * ((1 : ℝ) / (M : ℝ) * S) =
        (1 : ℝ) / (M : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ n * S) := by ring
    calc (1 : ℝ) / (2 : ℝ) ^ n * ((1 : ℝ) / (M : ℝ) * (((M : ℝ) * (2 : ℝ) ^ n - S) * Real.log (M : ℝ)))
        = ((1 : ℝ) / (2 : ℝ) ^ n * ((1 : ℝ) / (M : ℝ) * ((M : ℝ) * (2 : ℝ) ^ n)) -
            (1 : ℝ) / (2 : ℝ) ^ n * ((1 : ℝ) / (M : ℝ) * S)) * Real.log (M : ℝ) := by ring
      _ = (1 - (1 : ℝ) / (M : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ n * S)) * Real.log (M : ℝ) := by
          rw [h1, h2]
  -- Simplify RHS using `sum_bool_indicator` and the power constraint `hpow`
  have hrhs :
      ((1 : ℝ) / (2 : ℝ) ^ n) *
        ∑ h : Fin n → Bool,
          ((1 : ℝ) / (M : ℝ)) *
            ∑ m : Fin M,
              ∑ i : Fin n,
                (if h i then (1 / 2 : ℝ) * Real.log (1 + P) + ((enc m i) ^ 2 - P) / (2 * (1 + P))
                 else 0) ≤
      (n : ℝ) * gecCapacity P := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hperM : ∀ m : Fin M,
        ∑ h : Fin n → Bool,
          ∑ i : Fin n,
            (if h i then (1 / 2 : ℝ) * Real.log (1 + P) + ((enc m i) ^ 2 - P) / (2 * (1 + P))
             else 0) ≤
        (2 : ℝ) ^ n * ((n : ℝ) * gecCapacity P) := by
      intro m
      rw [Finset.sum_comm]
      simp_rw [sum_bool_indicator]
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hnonpos : ((∑ i : Fin n, (enc m i) ^ 2) - (n : ℝ) * P) / (2 * (1 + P)) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith [hpow m]) (by linarith)
      have hle : ((2 : ℝ) ^ n / 2) *
          ((n : ℝ) * ((1 / 2 : ℝ) * Real.log (1 + P)) +
            ((∑ i : Fin n, (enc m i) ^ 2) - (n : ℝ) * P) / (2 * (1 + P))) ≤
          ((2 : ℝ) ^ n / 2) * ((n : ℝ) * ((1 / 2 : ℝ) * Real.log (1 + P))) := by
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      unfold gecCapacity
      linarith
    calc ((1 : ℝ) / (2 : ℝ) ^ n) *
          (((1 : ℝ) / (M : ℝ)) *
            ∑ m : Fin M,
              ∑ h : Fin n → Bool,
                ∑ i : Fin n,
                  if h i then (1 / 2 : ℝ) * Real.log (1 + P) +
                    ((enc m i) ^ 2 - P) / (2 * (1 + P))
                  else 0)
        ≤ ((1 : ℝ) / (2 : ℝ) ^ n) *
            (((1 : ℝ) / (M : ℝ)) *
              ∑ _m : Fin M, ((2 : ℝ) ^ n * ((n : ℝ) * gecCapacity P))) := by
          gcongr with m
          exact hperM m
      _ = (n : ℝ) * gecCapacity P := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [show (1 : ℝ) / (2 : ℝ) ^ n * ((1 : ℝ) / (M : ℝ) *
              ((M : ℝ) * ((2 : ℝ) ^ n * ((n : ℝ) * gecCapacity P)))) =
            ((1 : ℝ) / (2 : ℝ) ^ n * (2 : ℝ) ^ n) * (((1 : ℝ) / (M : ℝ) * (M : ℝ)) *
              ((n : ℝ) * gecCapacity P)) by ring,
            one_div_mul_cancel h2n.ne', one_div_mul_cancel hMpos.ne', one_mul, one_mul]
  linarith

/-! ### 4. Boundedness and non-vacuity of `gecLogMaxM` -/

theorem gecLogMaxM_bddAbove {n : ℕ} {P ε : ℝ} (hP : 0 ≤ P) (hε1 : ε < 1) :
    BddAbove { r : ℝ | ∃ M : ℕ, 1 ≤ M ∧ IsGecCodeAchievable n M P ε ∧ r = Real.log (M : ℝ) } := by
  refine ⟨((n : ℝ) * gecCapacity P + 1) / (1 - ε), ?_⟩
  rintro r ⟨M, hM, ⟨enc, dec, hdec, hpow, herr⟩, rfl⟩
  have hconv := gec_code_converse hP hM enc dec hdec hpow
  have hlog0 : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM)
  have h1 : (1 - ε) * Real.log (M : ℝ) ≤ (1 - gecAvgError n M enc dec) * Real.log (M : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) hlog0
  exact (le_div_iff₀ (by linarith)).mpr (by linarith)

theorem gecLogMaxM_le {n : ℕ} {P ε : ℝ} (hP : 0 ≤ P) (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    gecLogMaxM n P ε ≤ ((n : ℝ) * gecCapacity P + 1) / (1 - ε) := by
  unfold gecLogMaxM
  refine csSup_le ⟨0, ⟨1, le_rfl, isGecCodeAchievable_one hP hε0, by simp⟩⟩ ?_
  rintro r ⟨M, hM, ⟨enc, dec, hdec, hpow, herr⟩, rfl⟩
  have hconv := gec_code_converse hP hM enc dec hdec hpow
  have hlog0 : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM)
  have h1 : (1 - ε) * Real.log (M : ℝ) ≤ (1 - gecAvgError n M enc dec) * Real.log (M : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) hlog0
  exact (le_div_iff₀ (by linarith)).mpr (by linarith)

theorem gecLogMaxM_nonneg {n : ℕ} {P ε : ℝ} (hP : 0 ≤ P) (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    0 ≤ gecLogMaxM n P ε := by
  unfold gecLogMaxM
  exact le_csSup (gecLogMaxM_bddAbove hP hε1) ⟨1, le_rfl, isGecCodeAchievable_one hP hε0, by simp⟩

/-! ### 5. Positivity of `gaussQinv ε` for `0 < ε < 1/2` -/

lemma stdNormalCDF_zero : stdNormalCDF 0 = 1 / 2 := by
  unfold stdNormalCDF
  have hsym : gaussianReal 0 1 (Set.Iic 0) = gaussianReal 0 1 (Set.Ici 0) := by
    have hneg : (gaussianReal (0 : ℝ) 1).map Neg.neg = gaussianReal 0 1 := by
      simpa using (gaussianReal_map_neg (μ := (0 : ℝ)) (v := 1))
    have hpre : Neg.neg ⁻¹' Set.Ici (0 : ℝ) = Set.Iic (0 : ℝ) := by
      ext x; simp
    conv_rhs => rw [← hneg]
    rw [Measure.map_apply measurable_neg measurableSet_Ici, hpre]
  have hzero : gaussianReal (0 : ℝ) 1 {0} = 0 := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ (measurableSet_singleton 0)]
    simp
  have hunion : Set.Iic (0 : ℝ) ∪ Set.Ici (0 : ℝ) = Set.univ := by
    ext x; simp
  have hinter : Set.Iic (0 : ℝ) ∩ Set.Ici (0 : ℝ) = {0} := by
    ext x; simp [le_antisymm_iff]
  have hadd := measure_union_add_inter (μ := gaussianReal (0 : ℝ) 1)
    (s := Set.Iic (0 : ℝ)) (t := Set.Ici (0 : ℝ)) measurableSet_Ici
  rw [hunion, hinter, hzero, add_zero, measure_univ, ← hsym] at hadd
  have hne : gaussianReal (0 : ℝ) 1 (Set.Iic 0) ≠ ⊤ := measure_ne_top _ _
  have hreal := congrArg ENNReal.toReal hadd
  rw [ENNReal.toReal_add hne hne, ENNReal.toReal_one] at hreal
  linarith

lemma stdNormalCDF_mono : Monotone stdNormalCDF := by
  intro a b hab
  unfold stdNormalCDF
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.Iic_subset_Iic.mpr hab))

lemma stdNormalCDF_le_half_add {s : ℝ} (hs : 0 ≤ s) :
    stdNormalCDF s ≤ 1 / 2 + s := by
  have hunion : Set.Iic s = Set.Iic 0 ∪ Set.Ioc 0 s := (Set.Iic_union_Ioc_eq_Iic hs).symm
  have hdisj : Disjoint (Set.Iic (0 : ℝ)) (Set.Ioc 0 s) := Set.Iic_disjoint_Ioc le_rfl
  have hsplit : gaussianReal (0 : ℝ) 1 (Set.Iic s) =
      gaussianReal 0 1 (Set.Iic 0) + gaussianReal 0 1 (Set.Ioc 0 s) := by
    rw [hunion, measure_union hdisj measurableSet_Ioc]
  have hpdf_le_one : ∀ x : ℝ, gaussianPDF (0 : ℝ) 1 x ≤ 1 := by
    intro x
    rw [gaussianPDF_def]
    refine ENNReal.ofReal_le_one.mpr ?_
    rw [gaussianPDFReal_def]
    have h2pi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
    have hsqrt : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi * (1 : ℝ≥0)) := by
      simp only [NNReal.coe_one, mul_one]
      exact Real.one_le_sqrt.mpr h2pi
    have hinv : (Real.sqrt (2 * Real.pi * (1 : ℝ≥0)))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ hsqrt
    have hexp : Real.exp (-(x - 0) ^ 2 / (2 * (1 : ℝ≥0))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by
        simp only [NNReal.coe_one, mul_one, sub_zero]
        have : 0 ≤ x ^ 2 := sq_nonneg x
        linarith)
    have hexp0 : 0 ≤ Real.exp (-(x - 0) ^ 2 / (2 * (1 : ℝ≥0))) := (Real.exp_pos _).le
    nlinarith
  have hioc : gaussianReal (0 : ℝ) 1 (Set.Ioc 0 s) ≤ ENNReal.ofReal s := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ measurableSet_Ioc]
    calc ∫⁻ x in Set.Ioc 0 s, gaussianPDF 0 1 x
        ≤ ∫⁻ _ in Set.Ioc 0 s, (1 : ℝ≥0∞) :=
          setLIntegral_mono' measurableSet_Ioc (fun x _ => hpdf_le_one x)
      _ = volume (Set.Ioc 0 s) := setLIntegral_one (Set.Ioc 0 s)
      _ = ENNReal.ofReal s := by rw [Real.volume_Ioc, sub_zero]
  have hreal : stdNormalCDF s = stdNormalCDF 0 + (gaussianReal (0 : ℝ) 1 (Set.Ioc 0 s)).toReal := by
    unfold stdNormalCDF
    rw [hsplit, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  rw [hreal, stdNormalCDF_zero]
  have hle : (gaussianReal (0 : ℝ) 1 (Set.Ioc 0 s)).toReal ≤ s :=
    ENNReal.toReal_le_of_le_ofReal hs hioc
  linarith

/-- For every `ε ∈ (0, 1/2)`, the inverse Gaussian tail satisfies `0 < gaussQinv ε`. -/
theorem gaussQinv_pos {ε : ℝ} (hε0 : 0 < ε) (hεhalf : ε < 1 / 2) :
    0 < gaussQinv ε := by
  have hnonempty : { s : ℝ | 1 - ε ≤ stdNormalCDF s }.Nonempty := by
    have htend : Tendsto (fun n : ℕ => gaussianReal (0 : ℝ) 1 (Set.Iic (n : ℝ)))
        atTop (nhds (gaussianReal (0 : ℝ) 1 (⋃ n : ℕ, Set.Iic (n : ℝ)))) :=
      tendsto_measure_iUnion_atTop (fun a b hab => Set.Iic_subset_Iic.mpr (by exact_mod_cast hab))
    have hunion : (⋃ n : ℕ, Set.Iic (n : ℝ)) = Set.univ := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_Iic, Set.mem_univ, iff_true]
      exact exists_nat_ge x
    rw [hunion, measure_univ] at htend
    have htend_real : Tendsto (fun n : ℕ => stdNormalCDF (n : ℝ)) atTop (nhds 1) := by
      have h := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp htend
      simpa only [Function.comp_def, ENNReal.toReal_one, stdNormalCDF] using h
    have hev := (tendsto_order.mp htend_real).1 (1 - ε) (by linarith)
    obtain ⟨N, hN⟩ := hev.exists
    exact ⟨(N : ℝ), hN.le⟩
  have hlb : ∀ s ∈ { s : ℝ | 1 - ε ≤ stdNormalCDF s }, 1 / 2 - ε ≤ s := by
    intro s hs
    simp only [Set.mem_ofPred_eq] at hs
    by_cases hs0 : 0 ≤ s
    · linarith [stdNormalCDF_le_half_add hs0]
    · have hlt : stdNormalCDF s ≤ 1 / 2 := by
        rw [← stdNormalCDF_zero]
        exact stdNormalCDF_mono (le_of_not_ge hs0)
      linarith
  have hge : 1 / 2 - ε ≤ gaussQinv ε := le_csInf hnonempty hlb
  linarith

end InfoTheory.Known.Certificates.GaussianErasureChannelDispersion
