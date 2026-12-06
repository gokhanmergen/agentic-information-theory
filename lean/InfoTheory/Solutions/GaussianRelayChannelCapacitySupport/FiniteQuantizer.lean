import InfoTheory.Known.GaussianAchievability
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

open Filter MeasureTheory
open scoped BigOperators Topology ENNReal

namespace InfoTheory.Solutions.GaussianRelayChannelCapacitySupport

open InfoTheory.Known.GaussianAchievability
  (qCard qIdx qVal qRound measurable_qIdx measurable_qRound tendsto_qRound mutualInfo_ge_dv)

abbrev GridBin (k : ℕ) := Option (Fin (qCard k) × Fin (qCard k))

instance (k : ℕ) : MeasurableSpace (GridBin k) := ⊤

instance (k : ℕ) : DiscreteMeasurableSpace (GridBin k) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

noncomputable def gridIndex (k : ℕ) (y : ℝ × ℝ) : GridBin k :=
  if |y.1| ≤ k ∧ |y.2| ≤ k then some (qIdx k y.1, qIdx k y.2) else none

noncomputable def gridValue (k : ℕ) (b : GridBin k) : ℝ × ℝ :=
  b.elim (0,0) (fun j => (qVal k j.1, qVal k j.2))

theorem measurable_gridIndex (k : ℕ) : Measurable (gridIndex k) := by
  unfold gridIndex
  apply Measurable.ite
  · exact (measurableSet_le (by fun_prop : Measurable fun y : ℝ × ℝ => |y.1|) measurable_const).inter
      (measurableSet_le (by fun_prop : Measurable fun y : ℝ × ℝ => |y.2|) measurable_const)
  · exact (Measurable.of_discrete (f := Option.some)).comp
      (((measurable_qIdx k).comp measurable_fst).prodMk ((measurable_qIdx k).comp measurable_snd))
  · exact measurable_const

theorem tendsto_grid (y : ℝ × ℝ) :
    Tendsto (fun k => gridValue k (gridIndex k y)) atTop (𝓝 y) := by
  have hbound (x : ℝ) : ∀ᶠ k : ℕ in atTop, |x| ≤ (k : ℝ) :=
    (tendsto_atTop.1 tendsto_natCast_atTop_atTop) |x|
  apply Tendsto.congr' _ ((tendsto_qRound (x := y.1) tendsto_const_nhds).prodMk_nhds
    (tendsto_qRound (x := y.2) tendsto_const_nhds))
  filter_upwards [hbound y.1, hbound y.2] with k hk hl
  simp [gridIndex, gridValue, hk, hl, qRound]

open Classical in
/-- The exact destination law of the finite quantized channel. -/
noncomputable def quantizedDMC {Ω β : Type*} [MeasurableSpace Ω] [Fintype β]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    (μ : Bool → Measure Ω) [∀ b, IsProbabilityMeasure (μ b)] (q : Ω → β) (hq : Measurable q) :
    DMC Bool β where
  trans b j := ((μ b).map q).real {j}
  nonneg _ _ := ENNReal.toReal_nonneg
  sum_one b := by
    haveI : IsProbabilityMeasure ((μ b).map q) := (Measure.isProbabilityMeasure_map_iff hq.aemeasurable).2 inferInstance
    simp_rw [measureReal_def]
    rw [← ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
    rw [← measure_biUnion_finset (fun i _ j _ h => Set.disjoint_singleton.mpr h)
      (fun _ _ => measurableSet_singleton _)]
    rw [show (⋃ j ∈ (Finset.univ : Finset β), ({j} : Set β)) = Set.univ by ext x; simp,
      measure_univ, ENNReal.toReal_one]

private theorem quantized_expectation {Ω β : Type*} [MeasurableSpace Ω] [Fintype β]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    (μ : Bool → Measure Ω) [∀ b, IsProbabilityMeasure (μ b)] (q : Ω → β) (hq : Measurable q)
    (b : Bool) (g : β → ℝ) :
    (∑ j, (quantizedDMC μ q hq).trans b j * g j) = ∫ y, g (q y) ∂(μ b) := by
  haveI : IsProbabilityMeasure ((μ b).map q) := (Measure.isProbabilityMeasure_map_iff hq.aemeasurable).2 inferInstance
  rw [← integral_map hq.aemeasurable (Measurable.of_discrete (f := g)).aestronglyMeasurable,
    integral_fintype Integrable.of_finite]
  rfl

private theorem grid_integral_converges (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ]
    {f : ℝ × ℝ → ℝ} (hf : Continuous f) {C : ℝ} (hC : ∀ y, |f y| ≤ C) :
    Tendsto (fun k => ∫ y, f (gridValue k (gridIndex k y)) ∂μ) atTop (𝓝 (∫ y, f y ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => C)
  · intro k
    exact (hf.measurable.comp ((Measurable.of_discrete (f := gridValue k)).comp
      (measurable_gridIndex k))).aestronglyMeasurable
  · exact integrable_const _
  · intro k
    exact ae_of_all _ (fun y => by simpa only [Real.norm_eq_abs] using hC (gridValue k (gridIndex k y)))
  · exact ae_of_all _ (fun y => (hf.continuousAt (x := y)).tendsto.comp (tendsto_grid y))

/-- A bounded continuous variational test gives a finite Gaussian grid
whose information exceeds the requested energy threshold. -/
theorem exists_grid_of_variational_test
    (μ : Bool → Measure (ℝ × ℝ)) [∀ b, IsProbabilityMeasure (μ b)]
    {f : ℝ × ℝ → ℝ} (hf : Continuous f) {C p E : ℝ} (hp : 0 < p) (hp₁ : p < 1)
    (hC : ∀ y, 0 ≤ f y ∧ f y ≤ C)
    (hexp : (1 - p) * (∫ y, Real.exp (f y) ∂(μ false)) +
      p * (∫ y, Real.exp (f y) ∂(μ true)) ≤ 2)
    (hgain : E < p * ((∫ y, f y ∂(μ true)) - 1)) :
    ∃ k : ℕ, E < (quantizedDMC μ (gridIndex k) (measurable_gridIndex k)).mutualInfo
        (ProbDist.bernoulli p hp.le hp₁.le) * Real.log 2 := by
  let pc := ProbDist.bernoulli p hp.le hp₁.le
  let F (k : ℕ) := ∫ y, f (gridValue k (gridIndex k y)) ∂(μ true)
  let G (k : ℕ) (b : Bool) := ∫ y, Real.exp (f (gridValue k (gridIndex k y))) ∂(μ b)
  let V (k : ℕ) := p * F k - Real.log (1 - p + p * ((1 - p) * G k false + p * G k true))
  have hF := grid_integral_converges (μ true) hf fun y => (abs_of_nonneg (hC y).1).trans_le (hC y).2
  have hG (b : Bool) := grid_integral_converges (μ b) (Real.continuous_exp.comp hf)
    (fun y => (abs_of_nonneg (Real.exp_pos _).le).trans_le (Real.exp_le_exp.2 (hC y).2))
  let e := (1 - p) * (∫ y, Real.exp (f y) ∂(μ false)) + p * (∫ y, Real.exp (f y) ∂(μ true))
  have he : 0 < 1 - p + p * e := by
    refine add_pos_of_pos_of_nonneg (sub_pos.mpr hp₁) (mul_nonneg hp.le ?_)
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hp₁.le) (integral_nonneg fun _ => (Real.exp_pos _).le))
      (mul_nonneg hp.le (integral_nonneg fun _ => (Real.exp_pos _).le))
  have hmix : Tendsto (fun k => 1 - p + p * ((1 - p) * G k false + p * G k true))
      atTop (𝓝 (1 - p + p * e)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul
      ((tendsto_const_nhds.mul (hG false)).add (tendsto_const_nhds.mul (hG true))))
  have hl : Tendsto V atTop
      (𝓝 (p * (∫ y, f y ∂(μ true)) - Real.log (1 - p + p * e))) :=
    (tendsto_const_nhds.mul hF).sub ((Real.continuousAt_log he.ne').tendsto.comp hmix)
  have hlog : Real.log (1 - p + p * e) ≤ p := by
    have h := Real.log_le_sub_one_of_pos he
    change e ≤ 2 at hexp
    linarith [mul_le_mul_of_nonneg_left hexp hp.le]
  have hmargin : E < p * (∫ y, f y ∂(μ true)) - Real.log (1 - p + p * e) := by
    linarith only [hgain, hlog]
  have hclose : ∀ᶠ k in atTop, E < V k := (tendsto_order.1 hl).1 E hmargin
  obtain ⟨k, hk⟩ := hclose.exists
  let W := quantizedDMC μ (gridIndex k) (measurable_gridIndex k)
  let T (b : Bool) (j : GridBin k) := if b then f (gridValue k j) else 0
  have h := mutualInfo_ge_dv W pc T
  have h₀ (b : Bool) : (∑ j, W.trans b j * Real.exp (f (gridValue k j))) = G k b :=
    quantized_expectation μ (gridIndex k) (measurable_gridIndex k) b _
  have h₁ : (∑ j, W.trans true j * f (gridValue k j)) = F k :=
    quantized_expectation μ (gridIndex k) (measurable_gridIndex k) true _
  refine ⟨k, hk.trans_le ?_⟩
  unfold V
  convert h using 1
  simp only [pc, T, ProbDist.bernoulli, Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, mul_zero,
    Finset.sum_const_zero, zero_add, add_zero, Real.exp_zero, mul_one, mul_assoc, ← Finset.mul_sum, h₁]
  simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, W.sum_one, h₀, mul_one]
  ring

end InfoTheory.Solutions.GaussianRelayChannelCapacitySupport
