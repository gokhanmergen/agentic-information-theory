import InfoTheory.PaperProofs.CantorMmseMidpointSupport.Defs

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace InfoTheory.PaperProofs.CantorMmseMidpoint

private noncomputable abbrev risk (μ : Measure ℝ) (γ : ℝ) (f : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ p : ℝ × ℝ, ENNReal.ofReal ((p.1 - f (√γ * p.1 + p.2)) ^ 2)
    ∂(μ.prod (gaussianReal 0 1))

private theorem risk_affine (μ : Measure ℝ) {γ a : ℝ} (hγ : 0 ≤ γ) (ha : 0 < a)
    (b : ℝ) {f : ℝ → ℝ} (hf : Measurable f) :
    risk (μ.map (fun x => a * x + b)) γ f =
      ENNReal.ofReal (a ^ 2) * risk μ (γ * a ^ 2) (fun y => (f (y + √γ * b) - b) / a) := by
  have hmap : Measurable fun x : ℝ => a * x + b := by fun_prop
  have hs : √(γ * a ^ 2) = √γ * a := by rw [Real.sqrt_mul hγ, Real.sqrt_sq ha.le]
  unfold risk
  have hprod : (μ.map (fun x : ℝ => a * x + b)).prod (gaussianReal 0 1) =
      (μ.prod (gaussianReal 0 1)).map (Prod.map (fun x : ℝ => a * x + b) id) := by
    simpa using Measure.map_prod_map μ (gaussianReal 0 1) hmap (measurable_id : Measurable (@id ℝ))
  rw [hprod, lintegral_map (by fun_prop) (by fun_prop), ← lintegral_const_mul']
  · refine lintegral_congr fun p => ?_
    rw [← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow, hs]
    change ENNReal.ofReal ((a * p.1 + b - f (√γ * (a * p.1 + b) + p.2)) ^ 2) = _
    have hy : √γ * (a * p.1 + b) + p.2 = √γ * a * p.1 + p.2 + √γ * b := by ring
    rw [hy]
    congr 2
    field_simp
    ring
  · exact ENNReal.ofReal_ne_top

/-- Positive scaling and translation equivariance for the Gaussian MMSE. -/
theorem mmse_map_affine (μ : Measure ℝ) {γ a : ℝ} (hγ : 0 ≤ γ) (ha : 0 < a) (b : ℝ) :
    mmse (μ.map (fun x => a * x + b)) γ = ENNReal.ofReal (a ^ 2) * mmse μ (γ * a ^ 2) := by
  have hc : ENNReal.ofReal (a ^ 2) ≠ 0 := by positivity
  have ht : ENNReal.ofReal (a ^ 2) ≠ ∞ := ENNReal.ofReal_ne_top
  apply le_antisymm
  · change _ ≤ ENNReal.ofReal (a ^ 2) *
      (⨅ (g : ℝ → ℝ) (_ : Measurable g), risk μ (γ * a^2) g)
    rw [ENNReal.mul_iInf_of_ne hc ht]
    refine le_iInf fun g => ?_
    rw [ENNReal.mul_iInf_of_ne hc ht]
    refine le_iInf fun hg => ?_
    let f : ℝ → ℝ := fun y => a * g (y - √γ * b) + b
    have hf : Measurable f := by dsimp [f]; fun_prop
    calc
      mmse (μ.map (fun x => a * x + b)) γ ≤ risk (μ.map (fun x => a * x + b)) γ f :=
        mmse_le_lintegral _ _ hf
      _ = ENNReal.ofReal (a ^ 2) * risk μ (γ * a ^ 2) g := by
        rw [risk_affine μ hγ ha b hf]
        congr 2
        funext y
        simp [f, ha.ne']
  · refine le_iInf₂ fun f hf => ?_
    change _ ≤ risk _ _ _
    rw [risk_affine μ hγ ha b hf]
    have hf' : Measurable (fun y => (f (y + √γ * b) - b) / a) := by fun_prop
    have hle := mmse_le_lintegral μ (γ * a ^ 2) hf'
    exact mul_le_mul' le_rfl hle

/-- The law of the sum of two independent inputs with respective laws `ν` and `μ`. -/
noncomputable def independentSum (ν μ : Measure ℝ) : Measure ℝ :=
  (ν.prod μ).map (fun p => p.1 + p.2)

set_option maxHeartbeats 1000000 in
/-- Revealing an independent summand can only decrease the Gaussian MMSE. -/
theorem mmse_le_independentSum (ν μ : Measure ℝ) [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ] (γ : ℝ) :
    mmse μ γ ≤ mmse (independentSum ν μ) γ := by
  refine le_iInf₂ fun f hf => ?_
  change mmse μ γ ≤ risk (independentSum ν μ) γ f
  have hsum : Measurable fun p : ℝ × ℝ => p.1 + p.2 := by fun_prop
  have hpoint (u : ℝ) : mmse μ γ ≤ risk μ γ (fun y => f (y + √γ * u) - u) := by
    have hf' : Measurable (fun y => f (y + √γ * u) - u) := by fun_prop
    have hle := mmse_le_lintegral μ γ hf'
    exact hle
  calc
    mmse μ γ = ∫⁻ u : ℝ, mmse μ γ ∂ν := by simp
    _ ≤ ∫⁻ u : ℝ, risk μ γ (fun y => f (y + √γ * u) - u) ∂ν :=
      lintegral_mono hpoint
    _ = risk (independentSum ν μ) γ f := by
      unfold independentSum risk
      have hprod : ((ν.prod μ).map (fun p : ℝ × ℝ => p.1 + p.2)).prod (gaussianReal 0 1) =
          ((ν.prod μ).prod (gaussianReal 0 1)).map (Prod.map (fun p : ℝ × ℝ => p.1 + p.2) id) := by
        simpa using Measure.map_prod_map (ν.prod μ) (gaussianReal 0 1) hsum
          (measurable_id : Measurable (@id ℝ))
      rw [hprod, lintegral_map (by fun_prop) (by fun_prop)]
      let c : ℝ × (ℝ × ℝ) → ℝ≥0∞ := fun p =>
        ENNReal.ofReal (((p.1 + p.2.1) - f (√γ * (p.1 + p.2.1) + p.2.2)) ^ 2)
      have hc : Measurable c := by dsimp only [c]; fun_prop
      calc
        _ = ∫⁻ p, c p ∂(ν.prod (μ.prod (gaussianReal 0 1))) := by
          rw [lintegral_prod _ hc.aemeasurable]
          refine lintegral_congr fun u => lintegral_congr fun p => ?_
          change ENNReal.ofReal ((p.1 - (f (√γ * p.1 + p.2 + √γ * u) - u)) ^ 2) =
            ENNReal.ofReal (((u + p.1) - f (√γ * (u + p.1) + p.2)) ^ 2)
          rw [show √γ * (u + p.1) + p.2 = √γ * p.1 + p.2 + √γ * u by ring]
          congr 2
          ring
        _ = _ := by
          rw [← Measure.prodAssoc_prod, lintegral_map hc MeasurableEquiv.prodAssoc.measurable]
          rfl


/-- Multiplying by `M^k` separates the first `k` digits and leaves an
unchanged Cantor series in the remaining digits, with no almost-everywhere
restriction on the digit sequence. -/
theorem scaled_cantorMap_split {M : ℕ} (hM : 2 ≤ M) (b : ℕ → Bool) (k : ℕ) :
    (M : ℝ) ^ k * cantorMap M b =
      (∑ j ∈ Finset.range k,
        ((M : ℝ) - 1) * (if b j then 1 else 0) * (M : ℝ) ^ (k - j - 1)) +
        cantorMap M (fun j => b (j + k)) := by
  have hm : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  rw [cantorMap, ← (summable_cantorTerm hM b).sum_add_tsum_nat_add k, mul_add]
  congr 1
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : j < k := Finset.mem_range.mp hj
    have hp : (M : ℝ) ^ k = (M : ℝ) ^ (k - j - 1) * (M : ℝ) ^ (j + 1) := by
      rw [← pow_add, show k - j - 1 + (j + 1) = k by omega]
    rw [hp, cantorTerm]
    field_simp [hm]
  · rw [cantorMap, ← tsum_mul_left]
    apply tsum_congr
    intro j
    have hp : j + k + 1 = (j + 1) + k := by omega
    simp only [cantorTerm, hp, pow_add]
    field_simp [hm]

end InfoTheory.PaperProofs.CantorMmseMidpoint
