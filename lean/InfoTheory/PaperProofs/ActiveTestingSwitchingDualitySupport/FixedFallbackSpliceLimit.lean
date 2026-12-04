module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedFallbackSplice

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

private theorem splice_real_cost_envelope {pre prob : ℝ≥0∞} (hpre : pre ≠ ⊤) (hprob : prob ≠ ⊤)
    {L a : ℝ} (hL : 0 < L) (ha : 0 ≤ a) :
    (pre+ENNReal.ofReal (L*a)*prob).toReal/L = pre.toReal/L+a*prob.toReal := by
  rw [ENNReal.toReal_add hpre (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hprob),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg hL.le ha), add_div]
  congr 1
  field_simp [hL.ne']

/-- If the original prefix has sublinear expected cost under a rival
and that rival almost always reaches the fresh fallback, the combined
test has exactly the fallback's first-order cost under that rival. -/
theorem tendsto_splice_firstOrder {pre full prob : ℝ → ℝ≥0∞} {rate : ℝ} (hrate : 0 < rate)
    (hfin : ∀ᶠ L : ℝ in atTop, pre L ≠ ⊤ ∧ prob L ≠ ⊤)
    (hpre : Tendsto (fun L : ℝ => (pre L).toReal/L) atTop (𝓝 0))
    (hprob : Tendsto (fun L : ℝ => (prob L).toReal) atTop (𝓝 1))
    (h : ∀ η > (0:ℝ), ∀ᶠ L : ℝ in atTop,
      pre L+ENNReal.ofReal (L*(rate-η))*prob L ≤ full L ∧
      full L ≤ pre L+ENNReal.ofReal (L*(rate+η))*prob L) :
    Tendsto (fun L : ℝ => (full L).toReal/L) atTop (𝓝 rate) := by
  have h₀ : ∀ᶠ L : ℝ in atTop, 0 < L := eventually_gt_atTop 0
  have hEnv (a : ℝ) : Tendsto (fun L : ℝ => (pre L).toReal/L+a*(prob L).toReal)
      atTop (𝓝 a) := by
    simpa only [mul_one,zero_add] using hpre.add (hprob.const_mul a)
  rw [tendsto_order]
  constructor
  · intro a ha
    let η := min (rate/2) ((rate-a)/2)
    have hη : 0 < η := lt_min (by positivity) (by linarith)
    have hηR : η ≤ rate/2 := min_le_left _ _
    have hηa : η ≤ (rate-a)/2 := min_le_right _ _
    have hR : 0 ≤ rate-η := by linarith
    have hLower : a < rate-η := by linarith
    filter_upwards [hfin,h₀,h η hη,(hEnv (rate-η)).eventually (Ioi_mem_nhds hLower)]
      with L hfin hL hBound hEnv'
    have hFull : full L ≠ ⊤ := ne_top_of_le_ne_top
      (ENNReal.add_ne_top.mpr ⟨hfin.1,ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin.2⟩) hBound.2
    have hle := div_le_div_of_nonneg_right (ENNReal.toReal_mono hFull hBound.1) hL.le
    rw [splice_real_cost_envelope hfin.1 hfin.2 hL hR] at hle
    exact hEnv'.trans_le hle
  · intro a ha
    let η := (a-rate)/2
    have hη : 0 < η := by dsimp [η]; linarith
    have hR : 0 ≤ rate+η := by positivity
    have hUpper : rate+η < a := by dsimp [η]; linarith
    filter_upwards [hfin,h₀,h η hη,(hEnv (rate+η)).eventually (Iio_mem_nhds hUpper)]
      with L hfin hL hBound hEnv'
    have hle := div_le_div_of_nonneg_right (ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨hfin.1,ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin.2⟩)
      hBound.2) hL.le
    rw [splice_real_cost_envelope hfin.1 hfin.2 hL hR] at hle
    exact hle.trans_lt hEnv'

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

open Lean in
run_cmd do
  let result := ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.tendsto_splice_firstOrder
  let axioms ← Lean.collectAxioms result
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "{result} depends on disallowed axioms: {extra}"
