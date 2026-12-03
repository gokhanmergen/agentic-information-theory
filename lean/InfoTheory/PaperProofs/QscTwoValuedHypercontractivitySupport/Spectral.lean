import InfoTheory.PaperProofs.QscTwoValuedHypercontractivitySupport.Basic

/-!
# Lemma 3 of the paper: spectral necessity from the single partition `k = m - 1`

The second-order expansion at the constant vector is one-sided: the perturbations
`(1 - ε, …, 1 - ε, 1 + (m - 1) ε)`, `ε > 0`, are positive multiples of `(t, …, t, 1)` with
`t ∈ [0, 1)`, so only the `k = m - 1` family is needed.
-/

open scoped BigOperators Topology
open Filter Set
open InfoTheory InfoTheory.Problems.HypercontractivityRibbonDiscrete
open InfoTheory.Solutions.HypercontractivityRibbonDiscrete
open InfoTheory.HypercontractivityRibbonDiscreteSupport
  (oneOutlierMoment oneOutlierMomentDeriv hasDerivAt_oneOutlierMoment oneOutlierMoment_zero
    oneOutlierMomentDeriv_zero hasDerivAt_oneOutlierMomentDeriv_zero root_le_iff)

namespace InfoTheory.PaperProofs.QscTwoValuedHypercontractivity

noncomputable section

/-- Right-sided second-derivative test at a local minimum with vanishing first derivative. -/
lemma secondDeriv_nonneg_of_rightMin {f g : ℝ → ℝ} {d : ℝ}
    (hf : ∀ t, HasDerivAt f (g t) t) (hg : HasDerivAt g d 0) (hg0 : g 0 = 0)
    (hmin : ∀ᶠ t in 𝓝[>] (0 : ℝ), f 0 ≤ f t) :
    0 ≤ d := by
  by_contra! hd
  have hsign : ∀ᶠ t in 𝓝[>] (0 : ℝ), t⁻¹ * g t < 0 := by
    have h := hg.tendsto_slope_zero_right.eventually (gt_mem_nhds hd)
    simpa only [gt_iff_lt, zero_add, hg0, sub_zero, smul_eq_mul] using h
  obtain ⟨b, hb, hsmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hsign.and hmin)
  have hb0 : 0 < b := hb
  have ht : b / 2 ∈ Ioo (0 : ℝ) b := ⟨by linarith, by linarith⟩
  obtain ⟨c, hc, heq⟩ := exists_hasDerivAt_eq_slope f g ht.1
    (fun x _ => (hf x).continuousAt.continuousWithinAt) (fun x _ => hf x)
  have hc' : c ∈ Ioo (0 : ℝ) b := ⟨hc.1, hc.2.trans ht.2⟩
  have hgc : g c < 0 := neg_of_mul_neg_right (hsmall hc').1 (inv_nonneg.mpr hc.1.le)
  have hnonneg : 0 ≤ (f (b / 2) - f 0) / (b / 2 - 0) :=
    div_nonneg (sub_nonneg.mpr (hsmall ht).2) (by linarith)
  exact hgc.not_ge (heq ▸ hnonneg)

/-- One-sided version of the one-outlier local bound. -/
lemma localBound_of_oneOutlier_right {w p q lam : ℝ} (hw : 0 < w) (hp : 1 < p)
    (hpq : p ≤ q)
    (htest : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      oneOutlierMoment w q lam t ≤ (oneOutlierMoment w p 1 t) ^ (q / p)) :
    lam ^ 2 * (q - 1) ≤ p - 1 := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := hp0.trans_le hpq
  have hpq' : 1 ≤ q / p := (le_div_iff₀ hp0).mpr (by simpa using hpq)
  let f t := (oneOutlierMoment w p 1 t) ^ (q / p) - oneOutlierMoment w q lam t
  let g t := oneOutlierMomentDeriv w p 1 t * (q / p) *
    (oneOutlierMoment w p 1 t) ^ (q / p - 1) - oneOutlierMomentDeriv w q lam t
  have hf t : HasDerivAt f (g t) t := by
    exact (((hasDerivAt_oneOutlierMoment hp.le).rpow_const (p := q / p) (Or.inr hpq'))).sub
      (hasDerivAt_oneOutlierMoment (hp.le.trans hpq))
  have hg0 : g 0 = 0 := by simp [g, oneOutlierMomentDeriv_zero hw]
  have hf0 : f 0 = 0 := by simp [f, oneOutlierMoment_zero hw]
  have hinner : (oneOutlierMoment w p 1 0) ≠ 0 := by simp [oneOutlierMoment_zero hw]
  have hpow := (hasDerivAt_oneOutlierMoment (w := w) (k := 1) (t := 0) hp.le).rpow_const
    (p := q / p - 1) (Or.inl hinner)
  have hprod := ((hasDerivAt_oneOutlierMomentDeriv_zero (k := 1) (r := p) hw).mul_const
    (q / p)).mul hpow
  have hdiff := hprod.sub (hasDerivAt_oneOutlierMomentDeriv_zero (k := lam) (r := q) hw)
  have hg : HasDerivAt g (q / w * ((p - 1) - lam ^ 2 * (q - 1))) 0 := by
    change HasDerivAt g _ 0 at hdiff
    convert hdiff using 1
    simp only [oneOutlierMomentDeriv_zero hw, oneOutlierMoment_zero hw, Real.one_rpow,
      one_pow, zero_mul, mul_zero, mul_one, add_zero]
    field_simp
  have hmin : ∀ᶠ t in 𝓝[>] (0 : ℝ), f 0 ≤ f t := by
    filter_upwards [htest] with t ht
    simpa [hf0, f] using sub_nonneg.mpr ht
  have hn := secondDeriv_nonneg_of_rightMin hf hg hg0 hmin
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hn (div_pos hq0 hw))

/-- The normalized one-outlier vector `(1 + s, 1 - s/(m-1), …)`. -/
def outlier {m : ℕ} (i : Fin m) (s : ℝ) : Fin m → ℝ :=
  single i (1 + 1 * s) (1 + (-1 / ((m : ℝ) - 1)) * s)

lemma avg_outlier {m : ℕ} (hm : 2 ≤ m) (i : Fin m) (s : ℝ) : avg (outlier i s) = 1 := by
  have hm1 : (m : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm; linarith
  have hm0 : (m : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm; linarith
  unfold outlier
  rw [avg_single (by omega)]
  field_simp
  ring

lemma meanPow_outlier {m : ℕ} (hm : 2 ≤ m) (i : Fin m) (r s : ℝ) :
    meanPow r (outlier i s) = oneOutlierMoment ((m : ℝ) - 1) r 1 s := by
  unfold outlier oneOutlierMoment
  rw [meanPow_single (by omega)]
  congr 1
  ring

lemma meanPow_Tlam_outlier {m : ℕ} (hm : 2 ≤ m) (lam : ℝ) (i : Fin m) (r s : ℝ) :
    meanPow r (Tlam lam (outlier i s)) = oneOutlierMoment ((m : ℝ) - 1) r lam s := by
  have hm1 : (m : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm; linarith
  have hT : Tlam lam (outlier i s) =
      single i (1 + lam * s) (1 + (-lam / ((m : ℝ) - 1)) * s) := by
    unfold outlier
    rw [Tlam_single]
    have ha := avg_outlier hm i s
    unfold outlier at ha
    rw [ha]
    congr 1
    · ring
    · field_simp
      ring
  rw [hT, meanPow_single (by omega)]
  unfold oneOutlierMoment
  congr 1
  ring

/-- **Lemma 3 (spectral necessity from `k = m - 1`).** If the single-partition test
`‖T_λ f‖_q ≤ ‖f‖_p` holds for all `f = (t, …, t, 1)`, `t ∈ [0, 1]`, then
`(q - 1) λ² ≤ p - 1`. (The paper's extra hypothesis `λ ≠ 0` is not needed.) -/
theorem lemma3_spectral {m : ℕ} (hm : 2 ≤ m) {lam p q : ℝ}
    (hlo : -(1 / ((m : ℝ) - 1)) ≤ lam) (hhi : lam ≤ 1) (hp : 1 < p) (hpq : p ≤ q)
    (i : Fin m) (htest : TestTop m lam p q i) :
    (q - 1) * lam ^ 2 ≤ p - 1 := by
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm; linarith
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have h := localBound_of_oneOutlier_right (w := (m : ℝ) - 1) (lam := lam) hm1 hp hpq ?_
  · linarith
  filter_upwards [Ioo_mem_nhdsGT hm1] with s hs
  have hc0 : 0 ≤ 1 + (-1 / ((m : ℝ) - 1)) * s := by
    have : s / ((m : ℝ) - 1) < 1 := (div_lt_one hm1).mpr hs.2
    have heq : 1 + (-1 / ((m : ℝ) - 1)) * s = 1 - s / ((m : ℝ) - 1) := by ring
    linarith
  have hca : 1 + (-1 / ((m : ℝ) - 1)) * s ≤ 1 + 1 * s := by
    have : 0 ≤ s / ((m : ℝ) - 1) := div_nonneg hs.1.le hm1.le
    have heq : 1 + (-1 / ((m : ℝ) - 1)) * s = 1 - s / ((m : ℝ) - 1) := by ring
    linarith [hs.1]
  have hb := bound_single_of_testTop hm hlo hhi hp0 hq0 htest hc0 hca
  change normR q (Tlam lam (outlier i s)) ≤ normR p (outlier i s) at hb
  have hfnn : ∀ j, 0 ≤ outlier i s j := single_nonneg (by linarith [hs.1]) hc0
  unfold normR at hb
  rw [root_le_iff (meanPow_nonneg hfnn) (meanPow_nonneg (Tlam_nonneg hm hlo hhi hfnn)) hp0 hq0,
    meanPow_outlier hm, meanPow_Tlam_outlier hm] at hb
  exact hb

end

end InfoTheory.PaperProofs.QscTwoValuedHypercontractivity
