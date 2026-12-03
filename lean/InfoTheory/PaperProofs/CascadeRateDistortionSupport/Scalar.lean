import InfoTheory.Bridge.MrsGerber

open Set Real InfoTheory

namespace InfoTheory.PaperProofs.CascadeRateDistortion

noncomputable section

/-- The exact two rates in Theorem 4, parts 1 and 2. -/
def becOuterRate (ε q : ℝ) : ℝ := 1 - ε * binaryEntropy q

def becRelayRate (ε q : ℝ) : ℝ :=
  1 - binaryEntropy q + binaryEntropy ((1 - ε) * q)

/-- Pure relaying's claimed rate is strictly above the stated outer rate for the entire
range of erasure probabilities and distortion ratios in Theorem 4. -/
theorem bec_relay_strict {ε q : ℝ} (he₀ : 0 < ε) (he₁ : ε < 1)
    (hq₀ : 0 < q) (hq₁ : q < 1 / 2) : becOuterRate ε q < becRelayRate ε q := by
  have h := strictConcave_binEntropy.2
    (show q ∈ Icc (0 : ℝ) 1 from ⟨hq₀.le, by linarith⟩)
    (show (0 : ℝ) ∈ Icc 0 1 by norm_num)
    hq₀.ne' (sub_pos.mpr he₁) he₀ (by ring : 1 - ε + ε = 1)
  simp only [smul_eq_mul, mul_zero, add_zero, binEntropy_zero] at h
  have hp : 0 ≤ (1 - ε) * q := mul_nonneg (sub_nonneg.mpr he₁.le) hq₀.le
  have hp' : (1 - ε) * q ≤ 1 := by
    nlinarith [mul_nonneg he₀.le hq₀.le]
  have hbits : (1 - ε) * binaryEntropy q < binaryEntropy ((1 - ε) * q) := by
    rw [InfoTheory.Known.binaryEntropy_eq_binEntropy hq₀.le (by linarith),
      InfoTheory.Known.binaryEntropy_eq_binEntropy hp hp', ← mul_div_assoc]
    exact (div_lt_div_iff_of_pos_right (Real.log_pos (by norm_num : (1 : ℝ) < 2))).2 h
  unfold becOuterRate becRelayRate
  rw [sub_mul, one_mul] at hbits
  linarith

def becGapCoefficient (ε q : ℝ) : ℝ :=
  16 * ε * (1 - ε) * q ^ 3 * (1 - q) / (1 - 2 * q) ^ 2

/-- The exact final comparison in the proof of Theorem 4(3), after the mutual-information
identities, the Pinsker lower bound and the SDPI lower bound have been established.
The quantities A and B are respectively I(X;V) and I(X;U|V). -/
theorem bec_gap_from_component_bounds {ε q A B T₁ T₂ gap : ℝ}
    (he₀ : 0 < ε) (he₁ : ε < 1) (hq₀ : 0 < q) (hq₁ : q < 1 / 2)
    (hB : 0 ≤ B) (hbits : A + B = 1 - binaryEntropy q)
    (hgap : gap = T₁ + ε * T₂)
    (h₁ : becGapCoefficient ε q * A ≤ T₁)
    (h₂ : (4 * q * (1 - q) / (1 - 2 * q) ^ 2) * B ≤ T₂) :
    0 < becGapCoefficient ε q * (1 - binaryEntropy q) ∧
      becGapCoefficient ε q * (1 - binaryEntropy q) ≤ gap := by
  have hq1 : 0 < 1 - q := by linarith
  have hden : 0 < (1 - 2 * q) ^ 2 := by
    have : 0 < 1 - 2 * q := by linarith
    positivity
  have hneg : 0 < 1 - ε := sub_pos.mpr he₁
  have hcoef : 0 < becGapCoefficient ε q := by
    unfold becGapCoefficient
    positivity
  have hh : binaryEntropy q < 1 := by
    rw [← InfoTheory.Known.binaryEntropy_half]
    exact InfoTheory.Bridge.binaryEntropy_strictMonoOn ⟨hq₀.le, hq₁.le⟩
      ⟨by norm_num, le_rfl⟩ hq₁
  have hfactor : 4 * (1 - ε) * q ^ 2 ≤ 1 := by
    have ht : 4 * q ^ 2 ≤ 1 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hq₁.le) (show 0 ≤ 1 / 2 + q by positivity)]
    calc
      4 * (1 - ε) * q ^ 2 = (1 - ε) * (4 * q ^ 2) := by ring
      _ ≤ (1 - ε) * 1 := mul_le_mul_of_nonneg_left ht hneg.le
      _ ≤ 1 := by linarith
  have hfactor' : becGapCoefficient ε q ≤ ε * (4 * q * (1 - q) / (1 - 2 * q) ^ 2) := by
    calc
      becGapCoefficient ε q =
          (4 * (1 - ε) * q ^ 2) * (ε * (4 * q * (1 - q) / (1 - 2 * q) ^ 2)) := by
            unfold becGapCoefficient
            ring
      _ ≤ 1 * (ε * (4 * q * (1 - q) / (1 - 2 * q) ^ 2)) :=
        mul_le_mul_of_nonneg_right hfactor (by positivity)
      _ = _ := one_mul _
  refine ⟨mul_pos hcoef (sub_pos.mpr hh), ?_⟩
  rw [← hbits, mul_add, hgap]
  refine add_le_add h₁ ?_
  calc
    becGapCoefficient ε q * B ≤ (ε * (4 * q * (1 - q) / (1 - 2 * q) ^ 2)) * B :=
      mul_le_mul_of_nonneg_right hfactor' hB
    _ = ε * ((4 * q * (1 - q) / (1 - 2 * q) ^ 2) * B) := mul_assoc _ _ _
    _ ≤ ε * T₂ := mul_le_mul_of_nonneg_left h₂ he₀.le

/-- Scalar Gaussian witness variance identities in the proof of Theorem 2.
The first coordinate is the posterior variance under the two independent observations.
The second is the conditional variance of the reconstruction given (X,Y). -/
theorem gaussian_witness_variance_algebra {n D : ℝ} (hn : 0 < n)
    (hD₀ : 0 < D) (hD : D < n / (1 + n)) :
    let v := n / (1 + n)
    let w := D * v / (v - D)
    0 < w ∧ (1 + n⁻¹ + w⁻¹)⁻¹ = D ∧ D ^ 2 / w = D * (1 - D / v) := by
  dsimp only
  have hn1 : 0 < 1 + n := by positivity
  have hv : 0 < n / (1 + n) := by positivity
  have hw : 0 < D * (n / (1 + n)) / (n / (1 + n) - D) :=
    div_pos (mul_pos hD₀ hv) (sub_pos.mpr hD)
  have hgap : n / (1 + n) - D ≠ 0 := (sub_pos.mpr hD).ne'
  have hprec : 1 + n⁻¹ + (D * (n / (1 + n)) / (n / (1 + n) - D))⁻¹ = D⁻¹ := by
    field_simp [hn.ne', hn1.ne', hD₀.ne', hv.ne', hgap]
    ring
  refine ⟨hw, by rw [hprec, inv_inv], ?_⟩
  field_simp [hn.ne', hn1.ne', hD₀.ne', hv.ne', hgap]

end

end InfoTheory.PaperProofs.CascadeRateDistortion
