import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Strong limits for the displacements in geodesic localization

The compact gradient tests identify the limiting score pairing. The
norm budgets then give a strong limit for the posterior displacement
and a sharp proportional limit for the reproduction displacement.
-/

open Filter
open scoped InnerProductSpace Topology

namespace InfoTheory.PaperProofs.RdpFisherWassersteinLaw

private theorem tendsto_of_eventual_norm_sq_small {E ι : Type*} [NormedAddCommGroup E]
    {l : Filter ι} {f : ι → E} {w : E}
    (h : ∀ ε > 0, ∀ᶠ i in l, ‖f i-w‖ ^ 2 < ε) : Tendsto f l (𝓝 w) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h (ε^2) (sq_pos_of_pos hε)] with i hi
  simpa only [dist_eq_norm] using
    (lt_of_not_ge fun hn => hi.not_ge (pow_le_pow_left₀ hε.le hn 2) : ‖f i - w‖ < ε)

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {l : Filter ι}

/-- Compact-gradient tests need only approximate the limiting score.
The energy upper bound and its pairing identify the strong limit. -/
theorem displacement_strong_limit_of_approximate_tests
    (v : ι → E) (w : E)
    (hNorm : ∀ ε > 0, ∀ᶠ i in l, ‖v i‖ ≤ ‖w‖ + ε)
    (hTest : ∀ ε > 0, ∃ g : E, ‖w-g‖ < ε ∧
      Tendsto (fun i => ⟪v i,g⟫_ℝ) l (𝓝 (⟪w,g⟫_ℝ))) :
    Tendsto v l (𝓝 w) := by
  have hbound : ∀ᶠ i in l, ‖v i‖ ≤ ‖w‖ + 1 := hNorm 1 zero_lt_one
  have hpair : Tendsto (fun i => ⟪v i,w⟫_ℝ) l (𝓝 (‖w‖^2)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let B := 2 * ‖w‖ + 1
    have hB : 0 < B := by dsimp [B]; positivity
    obtain ⟨g,hg,hlim⟩ := hTest (ε / (2*B)) (by positivity)
    have hh := Metric.tendsto_nhds.mp hlim (ε/2) (by positivity)
    filter_upwards [hbound,hh] with i hi htest
    have hsub : ‖v i - w‖ ≤ B := by
      calc
        _ ≤ ‖v i‖ + ‖w‖ := norm_sub_le _ _
        _ ≤ _ := by dsimp [B]; linarith only [hi]
    have herr : |⟪v i - w,w - g⟫_ℝ| < ε / 2 := by
      calc
        _ ≤ ‖v i-w‖ * ‖w-g‖ := abs_real_inner_le_norm _ _
        _ ≤ B * ‖w-g‖ := mul_le_mul_of_nonneg_right hsub (norm_nonneg _)
        _ < B * (ε / (2*B)) := mul_lt_mul_of_pos_left hg hB
        _ = _ := by field_simp <;> norm_num
    rw [Real.dist_eq, ← real_inner_self_eq_norm_sq]
    rw [Real.dist_eq] at htest
    have hid : ⟪v i,w⟫_ℝ - ⟪w,w⟫_ℝ =
        ⟪v i-w,w-g⟫_ℝ + (⟪v i,g⟫_ℝ - ⟪w,g⟫_ℝ) := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right]
      ring
    rw [hid]
    exact (abs_add_le _ _).trans_lt (by linarith only [herr,htest])
  apply tendsto_of_eventual_norm_sq_small
  intro ε hε
  let δ := min 1 (ε / (8 * (‖w‖+1)))
  have hd : 0 < δ := lt_min zero_lt_one (by positivity)
  have hd₁ : δ ≤ 1 := min_le_left _ _
  have hde : δ ≤ ε / (8 * (‖w‖+1)) := min_le_right _ _
  have hε' := Metric.tendsto_nhds.mp hpair (ε/4) (by positivity)
  filter_upwards [hNorm δ hd,hε'] with i hi hpi
  rw [norm_sub_sq_real, Real.dist_eq] at *
  have hnorm := pow_le_pow_left₀ (norm_nonneg (v i)) hi 2
  have herr : δ * (2 * ‖w‖ + δ) ≤ ε / 4 := by
    calc
      _ ≤ δ * (2*(‖w‖+1)) := mul_le_mul_of_nonneg_left (by linarith only [hd₁]) hd.le
      _ ≤ (ε / (8*(‖w‖+1))) * (2*(‖w‖+1)) :=
        mul_le_mul_of_nonneg_right hde (by positivity)
      _ = _ := by field_simp <;> norm_num
  have hp := (abs_lt.mp hpi).1
  nlinarith only [hnorm,herr,hp,hε]

private theorem two_displacement_square (a b : E) (t : ℝ) :
    ‖(1-t) • a - t • b‖^2 + t*(1-t)*‖a+b‖^2 =
      (1-t)*‖a‖^2 + t*‖b‖^2 := by
  rw [norm_sub_sq_real, norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left,
    real_inner_smul_right]
  simp only [Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- If the two displacements use their sharp combined budget, both are
asymptotically in the direction of their strongly convergent sum. -/
theorem displacement_strong_limit_of_split
    (a b : ι → E) (w : E) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hsum : Tendsto (fun i => a i + b i) l (𝓝 w))
    (ha : ∀ ε > 0, ∀ᶠ i in l, ‖a i‖ ≤ t * ‖w‖ + ε)
    (hb : ∀ ε > 0, ∀ᶠ i in l, ‖b i‖ ≤ (1-t) * ‖w‖ + ε) :
    Tendsto a l (𝓝 (t • w)) := by
  have hcol : Tendsto (fun i => (1-t) • a i - t • b i) l (𝓝 0) := by
    apply tendsto_of_eventual_norm_sq_small
    intro ε hε
    let δ := min 1 (ε / (16 * (‖w‖+1)))
    have hd : 0 < δ := lt_min zero_lt_one (by positivity)
    have hd₁ : δ ≤ 1 := min_le_left _ _
    have hde : δ ≤ ε / (16 * (‖w‖+1)) := min_le_right _ _
    have hlim : Tendsto (fun i => ‖a i + b i‖^2) l (𝓝 (‖w‖^2)) :=
      hsum.norm.pow 2
    have hsmall := Metric.tendsto_nhds.mp hlim (ε/2) (by positivity)
    filter_upwards [ha δ hd,hb δ hd,hsmall] with i hai hbi hci
    rw [sub_zero]
    have hA := pow_le_pow_left₀ (norm_nonneg (a i)) hai 2
    have hB := pow_le_pow_left₀ (norm_nonneg (b i)) hbi 2
    have h₁ : 0 ≤ 1-t := sub_nonneg.mpr ht'
    have hs := two_displacement_square (a i) (b i) t
    have ha' := mul_le_mul_of_nonneg_left hA h₁
    have hb' := mul_le_mul_of_nonneg_left hB ht
    have hmul : 0 ≤ t*(1-t) := mul_nonneg ht h₁
    have hmul' : t*(1-t) ≤ 1 := by nlinarith [mul_nonneg ht h₁, sq_nonneg t]
    have hc' := (abs_lt.mp (by simpa only [Real.dist_eq] using hci : |‖a i + b i‖^2 - ‖w‖^2| < ε/2)).1
    have hcs : t*(1-t)*‖w‖^2 - ε/2 ≤ t*(1-t)*‖a i + b i‖^2 := by
      have hc := mul_le_mul_of_nonneg_left hc'.le hmul
      have hh := mul_le_mul_of_nonneg_right hmul' (show 0 ≤ ε/2 by positivity)
      linarith only [hc,hh]
    have herror (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
        p * (δ * (2*(1-p)*‖w‖ + δ)) ≤ ε / 8 := by
      have hh : δ * (2*(1-p)*‖w‖+δ) ≤ δ * (2*(‖w‖+1)) := by
        apply mul_le_mul_of_nonneg_left _ hd.le
        nlinarith only [mul_nonneg hp (norm_nonneg w),hd₁]
      have hOne : 0 ≤ 1-p := sub_nonneg.mpr hp'
      have hh' : 0 ≤ δ * (2*(1-p)*‖w‖+δ) := by positivity
      calc
        _ ≤ _ := (mul_le_mul_of_nonneg_right hp' hh').trans_eq (one_mul _)
        _ ≤ (ε / (16*(‖w‖+1))) * (2*(‖w‖+1)) :=
          hh.trans (mul_le_mul_of_nonneg_right hde (by positivity))
        _ = _ := by field_simp <;> norm_num
    have hErrA := herror (1-t) h₁ (by linarith)
    rw [show 1-(1-t) = t by ring] at hErrA
    have hErrB := herror t ht ht'
    nlinarith only [hs,ha',hb',hcs,hErrA,hErrB,hε]
  have hh := (hsum.const_smul t).add hcol
  simp only [add_zero] at hh
  apply hh.congr'
  exact Eventually.of_forall fun i => by
    change t • (a i + b i) + ((1-t) • a i - t • b i) = a i
    rw [smul_add, sub_eq_add_neg, ← add_assoc, add_assoc (t • a i),
      add_comm (t • b i), ← add_assoc, ← add_smul]
    have ht₁ : t + (1-t) = 1 := by ring
    rw [ht₁, one_smul, add_assoc, add_neg_cancel, add_zero]

end InfoTheory.PaperProofs.RdpFisherWassersteinLaw
