import InfoTheory.Solutions.PrimitiveRelayChannelBscSupport.CfUpperBound
import InfoTheory.Solutions.PrimitiveRelayChannelBscSupport.BinaryEntropyBounds

/-! Curvature comparison for the two left-hand regimes of the CF Lagrangian kernel. -/

open Set
open InfoTheory.Solutions.PrimitiveRelayChannelBscSupport

namespace InfoTheory.PaperProofs.PrimitiveBscRelay

/-- Comparison with a function of larger second derivative, using matching first derivatives
at the right endpoint. Only continuity of the original functions is needed at the left endpoint. -/
lemma left_curvature_comparison {a b : ℝ} (hab : a < b)
    {f df ddf : ℝ → ℝ} (hf : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioc a b, HasDerivAt f (df t) t)
    (hdd : ∀ t ∈ Ioc a b, HasDerivAt df (ddf t) t)
    (hdf : 0 ≤ df b) (hddf : ∀ t ∈ Ioo a b, ddf t ≤ 0) :
    ∀ t ∈ Icc a b, f t ≤ f b := by
  have hanti : AntitoneOn df (Ioc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioc a b)
    · exact fun t ht => (hdd t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hdd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have hmem := interior_subset ht
      rw [(hdd t hmem).deriv]
      rw [interior_Ioc] at ht
      exact hddf t ht
  have hmono : MonotoneOn f (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b) hf
    · intro t ht
      rw [interior_Icc] at ht
      exact (hd t ⟨ht.1, ht.2.le⟩).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hd t ⟨ht.1, ht.2.le⟩).deriv]
      exact hdf.trans (hanti ⟨ht.1, ht.2.le⟩ ⟨hab, le_rfl⟩ ht.2.le)
  exact fun t ht => hmono ht ⟨hab.le, le_rfl⟩ ht.2

noncomputable def firstComparison (b t : ℝ) : ℝ :=
  b * (t * Real.log t - t * Real.log b - t + b) - (t - b)^2 / 2

lemma firstComparison_continuous (b : ℝ) : Continuous (firstComparison b) := by
  unfold firstComparison
  fun_prop (disch := exact Real.continuous_mul_log)

lemma firstComparison_deriv {b t : ℝ} (ht : 0 < t) :
    HasDerivAt (firstComparison b) (b * (Real.log t - Real.log b) - (t - b)) t := by
  unfold firstComparison
  convert (((((Real.hasDerivAt_mul_log ht.ne').sub ((hasDerivAt_id' t).mul_const (Real.log b))).sub
    (hasDerivAt_id' t)).add_const b).const_mul b).sub
    ((((hasDerivAt_id' t).sub_const b).pow 2).div_const 2) using 1
  ring

lemma firstComparison_deriv2 {b t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => b * (Real.log s - Real.log b) - (s - b)) ((b - t) / t) t := by
  convert ((((hasDerivAt_id' t).log ht.ne').sub_const (Real.log b)).const_mul b).sub
    ((hasDerivAt_id' t).sub_const b) using 1
  field_simp [ht.ne']

lemma firstComparison_le {b t : ℝ} (hb : 0 < b) (ht : t ∈ Icc 0 b) :
    firstComparison b t ≤ b^2 / 2 := by
  have hder : ∀ s ∈ Ioo 0 b, b * (Real.log s - Real.log b) - (s - b) ≤ 0 := by
    intro s hs
    have h := Real.log_le_sub_one_of_pos (div_pos hs.1 hb)
    rw [Real.log_div hs.1.ne' hb.ne'] at h
    have hm := mul_le_mul_of_nonneg_left h hb.le
    have heq : b * (s / b - 1) = s - b := by field_simp [hb.ne']
    rw [heq] at hm
    linarith
  have hf : AntitoneOn (firstComparison b) (Icc 0 b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 b) (firstComparison_continuous b).continuousOn
    · intro s hs
      rw [interior_Icc] at hs
      exact (firstComparison_deriv hs.1).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      rw [(firstComparison_deriv hs.1).deriv]
      exact hder s hs
  have h := hf ⟨le_rfl, hb.le⟩ ht ht.1
  calc firstComparison b t ≤ firstComparison b 0 := h
    _ = b^2 / 2 := by unfold firstComparison; ring

lemma klNat_le_at_zero {b t : ℝ} (hb : 0 < b) (hb' : b < 1) (ht : t ∈ Icc 0 b) :
    klNat t b ≤ -Real.log (1 - b) := by
  have hf : AntitoneOn (fun s => klNat s b) (Icc 0 b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 b) (continuous_klNat_left b).continuousOn
    · intro s hs
      rw [interior_Icc] at hs
      exact (hasDerivAt_klNat_left hs.1 (hs.2.trans hb')).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      have hinc := Real.strictMonoOn_log (show s ∈ Ioi 0 from hs.1) hb hs.2
      have hdec := Real.strictMonoOn_log (show 1 - b ∈ Ioi (0 : ℝ) from mem_Ioi.mpr (by linarith))
        (show 1 - s ∈ Ioi (0 : ℝ) from mem_Ioi.mpr (by linarith [hs.2])) (show 1 - b < 1 - s by linarith [hs.2])
      rw [(hasDerivAt_klNat_left hs.1 (hs.2.trans hb')).deriv]
      linarith
  calc klNat t b ≤ klNat 0 b := hf ⟨le_rfl, hb.le⟩ ht ht.1
    _ = -Real.log (1 - b) := by simp [klNat, Real.log_one]

lemma log_one_add_ge_sub_sq {x : ℝ} (hx : 0 ≤ x) :
    x - x^2 / 2 ≤ Real.log (1 + x) := by
  let f := fun t : ℝ => Real.log (1 + t) - (t - t^2 / 2)
  have hder (t : ℝ) (ht : 0 ≤ t) : HasDerivAt f (1 / (1 + t) - (1 - t)) t := by
    have hpos : 0 < 1 + t := by linarith
    convert (((hasDerivAt_id' t).const_add 1).log hpos.ne').sub
      ((hasDerivAt_id' t).sub (((hasDerivAt_id' t).pow 2).div_const 2)) using 1
    ring
  have hf : MonotoneOn f (Icc 0 x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
    · intro t ht
      exact (hder t ht.1).continuousAt.continuousWithinAt
    · intro t ht
      exact (hder t (interior_subset ht).1).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht0 := (interior_subset ht).1
      rw [(hder t ht0).deriv, sub_nonneg, le_div_iff₀ (by linarith)]
      nlinarith [sq_nonneg t]
  have h := hf ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
  simpa [f] using h

end InfoTheory.PaperProofs.PrimitiveBscRelay
