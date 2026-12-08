import InfoTheory.Bridge.MrsGerber
import Mathlib.Analysis.Convex.Slope

/-! The one-bit doubling gain and its sharp secant bound. -/

open Set InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.EntropicDoublingExchangeable

noncomputable def bitSumEntropy (u v : ℝ) : ℝ :=
  binaryEntropy (binaryConv (invBinaryEntropy u) (invBinaryEntropy v))

noncomputable def bernoulliGain (u : ℝ) : ℝ := bitSumEntropy u u - u

noncomputable def bernoulliConstant : ℝ := 1 / (4 * bernoulliGain (1 / 2))

theorem bitSumEntropy_comm (u v : ℝ) : bitSumEntropy u v = bitSumEntropy v u := by
  unfold bitSumEntropy
  rw [binaryConv_comm]

theorem bitSumEntropy_convex_left {v : ℝ} (hv : v ∈ Icc 0 1) :
    ConvexOn ℝ (Icc 0 1) (fun u => bitSumEntropy u v) := by
  have hp := invBinaryEntropy_mem_Icc hv.1 hv.2
  exact convexOn_mglFun hp.1 hp.2

private noncomputable def logOdds (r : ℝ) : ℝ := Real.log (1 + r) - Real.log (1 - r)

private theorem logOdds_deriv {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt logOdds (2 / (1 - r ^ 2)) r := by
  have h₁ : 1 + r ≠ 0 := by linarith [hr.1]
  have h₂ : 1 - r ≠ 0 := by linarith [hr.2]
  convert (((hasDerivAt_id r).const_add 1).log h₁).sub
    (((hasDerivAt_id r).const_sub 1).log h₂) using 1
  · rfl
  · have h₃ : 1 - r ^ 2 ≠ 0 := by nlinarith [mul_pos (sub_pos.mpr hr.2) (by linarith [hr.1] : 0 < 1 + r)]
    simp only [id_eq]
    field_simp
    ring

private theorem logOdds_pos {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : 0 < logOdds r := by
  unfold logOdds
  exact sub_pos.mpr (Real.log_lt_log (by linarith [hr.2]) (by linarith [hr.1]))

private theorem logOdds_continuous {a b : ℝ} (ha : -1 < a) (hb : b < 1) :
    ContinuousOn logOdds (Icc a b) := by
  refine ((continuousOn_const.add continuousOn_id).log ?_).sub
    ((continuousOn_const.sub continuousOn_id).log ?_)
  · intro x hx
    change 1 + x ≠ 0
    linarith [hx.1]
  · intro x hx
    change 1 - x ≠ 0
    linarith [hx.2]

private theorem logOdds_sq_deriv {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t => logOdds (t ^ 2)) (4 * r / (1 - r ^ 4)) r := by
  have hs : r ^ 2 ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [sq_nonneg r],
    (pow_lt_one₀ hr.1.le hr.2 (by decide : 2 ≠ 0))⟩
  convert (logOdds_deriv hs).comp r ((hasDerivAt_id r).pow 2) using 1
  all_goals first | rfl | (simp only [id_eq, Nat.cast_ofNat, Nat.reduceSubDiff, pow_one, mul_one]; ring)

private theorem logOdds_sq_secant {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b < 1) :
    ∃ c ∈ Ioo a b, logOdds (b ^ 2) - logOdds (a ^ 2) =
      (logOdds b - logOdds a) * (2 * c / (1 + c ^ 2)) := by
  have hcont : ContinuousOn (fun t : ℝ => logOdds (t ^ 2)) (Icc a b) :=
    (logOdds_continuous (a := 0) (b := b ^ 2) (by norm_num)
      (pow_lt_one₀ (ha.trans hab.le) hb (by decide : 2 ≠ 0))).comp
      (continuous_id.pow 2).continuousOn fun t ht => ⟨sq_nonneg _,
        pow_le_pow_left₀ (ha.trans ht.1) ht.2 _⟩
  obtain ⟨c, hc, he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
    (fun t => logOdds (t ^ 2)) (fun t => 4 * t / (1 - t ^ 4)) hab hcont
    (fun r hr => logOdds_sq_deriv ⟨ha.trans_lt hr.1, hr.2.trans hb⟩)
    logOdds (fun t => 2 / (1 - t ^ 2)) (logOdds_continuous (by linarith) hb)
    (fun r hr => logOdds_deriv ⟨by linarith [hr.1], hr.2.trans hb⟩)
  refine ⟨c, hc, ?_⟩
  have h₁ : 1 - c ^ 2 ≠ 0 := (sub_pos.mpr (pow_lt_one₀ (ha.trans hc.1.le) (hc.2.trans hb)
    (by decide : 2 ≠ 0))).ne'
  have h₂ : 1 - c ^ 4 ≠ 0 := (sub_pos.mpr (pow_lt_one₀ (ha.trans hc.1.le) (hc.2.trans hb)
    (by decide : 4 ≠ 0))).ne'
  have h₃ : 1 + c ^ 2 ≠ 0 := by positivity
  have h₄ : (4 * c / (1 - c ^ 4)) = (2 * c / (1 + c ^ 2)) * (2 / (1 - c ^ 2)) := by
    field_simp
    ring
  rw [h₄, ← mul_assoc] at he
  exact (mul_right_cancel₀ (div_ne_zero (by norm_num) h₁) he).symm

private theorem logOdds_sq_ratio_strictMono :
    StrictMonoOn (fun r => logOdds (r ^ 2) / logOdds r) (Ioo 0 1) := by
  intro x hx y hy hxy
  obtain ⟨c, hc, he₁⟩ := logOdds_sq_secant (a := 0) (b := x) le_rfl hx.1 hx.2
  obtain ⟨d, hd, he₂⟩ := logOdds_sq_secant hx.1.le hxy hy.2
  simp only [zero_pow (by decide : 2 ≠ 0), show logOdds 0 = 0 by simp [logOdds], sub_zero] at he₁
  have hcd : 2 * c / (1 + c ^ 2) < 2 * d / (1 + d ^ 2) := by
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
    have hcd' : c * d < 1 :=
      (mul_lt_mul_of_pos_left (hd.2.trans hy.2) hc.1).trans (by
        simpa using hc.2.trans hx.2)
    nlinarith [mul_pos (sub_pos.mpr (hc.2.trans hd.1)) (sub_pos.mpr hcd')]

  have hinc : 0 < logOdds y - logOdds x := by
    unfold logOdds
    have h₁ := Real.log_lt_log (show 0 < 1 + x by linarith [hx.1])
      (show 1 + x < 1 + y by linarith)
    have h₂ := Real.log_lt_log (show 0 < 1 - y by linarith [hy.2])
      (show 1 - y < 1 - x by linarith)
    linarith
  change logOdds (x ^ 2) / logOdds x < logOdds (y ^ 2) / logOdds y
  rw [he₁, mul_div_cancel_left₀ _ (logOdds_pos hx).ne']
  apply (lt_div_iff₀ (logOdds_pos hy)).2
  nlinarith [mul_pos hinc (sub_pos.mpr hcd)]

private noncomputable def biasEntropy (r : ℝ) : ℝ := binaryEntropy ((1 - r) / 2)

private theorem biasEntropy_continuous : ContinuousOn biasEntropy (Icc 0 1) := by
  exact binaryEntropy_continuousOn.comp (by fun_prop) (fun r hr =>
    ⟨by linarith [hr.2], by linarith [hr.1]⟩)

private theorem biasEntropy_deriv {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt biasEntropy (-logOdds r / (2 * Real.log 2)) r := by
  let p := (1 - r) / 2
  have hp : p ∈ Ioo 0 1 := ⟨by dsimp [p]; linarith [hr.2], by dsimp [p]; linarith [hr.1]⟩
  have hd := ((Real.hasDerivAt_binEntropy hp.1.ne' (ne_of_lt hp.2)).comp r
    (((hasDerivAt_id r).const_sub 1).div_const 2)).div_const (Real.log 2)
  have he : Real.log (1 - p) - Real.log p = logOdds r := by
    have hp' : 1 - p = (1 + r) / 2 := by dsimp [p]; ring
    rw [hp', show p = (1 - r) / 2 from rfl, Real.log_div (by linarith [hr.1]) (by norm_num),
      Real.log_div (by linarith [hr.2]) (by norm_num)]
    unfold logOdds
    ring
  have hd' : HasDerivAt (fun t => Real.binEntropy ((1 - t) / 2) / Real.log 2)
      (-logOdds r / (2 * Real.log 2)) r := by
    convert hd using 1
    · rfl
    · rw [← he]
      ring
  apply hd'.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hr.1 hr.2] with x hx
  exact Known.binaryEntropy_eq_binEntropy (p := (1 - x) / 2)
    (by linarith [hx.2]) (by linarith [hx.1])

private theorem biasEntropy_sq_deriv {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t => biasEntropy (t ^ 2)) (-(2 * r) * logOdds (r ^ 2) / (2 * Real.log 2)) r := by
  have hsq : r ^ 2 ∈ Ioo (0 : ℝ) 1 :=
    ⟨pow_pos hr.1 _, pow_lt_one₀ hr.1.le hr.2 (by decide : 2 ≠ 0)⟩
  convert (biasEntropy_deriv hsq).comp r ((hasDerivAt_id r).pow 2) using 1
  all_goals first | rfl | (simp only [id_eq, Nat.cast_ofNat, Nat.reduceSubDiff, pow_one, mul_one]; ring)

private theorem biasSlope_strictMono :
    StrictMonoOn (fun r => 2 * r * (logOdds (r ^ 2) / logOdds r)) (Ioo 0 1) := by
  intro x hx y hy hxy
  have hp : 0 < logOdds (x ^ 2) / logOdds x :=
    div_pos (logOdds_pos ⟨pow_pos hx.1 _, pow_lt_one₀ hx.1.le hx.2 (by decide : 2 ≠ 0)⟩)
      (logOdds_pos hx)
  have h := logOdds_sq_ratio_strictMono hx hy hxy
  exact (mul_lt_mul_of_pos_left h (show 0 < 2 * x by linarith [hx.1])).trans_le
    (mul_le_mul_of_nonneg_right (by linarith) (hp.trans h).le)

private theorem biasEntropy_secant {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ c ∈ Ioo a b, (biasEntropy (b ^ 2) - biasEntropy (a ^ 2)) /
        (biasEntropy b - biasEntropy a) =
      2 * c * (logOdds (c ^ 2) / logOdds c) := by
  have hsub : Icc a b ⊆ Icc (0 : ℝ) 1 := fun _ h => ⟨ha.trans h.1, h.2.trans hb⟩
  have hcont : ContinuousOn (fun t => biasEntropy (t ^ 2)) (Icc a b) :=
    biasEntropy_continuous.comp (continuous_id.pow 2).continuousOn (fun t ht =>
      ⟨sq_nonneg _, pow_le_one₀ (hsub ht).1 (hsub ht).2⟩)
  obtain ⟨c, hc, h⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
    (fun t => biasEntropy (t ^ 2)) (fun r => -(2 * r) * logOdds (r ^ 2) / (2 * Real.log 2))
    hab hcont (fun r hr => biasEntropy_sq_deriv ⟨ha.trans_lt hr.1, hr.2.trans_le hb⟩)
    biasEntropy (fun r => -logOdds r / (2 * Real.log 2))
    (biasEntropy_continuous.mono hsub)
    (fun r hr => biasEntropy_deriv ⟨ha.trans_lt hr.1, hr.2.trans_le hb⟩)
  have hn := (logOdds_pos ⟨ha.trans_lt hc.1, hc.2.trans_le hb⟩).ne'
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have he : biasEntropy b ≠ biasEntropy a := by
    apply ne_of_lt
    exact binaryEntropy_strictMonoOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      (by linarith)
  refine ⟨c, hc, ?_⟩
  field_simp [he, hn] at ⊢
  field_simp [hlog] at h
  linear_combination h

private theorem biasEntropy_inv {u : ℝ} (hu : u ∈ Icc 0 1) :
    biasEntropy (1 - 2 * invBinaryEntropy u) = u := by
  unfold biasEntropy
  rw [show (1 - (1 - 2 * invBinaryEntropy u)) / 2 = invBinaryEntropy u by ring]
  exact binaryEntropy_invBinaryEntropy hu.1 hu.2

private theorem bitSumEntropy_diag_bias (u : ℝ) :
    bitSumEntropy u u = biasEntropy ((1 - 2 * invBinaryEntropy u) ^ 2) := by
  unfold bitSumEntropy biasEntropy binaryConv
  congr 1
  ring

theorem bitSumEntropy_strictConcave_diagonal :
    StrictConcaveOn ℝ (Icc 0 1) (fun u => bitSumEntropy u u) := by
  apply strictConcaveOn_of_slope_strict_anti_adjacent (convex_Icc _ _)
  intro x y z hx hz hxy hyz
  have hy : y ∈ Icc (0 : ℝ) 1 := ⟨hx.1.trans hxy.le, hyz.le.trans hz.2⟩
  let r := fun u => 1 - 2 * invBinaryEntropy u
  have hr (u : ℝ) (hu : u ∈ Icc 0 1) : r u ∈ Icc (0 : ℝ) 1 := by
    have hp := invBinaryEntropy_mem_Icc hu.1 hu.2
    exact ⟨by dsimp [r]; linarith [hp.2], by dsimp [r]; linarith [hp.1]⟩
  have hlt (u v : ℝ) (hu : u ∈ Icc 0 1) (hv : v ∈ Icc 0 1) (h : u < v) :
      r v < r u := by
    dsimp [r]
    linarith [invBinaryEntropy_strictMonoOn hu hv h]
  obtain ⟨c, hc, h₁⟩ := biasEntropy_secant (hr y hy).1 (hlt x y hx hy hxy) (hr x hx).2
  obtain ⟨d, hd, h₂⟩ := biasEntropy_secant (hr z hz).1 (hlt y z hy hz hyz) (hr y hy).2
  have h₃ := biasSlope_strictMono
    (show d ∈ Ioo (0 : ℝ) 1 from ⟨(hr z hz).1.trans_lt hd.1, hd.2.trans_le (hr y hy).2⟩)
    (show c ∈ Ioo (0 : ℝ) 1 from ⟨(hr y hy).1.trans_lt hc.1, hc.2.trans_le (hr x hx).2⟩)
    (hd.2.trans hc.1)
  dsimp only at h₃
  rw [← h₁, ← h₂] at h₃
  dsimp only [r] at h₃
  rw [← bitSumEntropy_diag_bias, ← bitSumEntropy_diag_bias, ← bitSumEntropy_diag_bias,
    biasEntropy_inv hx, biasEntropy_inv hy, biasEntropy_inv hz] at h₃
  have hrev (a b c d : ℝ) : (a - b) / (c - d) = (b - a) / (d - c) := by
    rw [← neg_sub b a, ← neg_sub d c, neg_div_neg_eq]
  rwa [hrev (bitSumEntropy y y) (bitSumEntropy z z), hrev (bitSumEntropy x x) (bitSumEntropy y y)] at h₃

private theorem bernoulliGain_zero : bernoulliGain 0 = 0 := by
  have h : binaryEntropy 0 = 0 := by simp [binaryEntropy, negPLogP, log2]
  have h' : invBinaryEntropy 0 = 0 := by
    have hi := invBinaryEntropy_binaryEntropy (x := 0) (by norm_num) (by norm_num)
    rwa [h] at hi
  simp [bernoulliGain, bitSumEntropy, h', binaryConv, h]

private theorem bernoulliGain_one : bernoulliGain 1 = 0 := by
  have h : invBinaryEntropy 1 = 1 / 2 := by
    have hi := invBinaryEntropy_binaryEntropy (x := 1 / 2) (by norm_num) le_rfl
    rwa [Known.binaryEntropy_half] at hi
  rw [bernoulliGain, bitSumEntropy, h, binaryConv_half_right, Known.binaryEntropy_half, sub_self]

theorem bernoulliGain_half_pos : 0 < bernoulliGain (1 / 2) := by
  obtain ⟨-, hc⟩ := bitSumEntropy_strictConcave_diagonal
  have h := hc (show (0 : ℝ) ∈ Icc 0 1 by norm_num)
    (show (1 : ℝ) ∈ Icc 0 1 by norm_num) (by norm_num)
    (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
  have h₀ := bernoulliGain_zero
  have h₁ := bernoulliGain_one
  unfold bernoulliGain at *
  norm_num [smul_eq_mul] at h
  linarith

theorem bernoulliConstant_pos : 0 < bernoulliConstant :=
  one_div_pos.mpr (mul_pos (by norm_num) bernoulliGain_half_pos)

theorem bernoulliGain_secant {u : ℝ} (hu : u ∈ Icc 0 1) :
    2 * bernoulliGain (1 / 2) * min u (1 - u) ≤ bernoulliGain u := by
  have hc : ConcaveOn ℝ (Icc 0 1) bernoulliGain :=
    bitSumEntropy_strictConcave_diagonal.concaveOn.sub (convexOn_id (convex_Icc _ _))
  obtain ⟨-, hc⟩ := hc
  by_cases h : u ≤ 1 / 2
  · rw [min_eq_left (by linarith)]
    have hJ := hc (show (0 : ℝ) ∈ Icc 0 1 by norm_num)
      (show (1 / 2 : ℝ) ∈ Icc 0 1 by norm_num)
      (show 0 ≤ 1 - 2 * u by linarith) (show 0 ≤ 2 * u by linarith [hu.1]) (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, bernoulliGain_zero] at hJ
    rw [show 2 * u * (1 / 2) = u by ring] at hJ
    linarith
  · have ht : 1 / 2 < u := lt_of_not_ge h
    rw [min_eq_right (by linarith)]
    have hJ := hc (show (1 / 2 : ℝ) ∈ Icc 0 1 by norm_num)
      (show (1 : ℝ) ∈ Icc 0 1 by norm_num)
      (show 0 ≤ 2 * (1 - u) by linarith [hu.2]) (show 0 ≤ 2 * u - 1 by linarith) (by ring)
    simp only [smul_eq_mul, mul_one, bernoulliGain_one, mul_zero, add_zero] at hJ
    rw [show 2 * (1 - u) * (1 / 2) + (2 * u - 1) = u by ring] at hJ
    linarith

-- Check the axiom dependencies of the exported results.
run_cmd do
  for result in #[
      ``bitSumEntropy,
      ``bernoulliGain,
      ``bernoulliConstant,
      ``bitSumEntropy_comm,
      ``bitSumEntropy_convex_left,
      ``bitSumEntropy_strictConcave_diagonal,
      ``bernoulliGain_half_pos,
      ``bernoulliConstant_pos,
      ``bernoulliGain_secant] do
    let extra := (← Lean.collectAxioms result).filter
      (fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.EntropicDoublingExchangeable
