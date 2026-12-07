import InfoTheory.Core.Sanity
import InfoTheory.PaperProofs.BinaryMiExactModuliSupport.CmiTangent
import InfoTheory.PaperProofs.BinaryMiExactModuliSupport.BinaryBounds
import InfoTheory.PaperProofs.BinaryMiExactModuliSupport.Attainment

/-! One-dimensional comparisons used in the exact binary MI upper bound. -/

open Filter InfoTheory InfoTheory.Bridge InfoTheory.PaperProofs.MutualInformationSharpContinuity

namespace InfoTheory.PaperProofs.BinaryMiExactModuli

private noncomputable def binaryEntropyNat (p : ℝ) := entropyPairNat p (1 - p)

private lemma binaryEntropyNat_eq {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    binaryEntropyNat p = Real.log 2 * binaryEntropy p := by
  rw [binaryEntropyNat, entropyPairNat_eq hp (sub_nonneg.mpr hp1), G2_self_one_sub]

private lemma binaryEntropyNat_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1 / 2) :
    binaryEntropyNat a ≤ binaryEntropyNat b := by
  rw [binaryEntropyNat_eq ha (by linarith), binaryEntropyNat_eq (ha.trans hab) (by linarith)]
  exact mul_le_mul_of_nonneg_left (binaryEntropy_mono_half ha hab hb) (Real.log_nonneg (by norm_num))

private lemma binaryEntropyNat_le_half {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    binaryEntropyNat a ≤ binaryEntropyNat (1 / 2) := by
  rw [binaryEntropyNat_eq ha ha1, binaryEntropyNat_eq (by norm_num) (by norm_num),
    Sanity.binaryEntropy_half]
  exact mul_le_mul_of_nonneg_left (Known.binaryEntropy_le_one ha ha1) (Real.log_nonneg (by norm_num))

private lemma binaryEntropyNat_continuous : Continuous binaryEntropyNat := by
  unfold binaryEntropyNat entropyPairNat
  fun_prop

private lemma hasDerivAt_binaryEntropyNat {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    HasDerivAt binaryEntropyNat (Real.log (1 - p) - Real.log p) p := by
  have h₁ := hasDerivAt_entropyNat hp
  have h₂ := (hasDerivAt_entropyNat (sub_pos.mpr hp1)).comp p
    ((hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_id p))
  have he : binaryEntropyNat = (fun p => entropyNat p + entropyNat (1 - p) - entropyNat 1) := by
    funext p
    unfold binaryEntropyNat entropyPairNat
    rw [show p + (1 - p) = 1 by ring]
  rw [he]
  convert (h₁.add h₂).sub_const (entropyNat 1) using 1
  · funext v
    simp only [Function.comp_apply, Pi.add_apply]
  · ring

/-- Moving mass from the larger diagonal to the two equal off-diagonals does
not increase the information before the determinant reaches zero. -/
private lemma increase_off_mass {y t₀ t₁ : ℝ} (h₀ : 0 ≤ t₀) (h₀₁ : t₀ ≤ t₁)
    (h₁ : 0 < t₁) (hy : 0 ≤ y) (hx : 0 ≤ 1 - y - 2 * t₁)
    (hdet : t₁ ^ 2 ≤ (1 - y - 2 * t₁) * y) :
    tableInfoNat (1 - y - 2 * t₁) t₁ t₁ y ≤ tableInfoNat (1 - y - 2 * t₀) t₀ t₀ y := by
  let f (t : ℝ) := tableInfoNat (1 - y - 2 * t) t t y
  let d (t : ℝ) := 2 * (Real.log t + Real.log (1 - y - 2 * t + t) -
    Real.log (1 - y - 2 * t) - Real.log (t + y))
  have hy' : 0 < y := by
    refine lt_of_le_of_ne hy fun h => ?_
    have hdet' := hdet
    rw [← h, mul_zero] at hdet'
    nlinarith
  have hxc : 0 < 1 - y - 2 * t₁ := by
    refine lt_of_le_of_ne hx fun h => ?_
    rw [← h, zero_mul] at hdet
    nlinarith
  have hf : Continuous f := continuous_tableInfoNat_path (by fun_prop) continuous_id continuous_id continuous_const
  have hanti : AntitoneOn f (Set.Icc t₀ t₁) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) hf.continuousOn (f' := d)
    · intro s hs
      rw [interior_Icc] at hs
      have hs0 : 0 < s := h₀.trans_lt hs.1
      have hsx : 0 < 1 - y - 2 * s := by linarith [hs.2]
      have hh := hasDerivAt_tableInfoNat_path
        ((hasDerivAt_const s (1 - y)).sub ((hasDerivAt_id s).const_mul 2))
        (hasDerivAt_id s) (hasDerivAt_id s) (hasDerivAt_const s y) hsx hs0 hs0 hy'
      convert hh.hasDerivWithinAt using 1 <;> (simp only [f, d, id, Pi.sub_apply] <;> ring)
    · intro s hs
      rw [interior_Icc] at hs
      have hs0 : 0 < s := h₀.trans_lt hs.1
      have hsx : 0 < 1 - y - 2 * s := by linarith [hs.2]
      let x := 1 - y - 2 * s
      have hx' : 0 < x := hsx
      have hsdet : s ^ 2 ≤ x * y := by
        exact (pow_le_pow_left₀ hs0.le hs.2.le 2).trans
          (hdet.trans (mul_le_mul_of_nonneg_right (by dsimp [x]; linarith [hs.2]) hy))
      have h := Real.log_le_log (show 0 < s * (x + s) by positivity)
        (show s * (x + s) ≤ x * (s + y) by nlinarith only [hsdet])
      rw [Real.log_mul hs0.ne' (by positivity), Real.log_mul hx'.ne' (by positivity)] at h
      change 2 * (Real.log s + Real.log (x + s) - Real.log x - Real.log (s + y)) ≤ 0
      linarith only [h]
  exact hanti ⟨le_rfl, h₀₁⟩ ⟨h₀₁, le_rfl⟩ h₀₁

private lemma symmetric_diag_deriv {ε y : ℝ} (hε : 0 < ε) (hy : 0 < y)
    (hx : 0 < 1 - y - ε) :
    HasDerivAt (fun y => tableInfoNat (1 - y - ε) (ε / 2) (ε / 2) y)
      (Real.log y + 2 * Real.log (1 - y - ε + ε / 2) -
        Real.log (1 - y - ε) - 2 * Real.log (y + ε / 2)) y := by
  have h := hasDerivAt_tableInfoNat_path
    (((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id y)).sub_const ε)
    (hasDerivAt_const y (ε / 2)) (hasDerivAt_const y (ε / 2)) (hasDerivAt_id y)
    hx (by positivity) (by positivity) hy
  convert h using 1
  · funext s
    simp only [Pi.sub_apply, id]
  · simp only [Pi.sub_apply, id, add_comm (ε / 2) y]
    ring

private lemma binary_gap_deriv {ε y : ℝ} (hε : 0 < ε) (hy : 0 < y)
    (hx : 0 < 1 - y - ε) :
    HasDerivAt (fun y => binaryEntropyNat (y + ε) -
      tableInfoNat (1 - y - ε) (ε / 2) (ε / 2) y)
      (2 * Real.log (1 - y - ε) + 2 * Real.log (y + ε / 2) -
        Real.log (y + ε) - Real.log y - 2 * Real.log (1 - y - ε + ε / 2)) y := by
  have h := (hasDerivAt_binaryEntropyNat (p := y + ε) (by positivity) (by linarith)).comp y
    ((hasDerivAt_id y).add_const ε)
  convert h.sub (symmetric_diag_deriv hε hy hx) using 1
  · funext v
    simp only [Pi.sub_apply, Function.comp_apply, id]
  · rw [show 1 - (y + ε) = 1 - y - ε by ring]
    ring

private lemma diag_det_mono {ε a b : ℝ} (hab : a ≤ b) (hb : b ≤ (1 - ε) / 2) :
    a * (1 - ε - a) ≤ b * (1 - ε - b) := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr hab) (show 0 ≤ 1 - ε - a - b by linarith)]

private lemma cubic_deriv_numerator (ε y : ℝ) :
    (1 - y - ε)^2 * (y + ε / 2)^2 -
      (y + ε) * y * (1 - y - ε + ε / 2)^2 =
      ε * binaryMiCubic (ε / 2) (y + ε / 2) := by
  unfold binaryMiCubic
  ring

private lemma compare_gap_deriv {ε y : ℝ} (hε : 0 < ε) (hy : 0 < y) (hx : 0 < 1 - y - ε) :
    let d := 2 * Real.log (1 - y - ε) + 2 * Real.log (y + ε / 2) -
      Real.log (y + ε) - Real.log y - 2 * Real.log (1 - y - ε + ε / 2)
    (0 ≤ binaryMiCubic (ε / 2) (y + ε / 2) → 0 ≤ d) ∧
    (binaryMiCubic (ε / 2) (y + ε / 2) ≤ 0 → d ≤ 0) := by
  let x := 1 - y - ε
  have hx' : 0 < x := hx
  let N := x^2 * (y + ε / 2)^2
  let D := (y + ε) * y * (x + ε / 2)^2
  have hn : 0 < N := by positivity
  have hd : 0 < D := by positivity
  have he : Real.log N - Real.log D =
      2 * Real.log (1 - y - ε) + 2 * Real.log (y + ε / 2) -
        Real.log (y + ε) - Real.log y - 2 * Real.log (1 - y - ε + ε / 2) := by
    unfold N D
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity : y + ε ≠ 0) hy.ne', Real.log_pow, Real.log_pow, Real.log_pow]
    dsimp [x]
    ring
  dsimp only
  rw [← he]
  have hfac : N - D = ε * binaryMiCubic (ε / 2) (y + ε / 2) := cubic_deriv_numerator ε y
  exact ⟨fun h => sub_nonneg.mpr (Real.log_le_log hd (sub_nonneg.mp (hfac.symm ▸ mul_nonneg hε.le h))),
    fun h => sub_nonpos.mpr (Real.log_le_log hn (sub_nonpos.mp (hfac.symm ▸ mul_nonpos_of_nonneg_of_nonpos hε.le h)))⟩

/-- Threshold for the upper comparison of diagonal mass. -/
private lemma positive_det_at_half {ε : ℝ} (hε : 0 < ε) (hε' : ε < Real.sqrt 2 - 1) :
    (ε / 2)^2 < (1 / 2 - ε) * (1 - ε - (1 / 2 - ε)) := by
  have h : 1 + ε < Real.sqrt 2 := by linarith
  have hsq := sq_lt_sq₀ (show 0 ≤ 1 + ε by positivity) (Real.sqrt_nonneg 2) |>.mpr h
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq
  nlinarith

/-- With fixed off-diagonal entries, the information increases as the diagonal
becomes more balanced in the nonnegative-determinant part of the half interval. -/
private lemma diag_information_compare {ε a b : ℝ} (hε : 0 < ε) (ha : 0 < a)
    (hab : a ≤ b) (hb : b ≤ (1 - ε) / 2)
    (hdet : (ε / 2)^2 ≤ a * (1 - ε - a)) :
    tableInfoNat (1 - a - ε) (ε / 2) (ε / 2) a ≤ tableInfoNat (1 - b - ε) (ε / 2) (ε / 2) b := by
  let f (y : ℝ) := tableInfoNat (1 - y - ε) (ε / 2) (ε / 2) y
  let f' (y : ℝ) := Real.log y + 2 * Real.log (1 - y - ε + ε / 2) -
    Real.log (1 - y - ε) - 2 * Real.log (y + ε / 2)
  have hc : Continuous f := continuous_tableInfoNat_path (by fun_prop) continuous_const
    continuous_const continuous_id
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) hc.continuousOn
    (f' := f') (by
      intro y hy
      rw [interior_Icc] at hy
      have hy' : 0 < y := ha.trans hy.1
      have hx' : 0 < 1 - y - ε := by linarith [hy.2]
      exact (symmetric_diag_deriv hε hy' hx').hasDerivWithinAt)
    (by
      intro y hy
      rw [interior_Icc] at hy
      have hy' : 0 < y := ha.trans hy.1
      let x := 1 - y - ε
      let t := ε / 2
      have hx : 0 < x := by dsimp [x]; linarith [hy.2]
      have hxy : 0 ≤ x - y := by dsimp [x]; linarith [hy.2]
      have ht : 0 < t := by positivity
      have hdet' : 0 ≤ x * y - t ^ 2 := by
        have h := hdet.trans (diag_det_mono hy.1.le (hy.2.le.trans hb))
        dsimp [x, t]
        nlinarith only [h]
      have hid : y * (x + t)^2 - x * (y + t)^2 = (x - y) * (x * y - t^2) := by ring
      have hlog := Real.log_le_log (show 0 < x * (y + t)^2 by positivity)
        (show x * (y + t)^2 ≤ y * (x + t)^2 from
          sub_nonneg.mp (hid.symm ▸ mul_nonneg hxy hdet'))
      rw [Real.log_mul hx.ne' (by positivity), Real.log_mul hy'.ne' (by positivity),
        Real.log_pow, Real.log_pow] at hlog
      norm_num at hlog
      change 0 ≤ Real.log y + 2 * Real.log (x + t) - Real.log x - 2 * Real.log (y + t)
      linarith only [hlog])
  exact hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

private noncomputable def reducedGap (ε y : ℝ) : ℝ :=
  binaryEntropyNat (min (1 / 2) (y + ε)) -
    if (ε / 2)^2 ≤ y * (1 - ε - y)
      then tableInfoNat (1 - y - ε) (ε / 2) (ε / 2) y
      else 0

private lemma optimize_reduced_gap {ε b y : ℝ} (hε : 0 < ε)
    (hε' : ε < Real.sqrt 2 - 1) (hb : b ∈ Set.Ioo (ε / 2) (1 / 2 - ε / 2))
    (hroot : binaryMiCubic (ε / 2) b = 0) (hy : 0 ≤ y) (hy' : y ≤ (1 - ε) / 2) :
    reducedGap ε y ≤ binaryEntropyNat (b + ε / 2) -
      tableInfoNat (1 - (b + ε / 2)) (ε / 2) (ε / 2) (b - ε / 2) := by
  let t := ε / 2
  let s := 1 / 2 - ε
  let m := (1 - ε) / 2
  let x (v : ℝ) := 1 - v - ε
  let y₀ := (1 - ε - Real.sqrt (1 - 2 * ε)) / 2
  let yopt := b - t
  let f (v : ℝ) := binaryEntropyNat (v + ε) - tableInfoNat (x v) t t v
  have hεhalf : ε < 1 / 2 := by
    have hs : Real.sqrt 2 < (3 / 2 : ℝ) :=
      (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 3 / 2)).mpr (by norm_num)
    linarith
  have hs0 : 0 < s := by dsimp [s]; linarith
  have hsm : s ≤ m := by dsimp [s, m]; linarith
  have hy₀m : y₀ ≤ m := by dsimp [y₀, m]; linarith [Real.sqrt_nonneg (1 - 2 * ε)]
  have hy₀det : y₀ * (1 - ε - y₀) = t ^ 2 := by
    dsimp [y₀, t]
    nlinarith only [Real.sq_sqrt (show 0 ≤ 1 - 2 * ε by linarith)]
  have hy₀0 : 0 < y₀ := by
    by_contra h
    have hfac : 0 ≤ 1 - ε - y₀ := by linarith
    nlinarith only [hy₀det, mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h) hfac,
      show 0 < t ^ 2 from pow_pos (by positivity) _]
  have hsd := positive_det_at_half hε hε'
  have hy₀s : y₀ < s := by
    by_contra h
    have hdet := diag_det_mono (le_of_not_gt h) hy₀m
    dsimp only [s] at hdet
    dsimp [t] at hy₀det
    linarith only [hsd, hy₀det, hdet]
  have hyopt_s : yopt < s := by dsimp [yopt, t, s]; linarith [hb.2]
  have h₀x : 0 < x y₀ := by
    dsimp [x]
    dsimp [s] at hy₀s
    linarith only [hy₀s]
  have hdet0 : x y₀ * y₀ = t ^ 2 := by dsimp [x]; nlinarith only [hy₀det]
  have hproduct : x y₀ * (y₀ + t)^2 = y₀ * (x y₀ + t)^2 := by
    have hid : x y₀ * (y₀ + t)^2 - y₀ * (x y₀ + t)^2 = (x y₀ - y₀) * (t^2 - x y₀ * y₀) := by ring
    rw [hdet0, sub_self, mul_zero] at hid
    exact sub_eq_zero.mp hid
  have hcubic₀ : 0 < binaryMiCubic (ε / 2) (y₀ + ε / 2) := by
    have hpos : 0 < y₀ * (x y₀ + t)^2 * (x y₀ - (y₀ + ε)) := by
      have hsub : 0 < x y₀ - (y₀ + ε) := by dsimp [x, s] at *; linarith
      positivity
    have heq : x y₀ ^ 2 * (y₀ + t)^2 - (y₀ + ε) * y₀ * (x y₀ + t)^2 =
        y₀ * (x y₀ + t)^2 * (x y₀ - (y₀ + ε)) := by
      linear_combination x y₀ * hproduct
    have hh := cubic_deriv_numerator ε y₀
    change _ = ε * binaryMiCubic (ε / 2) (y₀ + ε / 2) at hh
    change x y₀ ^ 2 * (y₀ + t)^2 - (y₀ + ε) * y₀ * (x y₀ + t)^2 = _ at hh
    rw [heq] at hh
    exact pos_of_mul_pos_right (hh ▸ hpos) hε.le
  have hy₀opt : y₀ < yopt := by
    by_contra h
    have h₀ : y₀ + ε / 2 ∈ Set.Icc (0 : ℝ) (1 / 2) :=
      ⟨by positivity, by dsimp [s] at hy₀s; linarith⟩
    have hb' : b ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by linarith [hb.1], by linarith [hb.2]⟩
    have hc := (binaryMiCubic_strictAnti (show 0 ≤ ε / 2 by positivity)).antitoneOn hb' h₀
      (show b ≤ y₀ + ε / 2 by dsimp [yopt, t] at h; linarith)
    rw [hroot] at hc
    exact hcubic₀.not_ge hc
  have hf : Continuous f := (binaryEntropyNat_continuous.comp (by fun_prop)).sub
    (continuous_tableInfoNat_path (by unfold x; fun_prop) continuous_const continuous_const continuous_id)
  let f' (v : ℝ) := 2 * Real.log (x v) + 2 * Real.log (v + t) -
      Real.log (v + ε) - Real.log v - 2 * Real.log (x v + t)
  have hd (v : ℝ) (hv0 : 0 < v) (hvs : v ≤ s) : HasDerivAt f (f' v) v := by
    refine binary_gap_deriv hε hv0 ?_
    dsimp [s] at hvs
    linarith
  have hyhalf (v : ℝ) (hv : v ∈ Set.Icc y₀ s) : v + ε / 2 ∈ Set.Icc (0 : ℝ) (1 / 2) :=
    ⟨by linarith [hv.1], by dsimp [s] at hv; linarith [hv.2]⟩
  have hbmem : b ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by linarith [hb.1], by linarith [hb.2]⟩
  have hmono : MonotoneOn f (Set.Icc y₀ yopt) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) hf.continuousOn (f' := f')
    · intro v hv
      rw [interior_Icc] at hv
      exact (hd v (hy₀0.trans hv.1) (hv.2.le.trans hyopt_s.le)).hasDerivWithinAt
    · intro v hv
      rw [interior_Icc] at hv
      have hsign := (binaryMiCubic_strictAnti (show 0 ≤ ε / 2 by positivity)).antitoneOn
        (hyhalf v ⟨hv.1.le, hv.2.le.trans hyopt_s.le⟩) hbmem (show v + ε / 2 ≤ b by
          dsimp [yopt, t] at hv; linarith [hv.2])
      rw [hroot] at hsign
      exact (compare_gap_deriv hε (hy₀0.trans hv.1) (by dsimp [s] at hyopt_s; linarith [hv.2])).1 hsign
  have hanti : AntitoneOn f (Set.Icc yopt s) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) hf.continuousOn (f' := f')
    · intro v hv
      rw [interior_Icc] at hv
      exact (hd v (hy₀0.trans (hy₀opt.trans hv.1)) hv.2.le).hasDerivWithinAt
    · intro v hv
      rw [interior_Icc] at hv
      have hsign := (binaryMiCubic_strictAnti (show 0 ≤ ε / 2 by positivity)).antitoneOn
        hbmem (hyhalf v ⟨hy₀opt.le.trans hv.1.le, hv.2.le⟩) (show b ≤ v + ε / 2 by
          dsimp [yopt, t] at hv; linarith [hv.1])
      rw [hroot] at hsign
      exact (compare_gap_deriv hε (hy₀0.trans (hy₀opt.trans hv.1))
        (by dsimp [s] at hv; linarith [hv.2])).2 hsign
  have hmax (v : ℝ) (hv : v ∈ Set.Icc y₀ s) : f v ≤ f yopt := by
    rcases le_total v yopt with h | h
    · exact hmono ⟨hv.1, h⟩ ⟨hy₀opt.le, le_rfl⟩ h
    · exact hanti ⟨le_rfl, hyopt_s.le⟩ ⟨h, hv.2⟩ h
  have hcomp : reducedGap ε y ≤ f yopt := by
    by_cases hlow : y < y₀
    · have hdlt : y * (1 - ε - y) < t ^ 2 := by
        have hfac : 0 < (y₀ - y) * (1 - ε - y₀ - y) := mul_pos (sub_pos.mpr hlow) (by
          dsimp [m] at hy₀m
          linarith only [hy₀m, hlow])
        nlinarith only [hfac, hy₀det]
      have hI₀ := tableInfoNat_independent h₀x.le (show 0 ≤ t by positivity) (show 0 ≤ t by positivity)
        hy₀0.le (by nlinarith only [hdet0])
      have he : f y₀ = binaryEntropyNat (y₀ + ε) := by simp [f, hI₀]
      unfold reducedGap
      rw [ite_eq_right (not_le.mpr hdlt), sub_zero,
        min_eq_right (show y + ε ≤ 1 / 2 by dsimp [s] at hy₀s; linarith)]
      have hh : binaryEntropyNat (y + ε) ≤ binaryEntropyNat (y₀ + ε) :=
        binaryEntropyNat_mono (by positivity) (by linarith) (by dsimp [s] at hy₀s; linarith)
      rw [← he] at hh
      exact hh.trans (hmax y₀ ⟨le_rfl, hy₀s.le⟩)
    have hd : t ^ 2 ≤ y * (1 - ε - y) :=
      hy₀det ▸ diag_det_mono (le_of_not_gt hlow) hy'
    by_cases hys : y ≤ s
    · unfold reducedGap
      rw [ite_eq_left hd, min_eq_right (show y + ε ≤ 1 / 2 by dsimp [s] at hys; linarith)]
      exact hmax y ⟨le_of_not_gt hlow, hys⟩
    have hs_y : s ≤ y := le_of_not_ge hys
    have hJ := diag_information_compare hε hs0 hs_y hy' (by exact hsd.le)
    unfold reducedGap
    rw [ite_eq_left hd, min_eq_left (show 1 / 2 ≤ y + ε by dsimp [s] at hs_y; linarith)]
    have hf_s : f s = binaryEntropyNat (1 / 2) - tableInfoNat (1 - s - ε) t t s := by
      unfold f x
      rw [show s + ε = 1 / 2 by dsimp [s]; ring]
    exact (show binaryEntropyNat (1 / 2) -
      tableInfoNat (1 - y - ε) t t y ≤ f s by
        rw [hf_s]
        exact sub_le_sub le_rfl hJ).trans (hmax s ⟨hy₀s.le, le_rfl⟩)
  have heopt : f yopt = binaryEntropyNat (b + ε / 2) -
      tableInfoNat (1 - (b + ε / 2)) (ε / 2) (ε / 2) (b - ε / 2) := by
    dsimp [f, x, yopt, t]
    rw [show b - ε / 2 + ε = b + ε / 2 by ring,
      show 1 - (b - ε / 2) - ε = 1 - (b + ε / 2) by ring]
  simpa only [heopt] using hcomp

private lemma entropyNat_swap (p : ℝ) : binaryEntropyNat (1 - p) = binaryEntropyNat p := by
  unfold binaryEntropyNat entropyPairNat
  rw [show 1 - (1 - p) = p by ring, add_comm (1 - p)]
  ring

private lemma bound_binary_gap {ε p x a b y root : ℝ} (hε : 0 < ε) (hε' : ε < Real.sqrt 2 - 1)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) (hy : 0 ≤ y)
    (hsum : x + a + b + y = 1) (hxP : 1 - p - ε ≤ x) (hyP : p - ε ≤ y) (he : a + b ≤ ε)
    (hr : root ∈ Set.Ioo (ε / 2) (1 / 2 - ε / 2)) (hroot : binaryMiCubic (ε / 2) root = 0) :
    binaryEntropyNat p - tableInfoNat x a b y ≤ binaryEntropyNat (root + ε / 2) -
      tableInfoNat (1 - (root + ε / 2)) (ε / 2) (ε / 2) (root - ε / 2) := by
  wlog hxy : y ≤ x generalizing p x a b y
  · have h := this (p := 1 - p) (x := y) (y := x) (by linarith) (by linarith)
      hy ha hb hx (by linarith) (by linarith) (by linarith) he (le_of_not_ge hxy)
    rwa [entropyNat_swap, ← tableInfoNat_swap_diag x a b y] at h
  have hεhalf : ε < 1 / 2 := by
    have hs : Real.sqrt 2 < (3 / 2 : ℝ) :=
      (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 3 / 2)).mpr (by norm_num)
    linarith
  let x' := 1 - y - ε
  let t := ε / 2
  let t₀ := (a + b) / 2
  have hyhalf : y ≤ 1 / 2 := by linarith
  have hx' : 0 < x' := by dsimp [x']; linarith
  have hH : binaryEntropyNat p ≤ binaryEntropyNat (min (1 / 2) (y + ε)) := by
    by_cases h : y + ε ≤ 1 / 2
    · rw [min_eq_right h]
      exact binaryEntropyNat_mono hp (by linarith) h
    · rw [min_eq_left (le_of_not_ge h)]
      exact binaryEntropyNat_le_half hp hp1
  have hd : (if t^2 ≤ x' * y then tableInfoNat x' t t y else 0) ≤ tableInfoNat x a b y := by
    by_cases ht : t^2 ≤ x' * y
    · rw [ite_eq_left ht]
      have hx'' : x' ≤ x := by dsimp [x']; linarith
      have htt : t₀ ≤ t := by dsimp [t₀, t]; linarith
      have ht₀ : 0 ≤ t₀ := by positivity
      have hdet : t₀^2 ≤ x * y := (pow_le_pow_left₀ ht₀ htt 2).trans
        (ht.trans (mul_le_mul_of_nonneg_right hx'' hy))
      have h := increase_off_mass ht₀ htt (show 0 < t by positivity) hy
        (show 0 ≤ 1 - y - 2 * t by dsimp [t]; linarith) (by
          rw [show 1 - y - 2 * t = x' by dsimp [x', t]; ring]
          exact ht)
      rw [show 1 - y - 2 * t = x' by dsimp [x', t]; ring,
        show 1 - y - 2 * t₀ = x by dsimp [t₀]; linarith] at h
      exact h.trans (tableInfoNat_symmetrize hx ha hb hy hdet)
    · rw [ite_eq_right ht]
      exact tableInfoNat_nonneg hx ha hb hy
  have hbound := sub_le_sub hH hd
  by_cases hsort : y ≤ x'
  · have h := optimize_reduced_gap hε hε' hr hroot hy (show y ≤ (1 - ε) / 2 by dsimp [x'] at hsort; linarith)
    refine le_trans hbound (Eq.trans_le ?_ h)
    unfold reducedGap
    change _ - (if t^2 ≤ x' * y then tableInfoNat x' t t y else 0) = _
    rw [mul_comm x' y]
    congr 3; dsimp [x']; ring
  · have hsort' : x' ≤ y := le_of_not_ge hsort
    have hx'half : x' ≤ (1 - ε) / 2 := by dsimp [x'] at *; linarith
    have hv : 1 / 2 ≤ x' + ε := by dsimp [x']; linarith
    have hyv : 1 / 2 ≤ y + ε := by linarith
    have h := optimize_reduced_gap hε hε' hr hroot hx'.le hx'half
    refine le_trans hbound (Eq.trans_le ?_ h)
    unfold reducedGap
    rw [min_eq_left hv, min_eq_left hyv]
    have heq : 1 - x' - ε = y := by dsimp [x']; ring
    have heq' : 1 - ε - x' = y := by dsimp [x']; ring
    rw [heq, heq', ← tableInfoNat_swap_diag x' t t y]

private lemma family_nat_exact {ε b : ℝ}
    (hε : 0 < ε ∧ ε < Real.sqrt 2 - 1) (hb : b = binaryMiRoot ε hε) :
    binaryEntropyNat (b + ε / 2) - tableInfoNat (1 - (b + ε / 2)) (ε / 2) (ε / 2) (b - ε / 2) =
      Real.log 2 * binaryMiModulus ε := by
  subst b
  let b := binaryMiRoot ε hε
  let p := b + ε / 2
  have hs := (binaryMiRoot_spec ε hε).1
  have hp0 : 0 ≤ p := by dsimp [p, b]; linarith [hs.1]
  have hp1 : p ≤ 1 := by dsimp [p, b]; linarith [hs.2]
  have hep : ε ≤ p := by dsimp [p, b]; linarith [hs.1]
  let P := tabDist (1 - p) 0 0 p (by linarith) le_rfl le_rfl hp0 (by ring)
  let Q := tabDist (1 - p) (ε / 2) (ε / 2) (p - ε) (by linarith) (by linarith [hε.1])
    (by linarith [hε.1]) (by linarith) (by ring)
  have hI : mutualInfo P - mutualInfo Q =
      2 * (binaryEntropy p - binaryEntropy (p - ε / 2)) + p * binaryEntropy (ε / p) + ε :=
    (binary_family hε.1 hep hp1).2
  have hPs : tab2 (1 - p) 0 0 p = P.pmf := rfl
  have hQs : tab2 (1 - p) (ε / 2) (ε / 2) (p - ε) = Q.pmf := rfl
  have hP' := tableInfoNat_eq (sub_nonneg.mpr hp1) (le_refl (0 : ℝ)) (le_refl (0 : ℝ)) hp0
  rw [tableInfoNat_diag, hPs, ← mi_eq_block] at hP'
  have hQ' := tableInfoNat_eq (sub_nonneg.mpr hp1) (show 0 ≤ ε / 2 by linarith [hε.1])
    (show 0 ≤ ε / 2 by linarith [hε.1]) (sub_nonneg.mpr hep)
  rw [hQs, ← mi_eq_block] at hQ'
  have he : entropyPairNat (1 - p) p = binaryEntropyNat p := by
    unfold binaryEntropyNat entropyPairNat
    rw [add_comm (1 - p)]
    ring
  change binaryEntropyNat p - tableInfoNat (1 - p) (ε / 2) (ε / 2) (b - ε / 2) = _
  rw [he] at hP'
  rw [show b - ε / 2 = p - ε by dsimp [p]; ring, hP', hQ', ← mul_sub, hI,
    binaryMiModulus, dite_eq_left hε]
  simp only [p, b]
  rw [show binaryMiRoot ε hε + ε / 2 - ε / 2 = binaryMiRoot ε hε by ring]

/-- The exact unrestricted total-variation continuity modulus of binary MI, in bits. -/
theorem binary_mi_exact_modulus {ε : ℝ} (hε : 0 ≤ ε) :
    miModulus 2 ε = binaryMiModulus ε := by
  refine le_antisymm ?_ (binary_mi_modulus_lower hε)
  by_cases hsat : Real.sqrt 2 - 1 ≤ ε
  · have hsat0 : 0 < Real.sqrt 2 - 1 := by
      have h := (Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)).mpr (by norm_num : (1 : ℝ)^2 < 2)
      linarith
    rw [binary_mi_saturation hsat, binaryMiModulus,
      dite_eq_right (fun h => h.2.not_ge hsat), ite_eq_right ((hsat0.trans_le hsat).not_ge)]
  rcases eq_or_lt_of_le hε with rfl | he
  · simp [binaryMiModulus, binary_mi_zero]
  have he' : ε < Real.sqrt 2 - 1 := lt_of_not_ge hsat
  let root := binaryMiRoot ε ⟨he, he'⟩
  obtain ⟨hr, hrpoly⟩ := binaryMiRoot_spec ε ⟨he, he'⟩
  obtain ⟨P, Q, ht, hd, hI⟩ := mi_modulus_attained (d := 2) (by decide) hε
  let p := P.pmf (1, 1)
  let x := Q.pmf (0, 0)
  let a := Q.pmf (0, 1)
  let b := Q.pmf (1, 0)
  let y := Q.pmf (1, 1)
  have hp' : tab2 (P.pmf (0, 0)) 0 0 p = P.pmf := by
    have h := tab2_eta P.pmf
    rw [hd 0 1 (by decide), hd 1 0 (by decide)] at h
    exact h
  have hp1 : P.pmf (0, 0) = 1 - p := by
    have h := P.sum_one
    rw [← hp', sum_tab2 (fun a => a) (P.pmf (0, 0)) 0 0 p] at h
    linarith only [h]
  rw [hp1] at hp'
  have hq : tab2 x a b y = Q.pmf := tab2_eta Q.pmf
  have hsum : x + a + b + y = 1 := (sum_tab2 (fun a => a) x a b y).symm.trans (hq ▸ Q.sum_one)
  have htv := ht
  rw [tvDistance_eq_one_sub_sum_min, ← hp', ← hq, sum_tab2_two,
    min_eq_left (show 0 ≤ a from Q.nonneg (0, 1)), min_eq_left (show 0 ≤ b from Q.nonneg (1, 0))] at htv
  have ho : 1 - ε ≤ min (1 - p) x + min p y := by linarith
  have hpx : 1 - p - ε ≤ x := by linarith [min_le_right (1 - p) x, min_le_left p y]
  have hpy : p - ε ≤ y := by linarith [min_le_left (1 - p) x, min_le_right p y]
  have he'': a + b ≤ ε := by linarith [min_le_right (1 - p) x, min_le_right p y]
  have hp0 : 0 ≤ p := P.nonneg _
  have hpmax : p ≤ 1 := by linarith [P.nonneg (0, 0), hp1]
  have h := bound_binary_gap he he' hp0 hpmax (Q.nonneg (0,0)) (Q.nonneg (0,1))
    (Q.nonneg (1,0)) (Q.nonneg (1,1)) hsum hpx hpy he'' hr hrpoly
  have hnatP := tableInfoNat_eq (sub_nonneg.mpr hpmax) (le_refl (0 : ℝ)) (le_refl (0 : ℝ)) hp0
  rw [hp', ← mi_eq_block, tableInfoNat_diag] at hnatP
  have hnatQ := tableInfoNat_eq (Q.nonneg (0,0)) (Q.nonneg (0,1)) (Q.nonneg (1,0)) (Q.nonneg (1,1))
  change tableInfoNat x a b y = _ * J (tab2 x a b y) at hnatQ
  rw [hq, ← mi_eq_block] at hnatQ
  have hsym : binaryEntropyNat p = entropyPairNat (1 - p) p := by
    unfold binaryEntropyNat entropyPairNat
    rw [add_comm p]
    ring
  rw [hsym, hnatP, hnatQ, family_nat_exact ⟨he, he'⟩ rfl] at h
  apply le_of_mul_le_mul_left _ (Real.log_pos (by norm_num : (1 : ℝ) < 2))
  rw [← hI, mul_sub]
  exact h

/-- The small-radius expansion of the exact binary MI modulus. -/
theorem binary_mi_exact_expansion :
    Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
      (fun ε : ℝ => miModulus 2 ε - (binaryEntropy ε + ε - ε * Real.sqrt ε / Real.log 2))
      (fun ε => ε ^ 2) := by
  refine binary_mi_candidate_expansion.congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [binary_mi_exact_modulus hε.le]

end InfoTheory.PaperProofs.BinaryMiExactModuli
