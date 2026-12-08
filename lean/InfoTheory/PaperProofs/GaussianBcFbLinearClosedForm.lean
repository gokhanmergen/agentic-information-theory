import InfoTheory.Known.Certificates.GaussianBcFeedbackSumCapacity

/-!
# Closed form of the symmetric linear-feedback sum rate, and two consequences of `Statement`

Frozen objects: `InfoTheory.Problems.GaussianBcFeedbackSumCapacity`.

* `linearFbSumRate_symm_eq`: for `h ≠ 0`, `P > 0` and the unique `t > 1` with
  `(t+1)²(t-1) = 2 h² P t`, the frozen formula side equals `log₂ t` exactly.
* `exists_cubic_root`: such a `t` exists.
* `linearFbSumRate_le_slope`: for all gains, `linearFbSumRate h₁ h₂ P ≤ max(h₁²,h₂²) P / (2 ln 2)`
  (linear feedback has no first-order low-SNR gain).
* `statement_imp_closedForm`, `statement_imp_no_first_order_gain`: if `Statement` holds then the
  operational feedback sum-capacity equals `log₂ t` and is at most `h² P / (2 ln 2)` bits for
  every `P > 0`; i.e. a single feedback scheme with more than `1/2` nat per unit energy refutes it.
-/

open scoped ENNReal

namespace InfoTheory.PaperProofs.GaussianBcFbLinearClosedForm

open InfoTheory InfoTheory.Problems.GaussianBcFeedbackSumCapacity
open InfoTheory.Known.Certificates.GaussianBcFeedbackSumCapacity

lemma log2_le_log2 {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : log2 x ≤ log2 y :=
  div_le_div_of_nonneg_right (Real.log_le_log hx hxy) (Real.log_pos one_lt_two).le

lemma half_log2_sq {t : ℝ} (_ht : 0 < t) : (1 / 2 : ℝ) * log2 (t ^ 2) = log2 t := by
  simp only [log2, Real.log_pow]; push_cast; ring

lemma half_log2_mul {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (1 / 2 : ℝ) * log2 x + (1 / 2 : ℝ) * log2 y = (1 / 2 : ℝ) * log2 (x * y) := by
  simp only [log2, Real.log_mul hx.ne' hy.ne']; ring

/-- Algebraic consequences of the cubic: `a ≤ t² - 1 < 2a`. -/
lemma cubic_bounds {a t : ℝ} (ha : 0 < a) (_ht : 1 < t)
    (hc : 2 * a * t ≤ (t + 1) ^ 2 * (t - 1)) : a ≤ t ^ 2 - 1 := by
  by_contra hlt
  push Not at hlt
  have h1 : (t + 1) ^ 2 * (t - 1) = (t + 1) * (t ^ 2 - 1) := by ring
  have : (t + 1) * (t ^ 2 - 1) < (t + 1) * a := by
    apply mul_lt_mul_of_pos_left hlt; linarith
  nlinarith

/-- **Upper bound.** If `t > 1` and `2h²Pt ≤ (t+1)²(t-1)`, then `linearFbSumRate h h P ≤ log₂ t`. -/
theorem linearFbSumRate_symm_le {h P t : ℝ} (hh : h ≠ 0) (hP : 0 < P) (ht : 1 < t)
    (hc : 2 * (h ^ 2 * P) * t ≤ (t + 1) ^ 2 * (t - 1)) :
    linearFbSumRate h h P ≤ log2 t := by
  refine csSup_le (linearFbSum_nonempty hP.le) fun s ⟨R₁, R₂, hR, hs⟩ => ?_
  obtain ⟨-, -, P₁, P₂, ρ, hP₁, hP₂, hsum, hρ0, hρ1, hr1, hr2, hr12⟩ := hR
  subst hs
  set a := h ^ 2 * P with ha_def
  have hh2 : 0 < h ^ 2 := by positivity
  have ha : 0 < a := by positivity
  have habs : |h * h| = h ^ 2 := by rw [abs_mul_self, sq]
  set q := Real.sqrt (P₁ * P₂) with hq
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hq2 : q ^ 2 = P₁ * P₂ := Real.sq_sqrt (mul_nonneg hP₁ hP₂)
  have h2q : 2 * q ≤ P₁ + P₂ := by nlinarith [sq_nonneg (P₁ - P₂)]
  -- bound (ii): the sum constraint
  have hsumle : R₁ + R₂ ≤ (1 / 2 : ℝ) * log2 (1 + a * (1 + ρ)) := by
    refine le_trans hr12 (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    have hterm0 : 0 ≤ 2 * |h * h| * q * ρ := by positivity
    apply log2_le_log2
    · nlinarith
    · rw [habs, ha_def, ← hsum]
      have : 2 * q * ρ ≤ (P₁ + P₂) * ρ := mul_le_mul_of_nonneg_right h2q hρ0
      nlinarith
  -- bound (i): the individual constraints
  set w := 1 - ρ ^ 2 with hw
  have hw0 : 0 ≤ w := by nlinarith
  have hx1 : 0 < 1 + h ^ 2 * P₁ * w := by positivity
  have hx2 : 0 < 1 + h ^ 2 * P₂ * w := by positivity
  have hindle : R₁ + R₂ ≤ log2 (1 + a * w / 2) := by
    have h12 := add_le_add hr1 hr2
    rw [half_log2_mul hx1 hx2] at h12
    refine le_trans h12 ?_
    rw [← half_log2_sq (by positivity : (0:ℝ) < 1 + a * w / 2)]
    refine mul_le_mul_of_nonneg_left (log2_le_log2 (by positivity) ?_) (by norm_num)
    have : a = h ^ 2 * P₁ + h ^ 2 * P₂ := by rw [ha_def, ← hsum]; ring
    rw [this]
    nlinarith [sq_nonneg (h ^ 2 * P₁ * w - h ^ 2 * P₂ * w)]
  by_cases hcase : 1 + a * (1 + ρ) ≤ t ^ 2
  · refine le_trans hsumle ?_
    rw [← half_log2_sq (by linarith : (0:ℝ) < t)]
    exact mul_le_mul_of_nonneg_left (log2_le_log2 (by nlinarith) hcase) (by norm_num)
  · push Not at hcase
    refine le_trans hindle (log2_le_log2 (by positivity) ?_)
    -- x = a(1+ρ) > x₀ = t² - 1 ≥ a, and f(x) = 2x - x²/a is decreasing for x ≥ a
    have hx0 : a ≤ t ^ 2 - 1 := cubic_bounds ha ht hc
    set x := a * (1 + ρ) with hx
    set x0 := t ^ 2 - 1 with hx0def
    have hxx0 : x0 < x := by linarith
    -- a * w = (2 x - x²/a) ; multiply by a
    have hawa : a * (a * w) = 2 * a * x - x ^ 2 := by rw [hx, hw]; ring
    have hdec : 2 * a * x - x ^ 2 ≤ 2 * a * x0 - x0 ^ 2 := by
      nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ x - x0) (by linarith : (0:ℝ) ≤ x + x0 - 2 * a)]
    have hval : 2 * a * x0 - x0 ^ 2 ≤ 2 * a * (t - 1) := by
      have hm := mul_le_mul_of_nonneg_left hc (by linarith : (0:ℝ) ≤ t - 1)
      rw [hx0def]
      nlinarith [hm]
    have : a * (a * w) ≤ a * (2 * (t - 1)) := by linarith [hawa, hdec, hval]
    have := le_of_mul_le_mul_left this ha
    linarith

/-- **Lower bound.** If `t > 1` and `(t+1)²(t-1) = 2h²Pt`, then `log₂ t ≤ linearFbSumRate h h P`,
    attained at `P₁ = P₂ = P/2`, `ρ = (t²-1)/(h²P) - 1`, `R₁ = R₂ = ½ log₂ t`. -/
theorem log2_le_linearFbSumRate_symm {h P t : ℝ} (hh : h ≠ 0) (hP : 0 < P) (ht : 1 < t)
    (hc : (t + 1) ^ 2 * (t - 1) = 2 * (h ^ 2 * P) * t) :
    log2 t ≤ linearFbSumRate h h P := by
  set a := h ^ 2 * P with ha_def
  have hh2 : 0 < h ^ 2 := by positivity
  have ha : 0 < a := by positivity
  have hx0 : a ≤ t ^ 2 - 1 := cubic_bounds ha ht hc.ge
  have hlt : t ^ 2 - 1 ≤ 2 * a := by
    have h1 : (t + 1) * (t ^ 2 - 1) = 2 * a * t := by rw [← hc]; ring
    nlinarith
  set ρ := (t ^ 2 - 1) / a - 1 with hρ
  have hρa : a * (1 + ρ) = t ^ 2 - 1 := by rw [hρ]; field_simp; ring
  have hρ0 : 0 ≤ ρ := by
    rw [hρ, sub_nonneg, le_div_iff₀ ha]; linarith
  have hρ1 : ρ ≤ 1 := by
    rw [hρ, sub_le_iff_le_add, div_le_iff₀ ha]; linarith
  have hind : 1 + h ^ 2 * (P / 2) * (1 - ρ ^ 2) = t := by
    have e : h ^ 2 * (P / 2) * (1 - ρ ^ 2) = (a * (1 + ρ)) * (2 * a - a * (1 + ρ)) / (2 * a) := by
      rw [ha_def]; field_simp; ring
    rw [e, hρa]
    have h1 : (t + 1) * (t ^ 2 - 1) = 2 * a * t := by rw [← hc]; ring
    field_simp
    nlinarith
  have hlog0 : 0 ≤ log2 t := log2_nonneg_of_one_le ht.le
  have hmem : InLinearFbRegion h h P ((1 / 2 : ℝ) * log2 t) ((1 / 2 : ℝ) * log2 t) := by
    refine ⟨by positivity, by positivity, P / 2, P / 2, ρ, by positivity, by positivity,
      by ring, hρ0, hρ1, ?_, ?_, ?_⟩
    · rw [hind]
    · rw [hind]
    · have hsq : Real.sqrt (P / 2 * (P / 2)) = P / 2 := Real.sqrt_mul_self (by positivity)
      have habs : |h * h| = h ^ 2 := by rw [abs_mul_self, sq]
      rw [hsq, habs]
      have e : 1 + h ^ 2 * (P / 2) + h ^ 2 * (P / 2) + 2 * h ^ 2 * (P / 2) * ρ = t ^ 2 := by
        have : 1 + a * (1 + ρ) = t ^ 2 := by linarith
        rw [← this, ha_def]; ring
      rw [e, half_log2_sq (by linarith)]
      ring_nf; exact le_rfl
  exact le_csSup linearFbSum_bddAbove ⟨_, _, hmem, by ring⟩

/-- **Closed form** of the frozen symmetric linear-feedback sum rate. -/
theorem linearFbSumRate_symm_eq {h P t : ℝ} (hh : h ≠ 0) (hP : 0 < P) (ht : 1 < t)
    (hc : (t + 1) ^ 2 * (t - 1) = 2 * (h ^ 2 * P) * t) :
    linearFbSumRate h h P = log2 t :=
  le_antisymm (linearFbSumRate_symm_le hh hP ht hc.ge) (log2_le_linearFbSumRate_symm hh hP ht hc)

/-- The cubic `(t+1)²(t-1) = 2at` has a root `t > 1` for every `a > 0`. -/
theorem exists_cubic_root {a : ℝ} (ha : 0 < a) :
    ∃ t : ℝ, 1 < t ∧ (t + 1) ^ 2 * (t - 1) = 2 * a * t := by
  let g : ℝ → ℝ := fun t => (t + 1) ^ 2 * (t - 1) - 2 * a * t
  have hg : Continuous g := by fun_prop
  have h1 : g 1 ≤ 0 := by simp only [g]; nlinarith
  have h2 : 0 ≤ g (1 + 2 * a) := by simp only [g]; nlinarith [sq_nonneg a]
  obtain ⟨t, ⟨ht1, -⟩, hgt⟩ :=
    intermediate_value_Icc (by linarith : (1 : ℝ) ≤ 1 + 2 * a) hg.continuousOn ⟨h1, h2⟩
  refine ⟨t, ?_, by simp only [g] at hgt; linarith⟩
  rcases ht1.lt_or_eq with h | h
  · exact h
  · exfalso; subst h; simp only [g] at hgt; nlinarith

/-- **Linear feedback has no first-order low-SNR gain** (all gains):
    `linearFbSumRate h₁ h₂ P ≤ max(h₁², h₂²) · P / (2 ln 2)`. -/
theorem linearFbSumRate_le_slope {h₁ h₂ P : ℝ} (hP : 0 ≤ P) :
    linearFbSumRate h₁ h₂ P ≤ max (h₁ ^ 2) (h₂ ^ 2) * P / (2 * Real.log 2) := by
  refine csSup_le (linearFbSum_nonempty hP) fun s ⟨R₁, R₂, hR, hs⟩ => ?_
  obtain ⟨-, -, P₁, P₂, ρ, hP₁, hP₂, hsum, hρ0, hρ1, hr1, hr2, -⟩ := hR
  subst hs
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hw0 : 0 ≤ 1 - ρ ^ 2 := by nlinarith
  have hw1 : 1 - ρ ^ 2 ≤ 1 := by nlinarith
  have key : ∀ x : ℝ, 0 ≤ x → (1 / 2 : ℝ) * log2 (1 + x) ≤ x / (2 * Real.log 2) := by
    intro x hx
    have hlx : Real.log (1 + x) ≤ x := by
      have := Real.log_le_sub_one_of_pos (by linarith : (0:ℝ) < 1 + x); linarith
    rw [log2, show (1 / 2 : ℝ) * (Real.log (1 + x) / Real.log 2) =
      Real.log (1 + x) / (2 * Real.log 2) by ring]
    exact div_le_div_of_nonneg_right hlx (by positivity)
  have m1 : h₁ ^ 2 ≤ max (h₁ ^ 2) (h₂ ^ 2) := le_max_left _ _
  have m2 : h₂ ^ 2 ≤ max (h₁ ^ 2) (h₂ ^ 2) := le_max_right _ _
  have e1 := key (h₁ ^ 2 * P₁ * (1 - ρ ^ 2)) (by positivity)
  have e2 := key (h₂ ^ 2 * P₂ * (1 - ρ ^ 2)) (by positivity)
  have hsum' : (h₁ ^ 2 * P₁ * (1 - ρ ^ 2)) + (h₂ ^ 2 * P₂ * (1 - ρ ^ 2)) ≤
      max (h₁ ^ 2) (h₂ ^ 2) * P := by
    rw [← hsum]
    have : h₁ ^ 2 * P₁ * (1 - ρ ^ 2) ≤ max (h₁ ^ 2) (h₂ ^ 2) * P₁ := by
      calc h₁ ^ 2 * P₁ * (1 - ρ ^ 2) ≤ h₁ ^ 2 * P₁ * 1 := by gcongr
        _ ≤ max (h₁ ^ 2) (h₂ ^ 2) * P₁ := by nlinarith
    have : h₂ ^ 2 * P₂ * (1 - ρ ^ 2) ≤ max (h₁ ^ 2) (h₂ ^ 2) * P₂ := by
      calc h₂ ^ 2 * P₂ * (1 - ρ ^ 2) ≤ h₂ ^ 2 * P₂ * 1 := by gcongr
        _ ≤ max (h₁ ^ 2) (h₂ ^ 2) * P₂ := by nlinarith
    linarith
  calc R₁ + R₂ ≤ (h₁ ^ 2 * P₁ * (1 - ρ ^ 2)) / (2 * Real.log 2) +
        (h₂ ^ 2 * P₂ * (1 - ρ ^ 2)) / (2 * Real.log 2) := by linarith
    _ = ((h₁ ^ 2 * P₁ * (1 - ρ ^ 2)) + (h₂ ^ 2 * P₂ * (1 - ρ ^ 2))) / (2 * Real.log 2) := by ring
    _ ≤ max (h₁ ^ 2) (h₂ ^ 2) * P / (2 * Real.log 2) := by gcongr

/-- If `Statement` holds, the operational symmetric feedback sum-capacity is `log₂ t`. -/
theorem statement_imp_closedForm (hS : Statement) {h P t : ℝ} (hh : h ≠ 0) (hP : 0 < P)
    (ht : 1 < t) (hc : (t + 1) ^ 2 * (t - 1) = 2 * (h ^ 2 * P) * t) :
    bcFbSumCapacity h h P = ENNReal.ofReal (log2 t) := by
  rw [hS h P hh hP, linearFbSumRate_symm_eq hh hP ht hc]

/-- If `Statement` holds, feedback gives no first-order gain at low SNR: for every `P > 0`,
    the operational feedback sum-capacity is at most `h²P/(2 ln 2)` bits, i.e. `½` nat per unit
    received energy. -/
theorem statement_imp_no_first_order_gain (hS : Statement) {h P : ℝ} (hh : h ≠ 0) (hP : 0 < P) :
    bcFbSumCapacity h h P ≤ ENNReal.ofReal (h ^ 2 * P / (2 * Real.log 2)) := by
  rw [hS h P hh hP]
  refine ENNReal.ofReal_le_ofReal (le_trans (linearFbSumRate_le_slope hP.le) ?_)
  simp

/-- The root of the cubic satisfies `ln t < a/2`, i.e. `log₂ t < a/(2 ln 2)`. -/
theorem log2_root_lt {a t : ℝ} (ha : 0 < a) (ht : 1 < t)
    (hc : (t + 1) ^ 2 * (t - 1) = 2 * a * t) : log2 t < a / (2 * Real.log 2) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlt : Real.log t < a / 2 := by
    by_contra hge
    push Not at hge
    set u := a / 2 with hu
    have hu0 : 0 < u := by positivity
    set s := Real.exp u with hs
    have hs1 : 1 + u ≤ s := by have := Real.add_one_le_exp u; linarith
    have hst : s ≤ t := by
      rw [hs]; calc Real.exp u ≤ Real.exp (Real.log t) := Real.exp_le_exp.mpr hge
        _ = t := Real.exp_log (by linarith)
    -- ψ(x) = (x+1)²(x-1) - 2ax ; t ψ(s) - s ψ(t) = (s-t)(st(s+t+1)+1) ≤ 0, ψ(t) = 0
    have hψs : 0 < (s + 1) ^ 2 * (s - 1) - 2 * a * s := by
      set v := s - 1 with hv
      have hvu : u ≤ v := by linarith
      have hv0 : 0 < v := by linarith
      have e : (s + 1) ^ 2 * (s - 1) - 2 * a * s =
          4 * (v - u) * (1 + v) + v ^ 3 := by rw [hv, hu]; ring
      rw [e]; positivity
    have hs0 : 0 < s := by linarith
    have hkey : t * ((s + 1) ^ 2 * (s - 1) - 2 * a * s) - s * ((t + 1) ^ 2 * (t - 1) - 2 * a * t)
        = (s - t) * (s * t * (s + t + 1) + 1) := by ring
    have hneg : (s - t) * (s * t * (s + t + 1) + 1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    have hpos : 0 < t * ((s + 1) ^ 2 * (s - 1) - 2 * a * s) := mul_pos (by linarith) hψs
    rw [hc, sub_self, mul_zero, sub_zero] at hkey
    linarith
  rw [log2, div_lt_div_iff₀ hl2 (by positivity)]
  nlinarith

/-- **Strict** version in the symmetric case: `linearFbSumRate h h P < h²P/(2 ln 2)`. -/
theorem linearFbSumRate_symm_lt_slope {h P : ℝ} (hh : h ≠ 0) (hP : 0 < P) :
    linearFbSumRate h h P < h ^ 2 * P / (2 * Real.log 2) := by
  have ha : 0 < h ^ 2 * P := by positivity
  obtain ⟨t, ht, hc⟩ := exists_cubic_root ha
  rw [linearFbSumRate_symm_eq hh hP ht hc]
  exact log2_root_lt ha ht hc

/-- If `Statement` holds, the symmetric feedback sum-capacity lies **strictly** below the
    line `h²P/(2 ln 2)` bits for every `P > 0`. -/
theorem statement_imp_lt_slope (hS : Statement) {h P : ℝ} (hh : h ≠ 0) (hP : 0 < P) :
    bcFbSumCapacity h h P < ENNReal.ofReal (h ^ 2 * P / (2 * Real.log 2)) := by
  rw [hS h P hh hP]
  exact (ENNReal.ofReal_lt_ofReal_iff (by have := Real.log_pos one_lt_two; positivity)).mpr
    (linearFbSumRate_symm_lt_slope hh hP)

run_cmd do
  for decl in #[``linearFbSumRate_symm_le, ``log2_le_linearFbSumRate_symm,
      ``linearFbSumRate_symm_eq, ``exists_cubic_root, ``linearFbSumRate_le_slope,
      ``statement_imp_closedForm, ``statement_imp_no_first_order_gain,
      ``log2_root_lt, ``linearFbSumRate_symm_lt_slope, ``statement_imp_lt_slope] do
    let axs ← Lean.collectAxioms decl
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on nonstandard axioms: {extra}"

end InfoTheory.PaperProofs.GaussianBcFbLinearClosedForm
