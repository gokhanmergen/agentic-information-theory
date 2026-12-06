import InfoTheory.PaperProofs.BscUndetectedZeroRateSqrtSupport.Achievability
import InfoTheory.PaperProofs.BscUndetectedZeroRateSqrtSupport.Converse
import Lean.Util.CollectAxioms

/-!
# Zero-rate behavior of the BSC undetected-error exponent

Both bounds use the frozen operational exponent with maximal total error,
maximal undetected error, and the prescribed message count at every sufficiently
large blocklength. Rates and exponents are in bits.
-/

namespace InfoTheory.PaperProofs.BscUndetectedZeroRateSqrt

open InfoTheory InfoTheory.Problems.UndetectedErrorExponentDmc

private theorem eventually_bsc_converse {p l R : ℝ} (hp : 0 < p) (hh : p < 1 / 2)
    (hl : 0 < l) (hl₁ : l ≤ 1) (hR : l ^ 2 < R * Real.log 2)
    (hk : converseGain p l / (3 * (1 - 2 * p)) ≤ 1 / 4) :
    ∃ N : ℕ, ∀ n ≥ N,
      let M := Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R))
      let W := bsc p hp.le (by linarith)
      ∀ (enc : Fin M → Word n) (dec : Word n → Option (Fin M)),
        totalMaxError W n M enc dec ≤ 1 / 4 →
        Real.exp (-((n : ℝ) * converseThreshold p l)) / 8 ≤
          undetectedMaxError W n M enc dec := by
  let g := converseGain p l
  let k := g / (3 * (1 - 2 * p))
  let ρ := R * Real.log 2
  have hp₁ : p < 1 := by linarith
  have hg : 0 < g := by dsimp [g, converseGain]; positivity
  have hρ : 0 < ρ := lt_of_le_of_lt (sq_nonneg l) hR
  obtain ⟨A, hA⟩ := eventually_le_mul_nat hρ (2 * (4 + 1 / k) - 1)
  obtain ⟨B, hB⟩ := eventually_le_mul_nat (sub_pos.mpr hR) (Real.log 16)
  obtain ⟨C, hC⟩ := eventually_le_mul_nat (by positivity : 0 < g ^ 2) 576
  refine ⟨max 1 (max A (max B C)), fun n hn => ?_⟩
  dsimp only
  intro enc dec hdec
  let M := Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R))
  have hn₀ : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one ((le_max_left _ _).trans hn)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn₀
  have hN := (le_max_right 1 (max A (max B C))).trans hn
  have ha := hA n ((le_max_left A (max B C)).trans hN)
  have hb := hB n ((le_max_left B C).trans ((le_max_right A (max B C)).trans hN))
  have hc := hC n ((le_max_right B C).trans ((le_max_right A (max B C)).trans hN))
  have hM : Real.exp (n * ρ) ≤ (M : ℝ) := by
    dsimp [M, ρ]
    rw [show (n : ℝ) * (R * Real.log 2) = Real.log 2 * (n * R) by ring,
      ← Real.rpow_def_of_pos (by norm_num)]
    exact Nat.le_ceil _
  refine bsc_finite_converse hp hh hl hl₁ hn₀ hk ?_ ?_ ?_ enc dec hdec
  · change 4 + 1 / k ≤ (M : ℝ) / 2
    linarith [Real.add_one_le_exp ((n : ℝ) * ρ)]
  · have ht : Real.log 16 + l ^ 2 * n ≤ n * ρ := by
      change Real.log 16 ≤ n * (ρ - l ^ 2) at hb
      linarith
    have h := Real.exp_le_exp.mpr ht
    rw [Real.exp_add, Real.exp_log (by norm_num)] at h
    linarith [h.trans hM]
  · change (n : ℝ) / (g * n / 12)^2 ≤ 1 / 4
    rw [div_le_iff₀ (by positivity)]
    have h := mul_le_mul_of_nonneg_right hc hnR.le
    nlinarith only [h]

/-- The asymptotic converse with an explicit rate parameter. -/
theorem bsc_converse {p l R : ℝ} (hp : 0 < p) (hh : p < 1 / 2)
    (hl : 0 < l) (hl₁ : l ≤ 1) (hR : l ^ 2 < R * Real.log 2)
    (hk : converseGain p l / (3 * (1 - 2 * p)) ≤ 1 / 4)
    (hθ : 0 ≤ converseThreshold p l) :
    undetectedErrorExponent (bsc p hp.le (by linarith)) R ≤ converseThreshold p l / Real.log 2 := by
  let W := bsc p hp.le (by linarith)
  let θ := converseThreshold p l
  let u := θ / Real.log 2
  have hln : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨A, hA⟩ := eventually_bsc_converse hp hh hl hl₁ hR hk
  unfold undetectedErrorExponent
  by_cases hne : ({ E : ℝ | IsUndetectedExponentAchievable W R E }).Nonempty
  · apply csSup_le hne
    intro E hE
    change IsUndetectedExponentAchievable W R E at hE
    change E ≤ u
    by_contra! he
    let ε := min (1 / 4 : ℝ) ((E - u) / 2)
    have hε : 0 < ε := lt_min (by norm_num) (by linarith)
    have hue : ε ≤ (E - u) / 2 := min_le_right _ _
    have hε₁ : ε ≤ 1 / 4 := min_le_left _ _
    have hgap : 0 < (E - ε) * Real.log 2 - θ := by
      have hu : θ = u * Real.log 2 := by dsimp [u]; field_simp
      rw [hu, ← sub_mul]
      exact mul_pos (by linarith) hln
    obtain ⟨B, hB⟩ := hE.2 ε hε
    obtain ⟨C, hC⟩ := eventually_le_mul_nat hgap (Real.log 8 + 1)
    let n := max A (max B C)
    obtain ⟨enc, dec, ht, hu⟩ := hB n ((le_max_left B C).trans (le_max_right A _))
    have hfin := hA n (le_max_left A _) enc dec (ht.trans hε₁)
    have hcontra := hfin.trans hu
    rw [Real.rpow_def_of_pos (by norm_num), div_le_iff₀ (by norm_num : 0 < (8 : ℝ))] at hcontra
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 8), ← Real.exp_add, Real.exp_le_exp] at hcontra
    have hlarge := hC n ((le_max_right B C).trans (le_max_right A _))
    change -((n : ℝ) * θ) ≤ Real.log 2 * (-(n : ℝ) * (E - ε)) + Real.log 8 at hcontra
    change Real.log 8 + 1 ≤ (n : ℝ) * ((E - ε) * Real.log 2 - θ) at hlarge
    nlinarith only [hcontra, hlarge]
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact div_nonneg hθ hln.le

/-- The endpoint parameter \(J\) is the directed divergence between the two
BSC rows in bits. -/
theorem divergenceJ_eq_binaryKL {p : ℝ} (hp : 0 < p) (hp₁ : p < 1) :
    divergenceJ p = binaryKL p (1 - p) / Real.log 2 := by
  rw [binaryKL_change hp hp₁ hp hp₁]
  have h : binaryKL p p = 0 := by
    unfold binaryKL
    rw [div_self hp.ne', div_self (sub_pos.mpr hp₁).ne', Real.log_one]
    ring
  simp [h, divergenceJ]

/-- Explicit positive coefficient of the converse square-root bound. -/
noncomputable def lowerCoefficient (p : ℝ) : ℝ :=
  logOdds p / Real.log 2 * (p * (1 - p) * Real.sqrt (Real.log 2 / 2) / 768)

/-- Explicit positive coefficient of the Gilbert–Varshamov square-root bound. -/
noncomputable def upperCoefficient (p : ℝ) : ℝ :=
  1 + (logOdds p / Real.log 2) * ((1 - 2 * p) + 2) * Real.sqrt (Real.log 2)

/-- At every sufficiently small positive rate, the gap from half the row divergence is bounded
above and below by positive multiples of (sqrt R). -/
theorem bsc_undetected_zero_rate_sqrt {p : ℝ} (hp : 0 < p) (hh : p < 1 / 2) :
    0 < lowerCoefficient p ∧ 0 < upperCoefficient p ∧
    ∃ R₀ > 0, ∀ R, 0 < R → R ≤ R₀ →
      lowerCoefficient p * Real.sqrt R ≤
        divergenceJ p / 2 - undetectedErrorExponent (bsc p hp.le (by linarith)) R ∧
      divergenceJ p / 2 - undetectedErrorExponent (bsc p hp.le (by linarith)) R ≤
        upperCoefficient p * Real.sqrt R := by
  let q := Real.sqrt (Real.log 2)
  let q' := Real.sqrt (Real.log 2 / 2)
  let u := min ((1 / 4 : ℝ) / q) ((1 / 2 - p) / (4 * q))
  have hln : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hq : 0 < q := Real.sqrt_pos.mpr hln
  have hq' : 0 < q' := Real.sqrt_pos.mpr (by positivity)
  have hq_le : q' ≤ q := Real.sqrt_le_sqrt (by linarith)
  have hL := logOdds_pos hp hh
  have h1 : 0 < 1 - 2 * p := by linarith
  have hp₁ : p < 1 := by linarith
  have hu : 0 < u := lt_min (by positivity) (div_pos (by linarith) (by positivity))
  refine ⟨by unfold lowerCoefficient; positivity, by unfold upperCoefficient; positivity,
    min 1 (u ^ 2), lt_min (by norm_num) (by positivity), ?_⟩
  intro R hR hR₀
  let s := Real.sqrt R
  let v := q * s
  let d := 1 / 2 - v
  let a := p + 2 * v
  let l := q' * s
  let g := converseGain p l
  have hs : 0 < s := Real.sqrt_pos.mpr hR
  have hs2 : s ^ 2 = R := Real.sq_sqrt hR.le
  have hv : 0 < v := by dsimp [v]; positivity
  have hl : 0 < l := by dsimp [l]; positivity
  have hs₁ : s ≤ 1 := by
    simpa [s] using Real.sqrt_le_sqrt (hR₀.trans (min_le_left _ _))
  have hsu : s ≤ u := (Real.sqrt_le_sqrt (hR₀.trans (min_le_right _ _))).trans_eq
    (Real.sqrt_sq hu.le)
  have hv₁ : v ≤ 1 / 4 := by
    have h := hsu.trans (min_le_left ((1 / 4 : ℝ) / q) ((1 / 2 - p) / (4 * q)))
    have := (le_div_iff₀ hq).mp h
    simpa [v, mul_comm] using this
  have hv₂ : 4 * v ≤ 1 / 2 - p := by
    have h := hsu.trans (min_le_right ((1 / 4 : ℝ) / q) ((1 / 2 - p) / (4 * q)))
    have := (le_div_iff₀ (show 0 < 4 * q by positivity)).mp h
    dsimp [v]
    nlinarith
  have hv2 : v ^ 2 = R * Real.log 2 := by
    dsimp [v]
    rw [mul_pow, show q ^ 2 = Real.log 2 from Real.sq_sqrt hln.le, hs2, mul_comm]
  have hd : 0 < d := by dsimp [d]; linarith
  have hd₁ : d < 1 / 2 := by dsimp [d]; linarith
  have hdq : 1 / 4 ≤ d := by dsimp [d]; linarith
  have hpa : p < a := by dsimp [a]; linarith
  have ha : a < 1 / 2 := by dsimp [a]; linarith
  have hGV : R ≤ 1 - binaryEntropy d := by
    have h := binaryEntropy_gap hd (by linarith)
    have he : (d - 1 / 2) ^ 2 = R * Real.log 2 := by
      rw [← hv2]
      dsimp [d]
      ring
    rw [he] at h
    apply le_of_mul_le_mul_right _ hln
    linarith only [h, mul_nonneg hR.le hln.le]
  have hgap : R * Real.log 2 < d * binaryKL a p := by
    have h := binaryKL_pinsker (hp.trans hpa) (by linarith) hp hp₁
    have he : 2 * (a - p) ^ 2 = 8 * (R * Real.log 2) := by
      rw [← hv2]
      dsimp [a]
      ring
    rw [he] at h
    have hpositive : 0 < R * Real.log 2 := mul_pos hR hln
    have hd' := mul_le_mul_of_nonneg_right hdq hpositive.le
    have h' := mul_le_mul_of_nonneg_left h hd.le
    linarith
  have hlv : l ≤ v := mul_le_mul_of_nonneg_right hq_le hs.le
  have hl₂ : l ^ 2 < R * Real.log 2 := by
    have he : l ^ 2 = (Real.log 2 / 2) * R := by
      dsimp [l]
      rw [mul_pow, show q' ^ 2 = Real.log 2 / 2 from Real.sq_sqrt (by positivity), hs2]
    rw [he]
    linarith [mul_pos hR hln]
  have hgp : g ≤ (1 - 2 * p) / 4 := by
    have hpp : p * (1 - p) ≤ 1 := by nlinarith [sq_nonneg p]
    have h := mul_le_mul_of_nonneg_right hpp hl.le
    dsimp [g, converseGain]
    linarith
  have hk : g / (3 * (1 - 2 * p)) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hθ : 0 ≤ converseThreshold p l := by
    unfold converseThreshold
    apply mul_nonneg hL.le
    change 0 ≤ (1 - 2 * p) / 2 - g / 6
    linarith
  have hcon := bsc_converse hp hh hl (by linarith) hl₂ hk hθ
  have hach := bsc_achievability hp hpa ha hd hd₁ hR hGV hgap
  constructor
  · have he : (converseThreshold p l / Real.log 2) =
        divergenceJ p / 2 - lowerCoefficient p * s := by
      unfold converseThreshold divergenceJ lowerCoefficient converseGain
      dsimp [l, q']
      ring
    rw [he] at hcon
    linarith
  · have hkl := binaryKL_change (hp.trans hpa) (by linarith : a < 1) hp hp₁
    have hnn : 0 ≤ binaryKL a p := (by positivity : 0 ≤ 2 * (a - p) ^ 2).trans
      (binaryKL_pinsker (hp.trans hpa) (by linarith) hp hp₁)
    have hLB : d * ((1 - 2 * a) * logOdds p) ≤ d * binaryKL a (1 - p) := by
      rw [hkl]
      linarith [mul_nonneg hd.le hnn]
    have hlinear : (1 - 2 * p) / 2 - d * (1 - 2 * a) ≤ ((1 - 2 * p) + 2) * v := by
      dsimp [d, a]
      nlinarith [sq_nonneg v]
    have hrate : R ≤ s := by
      rw [← hs2, pow_two]
      exact mul_le_of_le_one_right hs.le hs₁
    have hX := mul_le_mul_of_nonneg_right hlinear hL.le
    have hach' := (div_le_iff₀ hln).mp hach
    apply le_of_mul_le_mul_right _ hln
    unfold divergenceJ upperCoefficient
    dsimp [v] at hX
    field_simp [hln.ne']
    nlinarith only [mul_le_mul_of_nonneg_right hrate hln.le, hX, hLB, hach']

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let namespaceName : Name := `InfoTheory.PaperProofs.BscUndetectedZeroRateSqrt
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked := 0
  for (name, info) in env.constants.toList do
    if namespaceName.isPrefixOf name && (info matches .thmInfo _) then
      let axioms ← Lean.collectAxioms name
      let extra := axioms.filter (!allowed.contains ·)
      unless extra.isEmpty do
        throwError "{name} depends on disallowed axioms: {extra}"
      checked := checked + 1
  if checked == 0 then
    throwError "The axiom guard found none of the zero-rate theorems."
  logInfo m!"Axiom guard passed for {checked} public theorems."

end InfoTheory.PaperProofs.BscUndetectedZeroRateSqrt
