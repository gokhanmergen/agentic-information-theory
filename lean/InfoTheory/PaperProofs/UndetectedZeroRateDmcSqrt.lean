import InfoTheory.PaperProofs.UndetectedZeroRateDmcSqrtSupport.Converse
import InfoTheory.PaperProofs.BscUndetectedZeroRateSqrtSupport.Channel

/-!
# Zero-rate behaviour of the undetected-error exponent of a strictly positive DMC

For every strictly positive DMC `W` with two distinct rows, with
`F_W = sup_P ∑_{x,x'} P(x) P(x') D(W_x ‖ W_{x'})` (`zeroRateValue`, nats) and the frozen
operational exponent `E_u(W,R)` (`undetectedErrorExponent`, bits, maximal total error → 0):

* `dmc_undetected_zero_rate_sqrt`: there are `c, C, R₀ > 0` with
  `c √R ≤ F_W / ln 2 − E_u(W,R) ≤ C √R` for every `R ∈ (0, R₀]`;
* `undetectedErrorExponent_tendsto_zero_rate`: `E_u(W,R) → F_W / ln 2` as `R ↓ 0`
  (Telatar's zero-rate value, recovered);
* `zeroRateValue_bsc_div_log`: for the BSC the general value `F_W / ln 2` equals the
  `divergenceJ p / 2` of the BSC Note, and `bsc_instance` restates the theorem there.
-/

namespace InfoTheory.PaperProofs.UndetectedZeroRateDmcSqrt

open scoped BigOperators Topology
open InfoTheory InfoTheory.Problems.UndetectedErrorExponentDmc Filter

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- **Asymptotic converse** for general converse parameters. -/
theorem converse_param [Nonempty X] [Nonempty Y] [DecidableEq Y] (W : DMC X Y)
    (hW : W.IsPositive) {B : ℝ} (hB : ∀ s t y, |llr W s t y| ≤ B) (hB1 : 1 ≤ B) {v : ℝ}
    (hv : 0 < v)
    (hvar : ∀ a s s' : X, ∀ c : ℝ, v * rowDiv W s s' ≤ ∑ y, W.trans a y * (c - llr W s s' y) ^ 2)
    (hF : 0 < zeroRateValue W) {R : ℝ} (hR : 0 < R) {κ l θ : ℝ}
    (hκ : 0 < κ) (hκF : κ ≤ zeroRateValue W / 2) (hl : 0 < l) (hθ : 0 < θ)
    (hlθ : l * θ ≤ R * Real.log 2 / 4)
    (hκc : 7 * κ ≤ min (θ / 2) (l * Real.exp (-(6 * l * (2 * B))) * (v * zeroRateValue W / 2) / 8))
    (hp₀ : min (θ / 2) (l * Real.exp (-(6 * l * (2 * B))) * (v * zeroRateValue W / 2) / 8) /
      (4 * B) ≤ 1 / 2) :
    Real.log 2 * undetectedErrorExponent W R ≤ zeroRateValue W - κ / 2 := by
  set F := zeroRateValue W with hFdef
  set p₀ := min (θ / 2) (l * Real.exp (-(6 * l * (2 * B))) * (v * F / 2) / 8) / (4 * B)
    with hp₀def
  set ρ := R * Real.log 2 with hρdef
  have hln : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hρ0 : 0 < ρ := mul_pos hR hln
  have hB0 : 0 < B := by linarith
  have hp₀pos : 0 < p₀ := by
    apply div_pos (lt_min (by positivity) (by positivity)) (by positivity)
  set Θ := F - κ / 2 with hΘ
  set u := Θ / Real.log 2 with hu
  suffices h : undetectedErrorExponent W R ≤ u by
    have := mul_le_mul_of_nonneg_left h hln.le
    rw [hu, mul_div_cancel₀ _ hln.ne'] at this
    exact this
  have hΘ0 : 0 ≤ Θ := by rw [hΘ]; linarith
  unfold undetectedErrorExponent
  by_cases hne : ({E : ℝ | IsUndetectedExponentAchievable W R E}).Nonempty
  · apply csSup_le hne
    intro E hE
    by_contra! hEu
    let ε := min (p₀ / 2) ((E - u) / 2)
    have hε : 0 < ε := lt_min (by positivity) (by linarith)
    have hεp : ε ≤ p₀ / 2 := min_le_left _ _
    have hεu : ε ≤ (E - u) / 2 := min_le_right _ _
    obtain ⟨N₀, hN₀⟩ := hE.2 ε hε
    let K := 4 + F / (2 * κ)
    have hK : 4 ≤ K := by have : 0 ≤ F / (2 * κ) := by positivity
                          linarith
    obtain ⟨N₁, hN₁⟩ := eventually_ge_mul (by positivity : 0 < ρ / 4) (Real.log K)
    obtain ⟨N₂, hN₂⟩ := eventually_ge_mul (by positivity : 0 < κ ^ 2 / (64 * B ^ 2))
      (Real.log 2)
    have hgap : 0 < (E - ε) * Real.log 2 - Θ := by
      have : u * Real.log 2 = Θ := by rw [hu, div_mul_cancel₀ _ hln.ne']
      nlinarith
    obtain ⟨N₃, hN₃⟩ := eventually_ge_mul hgap (Real.log (8 / p₀) + 1)
    let n := max 1 (max N₀ (max N₁ (max N₂ N₃)))
    have hn₀ : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn₀
    have hN : max N₀ (max N₁ (max N₂ N₃)) ≤ n := le_max_right _ _
    have h0 := hN₀ n ((le_max_left _ _).trans hN)
    have h1 := hN₁ n ((le_max_left _ _).trans ((le_max_right _ _).trans hN))
    have h2 := hN₂ n ((le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans hN)))
    have h3 := hN₃ n ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans hN)))
    dsimp only at h0
    obtain ⟨enc, dec, htot, hund⟩ := h0
    obtain ⟨hMlo, -⟩ := msgCount_bounds hR.le n
    rw [← hρdef] at hMlo
    have hM : 0 < Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R)) := by
      have : (0 : ℝ) < Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R)) := lt_of_lt_of_le (Real.exp_pos _) hMlo
      exact_mod_cast this
    -- the card condition
    have hcard : 2 * Real.exp (l * (θ * n)) ≤
        (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R)) : ℝ) / 4 - 1 - F / (2 * κ) := by
      set w := Real.exp (n * ρ / 4) with hw
      have hw1 : K ≤ w := by
        have := Real.exp_le_exp.mpr (show Real.log K ≤ n * (ρ / 4) from h1)
        rw [Real.exp_log (by linarith)] at this
        rw [hw]; convert this using 2; ring
      have hlt : Real.exp (l * (θ * n)) ≤ w := by
        rw [hw, Real.exp_le_exp]; nlinarith
      have hw4 : Real.exp (n * ρ) = w ^ 4 := by
        rw [hw, ← Real.exp_nat_mul]; congr 1; push_cast; ring
      have hK0 : 0 ≤ K := by linarith
      have hw0 : 0 ≤ w := by positivity
      have h4w : 4 ≤ w := by linarith
      have hw16 : 16 * w * K ≤ w ^ 4 := by
        have h3 : 4 * 4 * K ≤ w * w * w :=
          mul_le_mul (mul_le_mul h4w h4w (by norm_num) hw0) hw1 hK0 (by positivity)
        calc 16 * w * K = w * (4 * 4 * K) := by ring
          _ ≤ w * (w * w * w) := mul_le_mul_of_nonneg_left h3 hw0
          _ = w ^ 4 := by ring
      have hX0 : 0 ≤ F / (2 * κ) := by positivity
      have hX : F / (2 * κ) ≤ w * (F / (2 * κ)) := le_mul_of_one_le_left hX0 (by linarith)
      have e : 16 * w * K = 64 * w + 16 * (w * (F / (2 * κ))) := by
        change 16 * w * (4 + F / (2 * κ)) = _; ring
      rw [hw4] at hMlo
      linarith
    have hexp : Real.exp (-((n : ℝ) * κ ^ 2 / (64 * B ^ 2))) ≤ 1 / 2 := by
      have := Real.exp_le_exp.mpr (show Real.log 2 ≤ n * (κ ^ 2 / (64 * B ^ 2)) from h2)
      rw [Real.exp_log (by norm_num)] at this
      have heq : (n : ℝ) * κ ^ 2 / (64 * B ^ 2) = n * (κ ^ 2 / (64 * B ^ 2)) := by ring
      rw [heq, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num), one_div, inv_inv]
      exact this
    have hfin := finite_converse W hW hB hB1 hv hvar hn₀ hM hF hκ hκF hl hθ hκc hp₀ hcard hexp
      enc dec (htot.trans hεp)
    have hc := hfin.trans hund
    rw [Real.rpow_def_of_pos (by norm_num)] at hc
    have hp8 : 0 < p₀ / 8 := by positivity
    have hlog := Real.log_le_log (by positivity) hc
    rw [Real.log_mul hp8.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp] at hlog
    have hl8 : Real.log (8 / p₀) = -Real.log (p₀ / 8) := by
      rw [← Real.log_inv, inv_div]
    change Real.log (8 / p₀) + 1 ≤ n * ((E - ε) * Real.log 2 - Θ) at h3
    rw [hl8] at h3
    have e1 : Real.log 2 * (-(n : ℝ) * (E - ε)) = -((n : ℝ) * ((E - ε) * Real.log 2)) := by ring
    have e2 : (n : ℝ) * ((E - ε) * Real.log 2 - Θ) = n * ((E - ε) * Real.log 2) - n * Θ := by
      ring
    rw [e1] at hlog
    rw [e2] at h3
    have e3 : (n : ℝ) * (zeroRateValue W - κ / 2) = n * Θ := by rw [hΘ, hFdef]
    rw [e3] at hlog
    linarith
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact div_nonneg hΘ0 hln.le

/-- **Main theorem.** For every strictly positive DMC with two distinct rows, the zero-rate
deficit of the optimal undetected-error exponent is of exact order `√R`, uniformly on
`(0, R₀]`.  Exponents and rates are in bits; `zeroRateValue W` is in nats. -/
theorem dmc_undetected_zero_rate_sqrt [DecidableEq Y] (W : DMC X Y) (hW : W.IsPositive)
    {a b : X} (hab : W.trans a ≠ W.trans b) :
    ∃ c > 0, ∃ C > 0, ∃ R₀ > 0, ∀ R, 0 < R → R ≤ R₀ →
      c * Real.sqrt R ≤ zeroRateValue W / Real.log 2 - undetectedErrorExponent W R ∧
      zeroRateValue W / Real.log 2 - undetectedErrorExponent W R ≤ C * Real.sqrt R := by
  have : Nonempty X := ⟨a⟩
  have : Nonempty Y := by
    by_contra h
    have := W.sum_one a
    simp [not_nonempty_iff.mp h] at this
  obtain ⟨B, hB1, hB⟩ := exists_llr_bound W hW
  obtain ⟨v, hv, hvar⟩ := exists_variance_constant W hW
  set F := zeroRateValue W with hFdef
  have hF : 0 < F := zeroRateValue_pos W hW hab
  have hln : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hsl : 0 < Real.sqrt (Real.log 2) := Real.sqrt_pos.mpr hln
  have hsl2 : Real.sqrt (Real.log 2) ^ 2 = Real.log 2 := Real.sq_sqrt hln.le
  have hB0 : 0 < B := by linarith
  set c₂ := min (1 / 4 : ℝ) (v * F / 64) with hc₂
  have hc₂pos : 0 < c₂ := lt_min (by norm_num) (by positivity)
  set s₀ := min (1 / 2 : ℝ) (min (1 / (12 * B)) (14 * F)) with hs₀
  have hs₀pos : 0 < s₀ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  refine ⟨c₂ / (14 * Real.sqrt (Real.log 2)), by positivity,
    (2 + 24 * B) / Real.sqrt (Real.log 2), by positivity, s₀ ^ 2 / Real.log 2, by positivity,
    fun R hR hR₀ => ?_⟩
  set ρ := R * Real.log 2 with hρdef
  have hρ0 : 0 < ρ := mul_pos hR hln
  set s := Real.sqrt ρ with hsdef
  have hs0 : 0 < s := Real.sqrt_pos.mpr hρ0
  have hs2 : s ^ 2 = ρ := Real.sq_sqrt hρ0.le
  have hss : s = Real.sqrt R * Real.sqrt (Real.log 2) := by
    rw [hsdef, hρdef, Real.sqrt_mul hR.le]
  have hρs₀ : ρ ≤ s₀ ^ 2 := by
    rw [hρdef]; exact (le_div_iff₀ hln).mp hR₀
  have hss₀ : s ≤ s₀ := by
    rw [hsdef]; calc Real.sqrt ρ ≤ Real.sqrt (s₀ ^ 2) := Real.sqrt_le_sqrt hρs₀
      _ = s₀ := Real.sqrt_sq hs₀pos.le
  have hs12 : s ≤ 1 / 2 := hss₀.trans (min_le_left _ _)
  have hsB : s ≤ 1 / (12 * B) := hss₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hsF : s ≤ 14 * F := hss₀.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hρs : ρ ≤ s := by nlinarith
  constructor
  · -- converse
    set l := s / 2 with hldef
    set c₁ := min (s / 2 / 2) (l * Real.exp (-(6 * l * (2 * B))) * (v * F / 2) / 8) with hc₁
    have hexpB : 1 / 2 ≤ Real.exp (-(6 * l * (2 * B))) := by
      have h := Real.add_one_le_exp (-(6 * l * (2 * B)))
      have : 6 * l * (2 * B) ≤ 1 / 2 := by
        rw [hldef]
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 12 * B)).mp hsB
        nlinarith
      linarith
    have hc₁lo : s * c₂ ≤ c₁ := by
      apply le_min
      · have : c₂ ≤ 1 / 4 := min_le_left _ _
        nlinarith
      · have : c₂ ≤ v * F / 64 := min_le_right _ _
        have hk : 0 ≤ l * (v * F / 2) / 8 := by positivity
        have h := mul_le_mul_of_nonneg_left hexpB hk
        calc s * c₂ ≤ s * (v * F / 64) := mul_le_mul_of_nonneg_left this hs0.le
          _ = l * (v * F / 2) / 8 * (1 / 2) := by rw [hldef]; ring
          _ ≤ l * (v * F / 2) / 8 * Real.exp (-(6 * l * (2 * B))) := h
          _ = _ := by ring
    have hc₁hi : c₁ ≤ s / 4 := (min_le_left _ _).trans (by linarith)
    have hc₁pos : 0 < c₁ := lt_of_lt_of_le (by positivity) hc₁lo
    have hconv := converse_param W hW hB hB1 hv hvar hF hR (κ := c₁ / 7) (l := l) (θ := s / 2)
      (by positivity) (by linarith) (by positivity) (by positivity)
      (by rw [hldef, ← hρdef, ← hs2]; nlinarith) (by rw [← hc₁]; linarith)
      (by
        rw [← hc₁, div_le_iff₀ (by positivity)]
        nlinarith)
    have hd : s * c₂ / 14 ≤ F - Real.log 2 * undetectedErrorExponent W R := by linarith
    have he : F / Real.log 2 - undetectedErrorExponent W R =
        (F - Real.log 2 * undetectedErrorExponent W R) / Real.log 2 := by
      field_simp
    rw [he, le_div_iff₀ hln]
    have hqq : Real.log 2 / Real.sqrt (Real.log 2) = Real.sqrt (Real.log 2) := by
      rw [div_eq_iff hsl.ne', ← pow_two, hsl2]
    calc c₂ / (14 * Real.sqrt (Real.log 2)) * Real.sqrt R * Real.log 2 =
          c₂ * Real.sqrt R * (Real.log 2 / Real.sqrt (Real.log 2)) / 14 := by
          field_simp
      _ = s * c₂ / 14 := by rw [hqq, hss]; ring
      _ ≤ _ := hd
  · -- achievability
    have hach := achievability W hW hB hB1 hR (by nlinarith)
    rw [← hρdef, ← hsdef] at hach
    have he : F / Real.log 2 - undetectedErrorExponent W R =
        (F - Real.log 2 * undetectedErrorExponent W R) / Real.log 2 := by
      field_simp
    rw [he, div_le_iff₀ hln]
    calc F - Real.log 2 * undetectedErrorExponent W R ≤ (1 + 24 * B) * s + ρ := by linarith
      _ ≤ (2 + 24 * B) * s := by nlinarith
      _ = (2 + 24 * B) / Real.sqrt (Real.log 2) * Real.sqrt R * Real.log 2 := by
          have hqq : Real.log 2 / Real.sqrt (Real.log 2) = Real.sqrt (Real.log 2) := by
            rw [div_eq_iff hsl.ne', ← pow_two, hsl2]
          rw [show (2 + 24 * B) / Real.sqrt (Real.log 2) * Real.sqrt R * Real.log 2 =
            (2 + 24 * B) * Real.sqrt R * (Real.log 2 / Real.sqrt (Real.log 2)) by field_simp,
            hqq, hss]
          ring

/-- **Corollary (Telatar's zero-rate value, recovered).** `E_u(W,R) → F_W / ln 2` as
`R ↓ 0`. -/
theorem undetectedErrorExponent_tendsto_zero_rate [DecidableEq Y] (W : DMC X Y)
    (hW : W.IsPositive) {a b : X} (hab : W.trans a ≠ W.trans b) :
    Tendsto (fun R => undetectedErrorExponent W R) (𝓝[>] 0)
      (𝓝 (zeroRateValue W / Real.log 2)) := by
  obtain ⟨c, hc, C, hC, R₀, hR₀, h⟩ := dmc_undetected_zero_rate_sqrt W hW hab
  set F := zeroRateValue W / Real.log 2
  have hsq : Tendsto (fun R : ℝ => C * Real.sqrt R) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun R : ℝ => C * Real.sqrt R) (𝓝 0) (𝓝 (C * Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).const_mul C
    rw [Real.sqrt_zero, mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ R in 𝓝[>] (0 : ℝ), R ∈ Set.Ioo 0 R₀ := Ioo_mem_nhdsGT hR₀
  have hd : Tendsto (fun R => F - undetectedErrorExponent W R) (𝓝[>] 0) (𝓝 0) := by
    apply squeeze_zero' _ _ hsq
    · filter_upwards [hev] with R hR
      exact le_trans (by positivity) (h R hR.1 hR.2.le).1
    · filter_upwards [hev] with R hR
      exact (h R hR.1 hR.2.le).2
  have := (tendsto_const_nhds (x := F)).sub hd
  simp only [sub_sub_cancel, sub_zero] at this
  exact this

/-! ### Agreement with the BSC definitions of the Note -/

open BscUndetectedZeroRateSqrt in
theorem rowDiv_bsc {p : ℝ} (hp : 0 < p) (hh : p < 1 / 2) (x x' : Bool) :
    rowDiv (bsc p hp.le (by linarith)) x x' =
      if x = x' then 0 else (1 - 2 * p) * logOdds p := by
  have hp₁ : 0 < 1 - p := by linarith
  have hL : Real.log (p / (1 - p)) = -logOdds p := by
    rw [logOdds, ← Real.log_inv, inv_div]
  unfold rowDiv llr
  cases x <;> cases x' <;>
    simp [Fintype.sum_bool, bsc, div_self hp.ne', div_self hp₁.ne', hL, logOdds] <;> ring

open BscUndetectedZeroRateSqrt in
/-- **Definition check.** For `BSC(p)`, the general zero-rate value in bits equals half the
endpoint parameter `J` of the BSC Note: `F_W / ln 2 = divergenceJ p / 2`. -/
theorem zeroRateValue_bsc_div_log {p : ℝ} (hp : 0 < p) (hh : p < 1 / 2) :
    zeroRateValue (bsc p hp.le (by linarith)) / Real.log 2 = divergenceJ p / 2 := by
  set W := bsc p hp.le (by linarith)
  have hr : ∀ x x', rowDiv W x x' = if x = x' then 0 else (1 - 2 * p) * logOdds p :=
    rowDiv_bsc hp hh
  have hL := logOdds_pos hp hh
  have hJ : 0 ≤ (1 - 2 * p) * logOdds p := mul_nonneg (by linarith) hL.le
  have hq : ∀ P : Bool → ℝ, quadForm W P =
      2 * (P true * P false) * ((1 - 2 * p) * logOdds p) := by
    intro P
    unfold quadForm
    simp only [Fintype.sum_bool, hr]
    simp
    ring
  have hval : zeroRateValue W = (1 - 2 * p) * logOdds p / 2 := by
    apply le_antisymm
    · rw [zeroRateValue]
      refine csSup_le ⟨_, ⟨fun _ => 1 / 2, ⟨fun _ => by norm_num,
        by simp [Fintype.sum_bool]⟩, rfl⟩⟩ ?_
      rintro _ ⟨P, hP, rfl⟩
      rw [hq]
      have hs : P true + P false = 1 := by simpa [Fintype.sum_bool] using hP.2
      have : P true * P false ≤ 1 / 4 := by nlinarith [sq_nonneg (P true - P false)]
      nlinarith
    · have := quadForm_le_zeroRateValue W (fun x y => by
        change 0 < if x = y then 1 - p else p
        split_ifs <;> linarith) (P := fun _ => 1 / 2)
        ⟨fun _ => by norm_num, by simp [Fintype.sum_bool]⟩
      rw [hq] at this
      linarith
  rw [hval, divergenceJ]
  ring

open BscUndetectedZeroRateSqrt in
/-- **BSC instance.** The general theorem specializes to the √R window of the BSC Note, with
the same operational exponent and the same endpoint `J/2`. -/
theorem bsc_instance {p : ℝ} (hp : 0 < p) (hh : p < 1 / 2) :
    ∃ c > 0, ∃ C > 0, ∃ R₀ > 0, ∀ R, 0 < R → R ≤ R₀ →
      c * Real.sqrt R ≤
        divergenceJ p / 2 - undetectedErrorExponent (bsc p hp.le (by linarith)) R ∧
      divergenceJ p / 2 - undetectedErrorExponent (bsc p hp.le (by linarith)) R ≤
        C * Real.sqrt R := by
  have hpos : (bsc p hp.le (by linarith)).IsPositive := fun x y => by
    change 0 < if x = y then 1 - p else p
    split_ifs <;> linarith
  have hab : (bsc p hp.le (by linarith)).trans false ≠ (bsc p hp.le (by linarith)).trans true := by
    intro h
    have := congrFun h false
    simp [bsc] at this
    linarith
  rw [← zeroRateValue_bsc_div_log hp hh]
  exact dmc_undetected_zero_rate_sqrt _ hpos hab

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let namespaceName : Name := `InfoTheory.PaperProofs.UndetectedZeroRateDmcSqrt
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
    throwError "The axiom guard found no theorems."
  logInfo m!"Axiom guard passed for {checked} theorems."

end InfoTheory.PaperProofs.UndetectedZeroRateDmcSqrt
