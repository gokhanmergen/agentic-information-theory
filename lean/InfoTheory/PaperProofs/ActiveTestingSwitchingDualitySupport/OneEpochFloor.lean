module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.OneEpochMaximal
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

private theorem sixteenth_root_power {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (1/16 : ℝ)) ^ (16 : ℕ) = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

private theorem div_power_le_div {q k : ℝ} (hq : 1 ≤ q) (hk : 0 ≤ k)
    {n : ℕ} (hn : 1 ≤ n) : k/q^n ≤ k/q := by
  apply div_le_div_of_nonneg_left hk (by linarith)
  simpa only [pow_one] using pow_le_pow_right₀ hq hn

private theorem positive_start_floor {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (W₁ W₂ : ℕ → Ω → ℝ)
    {v₁ v₂ A B : ℝ} (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hMax₁ : EpochMaximalBound (μ := μ) W₁ v₁)
    (hWin₂ : ∀ lo : ℕ,
      EpochMaximalBound (μ := μ) (fun k ω => W₂ (lo+k) ω-W₂ lo ω) v₂)
    (hSmall : ∀ (n : ℕ), 0 < n → ∀ x r : ℝ, 0 ≤ r →
      μ.real {ω | |x+W₂ n ω| ≤ r} ≤ (A*r+B)/Real.sqrt n)
    {m x₁ x₂ h : ℝ} (hm : 2*4^16 ≤ m) (hx : m/2 ≤ x₁) (hh₀ : 0 ≤ h)
    (hh : h ≤ Real.sqrt m) :
    μ.real (oneEpochHit W₁ W₂ x₁ x₂ h) ≤
      4*A*h/Real.sqrt m + (76*v₁+4*v₂+2*A+2*B)/(x₁^(1/16:ℝ)) := by
  have hm₀ : 0 < m := by linarith [show (0:ℝ) < 2*4^16 by positivity]
  have hx₁ : 0 < x₁ := by linarith
  have hx4 : (4:ℝ)^16 ≤ x₁ := by linarith
  let q := x₁^(1/16:ℝ)
  have hq : 0 < q := Real.rpow_pos_of_pos hx₁ _
  have hq16 : q^16 = x₁ := sixteenth_root_power hx₁.le
  have hq4 : 4 ≤ q :=
    (pow_le_pow_iff_left₀ (by norm_num) hq.le (by decide : (16:ℕ) ≠ 0)).mp (hq16 ▸ hx4)
  have hq1 : 1 ≤ q := by linarith
  have hq4pow : 4 ≤ q^4 := by
    have hle := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) hq4 4
    norm_num at hle
    linarith
  have hq8 : q^8*q^8 = x₁ := by rw [← pow_add]; exact hq16
  let R := q^12
  let Δ := q^7
  have hR : 0 < R := by dsimp [R]; positivity
  have hΔ : 0 < Δ := by dsimp [Δ]; positivity
  have hR1 : 1 ≤ R := one_le_pow₀ hq1
  have hRlower : 4*q^8 ≤ R := by
    calc
      4*q^8 ≤ q^4*q^8 := mul_le_mul_of_nonneg_right hq4pow (by positivity)
      _ = R := by dsimp [R]; ring
  have hRupper : R ≤ x₁/4 := by
    have hmul : R*4 ≤ R*q^4 := mul_le_mul_of_nonneg_left hq4pow hR.le
    have hid : R*q^4 = x₁ := by dsimp [R]; rw [← pow_add]; exact hq16
    linarith
  have hSqrtM : Real.sqrt m ≤ 2*q^8 := by
    apply (Real.sqrt_le_iff).mpr ⟨by positivity, ?_⟩
    have hid : (2*q^8)^2 = 4*x₁ := by calc
      _ = 4*(q^8*q^8) := by ring
      _ = _ := by rw [hq8]
    rw [hid]
    linarith
  have hhR : h ≤ R/2 := by linarith [hh.trans hSqrtM]
  have hhx : h ≤ x₁/2 := by linarith
  let lo := ⌊x₁-R⌋₊
  let hi := ⌈x₁+R⌉₊
  let N := ⌈2*x₁⌉₊
  have hxLarge : 4 ≤ x₁ := by
    apply le_trans _ hx4
    norm_num
  have hlo : (lo:ℝ) ≤ x₁-R := Nat.floor_le (by linarith)
  have hlow : x₁-R < (lo:ℝ)+1 := Nat.lt_floor_add_one _
  have hlo' : x₁/2 ≤ (lo:ℝ) := by linarith
  have hloPos : 0 < lo := by exact_mod_cast (show 0 < (lo:ℝ) by linarith)
  have hhi : x₁+R ≤ (hi:ℝ) := Nat.le_ceil _
  have hhi' : (hi:ℝ) < x₁+R+1 := Nat.ceil_lt_add_one (by positivity)
  have hlohi : lo ≤ hi := by exact_mod_cast (show (lo:ℝ) ≤ (hi:ℝ) by linarith)
  have hlen : ((hi-lo:ℕ):ℝ) ≤ 4*R := by
    rw [Nat.cast_sub hlohi]
    linarith
  have hN : 2*x₁ ≤ (N:ℝ) := Nat.le_ceil _
  have hNlt : (N:ℝ) < 2*x₁+1 := Nat.ceil_lt_add_one (by positivity)
  have hN' : (N:ℝ) ≤ 3*x₁ := by linarith
  have hNpos : 0 < N := by exact_mod_cast (show 0 < (N:ℝ) by linarith)
  have hSqrtLo : q^8/2 ≤ Real.sqrt lo := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    have hid : (q^8/2)^2 = x₁/4 := by calc
      _ = (q^8*q^8)/4 := by ring
      _ = _ := by rw [hq8]
    rw [hid]
    linarith
  have hSmall' := hSmall lo hloPos x₂ (h+Δ) (by positivity)
  have hProb := one_epoch_positive_quantitative (μ := μ) W₁ W₂ x₁ x₂ h R Δ lo hi N
    hv₁ hR hΔ hlo hhi hN hNpos hhR hhx hMax₁ (hWin₂ lo) hSmall'
  have h₁ : (N:ℝ)*v₁/(R/2)^2 ≤ 12*v₁/q^8 := by
    calc
      _ ≤ 3*x₁*v₁/(R/2)^2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hN' hv₁) (by positivity)
      _ = _ := by
        rw [← hq16]
        dsimp [R]
        field_simp [hq.ne']
        ring
  have h₂ : 64*v₁/(N:ℝ) ≤ 64*v₁/q^16 := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    rw [hq16]
    linarith
  have h₃ : ((hi-lo:ℕ):ℝ)*v₂/Δ^2 ≤ 4*v₂/q^2 := by
    calc
      _ ≤ 4*R*v₂/Δ^2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hlen hv₂) (by positivity)
      _ = _ := by
        dsimp [R,Δ]
        field_simp [hq.ne']
  have h₄ : (A*(h+Δ)+B)/Real.sqrt lo ≤ 4*A*h/Real.sqrt m + 2*A/q + 2*B/q := by
    have hLead : 2*A*h/q^8 ≤ 4*A*h/Real.sqrt m := by
      have hd := div_le_div_of_nonneg_left (show 0 ≤ 4*A*h by positivity)
        (Real.sqrt_pos.mpr hm₀) hSqrtM
      convert hd using 1
      field_simp [hq.ne']
      ring
    calc
      _ ≤ (A*(h+Δ)+B)/(q^8/2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hSqrtLo
      _ = 2*A*h/q^8 + 2*A/q + 2*B/q^8 := by
        dsimp [Δ]
        field_simp [hq.ne']
      _ ≤ _ := by
        have hrem := div_power_le_div hq1 (show 0 ≤ 2*B by positivity) (by decide : 1 ≤ 8)
        linarith
  have h₁' := h₁.trans (div_power_le_div hq1 (show 0 ≤ 12*v₁ by positivity) (by decide : 1 ≤ 8))
  have h₂' := h₂.trans (div_power_le_div hq1 (show 0 ≤ 64*v₁ by positivity) (by decide : 1 ≤ 16))
  have h₃' := h₃.trans (div_power_le_div hq1 (show 0 ≤ 4*v₂ by positivity) (by decide : 1 ≤ 2))
  change μ.real (oneEpochHit W₁ W₂ x₁ x₂ h) ≤ 4*A*h/Real.sqrt m + (76*v₁+4*v₂+2*A+2*B)/q
  simp only [add_div]
  have hcombine : 76*v₁/q = 12*v₁/q+64*v₁/q := by ring
  linarith only [hProb,h₁',h₂',h₃',h₄,hcombine]

private theorem floor_of_walk_bounds {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (W₁ W₂ : ℕ → Ω → ℝ)
    {v₁ v₂ A B : ℝ} (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂) (hA : 0 < A) (hB : 0 ≤ B)
    (hMax₁ : EpochMaximalBound (μ := μ) W₁ v₁)
    (hMax₂ : EpochMaximalBound (μ := μ) W₂ v₂)
    (hWin₂ : ∀ lo : ℕ,
      EpochMaximalBound (μ := μ) (fun k ω => W₂ (lo+k) ω-W₂ lo ω) v₂)
    (hSmall : ∀ (n : ℕ), 0 < n → ∀ x r : ℝ, 0 ≤ r →
      μ.real {ω | |x+W₂ n ω| ≤ r} ≤ (A*r+B)/Real.sqrt n)
    {m x₁ x₂ h : ℝ} (hm : 2*4^16 ≤ m) (hx : m ≤ max |x₁| |x₂|)
    (hh₀ : 1 ≤ h) (hh : h ≤ Real.sqrt m) :
    μ.real (oneEpochHit W₁ W₂ x₁ x₂ h) ≤ 4*A*h/Real.sqrt m +
      (2*(76*v₁+4*v₂+2*A+2*B)+64*(v₁+v₂)+1)*m^(-(1/16):ℝ) := by
  have hm16 : 16 ≤ m := by
    apply le_trans _ hm
    norm_num
  have hm₀ : 0 < m := by linarith
  have hhpos : 0 ≤ h := by linarith
  let s := m^(1/16:ℝ)
  have hs : 0 < s := Real.rpow_pos_of_pos hm₀ _
  have hs16 : s^16 = m := sixteenth_root_power hm₀.le
  have hs1 : 1 ≤ s := by
    apply (pow_le_pow_iff_left₀ (by norm_num) hs.le (by decide : (16:ℕ) ≠ 0)).mp
    rw [hs16,one_pow]
    linarith
  rw [Real.rpow_neg hm₀.le]
  change _ ≤ 4*A*h/Real.sqrt m + (2*(76*v₁+4*v₂+2*A+2*B)+64*(v₁+v₂)+1)*s⁻¹
  by_cases hpos : m/2 ≤ x₁
  · have hPos := positive_start_floor W₁ W₂ hv₁ hv₂ hA.le hB hMax₁ hWin₂ hSmall
      (x₂ := x₂) hm hpos hhpos hh
    let q := x₁^(1/16:ℝ)
    have hxPos : 0 < x₁ := by linarith
    have hq : 0 < q := Real.rpow_pos_of_pos hxPos _
    have hq16 : q^16 = x₁ := sixteenth_root_power hxPos.le
    have hsq : s ≤ 2*q := by
      apply (pow_le_pow_iff_left₀ hs.le (by positivity) (by decide : (16:ℕ) ≠ 0)).mp
      rw [hs16,mul_pow,hq16]
      norm_num
      linarith
    have hcomp : (76*v₁+4*v₂+2*A+2*B)/q ≤ 2*(76*v₁+4*v₂+2*A+2*B)/s := by
      rw [div_le_div_iff₀ hq hs]
      nlinarith only [mul_le_mul_of_nonneg_left hsq (show 0 ≤ 76*v₁+4*v₂+2*A+2*B by positivity)]
    calc
      _ ≤ 4*A*h/Real.sqrt m + (76*v₁+4*v₂+2*A+2*B)/q := hPos
      _ ≤ 4*A*h/Real.sqrt m + 2*(76*v₁+4*v₂+2*A+2*B)/s := add_le_add_right hcomp _
      _ ≤ _ := by
        rw [div_eq_mul_inv (2*(76*v₁+4*v₂+2*A+2*B)) s]
        apply add_le_add_right
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        linarith [show 0 ≤ 64*(v₁+v₂) by positivity]
  · have hSide : x₁ ≤ -(m/2) ∨ (|x₁| < m/2 ∧ m ≤ |x₂|) := by
      by_cases hneg : x₁ ≤ -(m/2)
      · exact Or.inl hneg
      · have hx₁ : |x₁| < m/2 := abs_lt.mpr ⟨lt_of_not_ge hneg, lt_of_not_ge hpos⟩
        exact Or.inr ⟨hx₁, (le_max_iff.mp hx).resolve_left (by linarith)⟩
    let N := ⌈m⌉₊
    have hN : m ≤ (N:ℝ) := Nat.le_ceil m
    have hN' : (N:ℝ) ≤ 2*m := by
      have hc := Nat.ceil_lt_add_one hm₀.le
      change (N:ℝ) < m+1 at hc
      linarith
    have hh' : h ≤ m/4 := hh.trans <| (Real.sqrt_le_iff).mpr ⟨by positivity, by nlinarith⟩
    have hC := one_epoch_side_cases_bound W₁ W₂ hv₁ hv₂ hMax₁ hMax₂ hm₀ hN hN' hh' hSide
    calc
      _ ≤ 64*(v₁+v₂)/m := hC
      _ ≤ 64*(v₁+v₂)/s := by
        rw [← hs16]
        exact div_power_le_div hs1 (by positivity) (by decide)
      _ ≤ _ := by
        rw [div_eq_mul_inv]
        have hc : 64*(v₁+v₂)*s⁻¹ ≤ (2*(76*v₁+4*v₂+2*A+2*B)+64*(v₁+v₂)+1)*s⁻¹ := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          linarith [show 0 ≤ 2*(76*v₁+4*v₂+2*A+2*B) by positivity]
        have hlead : 0 ≤ 4*A*h/Real.sqrt m := by positivity
        linarith

universe u

/-- Lemma 3, the pathwise one-epoch square-root floor. The constants
are uniform over all probability spaces and i.i.d. bivariate increment
laws with the three prescribed moments. The coordinates of an increment
can be dependent. The hitting time ranges over all nonnegative integers. -/
theorem pathwise_one_epoch_floor (hBE : ShevtsovaBerryEsseen.{u}) (σ₁ σ₂ ρ₂ : ℝ)
    (hσ₁ : 0 ≤ σ₁) (hσ₂ : 0 < σ₂) (hρ₂ : 0 ≤ ρ₂) :
    ∃ m₀ C₁ C₂ : ℝ, 16 ≤ m₀ ∧ 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (X : ℕ → Ω → ℝ × ℝ), (∀ k, Measurable (X k)) → iIndepFun X μ →
        (∀ k, IdentDistrib (X k) (X 0) μ μ) →
        (∫ ω, (X 0 ω).1 ∂μ) = 0 → (∫ ω, (X 0 ω).2 ∂μ) = 0 →
        MemLp (fun ω => (X 0 ω).1) 2 μ →
        variance (fun ω => (X 0 ω).1) μ = σ₁^2 →
        variance (fun ω => (X 0 ω).2) μ = σ₂^2 →
        Integrable (fun ω => |(X 0 ω).2|^3) μ → (∫ ω, |(X 0 ω).2|^3 ∂μ) = ρ₂ →
        ∀ m, m₀ ≤ m → ∀ x₁ x₂ : ℝ, m ≤ max |x₁| |x₂| →
        ∀ h : ℝ, 1 ≤ h → h ≤ Real.sqrt m →
        μ.real {ω | ∃ t : ℕ,
          max |x₁-(t:ℝ)+epochWalk (fun k ω => (X k ω).1) t ω|
            |x₂+epochWalk (fun k ω => (X k ω).2) t ω| ≤ h} ≤
          C₁*h/Real.sqrt m + C₂*m^(-(1/16):ℝ) := by
  let A := (Real.sqrt (2*Real.pi))⁻¹*(2/σ₂)
  let B := 2*((0.4748:ℝ)*ρ₂/σ₂^3)
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨2*4^16, 4*A, 2*(76*σ₁^2+4*σ₂^2+2*A+2*B)+64*(σ₁^2+σ₂^2)+1,
    by norm_num, by positivity, by positivity, ?_⟩
  intro Ω instΩ μ instμ X hX hind hid hmean₁ hmean₂ hLp₁ hvar₁ hvar₂ hthird hρ m hm x₁ x₂ hx h hh₀ hh
  let X₁ k ω := (X k ω).1
  let X₂ k ω := (X k ω).2
  have hm₁ k : Measurable (X₁ k) := measurable_fst.comp (hX k)
  have hm₂ k : Measurable (X₂ k) := measurable_snd.comp (hX k)
  have hi₁ : iIndepFun X₁ μ := hind.comp (fun _ r => r.1) (fun _ => measurable_fst)
  have hi₂ : iIndepFun X₂ μ := hind.comp (fun _ r => r.2) (fun _ => measurable_snd)
  have hd₁ k : IdentDistrib (X₁ k) (X₁ 0) μ μ := (hid k).comp measurable_fst
  have hd₂ k : IdentDistrib (X₂ k) (X₂ 0) μ μ := (hid k).comp measurable_snd
  have hMean₁ k : (∫ ω, X₁ k ω ∂μ) = 0 := (hd₁ k).integral_eq.trans hmean₁
  have hMean₂ k : (∫ ω, X₂ k ω ∂μ) = 0 := (hd₂ k).integral_eq.trans hmean₂
  have hVar₁ k : variance (X₁ k) μ = σ₁^2 := (hd₁ k).variance_eq.trans hvar₁
  have hVar₂ k : variance (X₂ k) μ = σ₂^2 := (hd₂ k).variance_eq.trans hvar₂
  have hLp₂ : MemLp (X₂ 0) 2 μ := by
    apply (memLp_two_iff_integrable_sq (hm₂ 0).aestronglyMeasurable).mpr
    have hb : Integrable (fun ω => 1+|X₂ 0 ω|^3) μ := (integrable_const 1).add hthird
    apply hb.mono' ((hm₂ 0).pow_const (2:ℕ)).aestronglyMeasurable
    filter_upwards [] with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (X₂ 0 ω)]
    by_cases ha : |X₂ 0 ω| ≤ 1
    · calc
        |X₂ 0 ω|^2 ≤ (1:ℝ)^2 := pow_le_pow_left₀ (abs_nonneg _) ha 2
        _ ≤ 1+|X₂ 0 ω|^3 := by
          rw [one_pow]
          linarith [show 0 ≤ |X₂ 0 ω|^3 by positivity]
    · have hsq := pow_le_pow_right₀ (le_of_not_ge ha) (by decide : (2:ℕ) ≤ 3)
      linarith
  have hAllLp₁ k : MemLp (X₁ k) 2 μ := (hd₁ k).memLp_iff.mpr hLp₁
  have hAllLp₂ k : MemLp (X₂ k) 2 μ := (hd₂ k).memLp_iff.mpr hLp₂
  have hSecond : (∫ ω, (X₂ 0 ω)^2 ∂μ) = σ₂^2 := by
    have hv := hVar₂ 0
    rw [variance_eq_integral (hm₂ 0).aemeasurable, hMean₂ 0] at hv
    simpa only [sub_zero] using hv
  have hMax₁ := epoch_walk_maximal_bound X₁ (fun k => (hm₁ k).stronglyMeasurable) hi₁
    hAllLp₁ hMean₁ hVar₁
  have hMax₂ := epoch_walk_maximal_bound X₂ (fun k => (hm₂ k).stronglyMeasurable) hi₂
    hAllLp₂ hMean₂ hVar₂
  have hWin₂ := epoch_walk_window_maximal_bound X₂ (fun k => (hm₂ k).stronglyMeasurable) hi₂
    hAllLp₂ hMean₂ hVar₂
  have hSmall (n : ℕ) (hn : 0 < n) (x r : ℝ) (hr : 0 ≤ r) :
      μ.real {ω | |x+epochWalk X₂ n ω| ≤ r} ≤ (A*r+B)/Real.sqrt n := by
    have hb := shevtsova_shifted_walk_smallball hBE μ X₂ hm₂ hi₂ hd₂ (hMean₂ 0)
      hσ₂ hSecond hthird hn x hr
    have hρ' : (∫ ω, |X₂ 0 ω|^3 ∂μ) = ρ₂ := hρ
    rw [hρ'] at hb
    apply hb.trans_eq
    have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
    have hsqrt := (Real.sqrt_pos.mpr hnR).ne'
    dsimp [A,B]
    field_simp [hσ₂.ne',hsqrt]
  have hevent : {ω | ∃ t : ℕ,
      max |x₁-(t:ℝ)+epochWalk X₁ t ω| |x₂+epochWalk X₂ t ω| ≤ h} =
      oneEpochHit (epochWalk X₁) (epochWalk X₂) x₁ x₂ h := by
    ext ω
    simp only [oneEpochHit, Set.mem_ofPred_eq, max_le_iff]
  change μ.real {ω | ∃ t : ℕ,
    max |x₁-(t:ℝ)+epochWalk X₁ t ω| |x₂+epochWalk X₂ t ω| ≤ h} ≤ _
  rw [hevent]
  exact floor_of_walk_bounds _ _ (pow_nonneg hσ₁ _) (sq_nonneg σ₂) hA hB
    hMax₁ hMax₂ hWin₂ hSmall hm hx hh₀ hh

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
