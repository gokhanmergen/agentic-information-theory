import InfoTheory.PaperProofs.HolderKlRadiusThresholdSupport.OrderOne
import InfoTheory.PaperProofs.HolderKlCriticalEnvelope

/-! # Lower envelopes from first-order data

Let `φ ≥ 0` on `[0,1]` with derivative `φ'` inside, and first-order Taylor
remainder at most `K |y-x|^q` with `q > 1`.

* If `2x(1-x) ≤ φ x + φ' x (1/2 - x)` on `[0,1]` (the integrated Taylor
  inequality at the critical radius), then `φ ≥ c min(x,1-x)^2` with `c > 0`
  depending only on `K` and `q`.
* If `η ≤ φ x + φ' x (1/2 - x)` on `[0,1]` with `η > 0` (below the critical
  radius), then `φ ≥ c min(x,1-x)` with `c > 0` depending only on `K`, `q`, `η`.
-/

open Set

namespace InfoTheory.PaperProofs.HolderKlRadiusThreshold

/-- First-order data on `[0,1]`: continuity, nonnegativity, an interior
derivative, and a power-type Taylor remainder. -/
structure OrderOneData (φ φ' : ℝ → ℝ) (K q : ℝ) : Prop where
  cont : ContinuousOn φ (Icc 0 1)
  nonneg : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ φ x
  deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt φ (φ' t) t
  taylor : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
    |φ y - φ x - φ' x * (y - x)| ≤ K * |y - x|^q

theorem one_sub_mem_Icc {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : 1 - x ∈ Icc (0 : ℝ) 1 :=
  ⟨by linarith [hx.2], by linarith [hx.1]⟩

/-- First-order data are invariant under the reflection `x ↦ 1 - x`. -/
theorem OrderOneData.reflect {φ φ' : ℝ → ℝ} {K q : ℝ} (h : OrderOneData φ φ' K q) :
    OrderOneData (fun y => φ (1 - y)) (fun y => -φ' (1 - y)) K q where
  cont := h.cont.comp (continuousOn_const.sub continuousOn_id) fun _ hy => one_sub_mem_Icc hy
  nonneg := fun x hx => h.nonneg _ (one_sub_mem_Icc hx)
  deriv := fun t ht => by
    have h1 := (h.deriv (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).comp t
      ((hasDerivAt_id' t).const_sub 1)
    exact h1.congr_deriv (by ring)
  taylor := fun x hx y hy => by
    have h1 := h.taylor (1 - x) (one_sub_mem_Icc hx) (1 - y) (one_sub_mem_Icc hy)
    have e1 : φ (1 - y) - φ (1 - x) - φ' (1 - x) * ((1 - y) - (1 - x)) =
        φ (1 - y) - φ (1 - x) - -φ' (1 - x) * (y - x) := by ring
    have e2 : |(1 - y) - (1 - x)| = |y - x| := by
      rw [show (1 - y) - (1 - x) = -(y - x) by ring, abs_neg]
    rw [e1, e2] at h1
    exact h1

/-- A small scale on which `K s^q ≤ ε`. -/
theorem exists_small_rpow (K : ℝ) {ε B q : ℝ} (hε : 0 < ε) (hB : 0 < B) (hq : 0 < q) :
    ∃ s₁, 0 < s₁ ∧ s₁ ≤ B ∧ ∀ s, 0 ≤ s → s ≤ s₁ → K * s^q ≤ ε := by
  rcases le_or_gt K 0 with hK | hK
  · exact ⟨B, hB, le_rfl, fun s hs _ =>
      (mul_nonpos_of_nonpos_of_nonneg hK (Real.rpow_nonneg hs _)).trans hε.le⟩
  · have hpos : 0 < (ε / K)^q⁻¹ := Real.rpow_pos_of_pos (div_pos hε hK) _
    refine ⟨min B ((ε / K)^q⁻¹), lt_min hB hpos, min_le_left _ _, fun s hs hs1 => ?_⟩
    have h1 : s^q ≤ ((ε / K)^q⁻¹)^q :=
      Real.rpow_le_rpow hs (hs1.trans (min_le_right _ _)) hq.le
    rw [Real.rpow_inv_rpow (div_pos hε hK).le hq.ne'] at h1
    calc K * s^q ≤ K * (ε / K) := mul_le_mul_of_nonneg_left h1 hK.le
      _ = ε := by field_simp

private theorem mul_rpow_le {K q s ε : ℝ} (hs : 0 < s) (h : K * s^(q-1) ≤ ε) :
    K * s^q ≤ ε * s := by
  have e : s^q = s^(q-1) * s := by
    rw [Real.rpow_sub_one hs.ne', div_mul_cancel₀ _ hs.ne']
  rw [e, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h hs.le

/-- Middle bound at the critical radius. -/
theorem middle_lower {φ φ' : ℝ → ℝ} {K q : ℝ} (h : OrderOneData φ φ' K q)
    (hmass : ∀ x ∈ Icc (0 : ℝ) 1, 2 * x * (1 - x) ≤ φ x + φ' x * (1/2 - x))
    {s : ℝ} (hs : 0 < s) (hs4 : s ≤ 1/4) (hKs : K * s^(q-1) ≤ 1/2) :
    ∀ x ∈ Icc (1/4 : ℝ) (3/4), s / (4 * s + 1) ≤ φ x := by
  intro x hx
  have hx01 : x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hKq := mul_rpow_le hs hKs
  have hp := h.taylor x hx01 (x + s) ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hm := h.taylor x hx01 (x - s) ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [show x + s - x = s by ring, abs_of_pos hs] at hp
  rw [show x - s - x = -s by ring, abs_neg, abs_of_pos hs] at hm
  have hp0 := h.nonneg (x + s) ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hm0 := h.nonneg (x - s) ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hp' := (abs_le.mp hp).2
  have hm' := (abs_le.mp hm).2
  have hA1 : φ' x * s ≤ φ x + 1/2 * s := by linarith
  have hA2 : -(φ' x * s) ≤ φ x + 1/2 * s := by linarith
  have hM := hmass x hx01
  have hM' : 3/8 ≤ φ x + φ' x * (1/2 - x) := by nlinarith [hx.1, hx.2]
  have hu1 : 0 ≤ 1/4 + (1/2 - x) := by linarith [hx.2]
  have hu2 : 0 ≤ 1/4 - (1/2 - x) := by linarith [hx.1]
  have hprod : φ' x * s * (1/2 - x) ≤ (φ x + 1/2 * s) / 4 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hA1) hu1,
      mul_nonneg (by linarith : 0 ≤ φ x + 1/2 * s + φ' x * s) hu2]
  have hMs := mul_le_mul_of_nonneg_left hM' hs.le
  have hfin : s ≤ φ x * (4 * s + 1) := by nlinarith
  rw [div_le_iff₀ (by linarith)]
  linarith

/-- Quadratic envelope at the critical radius. -/
theorem quadratic_envelope_of_data {K q : ℝ} (hq : 1 < q) :
    ∃ c > 0, ∀ φ φ' : ℝ → ℝ, OrderOneData φ φ' K q →
      (∀ x ∈ Icc (0 : ℝ) 1, 2 * x * (1 - x) ≤ φ x + φ' x * (1/2 - x)) →
      ∀ x ∈ Icc (0 : ℝ) 1, c * (min x (1 - x))^2 ≤ φ x := by
  obtain ⟨s, hs, hs4, hsK⟩ := exists_small_rpow K (ε := 1/2) (B := 1/4) (q := q - 1)
    (by norm_num) (by norm_num) (by linarith)
  set t₀ := s / (4 * s + 1)
  have ht₀ : 0 < t₀ := div_pos hs (by linarith)
  refine ⟨min (1/2) (4 * t₀), lt_min (by norm_num) (by linarith), ?_⟩
  intro φ φ' h hmass
  -- left boundary layer for any data satisfying the mass bound
  have layer : ∀ ψ ψ' : ℝ → ℝ, OrderOneData ψ ψ' K q →
      (∀ x ∈ Icc (0 : ℝ) 1, 2 * x * (1 - x) ≤ ψ x + ψ' x * (1/2 - x)) →
      ∀ x ∈ Ioc (0 : ℝ) (1/4), x^2/2 ≤ ψ x := by
    intro ψ ψ' hd hm
    refine HolderKlCriticalEnvelope.envelope_of_mass (f' := ψ')
      (hd.cont.mono (Icc_subset_Icc le_rfl (by norm_num)))
      (fun y hy => hd.deriv y ⟨hy.1, by linarith [hy.2]⟩)
      (hd.nonneg 0 ⟨le_rfl, zero_le_one⟩) fun y hy => ?_
    have := hm y ⟨hy.1.le, by linarith [hy.2]⟩
    nlinarith [hy.1, hy.2]
  have hleft := layer φ φ' h hmass
  have hright := layer _ _ h.reflect (fun x hx => by
    have h1 := hmass (1 - x) (one_sub_mem_Icc hx)
    have e1 : 2 * (1 - x) * (1 - (1 - x)) = 2 * x * (1 - x) := by ring
    have e2 : φ' (1 - x) * (1/2 - (1 - x)) = -φ' (1 - x) * (1/2 - x) := by ring
    rw [e1, e2] at h1
    exact h1)
  have hmid := middle_lower h hmass hs hs4 (hsK s hs.le le_rfl)
  intro x hx
  have hc1 : min (1/2) (4 * t₀) ≤ 1/2 := min_le_left _ _
  have hc2 : min (1/2) (4 * t₀) ≤ 4 * t₀ := min_le_right _ _
  have hc0 : 0 ≤ min (1/2) (4 * t₀) := le_min (by norm_num) (by linarith)
  by_cases hl : x ≤ 1/4
  · rw [min_eq_left (show x ≤ 1 - x by linarith)]
    rcases hx.1.eq_or_lt with h0 | h0
    · rw [← h0]
      simpa using h.nonneg 0 ⟨le_rfl, zero_le_one⟩
    · have := hleft x ⟨h0, hl⟩
      nlinarith
  by_cases hr : 3/4 ≤ x
  · rw [min_eq_right (show 1 - x ≤ x by linarith)]
    rcases hx.2.eq_or_lt with h1 | h1
    · rw [h1]
      simpa using h.nonneg 1 ⟨zero_le_one, le_rfl⟩
    · have := hright (1 - x) ⟨by linarith, by linarith⟩
      simp only [sub_sub_cancel] at this
      nlinarith
  · push Not at hl hr
    have := hmid x ⟨hl.le, hr.le⟩
    have hw : min x (1 - x) ≤ 1/2 := by
      rcases le_total x (1 - x) with h' | h'
      · rw [min_eq_left h']; linarith
      · rw [min_eq_right h']; linarith
    have hw0 : 0 ≤ min x (1 - x) := le_min (by linarith) (by linarith)
    have hsq : (min x (1 - x))^2 ≤ 1/4 := by nlinarith
    nlinarith

/-- Left half of the linear envelope. -/
private theorem linear_left {φ φ' : ℝ → ℝ} {K q η x₁ : ℝ} (h : OrderOneData φ φ' K q)
    (hη : 0 < η) (hmass : ∀ x ∈ Icc (0 : ℝ) 1, η ≤ φ x + φ' x * (1/2 - x))
    (hx₁ : 0 < x₁) (hx₁2 : x₁ ≤ 1/2)
    (hK : ∀ s, 0 ≤ s → s ≤ x₁ → K * s^(q-1) ≤ η/2) :
    ∀ x ∈ Icc (0 : ℝ) (1/2), η * x₁ / 2 * x ≤ φ x := by
  intro x hx
  have hx01 : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1, by linarith [hx.2]⟩
  by_contra hlt
  push Not at hlt
  have hφ0 := h.nonneg x hx01
  have hxpos : 0 < x := by
    by_contra h0
    have hx0 : x = 0 := le_antisymm (not_lt.mp h0) hx.1
    rw [hx0, mul_zero] at hlt
    rw [hx0] at hφ0
    linarith
  have hx1x : x₁ * x ≤ 1/2 * (1/2) := mul_le_mul hx₁2 hx.2 hxpos.le (by norm_num)
  have hc : η * x₁ / 2 * x ≤ η / 8 := by nlinarith
  have hM := hmass x hx01
  have hd : η ≤ φ' x := by
    rcases le_or_gt (φ' x) 0 with hd0 | hd0
    · have := mul_nonpos_of_nonpos_of_nonneg hd0 (by linarith [hx.2] : (0 : ℝ) ≤ 1/2 - x)
      linarith
    · have := mul_le_mul_of_nonneg_left (by linarith [hx.1] : 1/2 - x ≤ (1 : ℝ)/2) hd0.le
      linarith
  obtain ⟨s, hsdef⟩ : ∃ s, s = min x x₁ := ⟨_, rfl⟩
  have hs : 0 < s := hsdef ▸ lt_min hxpos hx₁
  have hsx : s ≤ x := hsdef ▸ min_le_left _ _
  have hsx₁ : s ≤ x₁ := hsdef ▸ min_le_right _ _
  have hKs := mul_rpow_le hs (hK s hs.le hsx₁)
  have hm := h.taylor x hx01 (x - s) ⟨by linarith, by linarith [hx.2]⟩
  rw [show x - s - x = -s by ring, abs_neg, abs_of_pos hs] at hm
  have hm' := (abs_le.mp hm).2
  have hneg := h.nonneg (x - s) ⟨by linarith, by linarith [hx.2]⟩
  have hcs : η * x₁ / 2 * x ≤ η * s / 2 := by
    rcases le_total x x₁ with h' | h'
    · have : s = x := hsdef.trans (min_eq_left h')
      rw [this]
      nlinarith
    · have : s = x₁ := hsdef.trans (min_eq_right h')
      rw [this]
      have := mul_le_mul_of_nonneg_left (by linarith [hx.2] : x ≤ 1)
        (by positivity : 0 ≤ η * x₁ / 2)
      linarith
  have hds := mul_le_mul_of_nonneg_right hd hs.le
  nlinarith

/-- Linear envelope below the critical radius. -/
theorem linear_envelope_of_data {K q η : ℝ} (hq : 1 < q) (hη : 0 < η) :
    ∃ c > 0, ∀ φ φ' : ℝ → ℝ, OrderOneData φ φ' K q →
      (∀ x ∈ Icc (0 : ℝ) 1, η ≤ φ x + φ' x * (1/2 - x)) →
      ∀ x ∈ Icc (0 : ℝ) 1, c * min x (1 - x) ≤ φ x := by
  obtain ⟨x₁, hx₁, hx₁2, hK⟩ := exists_small_rpow K (ε := η/2) (B := 1/2) (q := q - 1)
    (by linarith) (by norm_num) (by linarith)
  refine ⟨η * x₁ / 2, by positivity, ?_⟩
  intro φ φ' h hmass x hx
  rcases le_total x (1/2) with hl | hr
  · rw [min_eq_left (show x ≤ 1 - x by linarith)]
    exact linear_left h hη hmass hx₁ hx₁2 hK x ⟨hx.1, hl⟩
  · rw [min_eq_right (show 1 - x ≤ x by linarith)]
    have := linear_left h.reflect hη (fun y hy => by
      have h1 := hmass (1 - y) (one_sub_mem_Icc hy)
      have e2 : φ' (1 - y) * (1/2 - (1 - y)) = -φ' (1 - y) * (1/2 - y) := by ring
      rw [e2] at h1
      exact h1) hx₁ hx₁2 hK (1 - x) ⟨by linarith [hx.2], by linarith⟩
    simpa only [sub_sub_cancel] using this

run_cmd do
  for result in #[``OrderOneData.reflect, ``exists_small_rpow, ``middle_lower,
      ``quadratic_envelope_of_data, ``linear_envelope_of_data] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.HolderKlRadiusThreshold
