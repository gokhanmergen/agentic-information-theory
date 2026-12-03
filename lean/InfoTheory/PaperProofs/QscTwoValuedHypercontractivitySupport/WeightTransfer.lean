import InfoTheory.PaperProofs.QscTwoValuedHypercontractivitySupport.Spectral

/-!
# Lemma 5 of the paper: weight transfer via `[0, 1]`-concavity

Both cases of the paper are proved, with the paper's hypotheses: the single-partition test
`k = m - 1` (not the full two-valued test), and `1 - λ + λ b* ≥ 0` (not `b* < m`).
The argument follows the formal solution's `weight_transfer_neg`, with `1 + μ - μ x`
replaced by the general affine output `λ x + 1 - λ`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Problems.HypercontractivityRibbonDiscrete
open InfoTheory.Solutions.HypercontractivityRibbonDiscrete
open InfoTheory.HypercontractivityRibbonDiscreteSupport (root_le_iff)

namespace InfoTheory.PaperProofs.QscTwoValuedHypercontractivity

noncomputable section

/-- The one-dimensional bound `(λ x + 1 - λ)^{q - 2} x^{2 - p} ≤ 1` on `(0, 1)` used for the
concavity of `Ψ_c`, in both cases of Lemma 5. -/
lemma prod_le_one_of_case {lam p q : ℝ} (hp : 1 < p) (hspec : (q - 1) * lam ^ 2 ≤ p - 1)
    (hcase : (lam < 0 ∧ p < 1 - lam ∧ 2 < q) ∨ (0 < lam ∧ lam < 1 ∧ p ≤ 2 ∧ 2 ≤ q)) :
    ∀ x ∈ Set.Ioo (0 : ℝ) 1, (lam * x + (1 - lam)) ^ (q - 2) * x ^ (2 - p) ≤ 1 := by
  rcases hcase with ⟨hneg, hplt, hq2⟩ | ⟨hpos, hlt1, hp2, hq2⟩
  · intro x hx
    have h := neg_corr_prod_le_one (μ := -lam) (by linarith) hp (by linarith) hq2
      (by rw [neg_sq]; exact hspec) x hx
    have heq : 1 + -lam - -lam * x = lam * x + (1 - lam) := by ring
    rwa [heq] at h
  · intro x hx
    have hu0 : 0 ≤ lam * x + (1 - lam) := by nlinarith [hx.1, hx.2]
    have hu1 : lam * x + (1 - lam) ≤ 1 := by nlinarith [hx.1, hx.2]
    have h1 : (lam * x + (1 - lam)) ^ (q - 2) ≤ 1 :=
      Real.rpow_le_one hu0 hu1 (by linarith)
    have h2 : x ^ (2 - p) ≤ 1 := Real.rpow_le_one hx.1.le hx.2.le (by linarith)
    calc (lam * x + (1 - lam)) ^ (q - 2) * x ^ (2 - p) ≤ 1 * 1 :=
          mul_le_mul h1 h2 (Real.rpow_nonneg hx.1.le _) zero_le_one
      _ = 1 := by ring

set_option maxHeartbeats 800000 in
/-- **Lemma 5 (weight transfer via `[0, 1]`-concavity), moment form.** -/
theorem lemma5_moment {m : ℕ} (hm : 3 ≤ m) {lam p q : ℝ}
    (hlo : -(1 / ((m : ℝ) - 1)) ≤ lam) (hhi : lam < 1) (hp : 1 < p) (hpq : p < q)
    (hspec : (q - 1) * lam ^ 2 ≤ p - 1)
    (hcase : (lam < 0 ∧ p < 1 - lam ∧ 2 < q) ∨ (0 < lam ∧ p ≤ 2 ∧ 2 ≤ q))
    (i : Fin m) (htest : TestTop m lam p q i)
    {y₁ b w : ℝ} (hy₁0 : 0 ≤ y₁) (hy₁1 : y₁ < 1) (hb1 : 1 < b)
    (_hbu : 0 ≤ 1 - lam + lam * b)
    (hw0 : 0 < w) (hw_le : w ≤ ((m : ℝ) - 1) / (m : ℝ))
    (hmean : w * y₁ + (1 - w) * b = 1) :
    w * (lam * y₁ + (1 - lam)) ^ q + (1 - w) * (lam * b + (1 - lam)) ^ q ≤
      (w * y₁ ^ p + (1 - w) * b ^ p) ^ (q / p) := by
  have hm3 : (3 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm1pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hq : 1 < q := by linarith
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hcase' : (lam < 0 ∧ p < 1 - lam ∧ 2 < q) ∨ (0 < lam ∧ lam < 1 ∧ p ≤ 2 ∧ 2 ≤ q) := by
    rcases hcase with h | ⟨h1, h2, h3⟩
    · exact Or.inl h
    · exact Or.inr ⟨h1, hhi, h2, h3⟩
  set w₀ : ℝ := ((m : ℝ) - 1) / (m : ℝ)
  have hw₀_pos : 0 < w₀ := div_pos hm1pos hmpos
  have hw₀_1m : 1 - w₀ = 1 / (m : ℝ) := by dsimp only [w₀]; field_simp [ne_of_gt hmpos]; ring
  -- The single-partition test at weight `w₀`
  have h_at_w₀ : ∀ y' : ℝ, 0 ≤ y' → y' ≤ b → w₀ * y' + (1 - w₀) * b = 1 →
      w₀ * (lam * y' + (1 - lam)) ^ q + (1 - w₀) * (lam * b + (1 - lam)) ^ q ≤
        (w₀ * y' ^ p + (1 - w₀) * b ^ p) ^ (q / p) := by
    intro y' hy'0 hy'b hy'mean
    let f : Fin m → ℝ := single i b y'
    have hf_nn : ∀ j, 0 ≤ f j := single_nonneg (by linarith) hy'0
    have hf_avg : avg f = 1 := by
      dsimp only [f]
      rw [avg_single (by omega)]
      rw [hw₀_1m] at hy'mean
      dsimp only [w₀] at hy'mean
      field_simp at hy'mean ⊢
      linarith
    have hmp_p : meanPow p f = w₀ * y' ^ p + (1 - w₀) * b ^ p := by
      dsimp only [f]
      rw [meanPow_single (by omega), hw₀_1m]
      dsimp only [w₀]; field_simp; ring
    have hT : Tlam lam f = single i (lam * b + (1 - lam)) (lam * y' + (1 - lam)) := by
      dsimp only [f]
      rw [Tlam_single]
      have ha : avg (single i b y') = 1 := hf_avg
      rw [ha, mul_one]
    have hmp_q : meanPow q (Tlam lam f) =
        w₀ * (lam * y' + (1 - lam)) ^ q + (1 - w₀) * (lam * b + (1 - lam)) ^ q := by
      rw [hT, meanPow_single (by omega), hw₀_1m]
      dsimp only [w₀]; field_simp; ring
    have hle := bound_single_of_testTop (by omega) hlo hhi.le hp0 hq0 htest hy'0 hy'b
    change normR q (Tlam lam f) ≤ normR p f at hle
    unfold normR at hle
    rw [root_le_iff (meanPow_nonneg hf_nn) (meanPow_nonneg (Tlam_nonneg (by omega) hlo hhi.le hf_nn))
      hp0 hq0, hmp_q, hmp_p] at hle
    exact hle
  -- Case `w = w₀` is immediate
  rcases eq_or_lt_of_le hw_le with rfl | hw_lt
  · exact h_at_w₀ y₁ hy₁0 (by linarith) hmean
  -- Case `0 < w < w₀`
  have hw_lt1 : w < 1 := by
    have : w₀ < 1 := by dsimp only [w₀]; rw [div_lt_one hmpos]; linarith
    linarith
  set y₁' : ℝ := 1 - (1 - w₀) / w₀ * (b - 1)
  set θ : ℝ := w * (1 - w₀) / (w₀ * (1 - w))
  have hθ0 : 0 < θ := div_pos (mul_pos hw0 (by rw [hw₀_1m]; positivity)) (mul_pos hw₀_pos (by linarith))
  have hθ1 : θ < 1 := by
    dsimp only [θ]
    rw [div_lt_one (mul_pos hw₀_pos (by linarith))]
    nlinarith
  have hy₁'_combo : y₁' = θ * y₁ + (1 - θ) * 1 := by
    have h1my₁ : 1 - y₁ = (1 - w) / w * (b - 1) := by
      field_simp [ne_of_gt hw0]; linarith
    dsimp only [y₁', θ]
    have hy₁_eq : y₁ = 1 - (1 - w) / w * (b - 1) := by linarith
    rw [hy₁_eq]
    field_simp [ne_of_gt hw0, ne_of_gt hw₀_pos, show 1 - w ≠ 0 by linarith]
    ring
  have hy₁'_nonneg : 0 ≤ y₁' := by rw [hy₁'_combo]; nlinarith
  have hy₁'_lt1 : y₁' < 1 := by rw [hy₁'_combo]; nlinarith
  have hy₁'_mean : w₀ * y₁' + (1 - w₀) * b = 1 := by
    dsimp only [y₁']; field_simp [ne_of_gt hw₀_pos]; ring
  have hν₀ := h_at_w₀ y₁' hy₁'_nonneg (by linarith) hy₁'_mean
  set c : ℝ := w₀ * y₁' ^ p + (1 - w₀) * b ^ p
  have hc_ge1 : 1 ≤ c := by
    have hj := (convexOn_rpow (le_of_lt hp)).2 hy₁'_nonneg (by linarith : (0 : ℝ) ≤ b)
      (le_of_lt hw₀_pos) (by rw [hw₀_1m]; positivity) (by ring : w₀ + (1 - w₀) = 1)
    simp only [smul_eq_mul] at hj
    rw [hy₁'_mean, Real.one_rpow] at hj
    exact hj
  have hc_pos : 0 < c := by linarith
  -- Linearized functional `Ψ_c`
  let Ψ : ℝ → ℝ := fun x =>
    (lam * x + (1 - lam)) ^ q - (q / p) * c ^ (q / p - 1) * x ^ p + (q / p - 1) * c ^ (q / p)
  let Ψ' : ℝ → ℝ := fun x =>
    q * lam * (lam * x + (1 - lam)) ^ (q - 1) - q * c ^ (q / p - 1) * x ^ (p - 1)
  -- Property 1: `E_{ν₀}[Ψ_c] ≤ 0`
  have hΨ_ν₀ : w₀ * Ψ y₁' + (1 - w₀) * Ψ b ≤ 0 := by
    have hid : w₀ * Ψ y₁' + (1 - w₀) * Ψ b =
        (w₀ * (lam * y₁' + (1 - lam)) ^ q + (1 - w₀) * (lam * b + (1 - lam)) ^ q) - c ^ (q / p) := by
      have hc_mul : c ^ (q / p - 1) * c = c ^ (q / p) := by
        rw [← Real.rpow_add_one (ne_of_gt hc_pos)]; congr 1; ring
      dsimp only [Ψ]
      calc w₀ * ((lam * y₁' + (1 - lam)) ^ q - q / p * c ^ (q / p - 1) * y₁' ^ p +
              (q / p - 1) * c ^ (q / p)) +
            (1 - w₀) * ((lam * b + (1 - lam)) ^ q - q / p * c ^ (q / p - 1) * b ^ p +
              (q / p - 1) * c ^ (q / p))
          = (w₀ * (lam * y₁' + (1 - lam)) ^ q + (1 - w₀) * (lam * b + (1 - lam)) ^ q) -
            (q / p) * (c ^ (q / p - 1) * c) + (q / p - 1) * c ^ (q / p) := by dsimp only [c]; ring
        _ = (w₀ * (lam * y₁' + (1 - lam)) ^ q + (1 - w₀) * (lam * b + (1 - lam)) ^ q) -
            c ^ (q / p) := by rw [hc_mul]; ring
    rw [hid]; linarith
  -- Property 2: `Ψ_c(1) ≥ 0`
  have hΨ_1 : 0 ≤ Ψ 1 := by
    have htan := rpow_tangent_le (α := q / p) (c := c) (s := 1)
      ((one_le_div (by linarith)).mpr (le_of_lt hpq)) hc_pos zero_le_one
    rw [Real.one_rpow] at htan
    have hΨ1_eq : Ψ 1 = 1 - (q / p) * c ^ (q / p - 1) + (q / p - 1) * c ^ (q / p) := by
      dsimp only [Ψ]; simp
    have hc_mul : c ^ (q / p - 1) * c = c ^ (q / p) := by
      rw [← Real.rpow_add_one (ne_of_gt hc_pos)]; congr 1; ring
    have hrew : c ^ (q / p) + q / p * c ^ (q / p - 1) * (1 - c) =
        q / p * c ^ (q / p - 1) - (q / p - 1) * c ^ (q / p) := by
      calc c ^ (q / p) + q / p * c ^ (q / p - 1) * (1 - c)
          = c ^ (q / p) + q / p * c ^ (q / p - 1) - q / p * (c ^ (q / p - 1) * c) := by ring
        _ = q / p * c ^ (q / p - 1) - (q / p - 1) * c ^ (q / p) := by rw [hc_mul]; ring
    linarith
  -- Property 3: `Ψ_c` is concave on `[0, 1]`
  have hu_pos : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → 0 < lam * x + (1 - lam) := by
    intro x hx0 hx1
    rcases le_or_gt lam 0 with hl | hl
    · nlinarith
    · nlinarith
  have hΨ_cont : ContinuousOn Ψ (Set.Icc 0 1) := by
    dsimp only [Ψ]
    refine (((continuous_const.mul continuous_id).add continuous_const).rpow_const
      fun _ => Or.inr (by linarith)).sub (continuous_const.mul
      (continuous_id.rpow_const fun _ => Or.inr (by linarith))) |>.add continuous_const
      |>.continuousOn
  have hl_deriv : ∀ x : ℝ, HasDerivAt (fun t : ℝ => lam * t + (1 - lam)) lam x := fun x => by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id x).const_mul lam).add_const (1 - lam)
  have hΨ_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt Ψ (Ψ' x) x := fun x hx => by
    have hu := hu_pos x hx.1.le hx.2.le
    have h1 := (hl_deriv x).rpow_const (p := q) (Or.inl (ne_of_gt hu))
    have h2 := ((hasDerivAt_id x).rpow_const (p := p) (Or.inl (ne_of_gt hx.1))).const_mul
      ((q / p) * c ^ (q / p - 1))
    have htot := (h1.fun_sub h2).add_const ((q / p - 1) * c ^ (q / p))
    have heq : lam * q * (lam * x + (1 - lam)) ^ (q - 1) -
        q / p * c ^ (q / p - 1) * (1 * p * id x ^ (p - 1)) = Ψ' x := by
      dsimp only [Ψ', id_eq]; field_simp [show p ≠ 0 by linarith]
    rw [heq] at htot; exact htot
  have hprod_le1 := prod_le_one_of_case hp hspec hcase'
  have hΨ'_anti : AntitoneOn Ψ' (Set.Ioo 0 1) := by
    have hd_Ψ' : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt Ψ' (q * (q - 1) * lam ^ 2 * (lam * x + (1 - lam)) ^ (q - 2) -
          q * (p - 1) * c ^ (q / p - 1) * x ^ (p - 2)) x := by
      intro x hx
      have hu := hu_pos x hx.1.le hx.2.le
      have h1 := ((hl_deriv x).rpow_const (p := q - 1) (Or.inl (ne_of_gt hu))).const_mul (q * lam)
      have h2 := ((hasDerivAt_id x).rpow_const (p := p - 1) (Or.inl (ne_of_gt hx.1))).const_mul
        (q * c ^ (q / p - 1))
      have hsub := h1.fun_sub h2
      have heq : q * lam * (lam * (q - 1) * (lam * x + (1 - lam)) ^ (q - 1 - 1)) -
          q * c ^ (q / p - 1) * (1 * (p - 1) * id x ^ (p - 1 - 1)) =
          q * (q - 1) * lam ^ 2 * (lam * x + (1 - lam)) ^ (q - 2) -
          q * (p - 1) * c ^ (q / p - 1) * x ^ (p - 2) := by
        simp only [id_eq]
        rw [show q - 1 - 1 = q - 2 by ring, show p - 1 - 1 = p - 2 by ring]; ring
      rw [heq] at hsub; exact hsub
    refine antitoneOn_of_deriv_nonpos (convex_Ioo 0 1)
      (fun x hx => (hd_Ψ' x hx).continuousAt.continuousWithinAt)
      (fun x hx => by
        rw [interior_Ioo] at hx; exact (hd_Ψ' x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [interior_Ioo] at hx
        rw [(hd_Ψ' x hx).deriv]
        have hxmul : x ^ (p - 2) * x ^ (2 - p) = 1 := by
          rw [← Real.rpow_add hx.1]; simp
        have hfac : q * (q - 1) * lam ^ 2 * (lam * x + (1 - lam)) ^ (q - 2) -
            q * (p - 1) * c ^ (q / p - 1) * x ^ (p - 2) =
            q * x ^ (p - 2) * ((q - 1) * lam ^ 2 * ((lam * x + (1 - lam)) ^ (q - 2) * x ^ (2 - p)) -
              (p - 1) * c ^ (q / p - 1)) := by
          have h1 : q * x ^ (p - 2) *
              ((q - 1) * lam ^ 2 * ((lam * x + (1 - lam)) ^ (q - 2) * x ^ (2 - p))) =
              q * (q - 1) * lam ^ 2 * (lam * x + (1 - lam)) ^ (q - 2) := by
            calc q * x ^ (p - 2) *
                  ((q - 1) * lam ^ 2 * ((lam * x + (1 - lam)) ^ (q - 2) * x ^ (2 - p)))
                = q * (q - 1) * lam ^ 2 * (lam * x + (1 - lam)) ^ (q - 2) *
                    (x ^ (p - 2) * x ^ (2 - p)) := by ring
              _ = q * (q - 1) * lam ^ 2 * (lam * x + (1 - lam)) ^ (q - 2) := by
                  rw [hxmul, mul_one]
          linarith
        rw [hfac]
        have hc_pow : 1 ≤ c ^ (q / p - 1) :=
          Real.one_le_rpow hc_ge1 (by rw [sub_nonneg, one_le_div (by linarith)]; linarith)
        have hbrack : (q - 1) * lam ^ 2 * ((lam * x + (1 - lam)) ^ (q - 2) * x ^ (2 - p)) -
            (p - 1) * c ^ (q / p - 1) ≤ 0 := by
          have h1 : (q - 1) * lam ^ 2 * ((lam * x + (1 - lam)) ^ (q - 2) * x ^ (2 - p)) ≤
              (q - 1) * lam ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left (hprod_le1 x hx) (by positivity)
          have h2 : (p - 1) * 1 ≤ (p - 1) * c ^ (q / p - 1) :=
            mul_le_mul_of_nonneg_left hc_pow (by linarith)
          linarith
        exact mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (by linarith) (Real.rpow_nonneg (le_of_lt hx.1) _)) hbrack)
  -- Concavity applied to `y₁' = θ y₁ + (1 - θ) * 1`
  have hconc := concave_combo_of_deriv_antitone hΨ_cont hΨ_deriv hΨ'_anti hy₁0 hy₁1 hθ0 hθ1
  rw [← hy₁'_combo] at hconc
  have hΨ_y₁' : θ * Ψ y₁ ≤ Ψ y₁' := by
    have hterm : 0 ≤ (1 - θ) * Ψ 1 := mul_nonneg (by linarith) hΨ_1
    linarith
  have hw₀θ : w₀ * θ = (1 - w₀) / (1 - w) * w := by
    dsimp only [θ]; field_simp [ne_of_gt hw₀_pos, show 1 - w ≠ 0 by linarith]
  have hΨ_ν : (1 - w₀) / (1 - w) * (w * Ψ y₁ + (1 - w) * Ψ b) ≤ 0 := by
    have heq : (1 - w₀) / (1 - w) * (w * Ψ y₁ + (1 - w) * Ψ b) =
        w₀ * (θ * Ψ y₁) + (1 - w₀) * Ψ b := by
      have h1 : (1 - w₀) / (1 - w) * (1 - w) = 1 - w₀ := div_mul_cancel₀ _ (by linarith)
      calc (1 - w₀) / (1 - w) * (w * Ψ y₁ + (1 - w) * Ψ b)
          = ((1 - w₀) / (1 - w) * w) * Ψ y₁ + ((1 - w₀) / (1 - w) * (1 - w)) * Ψ b := by ring
        _ = (w₀ * θ) * Ψ y₁ + (1 - w₀) * Ψ b := by rw [hw₀θ, h1]
        _ = w₀ * (θ * Ψ y₁) + (1 - w₀) * Ψ b := by ring
    rw [heq]
    have hmul := mul_le_mul_of_nonneg_left hΨ_y₁' (le_of_lt hw₀_pos)
    linarith
  have hΨ_ν' : w * Ψ y₁ + (1 - w) * Ψ b ≤ 0 :=
    nonpos_of_mul_nonpos_right hΨ_ν (div_pos (by rw [hw₀_1m]; positivity) (by linarith))
  -- Tangent-line lower bound of `s ↦ s ^ (q / p)` at `c`
  set s := w * y₁ ^ p + (1 - w) * b ^ p
  have hs_nn : 0 ≤ s := add_nonneg (mul_nonneg (le_of_lt hw0) (Real.rpow_nonneg hy₁0 p))
    (mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith) p))
  have htan := rpow_tangent_le (α := q / p) (c := c) (s := s)
    ((one_le_div (by linarith)).mpr (le_of_lt hpq)) hc_pos hs_nn
  have hc_mul : c ^ (q / p - 1) * c = c ^ (q / p) := by
    rw [← Real.rpow_add_one (ne_of_gt hc_pos)]; congr 1; ring
  have hrew_tan : c ^ (q / p) + q / p * c ^ (q / p - 1) * (s - c) =
      q / p * c ^ (q / p - 1) * s - (q / p - 1) * c ^ (q / p) := by
    calc c ^ (q / p) + q / p * c ^ (q / p - 1) * (s - c)
        = c ^ (q / p) + q / p * c ^ (q / p - 1) * s - q / p * (c ^ (q / p - 1) * c) := by ring
      _ = q / p * c ^ (q / p - 1) * s - (q / p - 1) * c ^ (q / p) := by rw [hc_mul]; ring
  have hrew_Ψ : w * Ψ y₁ + (1 - w) * Ψ b =
      (w * (lam * y₁ + (1 - lam)) ^ q + (1 - w) * (lam * b + (1 - lam)) ^ q) -
      (q / p * c ^ (q / p - 1) * s - (q / p - 1) * c ^ (q / p)) := by
    dsimp only [Ψ, s]; ring
  linarith

/-- **Lemma 5 (weight transfer via `[0, 1]`-concavity).** Under either case of the paper,
`‖λ X + 1 - λ‖_{L^q(ν*)} ≤ ‖X‖_{L^p(ν*)}` for every mean-one two-point law
`ν* = w* δ_{y₁} + (1 - w*) δ_{b*}` with `0 ≤ y₁ < 1 < b*`, `1 - λ + λ b* ≥ 0`, and
`0 < w* ≤ (m - 1)/m`, assuming only the single-partition test `k = m - 1`. -/
theorem lemma5_weight_transfer {m : ℕ} (hm : 3 ≤ m) {lam p q : ℝ}
    (hlo : -(1 / ((m : ℝ) - 1)) ≤ lam) (hhi : lam < 1) (hp : 1 < p) (hpq : p < q)
    (hspec : (q - 1) * lam ^ 2 ≤ p - 1)
    (hcase : (lam < 0 ∧ p < 1 - lam ∧ 2 < q) ∨ (0 < lam ∧ p ≤ 2 ∧ 2 ≤ q))
    (i : Fin m) (htest : TestTop m lam p q i)
    {y₁ b w : ℝ} (hy₁0 : 0 ≤ y₁) (hy₁1 : y₁ < 1) (hb1 : 1 < b)
    (hbu : 0 ≤ 1 - lam + lam * b)
    (hw0 : 0 < w) (hw_le : w ≤ ((m : ℝ) - 1) / (m : ℝ))
    (hmean : w * y₁ + (1 - w) * b = 1) :
    (w * (lam * y₁ + (1 - lam)) ^ q + (1 - w) * (lam * b + (1 - lam)) ^ q) ^ (1 / q) ≤
      (w * y₁ ^ p + (1 - w) * b ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hw1 : w < 1 := by
    have hm3 : (3 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
    have : ((m : ℝ) - 1) / (m : ℝ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    linarith
  have hu1 : 0 ≤ lam * y₁ + (1 - lam) := by
    rcases le_or_gt lam 0 with hl | hl
    · nlinarith
    · nlinarith
  have hu2 : 0 ≤ lam * b + (1 - lam) := by linarith
  have hA : 0 ≤ w * y₁ ^ p + (1 - w) * b ^ p :=
    add_nonneg (mul_nonneg hw0.le (Real.rpow_nonneg hy₁0 p))
      (mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith) p))
  have hB : 0 ≤ w * (lam * y₁ + (1 - lam)) ^ q + (1 - w) * (lam * b + (1 - lam)) ^ q :=
    add_nonneg (mul_nonneg hw0.le (Real.rpow_nonneg hu1 q))
      (mul_nonneg (by linarith) (Real.rpow_nonneg hu2 q))
  exact (root_le_iff hA hB hp0 hq0).mpr
    (lemma5_moment hm hlo hhi hp hpq hspec hcase i htest hy₁0 hy₁1 hb1 hbu hw0 hw_le hmean)

end

end InfoTheory.PaperProofs.QscTwoValuedHypercontractivity
