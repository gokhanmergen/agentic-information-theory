import InfoTheory.PaperProofs.SquareMiExactSupport.Certificate

/-!
# Exact MI modulus at `d = 3`: a coupled (non-separable) certificate

Attempt `attempts/conditional-entropy-sharp-continuity/2026-12-07-claude-opus-5-5-ternary-exact-mi.md`.

All logarithms are natural, `η = Real.negMulLog`.  We reuse the per-letter Lagrangian
`psi 2 ε` of the square case (`k = 2`, multipliers of the 2-block), whose separable bound
`psi ≤ ε/2` only gives `M₃ ≤ 2h - ε/2` nats.  The exact value `2h(ε) - ε log 2` needs the
three letters to be coupled through `∑ cᵢ = 1 - ε` and `∑ aᵢ = ε`.

With `ψ₃ = psi + a log 2` (the Lagrangian whose `a`-multiplier is tuned to *one*
outside letter carrying all of `∑ a = ε`), for `0 < ε ≤ 1/7`:

* `psi3_le`   : `ψ₃ ≤ ε` for every letter, and `ψ₃ ≤ ε/2` when `c ≥ ε/4`;
* `psi_le_big`: `psi ≤ 3ε/10` when `c ≥ 1 - 3ε/2` (and `c, ρ ≤ 1`);
* `three_sum` : `∑_{i<3} psi ≤ 2ε - ε log 2`, by a case split on which letters have
  `c ≥ ε/4` (two or three such letters: `ε/2 + ε/2 + ε`; exactly one: it carries
  `c ≥ 1 - 3ε/2`, so `3ε/10 + ε/2 + ε/2 + ε log 2 ≤ 2ε`; none: impossible);
* `ternary_vector_bound`: the vector inequality with right-hand side `2h(ε) - ε log 2`.
-/

namespace InfoTheory.PaperProofs.TernaryMiExact

open Real Finset InfoTheory.PaperProofs.SquareMiExact

variable {ε : ℝ}

theorem kap2 : kap 2 ε = 2 * ε := by unfold kap; ring

theorem lamR2 : lamR 2 ε = 2 - 4 * ε := by unfold lamR; ring

theorem Aval2 : Aval 2 ε = ε / 2 := by unfold Aval; ring

theorem lamA2 (hε : 0 < ε) : lamA 2 ε = -1 - log ε + log 2 := by
  unfold lamA; rw [Aval2, log_div hε.ne' (by norm_num)]; ring

theorem lamB2 (hε : 0 < ε) : lamB 2 ε = -log 2 - log ε - 1 := by
  unfold lamB
  rw [show ((2 : ℝ) - 1) / (2 * ε) = (2 * ε)⁻¹ by ring, log_inv, log_mul (by norm_num) hε.ne']
  ring

/-- Second-order Gibbs: `log y ≤ y - 1 - (1-y)²/2` on `(0, 1]`. -/
theorem log_le_quad {y : ℝ} (hy : 0 < y) (hy1 : y ≤ 1) :
    log y ≤ y - 1 - (1 - y) ^ 2 / 2 := by
  set g : ℝ → ℝ := fun y => log y - (y - 1 - (1 - y) ^ 2 / 2) with hg
  have hderiv : ∀ x, 0 < x → HasDerivAt g ((1 - x) ^ 2 / x) x := by
    intro x hx
    have h1 := hasDerivAt_log hx.ne'
    have h2 : HasDerivAt (fun y : ℝ => y - 1 - (1 - y) ^ 2 / 2) (2 - x) x := by
      have hq := (((hasDerivAt_id' x).const_mul 2).sub
        ((hasDerivAt_pow 2 x).div_const 2)).sub_const (3 / 2)
      convert hq using 1
      · funext y; simp only [Pi.sub_apply]; ring
      · norm_num
    convert h1.sub h2 using 1
    field_simp
    ring
  have hmono : MonotoneOn g (Set.Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    · exact fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioi] at hx
      exact (hderiv x hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ioi] at hx
      rw [(hderiv x hx).deriv]
      have : (0 : ℝ) < x := hx
      positivity
  have h := hmono hy (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num) hy1
  simp only [hg, log_one] at h
  linarith

/-- Chord of the convex function `x log x` on `[1/4, 1]`. -/
theorem mul_log_chord {x : ℝ} (hx : 1 / 4 ≤ x) (hx1 : x ≤ 1) :
    x * log x ≤ -(2 / 3) * (1 - x) * log 2 := by
  have hconv := strictConvexOn_mul_log.convexOn
  have h := hconv.2 (show (1 / 4 : ℝ) ∈ Set.Ici 0 by norm_num)
    (show (1 : ℝ) ∈ Set.Ici 0 by norm_num)
    (show (0 : ℝ) ≤ 4 * (1 - x) / 3 by linarith) (show (0 : ℝ) ≤ (4 * x - 1) / 3 by linarith)
    (by ring)
  simp only [smul_eq_mul] at h
  have hx' : 4 * (1 - x) / 3 * (1 / 4) + (4 * x - 1) / 3 * 1 = x := by ring
  rw [hx'] at h
  have hl : log (1 / 4 : ℝ) = -(2 * log 2) := by
    rw [show (1 / 4 : ℝ) = ((2 : ℝ) ^ 2)⁻¹ by norm_num, log_inv, log_pow]; push_cast; ring
  rw [hl, log_one] at h
  linarith

/-- `ℓ = log((1-ε)/(1-2ε)) ≤ log 2 - 1/2` for `ε ≤ 1/7`. -/
theorem ell_le (hε : 0 < ε) (hε7 : ε ≤ 1 / 7) :
    log (1 - ε) - log (1 - 2 * ε) ≤ log 2 - 1 / 2 := by
  have h1 : 0 < 1 - 2 * ε := by linarith
  have h1' : 0 < 1 - ε := by linarith
  have hle : (1 - ε) / (1 - 2 * ε) ≤ 6 / 5 := by rw [div_le_iff₀ h1]; linarith
  have hpos : 0 < (1 - ε) / (1 - 2 * ε) := div_pos h1' h1
  have hexp : exp (1 / 2 : ℝ) ≤ 5 / 3 := by
    have he := Real.exp_one_lt_d9
    have hsq : exp (1 / 2 : ℝ) * exp (1 / 2) = exp 1 := by rw [← exp_add]; norm_num
    nlinarith [exp_pos (1 / 2 : ℝ)]
  have hlog53 : (1 / 2 : ℝ) ≤ log (5 / 3) := (le_log_iff_exp_le (by norm_num)).mpr hexp
  have h65 : log (6 / 5 : ℝ) = log 2 - log (5 / 3) := by
    rw [← log_div (by norm_num) (by norm_num)]; norm_num
  have := log_le_log hpos hle
  rw [log_div h1'.ne' h1.ne'] at this
  linarith

/-- The crude bound for an `a`-letter with `0 < c`:
`ψ₃ ≤ ε + c (log c - log ε - 1 + 2ℓ)`. -/
theorem psi3_crude (hε : 0 < ε) (hε7 : ε ≤ 1 / 7) {c a ρ : ℝ} (hc : 0 < c) (ha : 0 ≤ a)
    (hρ : 0 < ρ) :
    psi 2 ε c a 0 ρ + a * log 2 ≤
      ε + c * (log c - log ε - 1 + 2 * (log (1 - ε) - log (1 - 2 * ε))) := by
  have h2 : 0 < 1 - 2 * ε := by linarith
  have hg := gibbs (add_nonneg hc.le ha) hε
  have hl := log_le_sub_one_of_pos (show 0 < ρ * (1 - 2 * ε) / c by positivity)
  rw [log_div (by positivity) hc.ne', log_mul hρ.ne' h2.ne'] at hl
  have hl2 : 2 * c * log ρ ≤
      2 * c * log c - 2 * c * log (1 - 2 * ε) + 2 * ρ * (1 - 2 * ε) - 2 * c := by
    have := mul_le_mul_of_nonneg_left hl (by positivity : (0 : ℝ) ≤ 2 * c)
    have e : 2 * c * (ρ * (1 - 2 * ε) / c - 1) = 2 * ρ * (1 - 2 * ε) - 2 * c := by
      field_simp
    linarith
  have hερ : 0 ≤ ε * ρ ^ 2 := by positivity
  unfold psi
  rw [kap2, lamR2, lamA2 hε]
  unfold lamC
  simp only [add_zero, mul_zero, sub_zero]
  unfold negMulLog at *
  nlinarith

/-- **Per-letter bounds for `ψ₃ = psi + a log 2`.**  `ψ₃ ≤ ε` always, and `ψ₃ ≤ ε/2`
when `c ≥ ε/4`. -/
theorem psi3_le (hε : 0 < ε) (hε7 : ε ≤ 1 / 7) {c a b ρ : ℝ}
    (hc : 0 ≤ c) (ha : 0 ≤ a) (hb : 0 ≤ b) (hρ0 : 0 ≤ ρ) (hab : a = 0 ∨ b = 0)
    (hρ : 0 < c + b → 0 < ρ) :
    psi 2 ε c a b ρ + a * log 2 ≤ ε ∧
      (ε / 4 ≤ c → psi 2 ε c a b ρ + a * log 2 ≤ ε / 2) := by
  have hk : (1 : ℝ) < 2 := by norm_num
  have hεk : ε ≤ (2 - 1) / 2 := by linarith
  have hl2 := Real.log_two_lt_d9
  rcases hab with ha0 | hb0
  · subst ha0
    have := psi_le hk hε hεk hc le_rfl hb hρ0 (Or.inl rfl) hρ
    rw [Aval2] at this
    exact ⟨by linarith, fun _ => by linarith⟩
  subst hb0
  rcases hc.eq_or_lt with hc0 | hcp
  · subst hc0
    refine ⟨?_, fun h => by linarith⟩
    have hg := gibbs ha hε
    have hερ : 0 ≤ ε * ρ ^ 2 := by positivity
    have hερ' : 0 ≤ ε * ρ := by positivity
    unfold psi
    rw [kap2, lamR2, lamA2 hε]
    simp only [zero_add, add_zero, mul_zero, zero_mul, sub_zero, negMulLog_zero]
    unfold negMulLog at *
    nlinarith
  have hρp := hρ (by linarith)
  by_cases hcε : ε ≤ c
  · have hm := gibbs_mono (add_nonneg hcp.le ha) hcp hε (Or.inr ⟨hcε, by linarith⟩)
    have hK := lemmaK hk hε.le (by linarith) hcp.le hρp
    rw [Aval2] at hK
    have : psi 2 ε c a 0 ρ + a * log 2 ≤ ε / 2 := by
      unfold psi
      rw [lamA2 hε]
      simp only [add_zero, mul_zero, sub_zero]
      unfold negMulLog at *
      nlinarith
    exact ⟨by linarith, fun _ => this⟩
  push Not at hcε
  have hcr := psi3_crude hε hε7 hcp ha hρp
  have hell := ell_le hε hε7
  have hlc : log c ≤ log ε := log_le_log hcp hcε.le
  have hcell : c * (log (1 - ε) - log (1 - 2 * ε)) ≤ c * (log 2 - 1 / 2) :=
    mul_le_mul_of_nonneg_left hell hcp.le
  constructor
  · have : c * (log c - log ε) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hcp.le (by linarith)
    nlinarith
  · intro hc4
    have hch := mul_log_chord (x := c / ε) (by rw [le_div_iff₀ hε]; linarith)
      (by rw [div_le_iff₀ hε]; linarith)
    rw [log_div hcp.ne' hε.ne'] at hch
    have hch' : c * (log c - log ε) ≤ -(2 / 3) * (ε - c) * log 2 := by
      have := mul_le_mul_of_nonneg_left hch hε.le
      have e1 : ε * (c / ε * (log c - log ε)) = c * (log c - log ε) := by field_simp
      have e2 : ε * (-(2 / 3) * (1 - c / ε) * log 2) = -(2 / 3) * (ε - c) * log 2 := by
        field_simp
      linarith
    have hlin : 0 ≤ (c - ε / 4) * (2 - 8 / 3 * log 2) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith

/-- **Heavy letter.**  If `c ≥ 1 - 3ε/2` (and `c, ρ ≤ 1`) then `psi ≤ 3ε/10`. -/
theorem psi_le_big (hε : 0 < ε) (hε7 : ε ≤ 1 / 7) {c a b ρ : ℝ}
    (hc1 : c ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b) (hρ1 : ρ ≤ 1) (hab : a = 0 ∨ b = 0)
    (hρ : 0 < c + b → 0 < ρ) (hcx : 1 - 3 * ε / 2 ≤ c) :
    psi 2 ε c a b ρ ≤ 3 * ε / 10 := by
  have hcp : 0 < c := by linarith
  have hρp : 0 < ρ := hρ (by linarith)
  have h1 : 0 < 1 - ε := by linarith
  -- Step 1: reduce to `K(c, ρ)`.
  have hstep1 : psi 2 ε c a b ρ ≤
      2 * negMulLog c + 2 * c * log ρ - lamC ε * c - 2 * ε * ρ ^ 2 - (2 - 4 * ε) * ρ := by
    rcases hab with ha0 | hb0
    · subst ha0
      have hM : 0 < 2 * ε * ρ ^ 2 := by positivity
      have hρ2 : ρ ^ 2 ≤ 1 := by nlinarith
      have hMc : 2 * ε * ρ ^ 2 ≤ c := by nlinarith
      have hm := gibbs_mono (show 0 ≤ c + b by linarith) hcp hM (Or.inr ⟨hMc, by linarith⟩)
      have hlogM : log (2 * ε * ρ ^ 2) = log 2 + log ε + 2 * log ρ := by
        rw [log_mul (by positivity) (by positivity), log_mul (by norm_num) hε.ne', log_pow]
        push_cast; ring
      rw [hlogM] at hm
      unfold psi
      rw [kap2, lamR2, lamB2 hε]
      simp only [add_zero, mul_zero, sub_zero]
      unfold negMulLog at *
      nlinarith
    · subst hb0
      have hm := gibbs_mono (add_nonneg hcp.le ha) hcp (show 0 < ε / 2 by positivity)
        (Or.inr ⟨by linarith, by linarith⟩)
      unfold psi
      rw [kap2, lamR2]
      unfold lamA
      rw [Aval2]
      simp only [add_zero, mul_zero, sub_zero]
      unfold negMulLog at *
      nlinarith
  -- Step 2: `K(c, ρ) ≤ 3ε/10`.
  set M := ρ * (1 - ε) with hMdef
  have hMp : 0 < M := by positivity
  have hlogM : log M = log ρ + log (1 - ε) := log_mul hρp.ne' h1.ne'
  have hK : 2 * negMulLog c + 2 * c * log ρ - lamC ε * c - 2 * ε * ρ ^ 2 - (2 - 4 * ε) * ρ =
      2 * (negMulLog c + c * (log M + 1)) - 2 * ε * ρ ^ 2 - (2 - 4 * ε) * ρ := by
    rw [hlogM]; unfold lamC; ring
  rw [hK] at hstep1
  by_cases hMx : 1 - 3 * ε / 2 ≤ M
  · have hg := gibbs hcp.le hMp
    have hr : 1 - ρ ≤ 1 / 12 := by nlinarith
    have hρρ : ρ * (1 - ρ) ≤ 1 / 12 := by nlinarith
    have : ε * (ρ * (1 - ρ)) ≤ ε * (1 / 12) := mul_le_mul_of_nonneg_left hρρ hε.le
    nlinarith
  push Not at hMx
  have hMc : M ≤ c := by linarith
  have hq := log_le_quad (y := M / c) (by positivity) (by rw [div_le_one hcp]; exact hMc)
  have hq' : negMulLog c + c * (log M + 1) ≤ M - (c - M) ^ 2 / 2 := by
    have e1 : negMulLog c + c * (log M + 1) = c * (log (M / c) + 1) := by
      rw [log_div hMp.ne' hcp.ne']; unfold negMulLog; ring
    have e2 : c * (M / c - 1 - (1 - M / c) ^ 2 / 2 + 1) = M - (c - M) ^ 2 / c / 2 := by
      field_simp; ring
    have hsq : (c - M) ^ 2 ≤ (c - M) ^ 2 / c := by
      rw [le_div_iff₀ hcp]; nlinarith [sq_nonneg (c - M)]
    have := mul_le_mul_of_nonneg_left (show log (M / c) + 1 ≤ M / c - 1 - (1 - M / c) ^ 2 / 2 + 1
      by linarith) hcp.le
    linarith
  have hcm : (1 - 3 * ε / 2 - M) ^ 2 ≤ (c - M) ^ 2 := by nlinarith
  -- the polynomial inequality, certified by a sum of squares times `1 + ε²`
  have hpoly : 2 * ε * ρ * (1 - ρ) - (1 - 3 * ε / 2 - ρ * (1 - ε)) ^ 2 ≤ 3 * ε / 10 := by
    have key : (1 + ε ^ 2) * (3 * ε / 10 - (2 * ε * ρ * (1 - ρ) - (1 - 3 * ε / 2 - ρ * (1 - ε)) ^ 2))
        = ((1 + ε ^ 2) * ρ + (-3 * ε ^ 2 + 3 * ε - 2) / 2) ^ 2
          + ε * (18 * ε ^ 2 - 20 * ε + 3) / 10 := by ring
    have hpos : 0 ≤ (1 + ε ^ 2) * (3 * ε / 10 - (2 * ε * ρ * (1 - ρ) -
        (1 - 3 * ε / 2 - ρ * (1 - ε)) ^ 2)) := by
      rw [key]
      have : 0 ≤ 18 * ε ^ 2 - 20 * ε + 3 := by nlinarith
      positivity
    have := (mul_nonneg_iff_of_pos_left (by positivity : (0 : ℝ) < 1 + ε ^ 2)).mp hpos
    linarith
  rw [hMdef] at hcm hq'
  nlinarith

/-- **Coupled three-letter certificate.** -/
theorem three_sum (hε : 0 < ε) (hε7 : ε ≤ 1 / 7) (c a b ρ : Fin 3 → ℝ)
    (hc0 : ∀ i, 0 ≤ c i) (ha0 : ∀ i, 0 ≤ a i) (hb0 : ∀ i, 0 ≤ b i) (hρ0 : ∀ i, 0 ≤ ρ i)
    (hab : ∀ i, a i = 0 ∨ b i = 0) (hρ : ∀ i, 0 < c i + b i → 0 < ρ i)
    (hcs : ∑ i, c i = 1 - ε) (has : ∑ i, a i = ε) (hρs : ∑ i, ρ i ≤ 1) :
    ∑ i, psi 2 ε (c i) (a i) (b i) (ρ i) ≤ 2 * ε - ε * log 2 := by
  have hk : (1 : ℝ) < 2 := by norm_num
  have hεk : ε ≤ (2 - 1) / 2 := by linarith
  have hl2 := Real.log_two_lt_d9
  rw [Fin.sum_univ_three] at hcs has hρs ⊢
  have hεl : ε * log 2 ≤ ε * (7 / 10) := mul_le_mul_of_nonneg_left (by linarith) hε.le
  have hal : a 0 * log 2 + a 1 * log 2 + a 2 * log 2 = ε * log 2 := by rw [← has]; ring
  have F : ∀ i, psi 2 ε (c i) (a i) (b i) (ρ i) + a i * log 2 ≤ ε ∧
      (ε / 4 ≤ c i → psi 2 ε (c i) (a i) (b i) (ρ i) + a i * log 2 ≤ ε / 2) := fun i =>
    psi3_le hε hε7 (hc0 i) (ha0 i) (hb0 i) (hρ0 i) (hab i) (hρ i)
  have H : ∀ i, psi 2 ε (c i) (a i) (b i) (ρ i) ≤ ε / 2 := fun i => by
    have := psi_le hk hε hεk (hc0 i) (ha0 i) (hb0 i) (hρ0 i) (hab i) (hρ i)
    rwa [Aval2] at this
  have hρ1 : ∀ i, ρ i ≤ 1 := by
    intro i; fin_cases i <;> simp <;> linarith [hρ0 0, hρ0 1, hρ0 2]
  have hc1 : ∀ i, c i ≤ 1 := by
    intro i; fin_cases i <;> simp <;> linarith [hc0 0, hc0 1, hc0 2]
  have G : ∀ i, 1 - 3 * ε / 2 ≤ c i → psi 2 ε (c i) (a i) (b i) (ρ i) ≤ 3 * ε / 10 :=
    fun i h => psi_le_big hε hε7 (hc1 i) (ha0 i) (hb0 i) (hρ1 i) (hab i) (hρ i) h
  obtain ⟨F0, F0'⟩ := F 0
  obtain ⟨F1, F1'⟩ := F 1
  obtain ⟨F2, F2'⟩ := F 2
  have H0 := H 0
  have H1 := H 1
  have H2 := H 2
  by_cases h0 : ε / 4 ≤ c 0 <;> by_cases h1 : ε / 4 ≤ c 1 <;> by_cases h2 : ε / 4 ≤ c 2
  · linarith [F0' h0, F1' h1, F2' h2]
  · linarith [F0' h0, F1' h1]
  · linarith [F0' h0, F2' h2]
  · push Not at h1 h2
    linarith [G 0 (by linarith)]
  · linarith [F1' h1, F2' h2]
  · push Not at h0 h2
    linarith [G 1 (by linarith)]
  · push Not at h0 h1
    linarith [G 2 (by linarith)]
  · push Not at h0 h1 h2
    linarith

/-- **Vector inequality at `d = 3`** (nats): with `tᵢ = cᵢ + bᵢ`, `R = ∑ ρᵢ²`,
`∑ c = 1 - ε`, `∑ a = ε`, `∑ b = ε - ω`, and `0 < ε ≤ 1/7`,
`∑ η(cᵢ+aᵢ) + ∑ η(tᵢ) + ∑ 2tᵢ log ρᵢ + ω log((1-R)/ω) ≤ 2h(ε) - ε log 2`. -/
theorem ternary_vector_bound {ω : ℝ} (hε : 0 < ε) (hε7 : ε ≤ 1 / 7)
    (c a b ρ : Fin 3 → ℝ)
    (hc0 : ∀ i, 0 ≤ c i) (ha0 : ∀ i, 0 ≤ a i) (hb0 : ∀ i, 0 ≤ b i) (hρ0 : ∀ i, 0 ≤ ρ i)
    (hab : ∀ i, a i = 0 ∨ b i = 0) (hρ : ∀ i, 0 < c i + b i → 0 < ρ i)
    (hcs : ∑ i, c i = 1 - ε) (has : ∑ i, a i = ε) (hbs : ∑ i, b i = ε - ω) (hω : 0 ≤ ω)
    (hρs : ∑ i, ρ i ≤ 1) (hRω : 0 < ω → ∑ i, ρ i ^ 2 < 1) (hR : ∑ i, ρ i ^ 2 ≤ 1) :
    ∑ i, negMulLog (c i + a i) + ∑ i, negMulLog (c i + b i) + ∑ i, 2 * (c i + b i) * log (ρ i)
      + ω * log ((1 - ∑ i, ρ i ^ 2) / ω) ≤
      2 * (negMulLog ε + negMulLog (1 - ε)) - ε * log 2 := by
  have hk' : (1 : ℝ) < 2 := by norm_num
  have hεk : ε ≤ ((2 : ℝ) - 1) / 2 := by linarith
  obtain ⟨h1, hlam, hA, hkap, hsq⟩ := param_facts hk' hε hεk
  have hpsi := three_sum hε hε7 c a b ρ hc0 ha0 hb0 hρ0 hab hρ hcs has hρs
  have hexp : ∑ i, psi 2 ε (c i) (a i) (b i) (ρ i) =
      ∑ i, negMulLog (c i + a i) + ∑ i, negMulLog (c i + b i) + ∑ i, 2 * (c i + b i) * log (ρ i)
        - kap 2 ε * ∑ i, ρ i ^ 2 - lamR 2 ε * ∑ i, ρ i - lamC ε * ∑ i, c i
        - lamA 2 ε * ∑ i, a i - lamB 2 ε * ∑ i, b i := by
    simp only [psi, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
  have hx₀ : 0 < ((2 : ℝ) - 1) / (2 * ε) := by positivity
  have htan := omega_tangent hω (by linarith : 0 ≤ 1 - ∑ i, ρ i ^ 2) hx₀
    (fun h => by have := hRω h; linarith)
  have hlb : log (((2 : ℝ) - 1) / (2 * ε)) - 1 = lamB 2 ε := rfl
  have hdiv : (1 - ∑ i, ρ i ^ 2) / (((2 : ℝ) - 1) / (2 * ε)) =
      kap 2 ε * (1 - ∑ i, ρ i ^ 2) := by
    unfold kap; field_simp
  rw [hlb, hdiv] at htan
  have hconst := const_eq hk' hε (by linarith)
  have hlog1 : log ((2 : ℝ) - 1) = 0 := by norm_num
  rw [hlog1, Aval2] at hconst
  have hρterm : lamR 2 ε * ∑ i, ρ i ≤ lamR 2 ε := by
    calc lamR 2 ε * ∑ i, ρ i ≤ lamR 2 ε * 1 := mul_le_mul_of_nonneg_left hρs hlam
      _ = lamR 2 ε := mul_one _
  rw [hcs, has, hbs] at hexp
  have e1 : lamB 2 ε * (ε - ω) = lamB 2 ε * ε - lamB 2 ε * ω := by ring
  have e2 : kap 2 ε * (1 - ∑ i, ρ i ^ 2) = kap 2 ε - kap 2 ε * ∑ i, ρ i ^ 2 := by ring
  have e3 : ω * lamB 2 ε = lamB 2 ε * ω := by ring
  linarith

end InfoTheory.PaperProofs.TernaryMiExact
