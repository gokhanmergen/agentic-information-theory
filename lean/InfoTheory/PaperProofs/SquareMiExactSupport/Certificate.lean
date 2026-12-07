import Mathlib

/-!
# Scalar certificate for the exact MI modulus at square input alphabets

Attempt `attempts/conditional-entropy-sharp-continuity/2026-12-07-claude-opus-5-5-square-exact-mi.md`.

All logarithms are natural.  `η x = -x log x` is `Real.negMulLog`.  For a real `k > 1`
and `0 < ε ≤ (k-1)/k` the multipliers are

* `κ = εk/(k-1)`, `λ = 2(1-ε) - 2ε/(k-1)`, `λ_c = -2 - 2 log(1-ε)`,
* `A = ε/(k(k-1))`, `λ_a = -1 - log A`, `λ_b = log((k-1)/(kε)) - 1`,

and the per-letter Lagrangian is
`ψ(c,a,b,ρ) = η(c+a) + η(c+b) + 2(c+b) log ρ - κρ² - λρ - λ_c c - λ_a a - λ_b b`.

* `psi_le` : `ψ ≤ A` whenever `a = 0 ∨ b = 0` (and `ρ > 0` if `c + b > 0`).
* `vector_bound` : summing over a `k²`-letter alphabet and adding the tangent bound for
  `ω log((1-R)/ω)` gives the vector inequality
  `∑ η(cᵢ+aᵢ) + ∑ [η(tᵢ) + 2tᵢ log ρᵢ] + ω log((1-∑ρᵢ²)/ω) ≤ 2h(ε) + 2ε log(k-1)`,
  `tᵢ = cᵢ + bᵢ`, which is the analytic core of `M_{k²}(ε) = 2h(ε) + 2ε log(k-1)`.
-/

namespace InfoTheory.PaperProofs.SquareMiExact

open Real Finset

/-- Gibbs/Young: `η(x) + x(log M + 1) ≤ M` for `x ≥ 0`, `M > 0`. -/
theorem gibbs {x M : ℝ} (hx : 0 ≤ x) (hM : 0 < M) :
    negMulLog x + x * (log M + 1) ≤ M := by
  rcases hx.eq_or_lt with rfl | hx
  · simp [hM.le]
  have h := log_le_sub_one_of_pos (div_pos hM hx)
  rw [log_div hM.ne' hx.ne'] at h
  have h2 : x * (log M - log x) ≤ x * (M / x - 1) := mul_le_mul_of_nonneg_left h hx.le
  have h3 : x * (M / x - 1) = M - x := by field_simp
  rw [negMulLog]
  nlinarith

/-- Monotone form: `η(x) + x(log M + 1) ≤ η(x₀) + x₀(log M + 1)` when `x ≤ x₀ ≤ M`
or `M ≤ x₀ ≤ x`. -/
theorem gibbs_mono {x x₀ M : ℝ} (hx : 0 ≤ x) (hx₀ : 0 < x₀) (hM : 0 < M)
    (h : (x ≤ x₀ ∧ x₀ ≤ M) ∨ (M ≤ x₀ ∧ x₀ ≤ x)) :
    negMulLog x + x * (log M + 1) ≤ negMulLog x₀ + x₀ * (log M + 1) := by
  have hg := gibbs hx hx₀
  have hsign : 0 ≤ (x₀ - x) * (log M - log x₀) := by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact mul_nonneg (by linarith) (by linarith [log_le_log hx₀ h2])
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith [log_le_log hM h1])
  simp only [negMulLog] at hg ⊢
  nlinarith

/-- Tangent bound for `ω log(u/ω)` at a point with ratio `x₀`. -/
theorem omega_tangent {ω u x₀ : ℝ} (hω : 0 ≤ ω) (hu : 0 ≤ u) (hx₀ : 0 < x₀)
    (hpos : 0 < ω → 0 < u) :
    ω * log (u / ω) ≤ ω * (log x₀ - 1) + u / x₀ := by
  rcases hω.eq_or_lt with rfl | hω
  · simp; positivity
  have hu' := hpos hω
  have h := log_le_sub_one_of_pos (div_pos (div_pos hu' hω) hx₀)
  rw [log_div (div_pos hu' hω).ne' hx₀.ne'] at h
  have h2 := mul_le_mul_of_nonneg_left h hω.le
  have h3 : ω * (u / ω / x₀ - 1) = u / x₀ - ω := by field_simp
  nlinarith

section params

variable (k ε : ℝ)

noncomputable def kap : ℝ := ε * k / (k - 1)
noncomputable def lamR : ℝ := 2 * (1 - ε) - 2 * ε / (k - 1)
noncomputable def lamC : ℝ := -2 - 2 * log (1 - ε)
noncomputable def Aval : ℝ := ε / (k * (k - 1))
noncomputable def lamA : ℝ := -1 - log (Aval k ε)
noncomputable def lamB : ℝ := log ((k - 1) / (k * ε)) - 1

/-- The per-letter Lagrangian. -/
noncomputable def psi (c a b ρ : ℝ) : ℝ :=
  negMulLog (c + a) + negMulLog (c + b) + 2 * (c + b) * log ρ - kap k ε * ρ ^ 2
    - lamR k ε * ρ - lamC ε * c - lamA k ε * a - lamB k ε * b

end params

variable {k ε : ℝ}

/-- The quadratic closing step: `2ρ(1-ε) - κρ² - λρ ≤ A`. -/
theorem quad_le (hk : 1 < k) (hε : 0 ≤ ε) (ρ : ℝ) :
    2 * ρ * (1 - ε) - kap k ε * ρ ^ 2 - lamR k ε * ρ ≤ Aval k ε := by
  have hk1 : 0 < k - 1 := by linarith
  have hk0 : 0 < k := by linarith
  have key : Aval k ε - (2 * ρ * (1 - ε) - kap k ε * ρ ^ 2 - lamR k ε * ρ) =
      ε / (k * (k - 1)) * (k * ρ - 1) ^ 2 := by
    unfold Aval kap lamR
    field_simp
    ring
  have : 0 ≤ ε / (k * (k - 1)) * (k * ρ - 1) ^ 2 := by positivity
  linarith

/-- Lemma K: `2η(x) + 2x log ρ - λ_c x - κρ² - λρ ≤ A` for `x ≥ 0`, `ρ > 0`. -/
theorem lemmaK (hk : 1 < k) (hε : 0 ≤ ε) (hε1 : ε < 1) {x ρ : ℝ} (hx : 0 ≤ x) (hρ : 0 < ρ) :
    2 * negMulLog x + 2 * x * log ρ - lamC ε * x - kap k ε * ρ ^ 2 - lamR k ε * ρ ≤
      Aval k ε := by
  have h1 : 0 < 1 - ε := by linarith
  have hg := gibbs hx (mul_pos hρ h1)
  rw [log_mul hρ.ne' h1.ne'] at hg
  have hq := quad_le hk hε ρ
  unfold lamC
  linarith

/-- Useful facts about the parameters on `0 < ε ≤ (k-1)/k`. -/
theorem param_facts (hk : 1 < k) (hε : 0 < ε) (hεk : ε ≤ (k - 1) / k) :
    0 < 1 - ε ∧ 0 ≤ lamR k ε ∧ 0 < Aval k ε ∧ 0 < kap k ε ∧ ε ≤ (k - 1) * (1 - ε) := by
  have hk1 : 0 < k - 1 := by linarith
  have hk0 : 0 < k := by linarith
  have hkε : k * ε ≤ k - 1 := by
    have := mul_le_mul_of_nonneg_left hεk hk0.le
    rwa [mul_div_cancel₀ _ hk0.ne'] at this
  have hsq : ε ≤ (k - 1) * (1 - ε) := by linarith
  refine ⟨by nlinarith, ?_, by unfold Aval; positivity, by unfold kap; positivity, hsq⟩
  unfold lamR
  rw [sub_nonneg, show 2 * ε / (k - 1) = 2 * (ε / (k - 1)) by ring]
  have : ε / (k - 1) ≤ 1 - ε := by rw [div_le_iff₀ hk1]; linarith
  linarith

/-- **Per-letter certificate.**  For `a = 0 ∨ b = 0`, `ψ(c,a,b,ρ) ≤ A`. -/
theorem psi_le (hk : 1 < k) (hε : 0 < ε) (hεk : ε ≤ (k - 1) / k) {c a b ρ : ℝ}
    (hc : 0 ≤ c) (ha : 0 ≤ a) (hb : 0 ≤ b) (hρ0 : 0 ≤ ρ) (hab : a = 0 ∨ b = 0)
    (hρ : 0 < c + b → 0 < ρ) :
    psi k ε c a b ρ ≤ Aval k ε := by
  obtain ⟨h1, hlam, hA, hkap, hsq⟩ := param_facts hk hε hεk
  have hk1 : 0 < k - 1 := by linarith
  have hk0 : 0 < k := by linarith
  have hε1 : ε < 1 := by linarith
  -- identities for the multipliers
  have hlamA : -lamA k ε = log (Aval k ε) + 1 := by unfold lamA; ring
  have hlamAx : ∀ x : ℝ, lamA k ε * x = -(x * (log (Aval k ε) + 1)) := by
    intro x; rw [← hlamA]; ring
  have hkapinv : (k - 1) / (k * ε) = (kap k ε)⁻¹ := by unfold kap; field_simp
  have hlamB : lamB k ε = -log (kap k ε) - 1 := by
    unfold lamB; rw [hkapinv, log_inv]
  set c₀ := (1 - ε) ^ 2 / kap k ε with hc₀
  have hc₀pos : 0 < c₀ := by positivity
  have hlogc₀ : log c₀ = 2 * log (1 - ε) - log (kap k ε) := by
    rw [hc₀, log_div (by positivity) hkap.ne', log_pow]; push_cast; ring
  unfold psi
  rcases (add_nonneg hc hb).eq_or_lt with ht | ht
  · -- c = b = 0
    have hc0 : c = 0 := by linarith
    have hb0 : b = 0 := by linarith
    subst hc0 hb0
    have hg := gibbs ha hA
    have : 0 ≤ kap k ε * ρ ^ 2 + lamR k ε * ρ := by positivity
    simp only [zero_add, add_zero, negMulLog_zero, mul_zero, zero_mul, sub_zero]
    have := hlamAx a
    linarith
  have hρp := hρ ht
  rcases hab with ha0 | hb0
  · -- a = 0: write ψ = g(c) + [η(t) + t(log(κρ²)+1)] - κρ² - λρ
    subst ha0
    set t := c + b with ht_def
    have hlogκρ : log (kap k ε * ρ ^ 2) = log (kap k ε) + 2 * log ρ := by
      rw [log_mul hkap.ne' (by positivity), log_pow]; push_cast; ring
    have hident : negMulLog (c + 0) + negMulLog t + 2 * t * log ρ - kap k ε * ρ ^ 2
        - lamR k ε * ρ - lamC ε * c - lamA k ε * 0 - lamB k ε * b =
        (negMulLog c + c * (log c₀ + 1)) + (negMulLog t + t * (log (kap k ε * ρ ^ 2) + 1))
          - kap k ε * ρ ^ 2 - lamR k ε * ρ := by
      rw [hlogc₀, hlogκρ, hlamB]; unfold lamC; rw [add_zero, ht_def]; ring
    rw [hident]
    by_cases h3a : c₀ ≤ ρ * (1 - ε)
    · have hg1 := gibbs hc hc₀pos
      have hg2 := gibbs ht.le (show 0 < kap k ε * ρ ^ 2 by positivity)
      -- c₀ - λρ ≤ c₀ - λ c₀/(1-ε) ≤ A
      have hρlow : c₀ / (1 - ε) ≤ ρ := by rw [div_le_iff₀ h1]; linarith
      have hfin : c₀ - lamR k ε * (c₀ / (1 - ε)) ≤ Aval k ε := by
        have key : Aval k ε - (c₀ - lamR k ε * (c₀ / (1 - ε))) =
            ((k - 1) * (1 - ε) - ε) ^ 2 / (k * ε * (k - 1)) := by
          rw [hc₀]; unfold Aval kap lamR; field_simp; ring
        have : 0 ≤ ((k - 1) * (1 - ε) - ε) ^ 2 / (k * ε * (k - 1)) := by positivity
        linarith
      have := mul_le_mul_of_nonneg_left hρlow hlam
      linarith
    push Not at h3a
    by_cases h3b : t ≤ c₀
    · have hm := gibbs_mono hc ht hc₀pos (Or.inl ⟨by linarith, h3b⟩)
      have hK := lemmaK hk hε.le hε1 ht.le hρp
      have hgt : (negMulLog t + t * (log c₀ + 1)) + (negMulLog t + t * (log (kap k ε * ρ ^ 2) + 1)) =
          2 * negMulLog t + 2 * t * log ρ - lamC ε * t := by
        rw [hlogc₀, hlogκρ]; unfold lamC; ring
      linarith
    push Not at h3b
    have hg1 := gibbs hc hc₀pos
    have hκρ : kap k ε * ρ ^ 2 ≤ c₀ := by
      have h4 : kap k ε * ρ ≤ 1 - ε := by
        by_contra hcon
        push Not at hcon
        have : c₀ ≤ ρ * (1 - ε) := by
          rw [hc₀, div_le_iff₀ hkap]
          have := mul_lt_mul_of_pos_left hcon h1
          nlinarith
        linarith
      have h5 : (kap k ε * ρ) ^ 2 ≤ (1 - ε) ^ 2 := pow_le_pow_left₀ (by positivity) h4 2
      rw [hc₀, le_div_iff₀ hkap]
      calc kap k ε * ρ ^ 2 * kap k ε = (kap k ε * ρ) ^ 2 := by ring
        _ ≤ (1 - ε) ^ 2 := h5
    have hm := gibbs_mono ht.le hc₀pos (show 0 < kap k ε * ρ ^ 2 by positivity)
      (Or.inr ⟨hκρ, h3b.le⟩)
    have hK := lemmaK hk hε.le hε1 hc₀pos.le hρp
    have hgc₀ : negMulLog c₀ + c₀ * (log c₀ + 1) = c₀ := by unfold negMulLog; ring
    have hid2 : (negMulLog c₀ + c₀ * (log c₀ + 1)) + (negMulLog c₀ + c₀ * (log (kap k ε * ρ ^ 2) + 1)) =
        2 * negMulLog c₀ + 2 * c₀ * log ρ - lamC ε * c₀ := by
      rw [hlogc₀, hlogκρ]; unfold lamC; ring
    linarith
  · -- b = 0
    subst hb0
    rw [add_zero] at ht ⊢
    have hρc : log (ρ ^ 2 * (1 - ε) ^ 2 / Aval k ε) = 2 * log ρ + 2 * log (1 - ε) - log (Aval k ε) := by
      rw [log_div (by positivity) hA.ne', log_mul (by positivity) (by positivity), log_pow, log_pow]
      push_cast; ring
    set M := ρ ^ 2 * (1 - ε) ^ 2 / Aval k ε with hM
    have hMpos : 0 < M := by positivity
    by_cases h2a : Aval k ε ≤ c
    · have hm := gibbs_mono (add_nonneg hc ha) ht hA (Or.inr ⟨h2a, by linarith⟩)
      have hK := lemmaK hk hε.le hε1 hc hρp
      have := hlamAx a
      linarith
    push Not at h2a
    have hg := gibbs (add_nonneg hc ha) hA
    by_cases h2b : ρ * (1 - ε) ≤ Aval k ε
    · have hg2 := gibbs hc hMpos
      -- M - κρ² - λρ ≤ 0
      have hX : 0 ≤ (1 - ε) ^ 2 / Aval k ε - kap k ε := by
        have key : (1 - ε) ^ 2 / Aval k ε - kap k ε =
            k * ((k - 1) ^ 2 * (1 - ε) ^ 2 - ε ^ 2) / (ε * (k - 1)) := by
          unfold Aval kap; field_simp
        rw [key]
        have : ε ^ 2 ≤ (k - 1) ^ 2 * (1 - ε) ^ 2 := by
          have := pow_le_pow_left₀ hε.le hsq 2; rwa [mul_pow] at this
        apply div_nonneg (mul_nonneg hk0.le (by linarith)) (by positivity)
      have hend : Aval k ε / (1 - ε) * ((1 - ε) ^ 2 / Aval k ε - kap k ε) ≤ lamR k ε := by
        have key : lamR k ε - Aval k ε / (1 - ε) * ((1 - ε) ^ 2 / Aval k ε - kap k ε) =
            ((k - 1) * (1 - ε) - ε) ^ 2 / ((k - 1) ^ 2 * (1 - ε)) := by
          unfold lamR Aval kap; field_simp; ring
        have : 0 ≤ ((k - 1) * (1 - ε) - ε) ^ 2 / ((k - 1) ^ 2 * (1 - ε)) := by positivity
        linarith
      have hρA : ρ ≤ Aval k ε / (1 - ε) := by rw [le_div_iff₀ h1]; linarith
      have hstep : ρ * ((1 - ε) ^ 2 / Aval k ε - kap k ε) ≤ lamR k ε :=
        le_trans (mul_le_mul_of_nonneg_right hρA hX) hend
      have hMeq : M = ρ ^ 2 * ((1 - ε) ^ 2 / Aval k ε - kap k ε) + kap k ε * ρ ^ 2 := by
        rw [hM]; ring
      have hfin : M - kap k ε * ρ ^ 2 - lamR k ε * ρ ≤ 0 := by
        have := mul_le_mul_of_nonneg_left hstep hρ0
        rw [hMeq]; nlinarith
      have hident : negMulLog c + c * (log M + 1) =
          negMulLog c + 2 * c * log ρ - lamC ε * c + lamA k ε * c := by
        rw [hρc]; unfold lamC lamA; ring
      have := hlamAx a
      have := hlamAx c
      linarith
    push Not at h2b
    have hMA : Aval k ε ≤ M := by
      rw [hM, le_div_iff₀ hA]
      have := mul_lt_mul'' h2b h2b hA.le hA.le
      calc Aval k ε * Aval k ε ≤ ρ * (1 - ε) * (ρ * (1 - ε)) := this.le
        _ = ρ ^ 2 * (1 - ε) ^ 2 := by ring
    have hm := gibbs_mono hc hA hMpos (Or.inl ⟨h2a.le, hMA⟩)
    have hK := lemmaK hk hε.le hε1 hA.le hρp
    have hident : negMulLog c + c * (log M + 1) =
        negMulLog c + 2 * c * log ρ - lamC ε * c + lamA k ε * c := by
      rw [hρc]; unfold lamC lamA; ring
    have hident2 : negMulLog (Aval k ε) + Aval k ε * (log M + 1) + Aval k ε =
        2 * negMulLog (Aval k ε) + 2 * Aval k ε * log ρ - lamC ε * Aval k ε := by
      rw [hρc]; unfold lamC negMulLog; ring
    have := hlamAx a
    have := hlamAx c
    linarith

/-- The constant of the certificate collapses to the block value. -/
theorem const_eq (hk : 1 < k) (hε : 0 < ε) (hε1 : ε < 1) :
    k ^ 2 * Aval k ε + lamR k ε + lamC ε * (1 - ε) + lamA k ε * ε + lamB k ε * ε + kap k ε =
      2 * (negMulLog ε + negMulLog (1 - ε)) + 2 * ε * log (k - 1) := by
  have hk1 : 0 < k - 1 := by linarith
  have hk0 : 0 < k := by linarith
  have h1 : 0 < 1 - ε := by linarith
  unfold lamA
  unfold Aval lamR lamC lamB kap negMulLog
  rw [log_div hε.ne' (by positivity), log_mul hk0.ne' hk1.ne',
    log_div hk1.ne' (by positivity), log_mul hk0.ne' hε.ne']
  field_simp
  ring

/-- **Vector inequality** on a `k²`-letter alphabet (nats).  With `tᵢ = cᵢ + bᵢ`,
`R = ∑ ρᵢ²`, `∑ c = 1 - ε`, `∑ a = ε`, `∑ b = ε - ω`:
`∑ η(cᵢ+aᵢ) + ∑ η(tᵢ) + ∑ 2tᵢ log ρᵢ + ω log((1-R)/ω) ≤ 2h(ε) + 2ε log(k-1)`. -/
theorem vector_bound {ι : Type*} [Fintype ι] {kn : ℕ} (hk : 2 ≤ kn)
    (hcard : Fintype.card ι = kn ^ 2) {ε ω : ℝ} (hε : 0 < ε)
    (hεk : ε ≤ ((kn : ℝ) - 1) / kn) (c a b ρ : ι → ℝ)
    (hc0 : ∀ i, 0 ≤ c i) (ha0 : ∀ i, 0 ≤ a i) (hb0 : ∀ i, 0 ≤ b i) (hρ0 : ∀ i, 0 ≤ ρ i)
    (hab : ∀ i, a i = 0 ∨ b i = 0) (hρ : ∀ i, 0 < c i + b i → 0 < ρ i)
    (hcs : ∑ i, c i = 1 - ε) (has : ∑ i, a i = ε) (hbs : ∑ i, b i = ε - ω) (hω : 0 ≤ ω)
    (hρs : ∑ i, ρ i ≤ 1) (hR : ∑ i, ρ i ^ 2 ≤ 1) (hRω : 0 < ω → ∑ i, ρ i ^ 2 < 1) :
    ∑ i, negMulLog (c i + a i) + ∑ i, negMulLog (c i + b i) + ∑ i, 2 * (c i + b i) * log (ρ i)
      + ω * log ((1 - ∑ i, ρ i ^ 2) / ω) ≤
      2 * (negMulLog ε + negMulLog (1 - ε)) + 2 * ε * log ((kn : ℝ) - 1) := by
  set k : ℝ := (kn : ℝ) with hkdef
  have hk' : 1 < k := by
    have : (2 : ℝ) ≤ k := by rw [hkdef]; exact_mod_cast hk
    linarith
  obtain ⟨h1, hlam, hA, hkap, hsq⟩ := param_facts hk' hε hεk
  have hk1 : 0 < k - 1 := by linarith
  have hk0 : 0 < k := by linarith
  -- per-letter sum
  have hpsi : ∑ i, psi k ε (c i) (a i) (b i) (ρ i) ≤ k ^ 2 * Aval k ε := by
    calc ∑ i, psi k ε (c i) (a i) (b i) (ρ i) ≤ ∑ _i : ι, Aval k ε :=
          Finset.sum_le_sum fun i _ =>
            psi_le hk' hε hεk (hc0 i) (ha0 i) (hb0 i) (hρ0 i) (hab i) (hρ i)
      _ = k ^ 2 * Aval k ε := by
          rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, hkdef]; push_cast; ring
  have hexp : ∑ i, psi k ε (c i) (a i) (b i) (ρ i) =
      ∑ i, negMulLog (c i + a i) + ∑ i, negMulLog (c i + b i) + ∑ i, 2 * (c i + b i) * log (ρ i)
        - kap k ε * ∑ i, ρ i ^ 2 - lamR k ε * ∑ i, ρ i - lamC ε * ∑ i, c i
        - lamA k ε * ∑ i, a i - lamB k ε * ∑ i, b i := by
    simp only [psi, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
  -- tangent bound for the global term
  have hx₀ : 0 < (k - 1) / (k * ε) := by positivity
  have htan := omega_tangent hω (by linarith : 0 ≤ 1 - ∑ i, ρ i ^ 2) hx₀
    (fun h => by have := hRω h; linarith)
  have hlb : log ((k - 1) / (k * ε)) - 1 = lamB k ε := rfl
  have hdiv : (1 - ∑ i, ρ i ^ 2) / ((k - 1) / (k * ε)) = kap k ε * (1 - ∑ i, ρ i ^ 2) := by
    unfold kap; field_simp
  rw [hlb, hdiv] at htan
  have hconst := const_eq hk' hε (by linarith)
  have hρterm : lamR k ε * ∑ i, ρ i ≤ lamR k ε := by
    calc lamR k ε * ∑ i, ρ i ≤ lamR k ε * 1 := mul_le_mul_of_nonneg_left hρs hlam
      _ = lamR k ε := mul_one _
  rw [hcs, has, hbs] at hexp
  have e1 : lamB k ε * (ε - ω) = lamB k ε * ε - lamB k ε * ω := by ring
  have e2 : kap k ε * (1 - ∑ i, ρ i ^ 2) = kap k ε - kap k ε * ∑ i, ρ i ^ 2 := by ring
  have e3 : ω * lamB k ε = lamB k ε * ω := by ring
  linarith

/-- **Vector inequality, any alphabet size** `d = card ι` (nats): the bound loses
`(k² - d) ε/(k(k-1))` against the square case; e.g. `d = 3`, `k = 2` gives `2h(ε) - ε/2`.  With `tᵢ = cᵢ + bᵢ`,
`R = ∑ ρᵢ²`, `∑ c = 1 - ε`, `∑ a = ε`, `∑ b = ε - ω`:
`∑ η(cᵢ+aᵢ) + ∑ η(tᵢ) + ∑ 2tᵢ log ρᵢ + ω log((1-R)/ω) ≤ 2h(ε) + 2ε log(k-1)`. -/
theorem vector_bound_card {ι : Type*} [Fintype ι] {kn : ℕ} (hk : 2 ≤ kn) {ε ω : ℝ} (hε : 0 < ε)
    (hεk : ε ≤ ((kn : ℝ) - 1) / kn) (c a b ρ : ι → ℝ)
    (hc0 : ∀ i, 0 ≤ c i) (ha0 : ∀ i, 0 ≤ a i) (hb0 : ∀ i, 0 ≤ b i) (hρ0 : ∀ i, 0 ≤ ρ i)
    (hab : ∀ i, a i = 0 ∨ b i = 0) (hρ : ∀ i, 0 < c i + b i → 0 < ρ i)
    (hcs : ∑ i, c i = 1 - ε) (has : ∑ i, a i = ε) (hbs : ∑ i, b i = ε - ω) (hω : 0 ≤ ω)
    (hρs : ∑ i, ρ i ≤ 1) (hR : ∑ i, ρ i ^ 2 ≤ 1) (hRω : 0 < ω → ∑ i, ρ i ^ 2 < 1) :
    ∑ i, negMulLog (c i + a i) + ∑ i, negMulLog (c i + b i) + ∑ i, 2 * (c i + b i) * log (ρ i)
      + ω * log ((1 - ∑ i, ρ i ^ 2) / ω) ≤
      2 * (negMulLog ε + negMulLog (1 - ε)) + 2 * ε * log ((kn : ℝ) - 1)
        - (((kn : ℝ) ^ 2 - Fintype.card ι) * (ε / ((kn : ℝ) * ((kn : ℝ) - 1)))) := by
  set k : ℝ := (kn : ℝ) with hkdef
  have hk' : 1 < k := by
    have : (2 : ℝ) ≤ k := by rw [hkdef]; exact_mod_cast hk
    linarith
  obtain ⟨h1, hlam, hA, hkap, hsq⟩ := param_facts hk' hε hεk
  have hk1 : 0 < k - 1 := by linarith
  have hk0 : 0 < k := by linarith
  -- per-letter sum
  have hpsi : ∑ i, psi k ε (c i) (a i) (b i) (ρ i) ≤ (Fintype.card ι : ℝ) * Aval k ε := by
    calc ∑ i, psi k ε (c i) (a i) (b i) (ρ i) ≤ ∑ _i : ι, Aval k ε :=
          Finset.sum_le_sum fun i _ =>
            psi_le hk' hε hεk (hc0 i) (ha0 i) (hb0 i) (hρ0 i) (hab i) (hρ i)
      _ = (Fintype.card ι : ℝ) * Aval k ε := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hexp : ∑ i, psi k ε (c i) (a i) (b i) (ρ i) =
      ∑ i, negMulLog (c i + a i) + ∑ i, negMulLog (c i + b i) + ∑ i, 2 * (c i + b i) * log (ρ i)
        - kap k ε * ∑ i, ρ i ^ 2 - lamR k ε * ∑ i, ρ i - lamC ε * ∑ i, c i
        - lamA k ε * ∑ i, a i - lamB k ε * ∑ i, b i := by
    simp only [psi, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
  -- tangent bound for the global term
  have hx₀ : 0 < (k - 1) / (k * ε) := by positivity
  have htan := omega_tangent hω (by linarith : 0 ≤ 1 - ∑ i, ρ i ^ 2) hx₀
    (fun h => by have := hRω h; linarith)
  have hlb : log ((k - 1) / (k * ε)) - 1 = lamB k ε := rfl
  have hdiv : (1 - ∑ i, ρ i ^ 2) / ((k - 1) / (k * ε)) = kap k ε * (1 - ∑ i, ρ i ^ 2) := by
    unfold kap; field_simp
  rw [hlb, hdiv] at htan
  have hconst := const_eq hk' hε (by linarith)
  have hρterm : lamR k ε * ∑ i, ρ i ≤ lamR k ε := by
    calc lamR k ε * ∑ i, ρ i ≤ lamR k ε * 1 := mul_le_mul_of_nonneg_left hρs hlam
      _ = lamR k ε := mul_one _
  rw [hcs, has, hbs] at hexp
  have e1 : lamB k ε * (ε - ω) = lamB k ε * ε - lamB k ε * ω := by ring
  have e2 : kap k ε * (1 - ∑ i, ρ i ^ 2) = kap k ε - kap k ε * ∑ i, ρ i ^ 2 := by ring
  have e3 : ω * lamB k ε = lamB k ε * ω := by ring
  have e4 : ((kn : ℝ) ^ 2 - Fintype.card ι) * (ε / ((kn : ℝ) * ((kn : ℝ) - 1))) =
      k ^ 2 * Aval k ε - (Fintype.card ι : ℝ) * Aval k ε := by
    rw [hkdef]; unfold Aval; ring
  linarith
