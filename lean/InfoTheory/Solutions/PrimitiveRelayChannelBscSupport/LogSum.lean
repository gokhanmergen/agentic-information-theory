import InfoTheory.Solutions.PrimitiveRelayChannelBscSupport.EntropyTools

/-!
# `psi(a, b) = a log₂ (a / b)` and a binary strong data-processing inequality

`sdpi_slice` is the key analytic step of the compress-and-forward ceiling: if the backward
channel `K(x | y_r) = A(x, y_r) / B(y_r)` (binary input `y_r`, binary output `x`) decomposes as
`K(x | y_r) = r(x) + τ [x = y_r]`, then for every kernel `Q(u | y_r)`
`I(U; X) ≤ τ I(U; Y_r)`, written with unnormalized weights via `psi`.
-/

open scoped BigOperators

namespace InfoTheory.Solutions.PrimitiveRelayChannelBscSupport

open InfoTheory

/-- `psi a b = a log₂ (a / b)` with the convention `psi a b = 0` for `a ≤ 0`. -/
noncomputable def psi (a b : ℝ) : ℝ := if a ≤ 0 then 0 else a * log2 (a / b)

theorem psi_self (a : ℝ) : psi a a = 0 := by
  unfold psi
  split_ifs with h
  · rfl
  · rw [div_self (by linarith), show log2 1 = 0 by simp [log2]]; ring

theorem psi_mul {c : ℝ} (hc : 0 < c) (a b : ℝ) : psi (c * a) (c * b) = c * psi a b := by
  unfold psi
  by_cases ha : a ≤ 0
  · have : c * a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc.le ha
    simp [ha, this]
  · have : ¬ c * a ≤ 0 := by
      push_neg; exact mul_pos hc (lt_of_not_ge ha)
    rw [if_neg this, if_neg ha, mul_div_mul_left a b hc.ne']
    ring

/-- Two-term log-sum inequality for `psi`. -/
theorem psi_add_le {a₁ a₂ b₁ b₂ : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hb₁ : 0 ≤ b₁)
    (hb₂ : 0 ≤ b₂) (h₁ : b₁ = 0 → a₁ = 0) (h₂ : b₂ = 0 → a₂ = 0) :
    psi (a₁ + a₂) (b₁ + b₂) ≤ psi a₁ b₁ + psi a₂ b₂ := by
  by_cases h : a₁ + a₂ ≤ 0
  · have e1 : a₁ = 0 := by linarith
    have e2 : a₂ = 0 := by linarith
    simp [psi, e1, e2]
  · have hls := InfoTheory.Bridge.log_sum_inequality (Finset.univ : Finset Bool)
      (fun i => if i then a₁ else a₂) (fun i => if i then b₁ else b₂)
      (by intro i _; cases i <;> simpa) (by intro i _; cases i <;> simpa)
      (by intro i _; cases i <;> simpa)
    simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false] at hls
    unfold psi
    rw [if_neg h]
    exact hls

/-- Log-sum: a `psi`-sum of two weight families with equal positive totals is nonnegative. -/
theorem psi_sum_nonneg {ι : Type*} [Fintype ι] (a b : ι → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hb : ∀ i, 0 ≤ b i) (hab : ∀ i, b i = 0 → a i = 0) (hsum : ∑ i, a i = ∑ i, b i) :
    0 ≤ ∑ i, psi (a i) (b i) := by
  have hls := InfoTheory.Bridge.log_sum_inequality (Finset.univ : Finset ι) a b
    (fun i _ => ha i) (fun i _ => hb i) (fun i _ => hab i)
  rw [hsum] at hls
  by_cases h0 : ∑ i, b i = 0
  · rw [h0] at hls
    simpa [psi] using hls
  · rw [div_self h0, show log2 1 = 0 by simp [log2], mul_zero] at hls
    simpa [psi] using hls

/-- `psi M (c d / e) = M (log₂ M + log₂ e - log₂ c - log₂ d)` under the natural support
    conditions. -/
theorem psi_split {M c d e : ℝ} (hM : 0 ≤ M) (hc : 0 < M → 0 < c) (hd : 0 < M → 0 < d)
    (he : 0 < e) :
    psi M (c * d / e) = M * (log2 M + log2 e - log2 c - log2 d) := by
  unfold psi
  by_cases h : M ≤ 0
  · have : M = 0 := le_antisymm h hM
    simp [this]
  · rw [if_neg h]
    have hM' : 0 < M := lt_of_not_ge h
    have hc' := hc hM'
    have hd' := hd hM'
    congr 1
    unfold log2
    rw [div_div_eq_mul_div, Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
    ring

/-- **Binary SDPI slice.** Weights `A x yr ≥ 0` with column sums `B yr > 0` and a
    decomposition `A x yr = B yr * r x + τ [x = yr] B yr` (`r ≥ 0`, `τ ≥ 0`). Then for every
    nonnegative `Q`,
    `∑ₓ ∑ᵤ psi(∑_{yr} A x yr Q yr u, (∑_{yr} A x yr) m u / S)
        ≤ τ ∑_{yr} ∑ᵤ psi(B yr Q yr u, B yr m u / S)`,
    where `m u = ∑_{yr} B yr Q yr u` and `S = ∑_{yr} B yr`. -/
theorem sdpi_slice {U : Type*} [Fintype U] (A : Bool → Bool → ℝ) (Q : Bool → U → ℝ)
    (B : Bool → ℝ) (m : U → ℝ) (S τ : ℝ) (r : Bool → ℝ)
    (hQ : ∀ yr u, 0 ≤ Q yr u) (hBpos : ∀ yr, 0 < B yr) (hr : ∀ x, 0 ≤ r x) (hτ : 0 ≤ τ)
    (hm : ∀ u, m u = B false * Q false u + B true * Q true u) (hS : S = B false + B true)
    (hdec : ∀ x yr, A x yr = B yr * r x + τ * (if x = yr then B yr else 0)) :
    ∑ x, ∑ u, psi (A x false * Q false u + A x true * Q true u)
        ((A x false + A x true) * m u / S)
      ≤ τ * ∑ yr, ∑ u, psi (B yr * Q yr u) (B yr * m u / S) := by
  have hSpos : 0 < S := by rw [hS]; linarith [hBpos false, hBpos true]
  have hmnn : ∀ u, 0 ≤ m u := fun u => by
    rw [hm]; nlinarith [hBpos false, hBpos true, hQ false u, hQ true u]
  have hBQ_le : ∀ x u, B x * Q x u ≤ m u := fun x u => by
    rw [hm]; cases x
    · nlinarith [hBpos true, hQ true u]
    · nlinarith [hBpos false, hQ false u]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ => ?_
  -- rewrite the two arguments as `r x m u + τ (·)`
  have h1 : A x false * Q false u + A x true * Q true u = r x * m u + τ * (B x * Q x u) := by
    rw [hdec x false, hdec x true, hm]
    cases x <;> simp <;> ring
  have h2 : (A x false + A x true) * m u / S = r x * m u + τ * (B x * m u / S) := by
    rw [hdec x false, hdec x true]
    field_simp
    rw [hS]
    cases x <;> simp <;> ring
  rw [h1, h2]
  have hrm : 0 ≤ r x * m u := mul_nonneg (hr x) (hmnn u)
  have hBQ : 0 ≤ B x * Q x u := mul_nonneg (hBpos x).le (hQ x u)
  have hBm : 0 ≤ B x * m u / S := div_nonneg (mul_nonneg (hBpos x).le (hmnn u)) hSpos.le
  rcases eq_or_lt_of_le hτ with hτ0 | hτpos
  · rw [← hτ0]; simp [psi_self]
  · have hle := psi_add_le hrm (mul_nonneg hτ hBQ) hrm (mul_nonneg hτ hBm) (fun h => h)
      (fun h => by
        have : B x * m u / S = 0 := by
          rcases mul_eq_zero.mp h with h' | h'
          · exact absurd h' hτpos.ne'
          · exact h'
        have hmu : m u = 0 := by
          rcases div_eq_zero_iff.mp this with h'' | h''
          · rcases mul_eq_zero.mp h'' with h3 | h3
            · exact absurd h3 (hBpos x).ne'
            · exact h3
          · exact absurd h'' hSpos.ne'
        have : B x * Q x u = 0 := le_antisymm (hmu ▸ hBQ_le x u) hBQ
        rw [this, mul_zero])
    rw [psi_self, zero_add, psi_mul hτpos] at hle
    exact hle

end InfoTheory.Solutions.PrimitiveRelayChannelBscSupport
