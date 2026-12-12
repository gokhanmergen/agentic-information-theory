import Mathlib

/-! # Conditioning a Cascade code on one node: the parameter identity

Elyasi and Mohajer (IEEE Trans. Inf. Theory 66(12), 2020, Theorem 1) give, for an
`(n, k, d)` Cascade code of mode `μ` with `t = d - k`, the parameters

* storage `α(k, t, μ) = ∑_{m=0}^{μ} t^(μ-m) * C(k, m)`,
* per-helper bandwidth `β(k, t, μ) = ∑_{m=1}^{μ} t^(μ-m) * C(k-1, m-1)`,
* file size `F(k, t, μ) = k * α(k, t, μ) - C(k, μ+1)`.

Conditioning an exact-repair code on one stored node lowers `k` and `d` by one, keeps
`t`, keeps the storage and bandwidth budgets, and lowers the file size by at most `α`.
The parameter identity proved here says that the homogeneous triple
`(α, β, F - α)` of mode `μ+1` at reconstruction threshold `k+2` is the sum of the triples
of modes `μ` and `μ+1` at threshold `k+1`.  Consequently, the one-node lift of any linear
functional that vanishes at two consecutive Cascade modes `μ, μ+1` of the smaller system
vanishes at mode `μ+1` of the larger system (`lift_tight`).

`t` is an arbitrary integer here; the identities are polynomial identities in `t`.
-/

open Finset
open scoped BigOperators

namespace InfoTheory.PaperProofs.CascadeConditioning

/-- Cascade storage `α(k, t, μ) = ∑_{m=0}^{μ} t^(μ-m) C(k,m)`. -/
def casA (k : ℕ) (t : ℤ) (μ : ℕ) : ℤ :=
  ∑ m ∈ range (μ + 1), t ^ (μ - m) * (k.choose m : ℤ)

/-- Cascade bandwidth `β(k, t, μ) = ∑_{j=0}^{μ-1} t^(μ-1-j) C(k-1,j)`
(the published sum reindexed by `j = m - 1`). -/
def casB (k : ℕ) (t : ℤ) (μ : ℕ) : ℤ :=
  ∑ j ∈ range μ, t ^ (μ - 1 - j) * ((k - 1).choose j : ℤ)

/-- Cascade file size `F(k, t, μ) = k α(k, t, μ) - C(k, μ+1)`. -/
def casF (k : ℕ) (t : ℤ) (μ : ℕ) : ℤ :=
  (k : ℤ) * casA k t μ - (k.choose (μ + 1) : ℤ)

/-- Pascal recursion for the storage parameter. -/
theorem casA_succ (k : ℕ) (t : ℤ) (μ : ℕ) :
    casA (k + 1) t (μ + 1) = casA k t (μ + 1) + casA k t μ := by
  unfold casA
  rw [Finset.sum_range_succ' _ (μ + 1), Finset.sum_range_succ' _ (μ + 1)]
  have h : ∀ m ∈ range (μ + 1),
      t ^ (μ + 1 - (m + 1)) * (((k + 1).choose (m + 1) : ℕ) : ℤ) =
        t ^ (μ + 1 - (m + 1)) * ((k.choose (m + 1) : ℕ) : ℤ) +
          t ^ (μ - m) * ((k.choose m : ℕ) : ℤ) := by
    intro m _
    rw [Nat.choose_succ_succ', Nat.cast_add, Nat.add_sub_add_right]
    ring
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib]
  simp
  ring

/-- The bandwidth of mode `μ+1` at threshold `k+1` is the storage of mode `μ` at threshold `k`. -/
theorem casB_succ_succ (k : ℕ) (t : ℤ) (μ : ℕ) :
    casB (k + 1) t (μ + 1) = casA k t μ := by
  unfold casB casA
  simp

/-- Pascal recursion for the bandwidth parameter. -/
theorem casB_succ (k : ℕ) (t : ℤ) (μ : ℕ) :
    casB (k + 2) t (μ + 1) = casB (k + 1) t (μ + 1) + casB (k + 1) t μ := by
  cases μ with
  | zero => simp [casB]
  | succ ν =>
    rw [casB_succ_succ, casB_succ_succ, casB_succ_succ]
    exact casA_succ k t ν

/-- Conditioning identity for the file size: `F - α` at threshold `k+1`, mode `μ+1`, equals
the sum of the file sizes of modes `μ+1` and `μ` at threshold `k`. -/
theorem casF_sub_casA (k : ℕ) (t : ℤ) (μ : ℕ) :
    casF (k + 1) t (μ + 1) - casA (k + 1) t (μ + 1) = casF k t (μ + 1) + casF k t μ := by
  unfold casF
  rw [casA_succ, Nat.choose_succ_succ' k (μ + 1)]
  push_cast
  ring

/-- The homogeneous functional `ℓ(α, β, F) = wa α + wb β - c F` evaluated at a Cascade mode. -/
def ell (k : ℕ) (t : ℤ) (wa wb c : ℤ) (μ : ℕ) : ℤ :=
  wa * casA k t μ + wb * casB k t μ - c * casF k t μ

/-- The one-node lift of `ℓ` is `(wa + c) α + wb β - c F`.  At mode `μ+1` of threshold
`k+2` it equals the sum of the values of `ℓ` at modes `μ` and `μ+1` of threshold `k+1`. -/
theorem lift_value (k : ℕ) (t : ℤ) (wa wb c : ℤ) (μ : ℕ) :
    ell (k + 2) t (wa + c) wb c (μ + 1) = ell (k + 1) t wa wb c μ + ell (k + 1) t wa wb c (μ + 1) := by
  unfold ell
  have hA := casA_succ (k + 1) t μ
  have hB := casB_succ k t μ
  have hF := casF_sub_casA (k + 1) t μ
  linear_combination (wa + c) * hA + wb * hB - c * hF - c * hA

/-- If a line through two consecutive Cascade modes `μ, μ+1` at threshold `k+1` is lifted by
conditioning on one node, the lifted line passes through Cascade mode `μ+1` at threshold
`k+2` (same `t = d - k`). -/
theorem lift_tight (k : ℕ) (t : ℤ) (wa wb c : ℤ) (μ : ℕ)
    (h₀ : ell (k + 1) t wa wb c μ = 0) (h₁ : ell (k + 1) t wa wb c (μ + 1) = 0) :
    ell (k + 2) t (wa + c) wb c (μ + 1) = 0 := by
  rw [lift_value, h₀, h₁, add_zero]

/-- If `ℓ ≥ 0` at every Cascade mode of threshold `k+1` (modes `0, …, k+1`), then the lifted
functional is `≥ 0` at every Cascade mode `1, …, k+2` of threshold `k+2`, with equality at mode
`ν+1` exactly when `ℓ` vanishes at both `ν` and `ν+1`. -/
theorem lift_nonneg_iff (k : ℕ) (t : ℤ) (wa wb c : ℤ) (ν : ℕ)
    (h₀ : 0 ≤ ell (k + 1) t wa wb c ν) (h₁ : 0 ≤ ell (k + 1) t wa wb c (ν + 1)) :
    0 ≤ ell (k + 2) t (wa + c) wb c (ν + 1) ∧
      (ell (k + 2) t (wa + c) wb c (ν + 1) = 0 ↔
        ell (k + 1) t wa wb c ν = 0 ∧ ell (k + 1) t wa wb c (ν + 1) = 0) := by
  rw [lift_value]
  constructor
  · exact add_nonneg h₀ h₁
  · constructor
    · intro h
      constructor <;> linarith
    · rintro ⟨a, b⟩
      rw [a, b, add_zero]

/-! ## Concrete instances (exact integer evaluation)

`(n, 5, 7)`: the certified `(n, 4, 6)` segment `89 α + 142 β ≥ 34` (modes 2–3) lifts to
`123 α + 142 β ≥ 34`, tight at Cascade mode 3 of `(n, 5, 7)`, i.e. `(α, β, F) = (58, 18, 285)`.

`(n, 6, 7)`: the certified `(n, 5, 6)` segments `145 α + 180 β ≥ 46` (modes 2–3) and
`181 α + 129 β ≥ 49` (modes 3–4) lift to `191 α + 180 β ≥ 46` and `230 α + 129 β ≥ 49`, tight at
Cascade modes 3 and 4 of `(n, 6, 7)`, `(42, 16, 237)` and `(57, 26, 336)`.

`(n, 5, 8)`: the certified `(n, 4, 7)` segment `150 α + 313 β ≥ 57` lifts to
`207 α + 313 β ≥ 57`, tight at Cascade mode 3 of `(n, 5, 8)`.
-/

theorem k5d7_mode3 : casA 5 2 3 = 58 ∧ casB 5 2 3 = 18 ∧ casF 5 2 3 = 285 ∧
    ell 5 2 123 142 34 3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

theorem k6d7_mode3 : casA 6 1 3 = 42 ∧ casB 6 1 3 = 16 ∧ casF 6 1 3 = 237 ∧
    ell 6 1 191 180 46 3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

theorem k6d7_mode4 : casA 6 1 4 = 57 ∧ casB 6 1 4 = 26 ∧ casF 6 1 4 = 336 ∧
    ell 6 1 230 129 49 4 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

theorem k5d8_mode3 : ell 5 3 207 313 57 3 = 0 := by decide

/-- The smaller-system facets used above vanish at their two Cascade modes. -/
theorem source_facets :
    ell 4 2 89 142 34 2 = 0 ∧ ell 4 2 89 142 34 3 = 0 ∧
    ell 5 1 145 180 46 2 = 0 ∧ ell 5 1 145 180 46 3 = 0 ∧
    ell 5 1 181 129 49 3 = 0 ∧ ell 5 1 181 129 49 4 = 0 ∧
    ell 4 3 150 313 57 2 = 0 ∧ ell 4 3 150 313 57 3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

run_cmd do
  for result in #[``casA_succ, ``casB_succ, ``casF_sub_casA, ``lift_value, ``lift_tight,
      ``lift_nonneg_iff, ``k5d7_mode3, ``k6d7_mode3, ``k6d7_mode4, ``k5d8_mode3,
      ``source_facets] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CascadeConditioning
