import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.BigOperators.Field

/-!
# Degree-two Delsarte shell inequality for `[-1, 0] ∪ {s}` spherical codes

Elementary step used in the attempt
`attempts/kissing-number-high-dim/2026-12-08-claude-opus-5-5-obtuse-shell-quadratic.md`.

* `sum_ip_sq_ge`: for unit vectors `x₁, …, x_m ∈ ℝ^d`, `m² ≤ d · ∑_{i,j} ⟨xᵢ, xⱼ⟩²`
  (the degree-two Delsarte/frame-potential inequality).
* `sum_ip_nonneg`: `∑_{i,j} ⟨xᵢ, xⱼ⟩ = ‖∑ xᵢ‖² ≥ 0`.
* `card_le_of_shell`: if all off-diagonal inner products are `≤ 0` or `= s` (`s ≥ 0`) and
  every point has at most `Δ` partners at inner product `s`, then `m ≤ d (2 + s(1+s) Δ)`.
  (Delsarte's inequality with the positive-definite polynomial `F(u) = u² + u`.)
* `shell_proj_ip`, `shell_proj_orth`, `shell_proj_unit`: projecting the `s`-shell of `x`
  onto `x^⊥` and renormalizing sends inner products `u ↦ (u - s²)/(1 - s²)`.
* `shell_proj_neg`, `shell_proj_pos`: hence `u ≤ 0 ↦ ≤ -s²/(1-s²)` and `s ↦ s/(1+s)`.

The linear bound for the projected shell (a `[-1,-β] ∪ {α}`-code) is the theorem of
Balla–Dräxler–Keevash–Sudakov (Invent. Math. 2018, Thm. 3.1) and is cited, not formalized.
-/

open Finset

namespace InfoTheory.PaperProofs.KissingObtuseShell

/-- Euclidean inner product on `Fin d → ℝ`. -/
def ip {d : ℕ} (x y : Fin d → ℝ) : ℝ := ∑ r, x r * y r

theorem ip_comm {d : ℕ} (x y : Fin d → ℝ) : ip x y = ip y x := by
  unfold ip; exact Finset.sum_congr rfl fun r _ => mul_comm _ _

/-- `∑_{i,j} ⟨xᵢ,xⱼ⟩² = ∑_{r,t} (∑ᵢ xᵢᵣ xᵢₜ)²`. -/
theorem sum_ip_sq_eq {m d : ℕ} (x : Fin m → Fin d → ℝ) :
    ∑ i, ∑ j, (ip (x i) (x j)) ^ 2 = ∑ r, ∑ t, (∑ i, x i r * x i t) ^ 2 := by
  unfold ip
  simp only [sq, Finset.sum_mul_sum]
  calc ∑ i, ∑ j, ∑ r, ∑ t, x i r * x j r * (x i t * x j t)
      = ∑ i, ∑ r, ∑ j, ∑ t, x i r * x j r * (x i t * x j t) := by
        exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ r, ∑ i, ∑ j, ∑ t, x i r * x j r * (x i t * x j t) := Finset.sum_comm
    _ = ∑ r, ∑ i, ∑ t, ∑ j, x i r * x j r * (x i t * x j t) := by
        exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ r, ∑ t, ∑ i, ∑ j, x i r * x j r * (x i t * x j t) := by
        exact Finset.sum_congr rfl fun r _ => Finset.sum_comm
    _ = ∑ r, ∑ t, ∑ i, ∑ j, x i r * x i t * (x j r * x j t) := by
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t _ =>
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring

/-- Degree-two Delsarte inequality: `m² ≤ d ∑_{i,j} ⟨xᵢ,xⱼ⟩²` for unit vectors in `ℝ^d`. -/
theorem sum_ip_sq_ge {m d : ℕ} (x : Fin m → Fin d → ℝ) (h1 : ∀ i, ip (x i) (x i) = 1) :
    (m : ℝ) ^ 2 ≤ d * ∑ i, ∑ j, (ip (x i) (x j)) ^ 2 := by
  rw [sum_ip_sq_eq]
  set S : Fin d → Fin d → ℝ := fun r t => ∑ i, x i r * x i t with hS
  have hdiag : ∑ r, S r r = m := by
    simp only [hS]
    rw [Finset.sum_comm]
    have : ∀ i, ∑ r, x i r * x i r = 1 := fun i => h1 i
    simp [this]
  have hcs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin d))) (f := fun r => S r r)
  rw [hdiag] at hcs
  simp only [card_univ, Fintype.card_fin] at hcs
  have hle : ∑ r, (S r r) ^ 2 ≤ ∑ r, ∑ t, (S r t) ^ 2 := by
    refine Finset.sum_le_sum fun r _ => ?_
    exact Finset.single_le_sum (f := fun t => (S r t) ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ r)
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  calc (m : ℝ) ^ 2 ≤ d * ∑ r, (S r r) ^ 2 := hcs
    _ ≤ d * ∑ r, ∑ t, (S r t) ^ 2 := mul_le_mul_of_nonneg_left hle hd

/-- `∑_{i,j} ⟨xᵢ,xⱼ⟩ = ‖∑ᵢ xᵢ‖² ≥ 0`. -/
theorem sum_ip_nonneg {m d : ℕ} (x : Fin m → Fin d → ℝ) :
    0 ≤ ∑ i, ∑ j, ip (x i) (x j) := by
  have : ∑ i, ∑ j, ip (x i) (x j) = ∑ r, (∑ i, x i r) ^ 2 := by
    unfold ip
    simp only [sq, Finset.sum_mul_sum]
    calc ∑ i, ∑ j, ∑ r, x i r * x j r = ∑ i, ∑ r, ∑ j, x i r * x j r :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ r, ∑ i, ∑ j, x i r * x j r := Finset.sum_comm
  rw [this]
  exact Finset.sum_nonneg fun r _ => sq_nonneg _

/-- Unit vectors have inner product `≥ -1`. -/
theorem ip_ge_neg_one {d : ℕ} (x y : Fin d → ℝ) (hx : ip x x = 1) (hy : ip y y = 1) :
    -1 ≤ ip x y := by
  have h0 : 0 ≤ ∑ r, (x r + y r) ^ 2 := Finset.sum_nonneg fun r _ => sq_nonneg _
  have hexp : ∑ r, (x r + y r) ^ 2 = ip x x + 2 * ip x y + ip y y := by
    unfold ip
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => by ring
  linarith

/-- **Shell inequality.** Unit vectors `x₁,…,x_m ∈ ℝ^d` whose off-diagonal inner products are
`≤ 0` or `= s` (`s ≥ 0`), each with at most `Δ` partners at inner product `s`, satisfy
`m ≤ d (2 + s(1+s) Δ)`. -/
theorem card_le_of_shell {m d : ℕ} (x : Fin m → Fin d → ℝ) (s : ℝ) (hs : 0 ≤ s) (Δ : ℕ)
    (h1 : ∀ i, ip (x i) (x i) = 1)
    (h2 : ∀ i j, i ≠ j → ip (x i) (x j) ≤ 0 ∨ ip (x i) (x j) = s)
    (hΔ : ∀ i, (univ.filter fun j => j ≠ i ∧ ip (x i) (x j) = s).card ≤ Δ) :
    (m : ℝ) ≤ d * (2 + s * (1 + s) * Δ) := by
  set K : ℝ := 2 + s * (1 + s) * Δ with hK
  have hK0 : 0 ≤ K := by positivity
  -- row bound
  have hrow : ∀ i, ∑ j, ((ip (x i) (x j)) ^ 2 + ip (x i) (x j)) ≤ K := by
    intro i
    have hterm : ∀ j, (ip (x i) (x j)) ^ 2 + ip (x i) (x j) ≤
        (if j = i then (2 : ℝ) else 0) +
          (if (j ≠ i ∧ ip (x i) (x j) = s) then s * (1 + s) else 0) := by
      intro j
      by_cases hji : j = i
      · subst hji; simp [h1]; norm_num
      · rcases h2 i j (Ne.symm hji) with hneg | hpos
        · have hge := ip_ge_neg_one (x i) (x j) (h1 i) (h1 j)
          split_ifs with hc
          · rw [hc.2]; nlinarith
          · nlinarith
        · simp only [hji, ite_false, ne_eq, not_false_eq_true, hpos, and_self, ite_true,
            zero_add]
          nlinarith
    calc ∑ j, ((ip (x i) (x j)) ^ 2 + ip (x i) (x j))
        ≤ ∑ j, ((if j = i then (2 : ℝ) else 0) +
          (if (j ≠ i ∧ ip (x i) (x j) = s) then s * (1 + s) else 0)) :=
          Finset.sum_le_sum fun j _ => hterm j
      _ = 2 + ((univ.filter fun j => j ≠ i ∧ ip (x i) (x j) = s).card : ℝ) * (s * (1 + s)) := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq' univ i (fun _ => (2 : ℝ)),
            ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          simp
      _ ≤ K := by
          have hc : ((univ.filter fun j => j ≠ i ∧ ip (x i) (x j) = s).card : ℝ) ≤ Δ := by
            exact_mod_cast hΔ i
          have : 0 ≤ s * (1 + s) := by positivity
          rw [hK]; nlinarith
  have htot : ∑ i, ∑ j, ((ip (x i) (x j)) ^ 2 + ip (x i) (x j)) ≤ m * K := by
    calc ∑ i, ∑ j, ((ip (x i) (x j)) ^ 2 + ip (x i) (x j)) ≤ ∑ _i : Fin m, K :=
          Finset.sum_le_sum fun i _ => hrow i
      _ = m * K := by simp
  have hsplit : ∑ i, ∑ j, ((ip (x i) (x j)) ^ 2 + ip (x i) (x j)) =
      ∑ i, ∑ j, (ip (x i) (x j)) ^ 2 + ∑ i, ∑ j, ip (x i) (x j) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_add_distrib
  have hsq := sum_ip_sq_ge x h1
  have hnn := sum_ip_nonneg x
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have key : (m : ℝ) ^ 2 ≤ d * (m * K) := by
    calc (m : ℝ) ^ 2 ≤ d * ∑ i, ∑ j, (ip (x i) (x j)) ^ 2 := hsq
      _ ≤ d * (m * K) := by
        apply mul_le_mul_of_nonneg_left _ hd
        linarith
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; simp; positivity
  · have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
    nlinarith

/-- Normalized projection of `y` onto `x^⊥` along the `s`-shell. -/
noncomputable def shellProj {d : ℕ} (x y : Fin d → ℝ) (s : ℝ) : Fin d → ℝ :=
  fun r => (y r - s * x r) / Real.sqrt (1 - s ^ 2)

theorem shell_proj_ip {d : ℕ} (x y z : Fin d → ℝ) (s : ℝ) (hs : s ^ 2 < 1)
    (hx : ip x x = 1) (hy : ip x y = s) (hz : ip x z = s) :
    ip (shellProj x y s) (shellProj x z s) = (ip y z - s ^ 2) / (1 - s ^ 2) := by
  have hpos : 0 < 1 - s ^ 2 := by linarith
  have hsq : Real.sqrt (1 - s ^ 2) * Real.sqrt (1 - s ^ 2) = 1 - s ^ 2 :=
    Real.mul_self_sqrt hpos.le
  have hyx : ip y x = s := by rw [ip_comm]; exact hy
  have hexp : ∑ r, (y r - s * x r) * (z r - s * x r) =
      ip y z - s * ip x z - s * ip y x + s ^ 2 * ip x x := by
    unfold ip
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => by ring
  have : ip (shellProj x y s) (shellProj x z s) =
      (∑ r, (y r - s * x r) * (z r - s * x r)) / (1 - s ^ 2) := by
    unfold ip shellProj
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [div_mul_div_comm, hsq]
  rw [this, hexp, hz, hyx, hx]
  ring

theorem shell_proj_orth {d : ℕ} (x y : Fin d → ℝ) (s : ℝ)
    (hx : ip x x = 1) (hy : ip x y = s) : ip x (shellProj x y s) = 0 := by
  have : ip x (shellProj x y s) = (ip x y - s * ip x x) / Real.sqrt (1 - s ^ 2) := by
    unfold ip shellProj
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun r _ => by ring
  rw [this, hy, hx]; simp

theorem shell_proj_unit {d : ℕ} (x y : Fin d → ℝ) (s : ℝ) (hs : s ^ 2 < 1)
    (hx : ip x x = 1) (hy1 : ip y y = 1) (hy : ip x y = s) :
    ip (shellProj x y s) (shellProj x y s) = 1 := by
  rw [shell_proj_ip x y y s hs hx hy hy, hy1]
  have hpos : 0 < 1 - s ^ 2 := by linarith
  field_simp

/-- Nonpositive inner products in the shell become `≤ -s²/(1-s²)`. -/
theorem shell_proj_neg {d : ℕ} (x y z : Fin d → ℝ) (s : ℝ) (hs : s ^ 2 < 1)
    (hx : ip x x = 1) (hy : ip x y = s) (hz : ip x z = s) (hyz : ip y z ≤ 0) :
    ip (shellProj x y s) (shellProj x z s) ≤ -(s ^ 2 / (1 - s ^ 2)) := by
  rw [shell_proj_ip x y z s hs hx hy hz]
  have hpos : 0 < 1 - s ^ 2 := by linarith
  rw [← neg_div, div_le_div_iff_of_pos_right hpos]
  linarith

/-- The inner product `s` in the shell becomes `s/(1+s)`. -/
theorem shell_proj_pos {d : ℕ} (x y z : Fin d → ℝ) (s : ℝ) (hs0 : 0 ≤ s) (hs : s < 1)
    (hx : ip x x = 1) (hy : ip x y = s) (hz : ip x z = s) (hyz : ip y z = s) :
    ip (shellProj x y s) (shellProj x z s) = s / (1 + s) := by
  have hs2 : s ^ 2 < 1 := by nlinarith
  rw [shell_proj_ip x y z s hs2 hx hy hz, hyz]
  have h1 : (1 : ℝ) + s ≠ 0 := by linarith
  have h2 : (1 : ℝ) - s ^ 2 ≠ 0 := by nlinarith
  field_simp
  ring

/-- At the kissing value `s = 1/2`: `m ≤ d (2 + (3/4) Δ)`. -/
theorem card_le_of_kissing_shell {m d : ℕ} (x : Fin m → Fin d → ℝ) (Δ : ℕ)
    (h1 : ∀ i, ip (x i) (x i) = 1)
    (h2 : ∀ i j, i ≠ j → ip (x i) (x j) ≤ 0 ∨ ip (x i) (x j) = 1 / 2)
    (hΔ : ∀ i, (univ.filter fun j => j ≠ i ∧ ip (x i) (x j) = 1 / 2).card ≤ Δ) :
    (m : ℝ) ≤ d * (2 + 3 / 4 * Δ) := by
  have := card_le_of_shell x (1 / 2) (by norm_num) Δ h1 h2 hΔ
  linarith [show (1 / 2 : ℝ) * (1 + 1 / 2) * Δ = 3 / 4 * Δ by ring]

end InfoTheory.PaperProofs.KissingObtuseShell

run_cmd do
  for result in [
      ``InfoTheory.PaperProofs.KissingObtuseShell.sum_ip_sq_ge,
      ``InfoTheory.PaperProofs.KissingObtuseShell.sum_ip_nonneg,
      ``InfoTheory.PaperProofs.KissingObtuseShell.ip_ge_neg_one,
      ``InfoTheory.PaperProofs.KissingObtuseShell.card_le_of_shell,
      ``InfoTheory.PaperProofs.KissingObtuseShell.card_le_of_kissing_shell,
      ``InfoTheory.PaperProofs.KissingObtuseShell.shell_proj_ip,
      ``InfoTheory.PaperProofs.KissingObtuseShell.shell_proj_orth,
      ``InfoTheory.PaperProofs.KissingObtuseShell.shell_proj_unit,
      ``InfoTheory.PaperProofs.KissingObtuseShell.shell_proj_neg,
      ``InfoTheory.PaperProofs.KissingObtuseShell.shell_proj_pos] do
    let axioms ← Lean.collectAxioms result
    for ax in axioms do
      unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
        throwError "{result} depends on non-standard axiom {ax}"
