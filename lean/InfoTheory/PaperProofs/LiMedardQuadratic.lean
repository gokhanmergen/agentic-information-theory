import InfoTheory.Problems.LiMedardConjecture
import Mathlib.Algebra.Order.Chebyshev

/-!
# The `q = 2` slice of the Li–Médard conjecture, for the frozen objects

For the exact operator `noiseOp` of `InfoTheory.Problems.LiMedardConjecture` (the BSC(α)
posterior mean on `{0,1}^n`) we prove, by a Fourier-free induction on `n`:

* `noise_stability_le` — for **every real-valued** `g : {0,1}^n → ℝ` and every `α` with
  `(1 - 2α)^2 ≤ 1`, writing `ρ = 1 - 2α`, `S = Σ_x g x`, `Q = Σ_x g(x)^2`,
  `2^n · Σ_y (T_ρ g)(y)^2 ≤ (1 - ρ^2) S^2 + ρ^2 2^n Q`,
  i.e. `E[(T_ρ g)^2] ≤ (E g)^2 + ρ^2 Var g` (the level-one Parseval bound);
* `statement_q_two` — the frozen `Statement` restricted to `q = 2`, for all `n ≥ 1`,
  all `α ∈ (0, 1/2)` and all balanced Boolean `f`.

Induction step: splitting off the first coordinate, with `A, B` the operator applied to the
two restrictions `g(1,·), g(0,·)`, the two output slices are `(1-α)A + αB` and `αA + (1-α)B`,
and `((1-α)A+αB)^2 + (αA+(1-α)B)^2 = (A+B)^2/2 + ρ^2 (A-B)^2/2`.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.LiMedardQuadratic

open InfoTheory.Problems.LiMedardConjecture

/-- BSC(α)^n transition kernel. -/
noncomputable def K (n : ℕ) (α : ℝ) (x y : Fin n → Bool) : ℝ :=
  ∏ i : Fin n, if x i = y i then 1 - α else α

/-- The noise operator on real-valued functions. -/
noncomputable def N (n : ℕ) (α : ℝ) (g : (Fin n → Bool) → ℝ) (y : Fin n → Bool) : ℝ :=
  ∑ x : Fin n → Bool, K n α x y * g x

theorem noiseOp_eq_N (n : ℕ) (α : ℝ) (f : (Fin n → Bool) → Bool) (y : Fin n → Bool) :
    noiseOp n α f y = N n α (fun x => if f x then 1 else 0) y := rfl

theorem sum_cons_split {n : ℕ} (F : (Fin (n + 1) → Bool) → ℝ) :
    ∑ x : Fin (n + 1) → Bool, F x =
      ∑ b : Bool, ∑ x' : Fin n → Bool, F (Fin.cons b x') := by
  rw [← (Fin.consEquiv (fun _ => Bool)).sum_comp, Fintype.sum_prod_type]
  rfl

theorem K_cons {n : ℕ} (α : ℝ) (b c : Bool) (x' y' : Fin n → Bool) :
    K (n + 1) α (Fin.cons b x') (Fin.cons c y') =
      (if b = c then 1 - α else α) * K n α x' y' := by
  unfold K
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

theorem N_cons {n : ℕ} (α : ℝ) (g : (Fin (n + 1) → Bool) → ℝ) (c : Bool)
    (y' : Fin n → Bool) :
    N (n + 1) α g (Fin.cons c y') =
      ∑ b : Bool, (if b = c then 1 - α else α) * N n α (fun x' => g (Fin.cons b x')) y' := by
  unfold N
  rw [sum_cons_split]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x' _ => ?_)
  rw [K_cons]; ring

theorem N_add {n : ℕ} (α : ℝ) (g h : (Fin n → Bool) → ℝ) (y : Fin n → Bool) :
    N n α (fun x => g x + h x) y = N n α g y + N n α h y := by
  unfold N; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem N_sub {n : ℕ} (α : ℝ) (g h : (Fin n → Bool) → ℝ) (y : Fin n → Bool) :
    N n α (fun x => g x - h x) y = N n α g y - N n α h y := by
  unfold N; rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

/-- **Level-one noise-stability bound** for real-valued functions:
`2^n Σ_y (T_ρ g)^2 ≤ (1-ρ^2)(Σ g)^2 + ρ^2 2^n Σ g^2`, `ρ = 1 - 2α`. -/
theorem noise_stability_le (α : ℝ) (hρ : (1 - 2 * α) ^ 2 ≤ 1) :
    ∀ (n : ℕ) (g : (Fin n → Bool) → ℝ),
      (2 : ℝ) ^ n * ∑ y : Fin n → Bool, (N n α g y) ^ 2 ≤
        (1 - (1 - 2 * α) ^ 2) * (∑ x, g x) ^ 2 +
          (1 - 2 * α) ^ 2 * (2 : ℝ) ^ n * ∑ x, (g x) ^ 2 := by
  intro n
  induction n with
  | zero =>
    intro g
    have hN : ∀ y : Fin 0 → Bool, N 0 α g y = g y := by
      intro y
      unfold N K
      rw [Fintype.sum_unique]
      simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
      congr 1; exact Subsingleton.elim _ _
    simp only [hN, pow_zero, one_mul, Fintype.sum_unique]
    nlinarith [sq_nonneg (g default)]
  | succ n ih =>
    intro g
    set ρ := 1 - 2 * α with hρdef
    -- restrictions
    set g1 : (Fin n → Bool) → ℝ := fun x' => g (Fin.cons true x') with hg1
    set g0 : (Fin n → Bool) → ℝ := fun x' => g (Fin.cons false x') with hg0
    set u : (Fin n → Bool) → ℝ := fun x => g1 x + g0 x with hu
    set v : (Fin n → Bool) → ℝ := fun x => g1 x - g0 x with hv
    -- slice identity
    have hslice : ∀ y' : Fin n → Bool,
        (N (n + 1) α g (Fin.cons true y')) ^ 2 + (N (n + 1) α g (Fin.cons false y')) ^ 2 =
          (N n α u y') ^ 2 / 2 + ρ ^ 2 * (N n α v y') ^ 2 / 2 := by
      intro y'
      rw [N_cons, N_cons, hu, hv, N_add, N_sub]
      simp only [Fintype.sum_bool, ite_true, Bool.true_eq_false, Bool.false_eq_true, ite_false]
      rw [hρdef]; ring
    have hL : ∑ y : Fin (n + 1) → Bool, (N (n + 1) α g y) ^ 2 =
        ∑ y' : Fin n → Bool, ((N n α u y') ^ 2 / 2 + ρ ^ 2 * (N n α v y') ^ 2 / 2) := by
      rw [sum_cons_split, Fintype.sum_bool, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun y' _ => hslice y')
    have hS : ∑ x : Fin (n + 1) → Bool, g x = ∑ x, u x := by
      rw [sum_cons_split, Fintype.sum_bool, hu, Finset.sum_add_distrib]
    have hQ : 2 * ∑ x : Fin (n + 1) → Bool, (g x) ^ 2 = ∑ x, (u x) ^ 2 + ∑ x, (v x) ^ 2 := by
      rw [sum_cons_split, Fintype.sum_bool, ← Finset.sum_add_distrib, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      simp only [hu, hv, hg1, hg0]; ring
    have ihu := ih u
    have ihv := ih v
    have hcs : (∑ x, v x) ^ 2 ≤ (2 : ℝ) ^ n * ∑ x, (v x) ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n → Bool))) (f := v)
      simpa [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        using this
    have h1 : 0 ≤ 1 - ρ ^ 2 := by linarith
    have hv' : (2 : ℝ) ^ n * ∑ y, (N n α v y) ^ 2 ≤ (2 : ℝ) ^ n * ∑ x, (v x) ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hcs h1]
    have hsplit : ∑ y' : Fin n → Bool, ((N n α u y') ^ 2 / 2 + ρ ^ 2 * (N n α v y') ^ 2 / 2) =
        (∑ y', (N n α u y') ^ 2) / 2 + ρ ^ 2 * (∑ y', (N n α v y') ^ 2) / 2 := by
      rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, ← Finset.mul_sum]
    rw [hL, hS, hsplit, pow_succ]
    have hvρ := mul_le_mul_of_nonneg_left hv' (sq_nonneg ρ)
    have e1 : ρ ^ 2 * (2 ^ n * 2) * ∑ x, (g x) ^ 2 =
        ρ ^ 2 * 2 ^ n * ∑ x, (u x) ^ 2 + ρ ^ 2 * (2 ^ n * ∑ x, (v x) ^ 2) := by
      rw [show ρ ^ 2 * (2 ^ n * 2) * ∑ x, (g x) ^ 2 =
        ρ ^ 2 * 2 ^ n * (2 * ∑ x, (g x) ^ 2) by ring, hQ]; ring
    have e2 : (2 : ℝ) ^ n * 2 * ((∑ y', (N n α u y') ^ 2) / 2 +
        ρ ^ 2 * (∑ y', (N n α v y') ^ 2) / 2) =
        2 ^ n * ∑ y', (N n α u y') ^ 2 + ρ ^ 2 * (2 ^ n * ∑ y', (N n α v y') ^ 2) := by ring
    rw [e2, e1]
    linarith [hvρ, ihu]

/-- **The `q = 2` case of the frozen Li–Médard `Statement`.** -/
theorem statement_q_two (n : ℕ) (α : ℝ) (_hn : 1 ≤ n) (hα0 : 0 < α) (hα1 : α < 1 / 2)
    (f : (Fin n → Bool) → Bool)
    (hbal : 2 * (Finset.univ.filter (fun x : Fin n → Bool => f x = true)).card = 2 ^ n) :
    ((1 : ℝ) / ((2 : ℝ) ^ n)) * ∑ y : Fin n → Bool, (noiseOp n α f y) ^ (2 : ℝ) ≤
      (α ^ (2 : ℝ) + (1 - α) ^ (2 : ℝ)) / 2 := by
  simp only [Real.rpow_two, noiseOp_eq_N]
  set g : (Fin n → Bool) → ℝ := fun x => if f x then 1 else 0 with hg
  have hρ : (1 - 2 * α) ^ 2 ≤ 1 := by nlinarith
  have key := noise_stability_le α hρ n g
  have hS : ∑ x, g x = (2 : ℝ) ^ n / 2 := by
    rw [hg, Finset.sum_boole]
    have : ((Finset.univ.filter (fun x : Fin n → Bool => f x = true)).card : ℝ) * 2 =
        (2 : ℝ) ^ n := by exact_mod_cast (by rw [mul_comm]; exact hbal)
    linarith
  have hQ : ∑ x, (g x) ^ 2 = ∑ x, g x := by
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [hg]; dsimp only; split_ifs <;> norm_num
  rw [hQ, hS] at key
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hp]
  have hp2 : (0 : ℝ) < 2 ^ n * 2 ^ n := by positivity
  set T := ∑ y : Fin n → Bool, (N n α g y) ^ 2
  -- key : 2^n T ≤ (1-ρ²)(2^n/2)² + ρ² 2^n (2^n/2)
  have : (2 : ℝ) ^ n * T ≤ (2 : ℝ) ^ n * ((α ^ 2 + (1 - α) ^ 2) / 2 * 2 ^ n) := by
    have e : (1 - (1 - 2 * α) ^ 2) * ((2 : ℝ) ^ n / 2) ^ 2 +
        (1 - 2 * α) ^ 2 * (2 : ℝ) ^ n * ((2 : ℝ) ^ n / 2) =
        (2 : ℝ) ^ n * ((α ^ 2 + (1 - α) ^ 2) / 2 * 2 ^ n) := by ring
    linarith
  exact le_of_mul_le_mul_left this hp

run_cmd do
  for result in #[``noise_stability_le, ``statement_q_two] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.LiMedardQuadratic
