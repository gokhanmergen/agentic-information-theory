import InfoTheory.Problems.ShannonCapacityC7
import InfoTheory.Known
import InfoTheory.Known.Certificates.ShannonCapacityC7
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The exact value of `ϑ(C₇)` on the frozen objects

The frozen statement `InfoTheory.Problems.ShannonCapacityC7.Statement` is
`shannonCapacity (cycleGraph 7) < lovaszTheta (cycleGraph 7)`, with `lovaszTheta` defined as
the infimum, over orthonormal representations, of `max_v 1/⟨c, u_v⟩²`. The certificate
`InfoTheory.Known.Certificates.ShannonCapacityC7.lovaszTheta_cycle7_le` proves the upper
bound `ϑ(C₇) ≤ 7 cos(π/7)/(1 + cos(π/7))`; its docstring records the matching lower bound
as *not certified*. This file supplies it.

* `sum_sq_le_lovaszTheta` — Lovász's lower bound (Lovász 1979, Lemma 4 / Theorem 5 (easy
  direction)): for every orthonormal representation `v` of the complement of `G` and every
  unit vector `w`, `∑_x ⟨w, v_x⟩² ≤ ϑ(G)`. Proof: `u_x ⊗ v_x` is an orthonormal family, so
  Bessel's inequality gives `∑_x ⟨c,u_x⟩²⟨w,v_x⟩² ≤ 1`.
* `lovaszTheta_cycle7_ge`, `lovaszTheta_cycle7_eq` — `ϑ(C₇) = 7 cos(π/7)/(1 + cos(π/7))`,
  using the three-dimensional complement representation
  `v_a = (√(γ/(1+γ)), √(1/(1+γ)) cos(6πa/7), √(1/(1+γ)) sin(6πa/7))`, `γ = cos(π/7)`.
* `statement_iff` — the frozen `Statement` is equivalent to
  `Θ(C₇) < 7 cos(π/7)/(1 + cos(π/7))`.
* `lovaszTheta_cycle7_bounds` — the decimal enclosure `3.31765 < ϑ(C₇) < 3.3177`, from the
  cubic `8γ³ - 4γ² - 4γ + 1 = 0` satisfied by `γ = cos(π/7)`.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.ShannonCapacityC7ThetaExact

open InfoTheory InfoTheory.Known

/-- Inner products of elementary tensors, with `Fin (d * e)` coordinates. -/
theorem sum_tensor_mul {d e : ℕ} (f g : Fin d → ℝ) (f' g' : Fin e → ℝ) :
    ∑ j : Fin (d * e),
        (f (finProdFinEquiv.symm j).1 * f' (finProdFinEquiv.symm j).2) *
          (g (finProdFinEquiv.symm j).1 * g' (finProdFinEquiv.symm j).2) =
      (∑ i, f i * g i) * (∑ k, f' k * g' k) := by
  rw [Equiv.sum_comp finProdFinEquiv.symm
    (fun p : Fin d × Fin e => (f p.1 * f' p.2) * (g p.1 * g' p.2)),
    Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

/-- **Lovász's lower bound** for `ϑ`: if `v` is an orthonormal representation of the
complement of `G` (unit vectors, orthogonal on the *edges* of `G`) and `w` is a unit vector,
then `∑_x ⟨w, v_x⟩² ≤ ϑ(G)`. -/
theorem sum_sq_le_lovaszTheta {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    {e : ℕ} (v : V → Fin e → ℝ) (w : Fin e → ℝ) (hv : ∀ x, ∑ k, v x k ^ 2 = 1)
    (horth : ∀ x y, x ≠ y → G.Adj x y → ∑ k, v x k * v y k = 0)
    (hw : ∑ k, w k ^ 2 = 1) :
    ∑ x, (∑ k, w k * v x k) ^ 2 ≤ lovaszTheta G := by
  classical
  refine le_csInf (lovaszTheta_set_nonempty G) ?_
  rintro t ⟨d, u, c, hu, hc, ht⟩
  set U : V → Fin (d * e) → ℝ := fun x j =>
    u x (finProdFinEquiv.symm j).1 * v x (finProdFinEquiv.symm j).2 with hU
  set C : Fin (d * e) → ℝ := fun j =>
    c (finProdFinEquiv.symm j).1 * w (finProdFinEquiv.symm j).2 with hC
  have hUU : ∀ x y, ∑ j, U x j * U y j =
      (∑ i, u x i * u y i) * (∑ k, v x k * v y k) := fun x y =>
    sum_tensor_mul (u x) (u y) (v x) (v y)
  have hCU : ∀ x, ∑ j, C j * U x j = (∑ i, c i * u x i) * (∑ k, w k * v x k) := fun x =>
    sum_tensor_mul c (u x) w (v x)
  have hCC : ∑ j, C j ^ 2 = 1 := by
    have := sum_tensor_mul c c w w
    simp only [← sq] at this
    rw [show (∑ j, C j ^ 2) = ∑ j : Fin (d * e),
        (c (finProdFinEquiv.symm j).1 * w (finProdFinEquiv.symm j).2) *
          (c (finProdFinEquiv.symm j).1 * w (finProdFinEquiv.symm j).2) by
        simp only [hC, sq]]
    rw [sum_tensor_mul c c w w]
    simp only [← sq]
    rw [hc, hw, one_mul]
  have hb := bessel_sum_sq_le Finset.univ U C
    (fun x _ => by
      rw [show (∑ j, U x j ^ 2) = ∑ j, U x j * U x j by simp only [sq], hUU]
      simp only [← sq]
      rw [hu.1 x, hv x, one_mul])
    (fun x _ y _ hxy => by
      rw [hUU]
      by_cases hadj : G.Adj x y
      · rw [horth x y hxy hadj, mul_zero]
      · rw [hu.2 x y hxy hadj, zero_mul])
  rw [hCC] at hb
  simp only [hCU, mul_pow] at hb
  obtain ⟨x₀⟩ := ‹Nonempty V›
  have ht0 : 0 ≤ t := le_trans (by positivity) (ht x₀).2
  have hx : ∀ x ∈ Finset.univ, (∑ k, w k * v x k) ^ 2 ≤
      t * ((∑ i, c i * u x i) ^ 2 * (∑ k, w k * v x k) ^ 2) := by
    intro x _
    have hpos : 0 < (∑ i, c i * u x i) ^ 2 := by
      have := (ht x).1; positivity
    have h1 : 1 ≤ t * (∑ i, c i * u x i) ^ 2 := by
      have := (ht x).2
      rwa [div_le_iff₀ hpos] at this
    calc (∑ k, w k * v x k) ^ 2 = 1 * (∑ k, w k * v x k) ^ 2 := by ring
      _ ≤ (t * (∑ i, c i * u x i) ^ 2) * (∑ k, w k * v x k) ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      _ = _ := by ring
  calc ∑ x, (∑ k, w k * v x k) ^ 2
      ≤ ∑ x, t * ((∑ i, c i * u x i) ^ 2 * (∑ k, w k * v x k) ^ 2) := Finset.sum_le_sum hx
    _ = t * ∑ x, (∑ i, c i * u x i) ^ 2 * (∑ k, w k * v x k) ^ 2 := by rw [Finset.mul_sum]
    _ ≤ t * 1 := mul_le_mul_of_nonneg_left hb ht0
    _ = t := mul_one t

/-- `cos(6π/7) = -cos(π/7)`. -/
theorem cos_six_pi_div_seven : Real.cos (6 * Real.pi / 7) = -Real.cos (Real.pi / 7) := by
  rw [← Real.cos_pi_sub]; congr 1; ring

/-- **Lovász's lower bound for `C₇`**: `7 cos(π/7)/(1 + cos(π/7)) ≤ ϑ(C₇)`. -/
theorem lovaszTheta_cycle7_ge :
    7 * Real.cos (Real.pi / 7) / (1 + Real.cos (Real.pi / 7)) ≤
      lovaszTheta (cycleGraph 7) := by
  set γ := Real.cos (Real.pi / 7) with hγ
  have hpi := Real.pi_pos
  have hγpos : 0 < γ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have h1γ : 0 < 1 + γ := by linarith
  set P := γ / (1 + γ) with hPdef
  set Q := 1 / (1 + γ) with hQdef
  have hP : 0 ≤ P := by positivity
  have hQ : 0 ≤ Q := by positivity
  have hPQ : P + Q = 1 := by rw [hPdef, hQdef]; field_simp; ring
  have hPγ : P - Q * γ = 0 := by rw [hPdef, hQdef]; field_simp; ring
  set p := Real.sqrt P
  set q := Real.sqrt Q
  have hp : p ^ 2 = P := Real.sq_sqrt hP
  have hq : q ^ 2 = Q := Real.sq_sqrt hQ
  let θ : ZMod 7 → ℝ := fun a => 6 * Real.pi * (a.val : ℝ) / 7
  let v : ZMod 7 → Fin 3 → ℝ := fun a => ![p, q * Real.cos (θ a), q * Real.sin (θ a)]
  let w : Fin 3 → ℝ := ![1, 0, 0]
  have hkey : ∀ a b : ZMod 7, (cycleGraph 7).Adj a b →
      ((a.val : ℤ) - b.val) ∈ ({1, -1, 6, -6} : Finset ℤ) := by decide
  have h := sum_sq_le_lovaszTheta (cycleGraph 7) v w ?_ ?_ ?_
  · have hsum : ∑ x : ZMod 7, (∑ k, w k * v x k) ^ 2 = 7 * P := by
      simp only [w, v, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      simp only [one_mul, zero_mul, add_zero, hp, Finset.sum_const, Finset.card_univ,
        ZMod.card, nsmul_eq_mul]
      norm_num
    rw [hsum] at h
    calc 7 * γ / (1 + γ) = 7 * P := by rw [hPdef]; ring
      _ ≤ _ := h
  · intro a
    simp only [v, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [mul_pow, mul_pow, hp, hq]
    nlinarith [Real.sin_sq_add_cos_sq (θ a)]
  · intro a b _ hadj
    have key := hkey a b hadj
    have hcos : Real.cos (θ a - θ b) = -γ := by
      have e : θ a - θ b = 6 * Real.pi * (((a.val : ℤ) - b.val : ℤ) : ℝ) / 7 := by
        simp only [θ]; push_cast; ring
      rw [e, hγ, ← cos_six_pi_div_seven]
      simp only [Finset.mem_insert, Finset.mem_singleton] at key
      rcases key with k | k | k | k <;> rw [k] <;> push_cast
      · congr 1; ring
      · rw [← Real.cos_neg]; congr 1; ring
      · rw [show 6 * Real.pi * 6 / 7 = -(6 * Real.pi / 7) + (3 : ℕ) * (2 * Real.pi) by
          push_cast; ring, Real.cos_add_nat_mul_two_pi, Real.cos_neg]
      · rw [show 6 * Real.pi * (-6) / 7 = -(-(6 * Real.pi / 7) + (3 : ℕ) * (2 * Real.pi)) by
          push_cast; ring, Real.cos_neg, Real.cos_add_nat_mul_two_pi, Real.cos_neg]
    simp only [v, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    calc p * p + q * Real.cos (θ a) * (q * Real.cos (θ b))
          + q * Real.sin (θ a) * (q * Real.sin (θ b))
        = p ^ 2 + q ^ 2 * Real.cos (θ a - θ b) := by rw [Real.cos_sub]; ring
      _ = 0 := by rw [hp, hq, hcos]; linarith
  · simp [w, Fin.sum_univ_three]

/-- **Exact value** on the frozen objects: `ϑ(C₇) = 7 cos(π/7)/(1 + cos(π/7))`. -/
theorem lovaszTheta_cycle7_eq :
    lovaszTheta (cycleGraph 7) =
      7 * Real.cos (Real.pi / 7) / (1 + Real.cos (Real.pi / 7)) :=
  le_antisymm Certificates.ShannonCapacityC7.lovaszTheta_cycle7_le lovaszTheta_cycle7_ge

/-- The frozen `Statement` is equivalent to `Θ(C₇) < 7 cos(π/7)/(1 + cos(π/7))`. -/
theorem statement_iff :
    InfoTheory.Problems.ShannonCapacityC7.Statement ↔
      shannonCapacity (cycleGraph 7) <
        7 * Real.cos (Real.pi / 7) / (1 + Real.cos (Real.pi / 7)) := by
  unfold InfoTheory.Problems.ShannonCapacityC7.Statement
  rw [lovaszTheta_cycle7_eq]

/-- `0.90096 < cos(π/7) < 0.90098`. -/
theorem cos_pi_div_seven_bounds :
    (90096 / 100000 : ℝ) < Real.cos (Real.pi / 7) ∧
      Real.cos (Real.pi / 7) < 90098 / 100000 := by
  set γ := Real.cos (Real.pi / 7) with hγ
  have hm := Certificates.ShannonCapacityC7.cos_pi_div_seven_minpoly
  rw [← hγ] at hm
  have hpi := Real.pi_pos
  have hpi2 := Real.pi_lt_d2
  have hlow : 1 - (Real.pi / 7) ^ 2 / 2 ≤ γ := Real.one_sub_sq_div_two_le_cos
  have hγ0 : (898 / 1000 : ℝ) < γ := by nlinarith
  have hγ1 : γ ≤ 1 := Real.cos_le_one _
  constructor
  · by_contra h
    have h' : γ ≤ 90096 / 100000 := not_lt.1 h
    have ha : 0 ≤ 90096 / 100000 - γ := sub_nonneg.2 h'
    have hb : 0 ≤ γ - 898 / 1000 := sub_nonneg.2 hγ0.le
    nlinarith [mul_nonneg ha hb, mul_nonneg (mul_nonneg ha hb) hb, mul_nonneg ha ha]
  · by_contra h
    have h' : 90098 / 100000 ≤ γ := not_lt.1 h
    have ha : 0 ≤ γ - 90098 / 100000 := sub_nonneg.2 h'
    have hb : 0 ≤ γ - 898 / 1000 := sub_nonneg.2 hγ0.le
    nlinarith [mul_nonneg ha hb, mul_nonneg (mul_nonneg ha hb) hb, mul_nonneg ha ha]

/-- Decimal enclosure of the exact value: `3.31765 < ϑ(C₇) < 3.3177`. -/
theorem lovaszTheta_cycle7_bounds :
    (331765 / 100000 : ℝ) < lovaszTheta (cycleGraph 7) ∧
      lovaszTheta (cycleGraph 7) < 33177 / 10000 := by
  rw [lovaszTheta_cycle7_eq]
  obtain ⟨h1, h2⟩ := cos_pi_div_seven_bounds
  set γ := Real.cos (Real.pi / 7)
  have hpos : 0 < 1 + γ := by linarith
  constructor
  · rw [lt_div_iff₀ hpos]; linarith
  · rw [div_lt_iff₀ hpos]; linarith

run_cmd do
  for result in #[``sum_sq_le_lovaszTheta, ``lovaszTheta_cycle7_ge, ``lovaszTheta_cycle7_eq,
      ``statement_iff, ``lovaszTheta_cycle7_bounds] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.ShannonCapacityC7ThetaExact
