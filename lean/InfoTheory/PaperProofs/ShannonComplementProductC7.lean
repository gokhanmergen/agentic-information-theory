import InfoTheory.Problems.ShannonCapacityComplementProduct
import InfoTheory.PaperProofs.ShannonCapacityC7ThetaExact

/-!
# The 7-cycle and the complementary capacity product

For the 7-cycle `C₇` (on `ZMod 7 = Fin 7`) and its complement `C̄₇` we prove, on the frozen
objects `shannonCapacity`, `lovaszTheta` and `graphCompl`:

* `lovaszTheta_compl_cycle7_le` — `ϑ(C̄₇) ≤ (1 + cos(π/7)) / cos(π/7)`, via the
  three-dimensional umbrella `v_a = (√(γ/(1+γ)), √(1/(1+γ)) cos(6πa/7), √(1/(1+γ)) sin(6πa/7))`,
  `γ = cos(π/7)`, which is orthogonal on the edges of `C₇` (= the distinct non-edges of `C̄₇`).
* `theta_product_cycle7_le` — `ϑ(C₇) ϑ(C̄₇) ≤ 7`.
* `capacity_product_cycle7_le` — `Θ(C₇) Θ(C̄₇) ≤ 7`.
* `capacity_eq_theta_of_product_ge` — if `7 ≤ Θ(C₇) Θ(C̄₇)`, then `Θ(C₇) = ϑ(C₇)`.
* `exists_order7_of_c7_statement` — if the frozen `ShannonCapacityC7.Statement`
  (`Θ(C₇) < ϑ(C₇)`) holds, there is a graph `G` on `Fin 7` with `Θ(G) Θ(Ḡ) < 7`.

So every proof that `Θ(G) Θ(Ḡ) ≥ n` holds for all graphs of order `7` would prove
`Θ(C₇) = ϑ(C₇)`.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.ShannonComplementProductC7

open InfoTheory InfoTheory.Known
open InfoTheory.Problems.ShannonCapacityComplementProduct (graphCompl)

/-- `ϑ(C̄₇) ≤ (1 + cos(π/7)) / cos(π/7)`. -/
theorem lovaszTheta_compl_cycle7_le :
    lovaszTheta (graphCompl (cycleGraph 7)) ≤
      (1 + Real.cos (Real.pi / 7)) / Real.cos (Real.pi / 7) := by
  set γ := Real.cos (Real.pi / 7) with hγ
  have hpi := Real.pi_pos
  have hγpos : 0 < γ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have h1γ : 0 < 1 + γ := by linarith
  set P := γ / (1 + γ) with hPdef
  set Q := 1 / (1 + γ) with hQdef
  have hP : 0 ≤ P := by positivity
  have hPpos : 0 < P := by positivity
  have hQ : 0 ≤ Q := by positivity
  set p := Real.sqrt P
  set q := Real.sqrt Q
  have hp : p ^ 2 = P := Real.sq_sqrt hP
  have hq : q ^ 2 = Q := Real.sq_sqrt hQ
  let θ : ZMod 7 → ℝ := fun a => 6 * Real.pi * (a.val : ℝ) / 7
  let v : ZMod 7 → Fin 3 → ℝ := fun a => ![p, q * Real.cos (θ a), q * Real.sin (θ a)]
  let w : Fin 3 → ℝ := ![1, 0, 0]
  have hkey : ∀ a b : ZMod 7, (cycleGraph 7).Adj a b →
      ((a.val : ℤ) - b.val) ∈ ({1, -1, 6, -6} : Finset ℤ) := by decide
  have hrep : IsOrthonormalRep (graphCompl (cycleGraph 7)) 3 v := by
    constructor
    · intro a
      simp only [v, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      rw [mul_pow, mul_pow, hp, hq]
      have hPQ : P + Q = 1 := by rw [hPdef, hQdef]; field_simp; ring
      nlinarith [Real.sin_sq_add_cos_sq (θ a)]
    · intro a b hne hna
      have hadj : (cycleGraph 7).Adj a b := by
        by_contra h
        exact hna ⟨hne, h⟩
      have key := hkey a b hadj
      have hcos : Real.cos (θ a - θ b) = -γ := by
        have e : θ a - θ b = 6 * Real.pi * (((a.val : ℤ) - b.val : ℤ) : ℝ) / 7 := by
          simp only [θ]; push_cast; ring
        rw [e, hγ, ← ShannonCapacityC7ThetaExact.cos_six_pi_div_seven]
        simp only [Finset.mem_insert, Finset.mem_singleton] at key
        rcases key with k | k | k | k <;> rw [k] <;> push_cast
        · congr 1; ring
        · rw [← Real.cos_neg]; congr 1; ring
        · rw [show 6 * Real.pi * 6 / 7 = -(6 * Real.pi / 7) + (3 : ℕ) * (2 * Real.pi) by
            push_cast; ring, Real.cos_add_nat_mul_two_pi, Real.cos_neg]
        · rw [show 6 * Real.pi * (-6) / 7 = -(-(6 * Real.pi / 7) + (3 : ℕ) * (2 * Real.pi)) by
            push_cast; ring, Real.cos_neg, Real.cos_add_nat_mul_two_pi, Real.cos_neg]
      have hPγ : P - Q * γ = 0 := by rw [hPdef, hQdef]; field_simp; ring
      simp only [v, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      calc p * p + q * Real.cos (θ a) * (q * Real.cos (θ b))
            + q * Real.sin (θ a) * (q * Real.sin (θ b))
          = p ^ 2 + q ^ 2 * Real.cos (θ a - θ b) := by rw [Real.cos_sub]; ring
        _ = 0 := by rw [hp, hq, hcos]; linarith
  have hw : ∑ i : Fin 3, (w i) ^ 2 = 1 := by simp [w, Fin.sum_univ_three]
  have hdot : ∀ a : ZMod 7, (∑ i : Fin 3, w i * v a i) = p := by
    intro a
    simp [w, v, Fin.sum_univ_three]
  have hp0 : p ≠ 0 := (Real.sqrt_pos.2 hPpos).ne'
  apply csInf_le (lovaszTheta_set_bddBelow _)
  refine ⟨3, v, w, hrep, hw, fun a => ⟨by rw [hdot a]; exact hp0, ?_⟩⟩
  rw [hdot a, hp, hPdef]
  field_simp
  exact le_refl _

/-- `ϑ(C₇) ϑ(C̄₇) ≤ 7`. -/
theorem theta_product_cycle7_le :
    lovaszTheta (cycleGraph 7) * lovaszTheta (graphCompl (cycleGraph 7)) ≤ 7 := by
  set γ := Real.cos (Real.pi / 7) with hγ
  have hpi := Real.pi_pos
  have hγpos : 0 < γ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have h1γ : 0 < 1 + γ := by linarith
  rw [ShannonCapacityC7ThetaExact.lovaszTheta_cycle7_eq]
  calc 7 * γ / (1 + γ) * lovaszTheta (graphCompl (cycleGraph 7))
      ≤ 7 * γ / (1 + γ) * ((1 + γ) / γ) :=
        mul_le_mul_of_nonneg_left lovaszTheta_compl_cycle7_le (by positivity)
    _ = 7 := by field_simp

/-- `Θ(C₇) Θ(C̄₇) ≤ 7`. -/
theorem capacity_product_cycle7_le :
    shannonCapacity (cycleGraph 7) * shannonCapacity (graphCompl (cycleGraph 7)) ≤ 7 :=
  (mul_le_mul (shannonCapacity_le_lovaszTheta _) (shannonCapacity_le_lovaszTheta _)
    (shannonCapacity_nonneg _) ((shannonCapacity_nonneg _).trans
      (shannonCapacity_le_lovaszTheta _))).trans theta_product_cycle7_le

/-- If the complementary product for `C₇` is at least `7`, then `Θ(C₇) = ϑ(C₇)`. -/
theorem capacity_eq_theta_of_product_ge
    (h : 7 ≤ shannonCapacity (cycleGraph 7) * shannonCapacity (graphCompl (cycleGraph 7))) :
    shannonCapacity (cycleGraph 7) = lovaszTheta (cycleGraph 7) := by
  refine le_antisymm (shannonCapacity_le_lovaszTheta _) ?_
  by_contra hlt
  push Not at hlt
  have hc0 : 0 ≤ shannonCapacity (graphCompl (cycleGraph 7)) := shannonCapacity_nonneg _
  have hcpos : 0 < shannonCapacity (graphCompl (cycleGraph 7)) := by
    by_contra h0
    have : shannonCapacity (graphCompl (cycleGraph 7)) = 0 := le_antisymm (not_lt.1 h0) hc0
    rw [this, mul_zero] at h
    norm_num at h
  have h1 : shannonCapacity (cycleGraph 7) * shannonCapacity (graphCompl (cycleGraph 7)) <
      lovaszTheta (cycleGraph 7) * lovaszTheta (graphCompl (cycleGraph 7)) :=
    calc _ < lovaszTheta (cycleGraph 7) * shannonCapacity (graphCompl (cycleGraph 7)) :=
          mul_lt_mul_of_pos_right hlt hcpos
      _ ≤ _ := mul_le_mul_of_nonneg_left (shannonCapacity_le_lovaszTheta _)
          ((shannonCapacity_nonneg _).trans hlt.le)
  linarith [theta_product_cycle7_le]

/-- A positive answer to the frozen `C₇` problem (`Θ(C₇) < ϑ(C₇)`) yields a graph of order `7`
whose complementary capacity product is below its order. -/
theorem exists_order7_of_c7_statement (h : InfoTheory.Problems.ShannonCapacityC7.Statement) :
    ∃ G : SimpleGraph (Fin 7), shannonCapacity G * shannonCapacity (graphCompl G) < 7 := by
  refine ⟨cycleGraph 7, ?_⟩
  by_contra hge
  push Not at hge
  exact (ne_of_lt h) (capacity_eq_theta_of_product_ge hge)

run_cmd do
  for result in #[``lovaszTheta_compl_cycle7_le, ``theta_product_cycle7_le,
      ``capacity_product_cycle7_le, ``capacity_eq_theta_of_product_ge,
      ``exists_order7_of_c7_statement] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.ShannonComplementProductC7
