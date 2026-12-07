import Mathlib

/-!
# Combinatorial core of the q-ary mutual-information second-order bound

Attempt `attempts/conditional-entropy-sharp-continuity/2026-12-07-claude-opus-5-5-qary-mi-second-order.md`
reduces the upper bound `M_d(ε) ≤ 2h(ε) + ε log C_d + O(ε^{3/2})` on the classical
mutual-information continuity modulus to the following elementary inequality for a
"common part" `c` (mass `1 - ε`) and a "removed part" `a` (mass at most `ε`):

  `(∑ᵢ aᵢ/(cᵢ+aᵢ)) · (1 - ∑ᵢ cᵢ²) ≤ C + 2(d-1)ε + 2(d-1)²θ + ε/θ`

for every `θ > 0` with `ε + dθ < 1`, where `C ≥ (d-k)(k-1)/k` for all `1 ≤ k ≤ d`.
This file proves that inequality (`pi_bound`) and its specialisation at
`θ = √ε / (√2 (d-1))` (`pi_bound_sqrt`).  The information-theoretic steps (the coupling
identity, the Jensen/Gibbs steps and output compression) are not formalised here.
-/

namespace InfoTheory.PaperProofs.QaryMiSecondOrder

open Finset

/-- Elementary closing step: the real-arithmetic part of `pi_bound`. -/
theorem final_algebra {d k ε θ C : ℝ} (hk1 : 1 ≤ k) (hkd : k ≤ d) (hε : 0 ≤ ε) (hθ : 0 < θ)
    (hs0 : 0 ≤ 1 - ε - (d - k) * θ) (hC : (d - k) * (k - 1) / k ≤ C) :
    (d - k + ε / θ) * (1 - (1 - ε - (d - k) * θ) ^ 2 / k) ≤
      C + 2 * (d - 1) * ε + 2 * (d - 1) ^ 2 * θ + ε / θ := by
  set s := 1 - ε - (d - k) * θ with hs
  have hkpos : 0 < k := by linarith
  have hs1 : s ≤ 1 := by
    have : 0 ≤ (d - k) * θ := mul_nonneg (by linarith) hθ.le
    linarith
  have hsq : s ^ 2 / k ≤ s ^ 2 := div_le_self (sq_nonneg s) hk1
  have hV0 : 0 ≤ 1 - s ^ 2 / k := by nlinarith
  have hV1 : 1 - s ^ 2 / k ≤ 1 := by
    have : 0 ≤ s ^ 2 / k := div_nonneg (sq_nonneg s) hkpos.le
    linarith
  have hεθ : 0 ≤ ε / θ := div_nonneg hε hθ.le
  -- split the product
  have hsplit : (d - k + ε / θ) * (1 - s ^ 2 / k) =
      (d - k) * (k - 1) / k + (d - k) * (1 - s ^ 2) / k + ε / θ * (1 - s ^ 2 / k) := by
    field_simp
    ring
  rw [hsplit]
  have h2 : ε / θ * (1 - s ^ 2 / k) ≤ ε / θ := by
    calc ε / θ * (1 - s ^ 2 / k) ≤ ε / θ * 1 := mul_le_mul_of_nonneg_left hV1 hεθ
      _ = ε / θ := mul_one _
  have h1 : (d - k) * (1 - s ^ 2) / k ≤ 2 * (d - 1) * ε + 2 * (d - 1) ^ 2 * θ := by
    have hdk : 0 ≤ d - k := by linarith
    have h1s : 0 ≤ 1 - s ^ 2 := by nlinarith
    have hA : (d - k) * (1 - s ^ 2) / k ≤ (d - k) * (1 - s ^ 2) :=
      div_le_self (mul_nonneg hdk h1s) hk1
    have hB : 1 - s ^ 2 ≤ 2 * (ε + (d - 1) * θ) := by
      have h1ms : 1 - s ≤ ε + (d - 1) * θ := by
        have : (d - k) * θ ≤ (d - 1) * θ := mul_le_mul_of_nonneg_right (by linarith) hθ.le
        linarith
      nlinarith
    have hC' : (d - k) * (1 - s ^ 2) ≤ (d - 1) * (2 * (ε + (d - 1) * θ)) := by
      have hd1 : d - k ≤ d - 1 := by linarith
      calc (d - k) * (1 - s ^ 2) ≤ (d - 1) * (1 - s ^ 2) :=
            mul_le_mul_of_nonneg_right hd1 h1s
        _ ≤ (d - 1) * (2 * (ε + (d - 1) * θ)) :=
            mul_le_mul_of_nonneg_left hB (by linarith)
    nlinarith
  linarith

/-- **Combinatorial core.**  For nonnegative `c, a` on a nonempty finite set of size `d`
with `∑ c = 1 - ε`, `∑ a ≤ ε`, any `θ > 0` with `ε + dθ < 1`, and any `C` dominating
`(d-k)(k-1)/k` for `1 ≤ k ≤ d`,
`(∑ aᵢ/(cᵢ+aᵢ)) (1 - ∑ cᵢ²) ≤ C + 2(d-1)ε + 2(d-1)²θ + ε/θ`. -/
theorem pi_bound {ι : Type*} [Fintype ι] [DecidableEq ι] (c a : ι → ℝ) {ε θ C : ℝ}
    (hc : ∀ i, 0 ≤ c i) (ha : ∀ i, 0 ≤ a i) (hcs : ∑ i, c i = 1 - ε) (has : ∑ i, a i ≤ ε)
    (hε : 0 ≤ ε) (hθ : 0 < θ) (hsmall : ε + (Fintype.card ι : ℝ) * θ < 1)
    (hC : ∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card ι →
      ((Fintype.card ι : ℝ) - k) * (k - 1) / k ≤ C) :
    (∑ i, a i / (c i + a i)) * (1 - ∑ i, c i ^ 2) ≤
      C + 2 * ((Fintype.card ι : ℝ) - 1) * ε + 2 * ((Fintype.card ι : ℝ) - 1) ^ 2 * θ
        + ε / θ := by
  classical
  set d : ℕ := Fintype.card ι with hd
  set K : Finset ι := univ.filter (fun i => θ ≤ c i) with hK
  set k : ℕ := K.card with hkdef
  have hτ0 : ∀ i, 0 ≤ a i / (c i + a i) := fun i =>
    div_nonneg (ha i) (add_nonneg (hc i) (ha i))
  have hτ1 : ∀ i, a i / (c i + a i) ≤ 1 := fun i =>
    div_le_one_of_le₀ (by linarith [hc i]) (add_nonneg (hc i) (ha i))
  have hτK : ∀ i ∈ K, a i / (c i + a i) ≤ a i / θ := by
    intro i hi
    have hθc : θ ≤ c i := (mem_filter.mp hi).2
    exact div_le_div_of_nonneg_left (ha i) hθ (by linarith [ha i])
  -- the complement
  have hsplitT : ∑ i, a i / (c i + a i) =
      ∑ i ∈ K, a i / (c i + a i) + ∑ i ∈ univ.filter (fun i => ¬ θ ≤ c i), a i / (c i + a i) :=
    (sum_filter_add_sum_filter_not univ (fun i => θ ≤ c i) _).symm
  have hsplitc : ∑ i, c i =
      ∑ i ∈ K, c i + ∑ i ∈ univ.filter (fun i => ¬ θ ≤ c i), c i :=
    (sum_filter_add_sum_filter_not univ (fun i => θ ≤ c i) _).symm
  have hcardc : ((univ.filter (fun i => ¬ θ ≤ c i)).card : ℝ) = (d : ℝ) - k := by
    have := card_filter_add_card_filter_not (s := (univ : Finset ι))
      (fun i => θ ≤ c i)
    rw [card_univ] at this
    have h' : (K.card : ℝ) + ((univ.filter (fun i => ¬ θ ≤ c i)).card : ℝ) = d := by
      exact_mod_cast this
    linarith
  -- bound on T
  have hT : ∑ i, a i / (c i + a i) ≤ ((d : ℝ) - k) + ε / θ := by
    rw [hsplitT]
    have hA : ∑ i ∈ K, a i / (c i + a i) ≤ ε / θ := by
      calc ∑ i ∈ K, a i / (c i + a i) ≤ ∑ i ∈ K, a i / θ := sum_le_sum hτK
        _ = (∑ i ∈ K, a i) / θ := by rw [sum_div]
        _ ≤ (∑ i, a i) / θ := by
            apply div_le_div_of_nonneg_right _ hθ.le
            exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => ha i)
        _ ≤ ε / θ := div_le_div_of_nonneg_right has hθ.le
    have hB : ∑ i ∈ univ.filter (fun i => ¬ θ ≤ c i), a i / (c i + a i) ≤ (d : ℝ) - k := by
      calc ∑ i ∈ univ.filter (fun i => ¬ θ ≤ c i), a i / (c i + a i)
          ≤ ∑ i ∈ univ.filter (fun i => ¬ θ ≤ c i), (1 : ℝ) := sum_le_sum (fun i _ => hτ1 i)
        _ = (d : ℝ) - k := by rw [sum_const, nsmul_eq_mul, mul_one, hcardc]
    linarith
  -- mass outside K is small
  have hout : ∑ i ∈ univ.filter (fun i => ¬ θ ≤ c i), c i ≤ ((d : ℝ) - k) * θ := by
    calc ∑ i ∈ univ.filter (fun i => ¬ θ ≤ c i), c i
        ≤ ∑ i ∈ univ.filter (fun i => ¬ θ ≤ c i), θ :=
          sum_le_sum (fun i hi => le_of_lt (not_le.mp (mem_filter.mp hi).2))
      _ = ((d : ℝ) - k) * θ := by rw [sum_const, nsmul_eq_mul, hcardc]
  have hσ : 1 - ε - ((d : ℝ) - k) * θ ≤ ∑ i ∈ K, c i := by linarith
  have hkd : (k : ℝ) ≤ d := by
    have : K.card ≤ d := by rw [hd, ← card_univ]; exact card_le_card (subset_univ _)
    exact_mod_cast this
  -- K is nonempty
  have hk1 : 1 ≤ k := by
    by_contra hcon
    have hk0 : k = 0 := by omega
    have hKe : K = ∅ := card_eq_zero.mp hk0
    have hsumK : ∑ i ∈ K, c i = 0 := by rw [hKe, sum_empty]
    have : (1 : ℝ) - ε ≤ (d : ℝ) * θ := by
      have := hout
      rw [hk0, Nat.cast_zero, sub_zero] at this
      linarith
    linarith
  have hk1r : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hs0 : 0 ≤ 1 - ε - ((d : ℝ) - k) * θ := by
    have : ((d : ℝ) - k) * θ ≤ (d : ℝ) * θ :=
      mul_le_mul_of_nonneg_right (by linarith) hθ.le
    linarith
  -- Cauchy–Schwarz on K
  have hCS : (∑ i ∈ K, c i) ^ 2 ≤ (k : ℝ) * ∑ i ∈ K, c i ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := K) (f := c)
    simpa [hkdef] using this
  have hsq : (1 - ε - ((d : ℝ) - k) * θ) ^ 2 / k ≤ ∑ i, c i ^ 2 := by
    have hK2 : ∑ i ∈ K, c i ^ 2 ≤ ∑ i, c i ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => sq_nonneg (c i))
    have hpos : (0 : ℝ) < k := by linarith
    rw [div_le_iff₀ hpos]
    have h1 : (1 - ε - ((d : ℝ) - k) * θ) ^ 2 ≤ (∑ i ∈ K, c i) ^ 2 :=
      pow_le_pow_left₀ hs0 hσ 2
    nlinarith
  have hT0 : 0 ≤ ∑ i, a i / (c i + a i) := sum_nonneg (fun i _ => hτ0 i)
  have hV0 : 0 ≤ 1 - (1 - ε - ((d : ℝ) - k) * θ) ^ 2 / k := by
    have hs1 : 1 - ε - ((d : ℝ) - k) * θ ≤ 1 := by
      have : 0 ≤ ((d : ℝ) - k) * θ := mul_nonneg (by linarith) hθ.le
      linarith
    have hle : (1 - ε - ((d : ℝ) - k) * θ) ^ 2 / k ≤ (1 - ε - ((d : ℝ) - k) * θ) ^ 2 :=
      div_le_self (sq_nonneg _) hk1r
    nlinarith
  have hstep : (∑ i, a i / (c i + a i)) * (1 - ∑ i, c i ^ 2) ≤
      (((d : ℝ) - k) + ε / θ) * (1 - (1 - ε - ((d : ℝ) - k) * θ) ^ 2 / k) := by
    calc (∑ i, a i / (c i + a i)) * (1 - ∑ i, c i ^ 2)
        ≤ (∑ i, a i / (c i + a i)) * (1 - (1 - ε - ((d : ℝ) - k) * θ) ^ 2 / k) :=
          mul_le_mul_of_nonneg_left (by linarith) hT0
      _ ≤ (((d : ℝ) - k) + ε / θ) * (1 - (1 - ε - ((d : ℝ) - k) * θ) ^ 2 / k) :=
          mul_le_mul_of_nonneg_right hT hV0
  have hCk : ((d : ℝ) - k) * ((k : ℝ) - 1) / k ≤ C := hC k hk1 (by exact_mod_cast hkd)
  exact hstep.trans (final_algebra hk1r hkd hε hθ hs0 hCk)

/-- Specialisation at `θ = √ε / (√2 (d - 1))`: the excess over `C` is
`2√2 (d-1) √ε + 2 (d-1) ε`. -/
theorem pi_bound_sqrt {ι : Type*} [Fintype ι] [DecidableEq ι] (c a : ι → ℝ) {ε C : ℝ}
    (hd2 : 2 ≤ Fintype.card ι)
    (hc : ∀ i, 0 ≤ c i) (ha : ∀ i, 0 ≤ a i) (hcs : ∑ i, c i = 1 - ε) (has : ∑ i, a i ≤ ε)
    (hε : 0 < ε)
    (hsmall : ε + (Fintype.card ι : ℝ) * (Real.sqrt ε / (Real.sqrt 2 * ((Fintype.card ι : ℝ) - 1)))
      < 1)
    (hC : ∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card ι →
      ((Fintype.card ι : ℝ) - k) * (k - 1) / k ≤ C) :
    (∑ i, a i / (c i + a i)) * (1 - ∑ i, c i ^ 2) ≤
      C + 2 * Real.sqrt 2 * ((Fintype.card ι : ℝ) - 1) * Real.sqrt ε
        + 2 * ((Fintype.card ι : ℝ) - 1) * ε := by
  set D : ℝ := (Fintype.card ι : ℝ) - 1 with hD
  have hD1 : (1 : ℝ) ≤ D := by
    have : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hd2
    linarith
  have hDpos : 0 < D := by linarith
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hse : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  set θ : ℝ := Real.sqrt ε / (Real.sqrt 2 * D) with hθdef
  have hθ : 0 < θ := div_pos hse (mul_pos hs2 hDpos)
  have h := pi_bound c a hc ha hcs has hε.le hθ hsmall hC
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hsqe : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε.le
  have e1 : 2 * D ^ 2 * θ = Real.sqrt 2 * D * Real.sqrt ε := by
    rw [hθdef]
    field_simp
    nlinarith [hsq2]
  have e2 : ε / θ = Real.sqrt 2 * D * Real.sqrt ε := by
    rw [hθdef, div_div_eq_mul_div]
    field_simp
    nlinarith [hsqe]
  have : C + 2 * D * ε + 2 * D ^ 2 * θ + ε / θ =
      C + 2 * Real.sqrt 2 * D * Real.sqrt ε + 2 * D * ε := by
    rw [e1, e2]; ring
  linarith [h, this.le, this.ge]

open Lean in
run_cmd
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``final_algebra, ``pi_bound, ``pi_bound_sqrt] do
    let axioms ← collectAxioms decl
    for ax in axioms do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"

end InfoTheory.PaperProofs.QaryMiSecondOrder
