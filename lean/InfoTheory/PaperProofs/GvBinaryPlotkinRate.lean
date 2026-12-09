import InfoTheory.Known.Coding
import InfoTheory.Problems.GilbertVarshamovBinary
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Asymptotic Plotkin bound on the frozen binary rate object

For the exact objects of `InfoTheory.Problems.GilbertVarshamovBinary.Statement`
(`maxCodeSize 2 n d` and `asymptoticCodeRate 2 δ`) we prove:

* `sum_dist_le_of_agree`: if the words of a binary family `F` agree outside a coordinate set
  `T`, then `∑_{x,y ∈ F} d(x,y) ≤ |T| |F|² / 2` (Plotkin's column count).
* `card_le_two_mul_of_agree`: a binary code of minimum distance `d ≥ 1` whose words agree
  outside a set of at most `2d - 1` coordinates has at most `2d` words.
* `maxCodeSize_le_plotkin`: `A_2(n, d) ≤ 2^(n - (2d - 1)) · 2d` for `1 ≤ d`, `2d - 1 ≤ n`
  (Plotkin bound after shortening; MacWilliams–Sloane Ch. 2 §2 and Ch. 17 §7).
* `asymptoticCodeRate_two_le_one_sub_two_mul`: `R_2(δ) ≤ 1 - 2δ` for `0 < δ ≤ 1/2`.
* `gv_plotkin_sandwich`: `1 - h(δ) ≤ R_2(δ) ≤ 1 - 2δ < 1 - δ` on `(0, 1/2)`.

This sharpens the Singleton-type upper half of the certificate sandwich
`1 - h(δ) ≤ R_2(δ) ≤ 1 - δ`. It is a textbook bound; nothing here decides the open
`Statement`.
-/

open scoped BigOperators Classical
open Finset

namespace InfoTheory.PaperProofs.GvBinaryPlotkinRate

open InfoTheory InfoTheory.Known

/-- Hamming distance as a sum of coordinate disagreement indicators. -/
theorem hammingDistVec_eq_sum {n : ℕ} (x y : Fin n → Fin 2) :
    (hammingDistVec x y : ℝ) = ∑ k : Fin n, if x k = y k then (0 : ℝ) else 1 := by
  unfold hammingDistVec
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : x k = y k <;> simp [h]

/-- One column contributes at most `|F|²/2` disagreeing ordered pairs. -/
theorem column_le {n : ℕ} (F : Finset (Fin n → Fin 2)) (k : Fin n) :
    (∑ x ∈ F, ∑ y ∈ F, if x k = y k then (0 : ℝ) else 1) ≤ (F.card : ℝ) ^ 2 / 2 := by
  let a (x : Fin n → Fin 2) : ℝ := ((x k : ℕ) : ℝ)
  have h01 : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  have hform (x y : Fin n → Fin 2) : (if x k = y k then (0 : ℝ) else 1) =
      a x * (1 - a y) + (1 - a x) * a y := by
    rcases h01 (x k) with h1 | h1 <;> rcases h01 (y k) with h2 | h2 <;>
      simp [a, h1, h2]
  simp_rw [hform, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  nlinarith [sq_nonneg ((F.card : ℝ) - 2 * ∑ i ∈ F, a i)]

/-- **Plotkin column count.** If all words of `F` agree outside `T`, then the sum of all
ordered pairwise distances is at most `|T| |F|² / 2`. -/
theorem sum_dist_le_of_agree {n : ℕ} (F : Finset (Fin n → Fin 2)) (T : Finset (Fin n))
    (hT : ∀ x ∈ F, ∀ y ∈ F, ∀ k, k ∉ T → x k = y k) :
    (∑ x ∈ F, ∑ y ∈ F, (hammingDistVec x y : ℝ)) ≤ T.card * (F.card : ℝ) ^ 2 / 2 := by
  simp_rw [hammingDistVec_eq_sum]
  rw [show (∑ x ∈ F, ∑ y ∈ F, ∑ k : Fin n, if x k = y k then (0 : ℝ) else 1) =
      ∑ k : Fin n, ∑ x ∈ F, ∑ y ∈ F, if x k = y k then (0 : ℝ) else 1 by
    simp_rw [Finset.sum_comm (s := F) (t := (Finset.univ : Finset (Fin n)))]]
  rw [← Finset.sum_subset (Finset.subset_univ T)]
  · calc (∑ k ∈ T, ∑ x ∈ F, ∑ y ∈ F, if x k = y k then (0 : ℝ) else 1)
          ≤ ∑ _k ∈ T, (F.card : ℝ) ^ 2 / 2 := Finset.sum_le_sum fun k _ => column_le F k
      _ = T.card * (F.card : ℝ) ^ 2 / 2 := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  · intro k _ hk
    apply Finset.sum_eq_zero
    intro x hx
    apply Finset.sum_eq_zero
    intro y hy
    simp [hT x hx y hy k hk]

/-- **Plotkin bound on a support of size `2d - 1`.** A binary code of minimum distance
`d ≥ 1` whose words agree outside a set `T` with `|T| + 1 ≤ 2d` has at most `2d` words. -/
theorem card_le_two_mul_of_agree {n d : ℕ} (F : Finset (Fin n → Fin 2)) (T : Finset (Fin n))
    (hF : IsCode 2 n d F) (hT : ∀ x ∈ F, ∀ y ∈ F, ∀ k, k ∉ T → x k = y k)
    (hTd : T.card + 1 ≤ 2 * d) : F.card ≤ 2 * d := by
  have hup := sum_dist_le_of_agree F T hT
  set M : ℝ := ((F.card : ℕ) : ℝ) with hM
  have hrow : ∀ x ∈ F, ((F.card - 1 : ℕ) : ℝ) * d ≤ ∑ y ∈ F, (hammingDistVec x y : ℝ) := by
    intro x hx
    rw [← Finset.sum_erase_add F _ hx, hammingDistVec_self, Nat.cast_zero, add_zero]
    have := Finset.card_nsmul_le_sum (F.erase x) (fun y => (hammingDistVec x y : ℝ)) (d : ℝ)
      (fun y hy => by
        have hy' := Finset.mem_erase.mp hy
        exact_mod_cast hF x hx y hy'.2 (Ne.symm hy'.1))
    rw [nsmul_eq_mul, Finset.card_erase_of_mem hx] at this
    exact this
  have hlow : M * (((F.card - 1 : ℕ) : ℝ) * d) ≤
      ∑ x ∈ F, ∑ y ∈ F, (hammingDistVec x y : ℝ) := by
    have := Finset.card_nsmul_le_sum F (fun x => ∑ y ∈ F, (hammingDistVec x y : ℝ)) _ hrow
    rwa [nsmul_eq_mul] at this
  rcases Nat.eq_zero_or_pos F.card with h0 | hpos
  · omega
  have hcast : ((F.card - 1 : ℕ) : ℝ) = M - 1 := by
    rw [Nat.cast_sub hpos, Nat.cast_one]
  rw [hcast] at hlow
  have hT' : (T.card : ℝ) + 1 ≤ 2 * d := by exact_mod_cast hTd
  have hMpos : (0 : ℝ) < M := by rw [hM]; exact_mod_cast hpos
  have hT0 : (0 : ℝ) ≤ T.card := by positivity
  have key : M * ((M - 1) * d) ≤ M * (T.card * M / 2) := by
    calc M * ((M - 1) * d) ≤ _ := hlow
      _ ≤ T.card * M ^ 2 / 2 := hup
      _ = M * (T.card * M / 2) := by ring
  have key2 : (M - 1) * d ≤ T.card * M / 2 := le_of_mul_le_mul_left key hMpos
  have : M ≤ 2 * d := by nlinarith
  rw [hM] at this
  exact_mod_cast this

/-- **Plotkin bound after shortening.** `A_2(n, d) ≤ 2^(n - (2d - 1)) · 2d` whenever
`1 ≤ d` and `2d - 1 ≤ n`. -/
theorem maxCodeSize_le_plotkin {n d : ℕ} (hd : 1 ≤ d) (hdn : 2 * d - 1 ≤ n) :
    maxCodeSize 2 n d ≤ 2 ^ (n - (2 * d - 1)) * (2 * d) := by
  obtain ⟨C, hC, hc⟩ := exists_code_card_eq_maxCodeSize 2 n d
  set p := n - (2 * d - 1) with hp
  let π : (Fin n → Fin 2) → (Fin p → Fin 2) := fun x i => x ⟨i.val, by omega⟩
  let T : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => p ≤ i.val)
  have hTcard : T.card = 2 * d - 1 := by
    rw [card_filter_le_val n p]; omega
  have hfib : ∀ b : Fin p → Fin 2, (C.filter (fun x => π x = b)).card ≤ 2 * d := by
    intro b
    apply card_le_two_mul_of_agree _ T
    · intro x hx y hy hxy
      exact hC x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hxy
    · intro x hx y hy k hk
      have hkp : k.val < p := by
        by_contra h
        exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
      have h1 := congrFun ((Finset.mem_filter.mp hx).2) ⟨k.val, hkp⟩
      have h2 := congrFun ((Finset.mem_filter.mp hy).2) ⟨k.val, hkp⟩
      simpa [π] using h1.trans h2.symm
    · omega
  rw [← hc, Finset.card_eq_sum_card_fiberwise (f := π) (t := Finset.univ)
    (fun x _ => Finset.mem_coe.mpr (Finset.mem_univ _))]
  calc (∑ b ∈ (Finset.univ : Finset (Fin p → Fin 2)), (C.filter (fun x => π x = b)).card)
        ≤ ∑ _b ∈ (Finset.univ : Finset (Fin p → Fin 2)), 2 * d :=
          Finset.sum_le_sum fun b _ => hfib b
    _ = 2 ^ p * (2 * d) := by simp

/-- `log x ≤ 2 √x` for `x > 0`. -/
theorem log_le_two_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 := Real.log_le_sub_one_of_pos hs
  rw [Real.log_sqrt hx.le] at h1
  linarith

/-- Per-blocklength Plotkin estimate on the normalised rate term:
`(1/n) log₂ A_2(n, ⌈δn⌉) ≤ 1 - 2δ + 8/√n` for `0 < δ ≤ 1/2`, `n ≥ 1`. -/
theorem plotkin_term_le {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1 / 2) {n : ℕ} (hn : 1 ≤ n) :
    (Real.log (maxCodeSize 2 n (Nat.ceil (δ * (n : ℝ))) : ℝ) / Real.log 2) / (n : ℝ)
      ≤ 1 - 2 * δ + 8 / Real.sqrt n := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  set d := Nat.ceil (δ * (n : ℝ)) with hd
  have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  have hdlt : (d : ℝ) < δ * n + 1 := Nat.ceil_lt_add_one (by positivity)
  have hdge : δ * n ≤ d := Nat.le_ceil _
  have h2dn : 2 * d - 1 ≤ n := by
    have : (2 * d : ℝ) < n + 2 := by nlinarith
    have : 2 * d < n + 2 := by exact_mod_cast this
    omega
  have hP := maxCodeSize_le_plotkin hd1 h2dn
  have hA1 := one_le_maxCodeSize (q := 2) (by norm_num) n d
  have hlog : Real.log (maxCodeSize 2 n d : ℝ) ≤
      ((n - (2 * d - 1) : ℕ) : ℝ) * Real.log 2 + Real.log (2 * d) := by
    rw [← Real.log_pow, ← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (by exact_mod_cast hA1) (by exact_mod_cast hP)
  have hcast : ((n - (2 * d - 1) : ℕ) : ℝ) = n - 2 * d + 1 := by
    rw [Nat.cast_sub h2dn, Nat.cast_sub (by omega)]; push_cast; ring
  rw [hcast] at hlog
  -- `log (2d) ≤ 2 √(2d) ≤ 2 √(4n) = 4 √n`
  have h2d4n : (2 * d : ℝ) ≤ 4 * n := by
    have : d ≤ n := by omega
    have : (d : ℝ) ≤ n := by exact_mod_cast this
    linarith
  have hsq : Real.sqrt (4 * n) = 2 * Real.sqrt n := by
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hlog2d : Real.log (2 * d) ≤ 4 * Real.sqrt n := by
    have := log_le_two_sqrt (x := 2 * d) (by positivity)
    have h2 : Real.sqrt (2 * d) ≤ Real.sqrt (4 * n) := Real.sqrt_le_sqrt h2d4n
    rw [hsq] at h2; linarith
  have hsn : 1 ≤ Real.sqrt n := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have hsnpos : 0 < Real.sqrt n := by linarith
  rw [div_le_iff₀ hnpos, div_le_iff₀ hl2]
  -- target: log A ≤ (1 - 2δ + 8/√n) * n * log 2
  have hdiv : 8 / Real.sqrt n * n = 8 * Real.sqrt n := by
    rw [div_mul_eq_mul_div, div_eq_iff hsnpos.ne', mul_assoc, Real.mul_self_sqrt hnpos.le]
  have hexp : (1 - 2 * δ + 8 / Real.sqrt n) * n * Real.log 2 =
      (n - 2 * δ * n) * Real.log 2 + 8 * Real.sqrt n * Real.log 2 := by
    rw [add_mul, add_mul, hdiv]; ring
  rw [hexp]
  have hA : (n - 2 * (d : ℝ) + 1) * Real.log 2 ≤ (n - 2 * δ * n) * Real.log 2 + Real.log 2 := by
    nlinarith
  have hB : Real.log 2 + 4 * Real.sqrt n ≤ 8 * Real.sqrt n * Real.log 2 := by
    nlinarith [Real.log_two_lt_d9, Real.log_two_gt_d9]
  linarith

/-- The set in the `sInf` defining `R_2(δ)` is bounded below by `0`. -/
theorem rate_set_bddBelow (δ : ℝ) : BddBelow {r : ℝ | ∃ N : ℕ, ∀ n ≥ N,
    (Real.log (maxCodeSize 2 n (Nat.ceil (δ * (n : ℝ))) : ℝ) / Real.log ((2 : ℕ) : ℝ)) / (n : ℝ)
      ≤ r} := by
  refine ⟨0, ?_⟩
  rintro r ⟨N, hN⟩
  have := hN N le_rfl
  have h0 := (binary_rate_term_mem_Icc N (Nat.ceil (δ * (N : ℝ)))).1
  push_cast at this
  linarith

/-- **Asymptotic Plotkin bound** on the frozen object: `R_2(δ) ≤ 1 - 2δ` for `0 < δ ≤ 1/2`. -/
theorem asymptoticCodeRate_two_le_one_sub_two_mul {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1 / 2) :
    asymptoticCodeRate 2 δ ≤ 1 - 2 * δ := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨N, hN⟩ := exists_nat_gt ((8 / ε) ^ 2)
  unfold asymptoticCodeRate
  refine csInf_le (rate_set_bddBelow δ) ⟨N + 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have := plotkin_term_le h0 h1 hn1
  have hnN : (8 / ε) ^ 2 ≤ (n : ℝ) := by
    have : (N : ℝ) ≤ n := by exact_mod_cast (by omega : N ≤ n)
    linarith
  have hsq : 8 / ε ≤ Real.sqrt n := Real.le_sqrt_of_sq_le hnN
  have hsqpos : 0 < Real.sqrt n := lt_of_lt_of_le (by positivity) hsq
  have h6 : 8 / Real.sqrt n ≤ ε := by
    rw [div_le_iff₀ hsqpos]
    rw [div_le_iff₀ hε] at hsq
    linarith
  push_cast
  linarith

/-- **Sandwich.** For `δ ∈ (0, 1/2)`: `1 - h(δ) ≤ R_2(δ) ≤ 1 - 2δ`, and the Plotkin value
`1 - 2δ` is strictly below the Singleton value `1 - δ`. -/
theorem gv_plotkin_sandwich {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 2) :
    gilbertVarshamov δ ≤ asymptoticCodeRate 2 δ ∧ asymptoticCodeRate 2 δ ≤ 1 - 2 * δ ∧
      1 - 2 * δ < 1 - δ :=
  ⟨gilbertVarshamov_le_asymptoticCodeRate h0 h1,
    asymptoticCodeRate_two_le_one_sub_two_mul h0 h1.le, by linarith⟩

/-- Restatement: the frozen `Statement` is equivalent to `R_2(δ) ≤ 1 - h(δ)` on `(0, 1/2)`,
and every value it could take lies in `[1 - h(δ), 1 - 2δ]`. -/
theorem statement_iff_le :
    InfoTheory.Problems.GilbertVarshamovBinary.Statement ↔
      ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → asymptoticCodeRate 2 δ ≤ gilbertVarshamov δ := by
  constructor
  · intro h δ h0 h1; exact (h δ h0 h1).le
  · intro h δ h0 h1
    exact le_antisymm (h δ h0 h1) (gilbertVarshamov_le_asymptoticCodeRate h0 h1)

run_cmd do
  for result in #[``sum_dist_le_of_agree, ``card_le_two_mul_of_agree, ``maxCodeSize_le_plotkin,
      ``plotkin_term_le, ``asymptoticCodeRate_two_le_one_sub_two_mul, ``gv_plotkin_sandwich,
      ``statement_iff_le] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.GvBinaryPlotkinRate
