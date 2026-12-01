import InfoTheory.Problems.KornerMartonModuloSum
import InfoTheory.Known

/-!
# Certificate for `InfoTheory.Problems.KornerMartonModuloSum`

The frozen statement asks whether the minimum achievable sum-rate
`R_sum*(P) = moduloSumMinSumRate P` for lossless distributed computation of `X ⊕ Y` over a
binary 2-DMS `P` is algorithmically computable from rational weights `w`.

## Certified (about exactly these objects)
* `isModuloSumAchievable_one_one` — uncoded transmission achieves `(R₁, R₂) = (1, 1)` with zero
  error for every binary source `P`, so the `sInf` set is nonempty and contains `2`.
* `moduloSumMinSumRate_nonneg`, `moduloSumMinSumRate_le_two` — `0 ≤ R_sum*(P) ≤ 2` for every
  binary source `P`, certifying that `moduloSumMinSumRate P` is a genuine infimum (not a junk
  value of `Real.sInf`).
* `moduloSumMinSumRate_eq_zero_of_diag` — when `P(false, true) = P(true, false) = 0` (`X = Y`
  almost surely, so `X ⊕ Y = false`), `(0, 0)` is achievable with zero error and `R_sum*(P) = 0`.
* `instance_bounds` — for every rational instance `binSourceOfWeights w hw` quantified in
  `Statement`, `0 ≤ R_sum* ≤ 2`.
-/

open scoped BigOperators

namespace InfoTheory.Known.Certificates.KornerMartonModuloSum

open InfoTheory InfoTheory.Problems.KornerMartonModuloSum

/-- Uncoded transmission achieves `(R₁, R₂) = (1, 1)` with zero error for any binary 2-DMS `P`. -/
theorem isModuloSumAchievable_one_one (P : ProbDist (Bool × Bool)) :
    IsModuloSumAchievable P 1 1 := by
  refine ⟨by norm_num, by norm_num, fun ε hε => ⟨0, fun n _ => ?_⟩⟩
  set M := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (1 + ε)))) with hM
  have h2n_le : (2 ^ n : ℕ) ≤ M := by
    have hpow : ((2 ^ n : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (1 + ε)) := by
      have h1 : ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ (n : ℝ) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
      rw [h1]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith
    have hfloor : 2 ^ n ≤ Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (1 + ε))) :=
      Nat.le_floor hpow
    exact le_trans hfloor (le_max_right _ _)
  have hcard : Fintype.card (Fin n → Bool) = 2 ^ n := by simp
  let e : (Fin n → Bool) ≃ Fin (2 ^ n) := Fintype.equivFinOfCardEq hcard
  let emb : Fin (2 ^ n) → Fin M := fun k => ⟨k.1, lt_of_lt_of_le k.2 h2n_le⟩
  have hMpos : 0 < M := lt_of_lt_of_le (Nat.two_pow_pos n) h2n_le
  let enc : (Fin n → Bool) → Fin M := fun x => emb (e x)
  let invM : Fin M → (Fin n → Bool) := fun k =>
    if hk : k.1 < 2 ^ n then e.symm ⟨k.1, hk⟩ else fun _ => false
  let dec : Fin M × Fin M → Fin n → Bool := fun p i => xor (invM p.1 i) (invM p.2 i)
  refine ⟨enc, enc, dec, ?_⟩
  have hinv : ∀ x : Fin n → Bool, invM (enc x) = x := by
    intro x
    have hk : (enc x).1 < 2 ^ n := (e x).2
    simp [invM, enc, emb, hk]
  have herr : moduloSumError P n M M enc enc dec = 0 := by
    unfold moduloSumError
    refine Finset.sum_eq_zero fun s _ => ?_
    have hdec : dec (enc (fun i => (s i).1), enc (fun i => (s i).2)) =
        (fun i => xor (s i).1 (s i).2) := by
      funext i
      simp [dec, hinv]
    simp [hdec]
  rw [herr]
  exact hε.le

theorem moduloSumSet_nonempty (P : ProbDist (Bool × Bool)) :
    ({ S : ℝ | ∃ R₁ R₂ : ℝ, R₁ + R₂ = S ∧ IsModuloSumAchievable P R₁ R₂ }).Nonempty :=
  ⟨2, 1, 1, by norm_num, isModuloSumAchievable_one_one P⟩

theorem moduloSumSet_bddBelow (P : ProbDist (Bool × Bool)) :
    BddBelow { S : ℝ | ∃ R₁ R₂ : ℝ, R₁ + R₂ = S ∧ IsModuloSumAchievable P R₁ R₂ } := by
  refine ⟨0, fun S hS => ?_⟩
  rcases hS with ⟨R₁, R₂, rfl, h1, h2, _⟩
  linarith

theorem moduloSumMinSumRate_nonneg (P : ProbDist (Bool × Bool)) :
    0 ≤ moduloSumMinSumRate P :=
  le_csInf (moduloSumSet_nonempty P) fun _ ⟨R₁, R₂, hEq, h1, h2, _⟩ => by linarith

theorem moduloSumMinSumRate_le_two (P : ProbDist (Bool × Bool)) :
    moduloSumMinSumRate P ≤ 2 :=
  csInf_le (moduloSumSet_bddBelow P) ⟨1, 1, by norm_num, isModuloSumAchievable_one_one P⟩

/-- If `X = Y` almost surely, `(0, 0)` is achievable with zero error and `R_sum*(P) = 0`. -/
theorem moduloSumMinSumRate_eq_zero_of_diag (P : ProbDist (Bool × Bool))
    (hft : P.pmf (false, true) = 0) (htf : P.pmf (true, false) = 0) :
    moduloSumMinSumRate P = 0 := by
  have h00 : IsModuloSumAchievable P 0 0 := by
    refine ⟨le_rfl, le_rfl, fun ε hε => ⟨0, fun n _ => ?_⟩⟩
    set M := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (0 + ε))))
    have hMpos : 0 < M := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
    refine ⟨fun _ => ⟨0, hMpos⟩, fun _ => ⟨0, hMpos⟩, fun _ _ => false, ?_⟩
    have herr : moduloSumError P n M M (fun _ => ⟨0, hMpos⟩) (fun _ => ⟨0, hMpos⟩)
        (fun _ _ => false) = 0 := by
      unfold moduloSumError
      refine Finset.sum_eq_zero fun s _ => ?_
      by_cases hxor : (fun _ : Fin n => false) = (fun i => xor (s i).1 (s i).2)
      · simp [hxor]
      · have hex : ∃ i : Fin n, xor (s i).1 (s i).2 = true := by
          by_contra hall
          push Not at hall
          apply hxor
          funext i
          cases hsi : xor (s i).1 (s i).2
          · rfl
          · exact absurd hsi (hall i)
        rcases hex with ⟨i, hi⟩
        have hzero : P.pmf (s i) = 0 := by
          rcases hpair : s i with ⟨a, b⟩
          rw [hpair] at hi
          cases a <;> cases b <;> simp at hi
          · exact hft
          · exact htf
        have hprod : (∏ j : Fin n, P.pmf (s j)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) hzero
        simp [hprod]
    rw [herr]
    exact hε.le
  exact le_antisymm
    (csInf_le (moduloSumSet_bddBelow P) ⟨0, 0, by norm_num, h00⟩)
    (moduloSumMinSumRate_nonneg P)

/-- Bounds for every rational instance quantified in `Statement`. -/
theorem instance_bounds (w : Bool → Bool → ℕ) (hw : 0 < ∑ x : Bool, ∑ y : Bool, w x y) :
    0 ≤ moduloSumMinSumRate (binSourceOfWeights w hw) ∧
      moduloSumMinSumRate (binSourceOfWeights w hw) ≤ 2 :=
  ⟨moduloSumMinSumRate_nonneg _, moduloSumMinSumRate_le_two _⟩

end InfoTheory.Known.Certificates.KornerMartonModuloSum
