import InfoTheory.Problems.EntropyRegion
import InfoTheory.Solutions.EntropyRegionSupport.LTSStatement

/-!
# Bridge: our frozen `EntropyRegion.Statement` implies the ported `LTSMain`

The two formalizations of "`cl(Γ*_4)` is semialgebraic" differ only in presentation:

| | ours (`Problems/EntropyRegion.lean`, `Core/Entropy.lean`) | ported (`LTSStatement.lean`) |
|---|---|---|
| coordinates | all `Finset (Fin 4)` (16, incl. `∅`) | nonempty subsets (15) |
| entropy | `negPLogP p = -p log₂ p` (`0` for `p ≤ 0`) | `Real.negMulLog p / Real.log 2` |
| laws | `ProbDist (Fin 4 → Fin k)` | nonnegative `p` on `Fin 4 → Fin k` summing to `1` |
| closure | `∀ ε > 0, ∃` entropic `h'`, `∀ S, |h S - h' S| < ε` | `closure` in the product (sup) topology |
| semialgebraic | finite union of `{∀ j, 0 ≤ P i j}` (real coefficients) | finite union of `{P = 0, 0 < Q}` (`MvPolynomial`, real coefficients) |

Every entropic vector of ours has `h ∅ = 0`, so our set is the graph of the ported one under
the linear embedding `ext : ℝ^15 → ℝ^16` (`ext x ∅ = 0`). We prove
`x ∈ closure (entropicVectors 4) ↔ InAlmostEntropicCone 4 (ext x)` and pull the polynomial
description back along `ext`, splitting each `0 ≤ P` into `P = 0 ∨ 0 < P`.
-/

open scoped BigOperators

namespace InfoTheory.Solutions.EntropyRegionSupport

open InfoTheory InfoTheory.Problems.EntropyRegion

namespace LTSBridge

local notation "NE" => OMA.S_itp_entropy_region.NonemptySubset 4

/-- The linear embedding `ℝ^15 → ℝ^16` putting `0` in the `∅` coordinate. -/
noncomputable def ext (x : NE → ℝ) (T : Finset (Fin 4)) : ℝ :=
  if hT : T.Nonempty then x ⟨T, hT⟩ else 0

theorem negPLogP_eq {q : ℝ} (hq : 0 ≤ q) : negPLogP q = Real.negMulLog q / Real.log 2 := by
  unfold negPLogP log2
  split_ifs with h
  · have : q = 0 := le_antisymm h hq
    simp [this]
  · rw [Real.negMulLog]
    ring

/-- Our subset entropy of `P` is the ported `subsetEntropy` of its mass function. -/
theorem subsetEntropyVec_eq {k : ℕ} (P : ProbDist (Fin 4 → Fin k)) (S : Finset (Fin 4)) :
    subsetEntropyVec P S = OMA.S_itp_entropy_region.subsetEntropy P.pmf S := by
  classical
  unfold subsetEntropyVec shannonEntropy OMA.S_itp_entropy_region.subsetEntropy
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hm : (P.map (fun x (i : S) => x i.1)).pmf y =
      OMA.S_itp_entropy_region.marginalMass P.pmf S y := by
    unfold ProbDist.map OMA.S_itp_entropy_region.marginalMass
    dsimp only
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
  rw [hm]
  exact negPLogP_eq (by rw [← hm]; exact (P.map _).nonneg y)

theorem subsetEntropyVec_empty {k : ℕ} (P : ProbDist (Fin 4 → Fin k)) :
    subsetEntropyVec P ∅ = 0 := by
  classical
  unfold subsetEntropyVec shannonEntropy
  set Q := P.map (fun x (i : (∅ : Finset (Fin 4))) => x i.1)
  have hsub : Subsingleton ((∅ : Finset (Fin 4)) → Fin k) :=
    ⟨fun a b => funext fun i => absurd i.2 (Finset.notMem_empty _)⟩
  have h1 : ∀ b, Q.pmf b = 1 := by
    intro b
    have hs := Q.sum_one
    have huniv : (Finset.univ : Finset ((∅ : Finset (Fin 4)) → Fin k)) = {b} := by
      ext a
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim a b
    rwa [huniv, Finset.sum_singleton] at hs
  simp [h1, negPLogP, log2]

/-- Membership in the ported closure is our almost-entropic membership of `ext x`. -/
theorem mem_closure_iff (x : NE → ℝ) :
    x ∈ closure (OMA.S_itp_entropy_region.entropicVectors 4) ↔
      InAlmostEntropicCone 4 (ext x) := by
  rw [Metric.mem_closure_iff]
  constructor
  · intro hx ε hε
    obtain ⟨y, ⟨k, p, hp0, hp1, hy⟩, hxy⟩ := hx ε hε
    let P : ProbDist (Fin 4 → Fin k) := ⟨p, hp0, hp1⟩
    refine ⟨subsetEntropyVec P, ⟨k, P, fun _ => rfl⟩, fun T => ?_⟩
    by_cases hT : T.Nonempty
    · have hle := dist_le_pi_dist x y ⟨T, hT⟩
      rw [Real.dist_eq, hy] at hle
      simp only [ext, dif_pos hT]
      rw [subsetEntropyVec_eq]
      exact lt_of_le_of_lt hle hxy
    · rw [Finset.not_nonempty_iff_eq_empty] at hT
      subst hT
      simp [ext, subsetEntropyVec_empty, hε]
  · intro hx ε hε
    obtain ⟨h', ⟨k, P, hP⟩, hclose⟩ := hx (ε / 2) (by linarith)
    refine ⟨fun S => h' S.1, ⟨k, P.pmf, P.nonneg, P.sum_one, fun S => ?_⟩, ?_⟩
    · show h' S.1 = _
      rw [hP, subsetEntropyVec_eq]
    · have hε2 : (0 : ℝ) ≤ ε / 2 := by linarith
      refine lt_of_le_of_lt ((dist_pi_le_iff hε2).2 fun S => ?_) (by linarith)
      have := hclose S.1
      simp only [ext, dif_pos S.2] at this
      rw [Real.dist_eq]
      exact this.le

/-- Polynomial for the `A`-coordinate of `ext`. -/
noncomputable def extPoly (A : Finset (Fin 4)) : MvPolynomial NE ℝ :=
  if hA : A.Nonempty then MvPolynomial.X ⟨A, hA⟩ else 0

theorem eval_extPoly (x : NE → ℝ) (A : Finset (Fin 4)) :
    MvPolynomial.eval x (extPoly A) = ext x A := by
  unfold extPoly ext
  split_ifs <;> simp

/-- The bridge: our frozen statement implies the ported one. -/
theorem statement_imp_LTSMain : Statement → OMA.S_itp_entropy_region.LTSMain := by
  classical
  rintro ⟨m, k, P, hpoly, hmem⟩
  choose d coeff hP using hpoly
  -- Pull each polynomial back along `ext`.
  let mvP : Fin m → Fin k → MvPolynomial NE ℝ := fun i j =>
    ∑ e : Finset (Fin 4) → Fin (d i j + 1),
      MvPolynomial.C (coeff i j e) * ∏ A : Finset (Fin 4), (extPoly A) ^ (e A).1
  have heval : ∀ i j x, MvPolynomial.eval x (mvP i j) = P i j (ext x) := by
    intro i j x
    simp only [mvP, hP i j, map_sum, map_mul, map_prod, map_pow, MvPolynomial.eval_C,
      eval_extPoly]
  have hiff : ∀ x : NE → ℝ, x ∈ closure (OMA.S_itp_entropy_region.entropicVectors 4) ↔
      ∃ i : Fin m, ∀ j : Fin k, 0 ≤ MvPolynomial.eval x (mvP i j) := by
    intro x
    rw [mem_closure_iff]
    have := hmem (ext x)
    simp only [Set.mem_setOf_eq] at this
    rw [this]
    simp only [heval]
  -- Split each `0 ≤ Q` into `Q = 0 ∨ 0 < Q`, indexed by a sign pattern `c`.
  let e := Fintype.equivFin (Fin m × (Fin k → Bool))
  refine ⟨Fintype.card (Fin m × (Fin k → Bool)), fun _ => k, fun _ => k,
    fun t j => if (e.symm t).2 j then mvP (e.symm t).1 j else 0,
    fun t j => if (e.symm t).2 j then 1 else mvP (e.symm t).1 j, ?_⟩
  ext x
  rw [hiff, Set.mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    let c : Fin k → Bool := fun j => decide (MvPolynomial.eval x (mvP i j) = 0)
    refine ⟨e (i, c), ?_, ?_⟩
    · intro j
      simp only [Equiv.symm_apply_apply]
      by_cases hc : c j = true
      · rw [if_pos hc]; simpa [c] using hc
      · rw [if_neg hc]; simp
    · intro j
      simp only [Equiv.symm_apply_apply]
      by_cases hc : c j = true
      · rw [if_pos hc, map_one]; exact one_pos
      · rw [if_neg hc]
        have hne : MvPolynomial.eval x (mvP i j) ≠ 0 := by simpa [c] using hc
        exact lt_of_le_of_ne (hi j) (Ne.symm hne)
  · rintro ⟨t, heq, hlt⟩
    refine ⟨(e.symm t).1, fun j => ?_⟩
    have h1 := heq j
    have h2 := hlt j
    by_cases hc : (e.symm t).2 j = true
    · simp only [if_pos hc] at h1
      exact h1.ge
    · simp only [if_neg hc] at h2
      exact h2.le

end LTSBridge

end InfoTheory.Solutions.EntropyRegionSupport
