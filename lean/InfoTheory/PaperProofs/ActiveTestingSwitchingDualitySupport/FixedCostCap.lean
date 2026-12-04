module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.CanonicalEpochCoordinates
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

variable {A : Type*} [DecidableEq A]

/-- Number of pulls of a specified action on selected sample indices. -/
def fixedPullCount (act : ℕ → A) (select : ℕ → Bool) (a : A) (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range n, if select k = true ∧ act k = a then 1 else 0

theorem fixedPullCount_le_total (act : ℕ → A) (select : ℕ → Bool) (a : A) (n : ℕ) :
    fixedPullCount act select a n ≤ fixedPullCount act (fun _ => true) a n := by
  apply Finset.sum_le_sum
  intro k _
  cases hs : select k <;> by_cases hk : act k = a <;> simp [hs,hk]

/-- Every non-probe, non-core-cleanup pull is taken while its own coordinate
is positive. The last such pull bounds the entire selected count. -/
theorem fixed_noncleanup_count_bound (act : ℕ → A) (select probe : ℕ → Bool) (a : A)
    (N : ℕ) (x Lthr εL B : ℝ) (θ U : ℕ → ℝ)
    (hθ : ∀ n < N, θ n = x*Lthr - fixedPullCount act (fun _ => true) a n + U n)
    (hU : ∀ n < N, U n ≤ εL)
    (hProbe : ∀ n < N, probe n = true → (fixedPullCount act (fun _ => true) a (n+1) : ℝ) ≤ B)
    (hPos : ∀ n < N, probe n = false → select n = true → act n = a → 0 < θ n)
    (hB : 0 ≤ B) :
    (fixedPullCount act select a N : ℝ) ≤ max B (x*Lthr+εL+1) := by
  have hAux : ∀ n ≤ N, (fixedPullCount act select a n : ℝ) ≤ max B (x*Lthr+εL+1) := by
    intro n
    induction n with
    | zero =>
      intro _
      simpa [fixedPullCount] using hB.trans (le_max_left B (x*Lthr+εL+1))
    | succ n ih =>
      intro hn
      have hnN := Nat.lt_of_succ_le hn
      by_cases hh : select n = true ∧ act n = a
      · cases hp : probe n with
        | true =>
          exact (Nat.cast_le.mpr (fixedPullCount_le_total act select a (n+1))).trans
            ((hProbe n hnN hp).trans (le_max_left _ _))
        | false =>
          have hPos' := hPos n hnN hp hh.1 hh.2
          have hθ' := hθ n hnN
          have hUn := hU n hnN
          have hCount : (fixedPullCount act select a n : ℝ) ≤
              (fixedPullCount act (fun _ => true) a n : ℝ) :=
            Nat.cast_le.mpr (fixedPullCount_le_total act select a n)
          have he : fixedPullCount act select a (n+1) = fixedPullCount act select a n+1 := by
            unfold fixedPullCount
            rw [Finset.sum_range_succ, if_pos hh]
          rw [he, Nat.cast_add, Nat.cast_one]
          exact (show (fixedPullCount act select a n:ℝ)+1 ≤ x*Lthr+εL+1 by linarith).trans
            (le_max_right _ _)
      · have he : fixedPullCount act select a (n+1) = fixedPullCount act select a n := by
          unfold fixedPullCount
          rw [Finset.sum_range_succ, if_neg hh, add_zero]
        rw [he]
        exact ih (Nat.le_of_succ_le hn)
  exact hAux N le_rfl

/-- At a boundary of the cleanup cycles, the centered error differs by
at most twice its bound from the error at entry. This bounds the number
of fully completed cycles before the check allows stopping. -/
theorem fixed_cleanup_cycle_count {I : Type*} (entry U₀ : I → ℝ)
    (U θ : ℕ → I → ℝ) (εL M : ℝ) (N : ℕ)
    (hEntry : ∀ a, entry a ≤ M) (hU₀ : ∀ a, |U₀ a| ≤ εL)
    (hU : ∀ n < N, ∀ a, |U n a| ≤ εL)
    (hDrift : ∀ n < N, ∀ a, θ n a = entry a - (n:ℝ) + (U n a-U₀ a))
    (hContinue : ∀ n < N, ∃ a, 0 < θ n a) :
    N = 0 ∨ (N:ℝ) ≤ M+2*εL+1 := by
  by_cases hz : N = 0
  · exact Or.inl hz
  · refine Or.inr ?_
    let n := N-1
    have hn : n < N := by omega
    have hN : n+1 = N := by omega
    obtain ⟨a,ha⟩ := hContinue n hn
    have hδ : U n a-U₀ a ≤ 2*εL := by
      linarith [(abs_le.mp (hU n hn a)).2,(abs_le.mp (hU₀ a)).1]
    have hh := hDrift n hn a
    rw [← hN, Nat.cast_add, Nat.cast_one]
    linarith [hEntry a]

/-- Once the final coordinate is nonpositive, the positive-drift count
formula forces the corresponding sample count above its target minus
the centered-error allowance. -/
theorem fixed_terminal_count_lower (x Lthr εL θ U : ℝ) (N : ℕ)
    (hθ : θ = x*Lthr-(N:ℝ)+U) (hClear : θ ≤ 0) (hU : -εL ≤ U) :
    x*Lthr-εL ≤ (N:ℝ) := by
  linarith

/-- At the terminal check an inactive rival's strict primal slack absorbs
both the centered likelihood error and the individual count errors. -/
theorem fixed_inactive_likelihood_threshold {I : Type*} [Fintype I]
    (D x : I → ℝ) (N : I → ℕ) (Lthr εL V slack : ℝ)
    (hD : ∀ a, 0 ≤ D a) (hCount : ∀ a, x a*Lthr-εL ≤ (N a:ℝ))
    (hSlack : 1+slack ≤ ∑ a, D a*x a) (hL : 0 ≤ Lthr)
    (hErr : εL*(1+∑ a, D a) ≤ Lthr*slack) (hV : -εL ≤ V) :
    Lthr ≤ ∑ a, D a*(N a : ℝ)+V := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun a _ =>
    mul_le_mul_of_nonneg_left (hCount a) (hD a)
  have he : (∑ a, D a*(x a*Lthr-εL)) =
      (∑ a, D a*x a)*Lthr-εL*∑ a, D a := by
    simp_rw [mul_sub, ← mul_assoc]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, mul_comm εL]
  rw [he] at h
  have hs := mul_le_mul_of_nonneg_right hSlack hL
  nlinarith only [h,hErr,hV,hs]

/-- The nonnegative reverse coordinate transform converts the final
nonpositive canonical coordinates to all active likelihood thresholds. -/
theorem fixed_active_likelihood_threshold {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (D : I → J → ℝ) (B : I → J → ℝ) (θ : I → ℝ) (Z : J → ℝ) (Lthr : ℝ)
    (hD : ∀ a j, 0 ≤ D a j)
    (hInv : ∀ j k, ∑ a, D a j*B a k = if j=k then 1 else 0)
    (hθ : ∀ a, θ a = ∑ j, B a j*(Lthr-Z j)) (hClear : ∀ a, θ a ≤ 0) (j : J) :
    Lthr ≤ Z j := by
  have hp : (∑ a, D a j*θ a) ≤ 0 :=
    Finset.sum_nonpos fun a _ => mul_nonpos_of_nonneg_of_nonpos (hD a j) (hClear a)
  have he : (∑ a, D a j*θ a) = Lthr-Z j := calc
    _ = ∑ a, ∑ k, D a j*(B a k*(Lthr-Z k)) := by simp [hθ, Finset.mul_sum]
    _ = ∑ k, ∑ a, D a j*(B a k*(Lthr-Z k)) := Finset.sum_comm
    _ = ∑ k, (∑ a, D a j*B a k)*(Lthr-Z k) := by simp only [Finset.sum_mul,mul_assoc]
    _ = _ := by simp [hInv]
  rw [he,sub_nonpos] at hp
  exact hp

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
