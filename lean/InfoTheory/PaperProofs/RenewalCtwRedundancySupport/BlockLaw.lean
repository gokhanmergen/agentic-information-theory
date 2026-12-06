import Mathlib.Analysis.PSeries
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Equilibrium renewal blocks via the stationary forward-recurrence chain. -/

namespace InfoTheory.PaperProofs.RenewalCtwRedundancy

open scoped ENNReal

abbrev Word (n : ℕ) := Fin n → Bool

/-- The gap law is indexed from zero: mass at `i` is the probability of a gap of length `i+1`. -/
noncomputable def gapTail (gap : PMF ℕ) (k : ℕ) : ℝ≥0∞ :=
  ∑' i : ℕ, gap (i + k)

noncomputable def meanGap (gap : PMF ℕ) : ℝ≥0∞ :=
  ∑' k : ℕ, gapTail gap k

/-- Uniform bound on the true survival function, rather than on individual masses. -/
def PowerTail (β C : ℝ) (gap : PMF ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → gapTail gap k ≤ ENNReal.ofReal (C * (k : ℝ) ^ (-β))

theorem gapTail_zero (gap : PMF ℕ) : gapTail gap 0 = 1 := by
  simp [gapTail]

theorem gapTail_step (gap : PMF ℕ) (k : ℕ) :
    gapTail gap k = gap k + gapTail gap (k + 1) := by
  unfold gapTail
  rw [tsum_eq_zero_add' (f := fun i : ℕ => gap (i + k)) CompleteLattice.summable]
  simp [Nat.add_comm, Nat.add_left_comm]

theorem meanGap_ge_one (gap : PMF ℕ) : 1 ≤ meanGap gap := by
  rw [← gapTail_zero gap]
  exact le_tsum _ 0

theorem meanGap_ne_top {gap : PMF ℕ} {β C : ℝ}
    (hβ : 1 < β) (hC : 0 < C) (hp : PowerTail β C gap) : meanGap gap ≠ ⊤ := by
  have hs : Summable (fun k : ℕ => C * ((k + 1 : ℕ) : ℝ) ^ (-β)) :=
    ((summable_nat_add_iff 1).2 (Real.summable_nat_rpow.mpr (by linarith))).mul_left C
  have hn (k : ℕ) : 0 ≤ C * ((k + 1 : ℕ) : ℝ) ^ (-β) :=
    mul_nonneg hC.le (Real.rpow_nonneg (by positivity) _)
  have ht : (∑' k : ℕ, ENNReal.ofReal (C * ((k + 1 : ℕ) : ℝ) ^ (-β))) ≠ ⊤ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hn hs]
    exact ENNReal.ofReal_ne_top
  have hle : (∑' k : ℕ, gapTail gap (k + 1)) ≤
      ∑' k : ℕ, ENNReal.ofReal (C * ((k + 1 : ℕ) : ℝ) ^ (-β)) :=
    tsum_le_tsum fun k => hp (k + 1) (by omega)
  unfold meanGap
  rw [tsum_eq_zero_add' (f := gapTail gap) CompleteLattice.summable, gapTail_zero]
  exact ENNReal.add_ne_top.2 ⟨by simp, ne_top_of_le_ne_top ht hle⟩

/-- The equilibrium distribution of the number of steps until the next renewal. -/
noncomputable def forwardDelay (gap : PMF ℕ) (hμ : meanGap gap ≠ ⊤) : PMF ℕ :=
  ⟨fun k => (meanGap gap)⁻¹ * gapTail gap k, CompleteLattice.summable.hasSum_iff.2 (by
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.inv_mul_cancel (ne_of_gt (zero_lt_one.trans_le (meanGap_ge_one gap))) hμ)⟩

@[simp] theorem forwardDelay_apply (gap : PMF ℕ) (hμ : meanGap gap ≠ ⊤) (k : ℕ) :
    forwardDelay gap hμ k = (meanGap gap)⁻¹ * gapTail gap k := rfl

/-- After a renewal, draw a fresh gap. Otherwise the forward delay decreases by one. -/
noncomputable def nextDelay (gap : PMF ℕ) : ℕ → PMF ℕ
  | 0 => gap
  | k + 1 => PMF.pure k

/-- The delay law is invariant under the countdown transition. -/
theorem forwardDelay_stationary (gap : PMF ℕ) (hμ : meanGap gap ≠ ⊤) :
    (forwardDelay gap hμ).bind (nextDelay gap) = forwardDelay gap hμ := by
  classical
  ext k
  rw [PMF.bind_apply, tsum_eq_zero_add' CompleteLattice.summable]
  simp only [nextDelay, forwardDelay_apply, gapTail_zero, mul_one, PMF.pure_apply]
  simp only [mul_ite, mul_one, mul_zero]
  rw [tsum_eq_single k (fun a ha => if_neg (Ne.symm ha)), if_pos rfl, ← mul_add,
    ← gapTail_step]

/-- Emit one exactly at delay zero, then step the chain. -/
noncomputable def renewalFrom (gap : PMF ℕ) : (n : ℕ) → ℕ → PMF (Word n)
  | 0, _ => PMF.pure Fin.elim0
  | n + 1, k => (nextDelay gap k).bind fun j =>
      (renewalFrom gap n j).map (Fin.cons (decide (k = 0)))

/-- The length-`n` stationary renewal block marginal. -/
noncomputable def renewalBlock (gap : PMF ℕ) (hμ : meanGap gap ≠ ⊤) (n : ℕ) :
    PMF (Word n) :=
  (forwardDelay gap hμ).bind (renewalFrom gap n)

/-- Deleting the initial symbol preserves the shorter stationary block law. -/
theorem renewalBlock_tail (gap : PMF ℕ) (hμ : meanGap gap ≠ ⊤) (n : ℕ) :
    (renewalBlock gap hμ (n + 1)).map Fin.tail = renewalBlock gap hμ n := by
  unfold renewalBlock
  rw [PMF.map_bind]
  simp only [renewalFrom, PMF.map_bind, PMF.map_comp, Function.comp_def, Fin.tail_cons,
    show (fun x : Word n => x) = id by rfl, PMF.map_id]
  rw [← PMF.bind_bind, forwardDelay_stationary]

/-- Given a fixed initial delay, dropping the last bit gives the shorter block. -/
theorem renewalFrom_init (gap : PMF ℕ) (n k : ℕ) :
    (renewalFrom gap (n + 1) k).map Fin.init = renewalFrom gap n k := by
  induction n generalizing k with
  | zero =>
    have he : (Fin.init : Word 1 → Word 0) = Function.const _ Fin.elim0 := by
      funext x i
      exact Fin.elim0 i
    rw [he, PMF.map_const]
    rfl
  | succ n ih =>
    have hcons (b : Bool) (x : Word (n + 1)) :
        (@Fin.init (n + 1) (fun _ => Bool)) (Fin.cons b x) =
          Fin.cons (α := fun _ => Bool) b ((@Fin.init n (fun _ => Bool)) x) := by
      funext i
      cases i using Fin.cases with
      | zero => simp [Fin.init]
      | succ i =>
        simp only [Fin.init, Fin.cons_succ]
        rw [Fin.castSucc_succ, Fin.cons_succ]
    rw [renewalFrom, PMF.map_bind, renewalFrom]
    congr 1
    funext j
    rw [PMF.map_comp, ← ih j, PMF.map_comp]
    congr 1
    funext x
    exact hcons _ _

/-- Prefix consistency of the stationary block law. -/
theorem renewalBlock_init (gap : PMF ℕ) (hμ : meanGap gap ≠ ⊤) (n : ℕ) :
    (renewalBlock gap hμ (n + 1)).map Fin.init = renewalBlock gap hμ n := by
  simp [renewalBlock, PMF.map_bind, renewalFrom_init]

/-- Equilibrium age and delay. The pair `(a,d)` has surrounding gap length `a+d+1`.
In particular, delay zero means the symbol about to be emitted is a renewal. -/
noncomputable def ageDelay (gap : PMF ℕ) (hμ : meanGap gap ≠ ⊤) : PMF (ℕ × ℕ) :=
  ⟨fun pair => (meanGap gap)⁻¹ * gap (pair.1 + pair.2),
    CompleteLattice.summable.hasSum_iff.2 (by
      rw [tsum_prod']
      simp_rw [ENNReal.tsum_mul_left]
      change (meanGap gap)⁻¹ * (∑' a : ℕ, ∑' d : ℕ, gap (a + d)) = 1
      have he : (∑' a : ℕ, ∑' d : ℕ, gap (a + d)) = meanGap gap := by
        unfold meanGap gapTail
        congr 1
        funext a
        congr 1
        funext d
        rw [Nat.add_comm]
      rw [he]
      exact ENNReal.inv_mul_cancel (ne_of_gt (zero_lt_one.trans_le (meanGap_ge_one gap))) hμ)⟩

theorem ageDelay_apply (gap : PMF ℕ) (hμ : meanGap gap ≠ ⊤) (a d : ℕ) :
    ageDelay gap hμ (a, d) = (meanGap gap)⁻¹ * gap (a + d) := rfl

/-- The age and forward-delay marginals both equal the equilibrium survival law. -/
theorem ageDelay_age_mass (gap : PMF ℕ) (hμ : meanGap gap ≠ ⊤) (a : ℕ) :
    (∑' d : ℕ, ageDelay gap hμ (a, d)) = forwardDelay gap hμ a := by
  simp only [ageDelay_apply, forwardDelay_apply, ENNReal.tsum_mul_left, gapTail]
  congr 2
  funext d
  rw [Nat.add_comm]

theorem ageDelay_forward_mass (gap : PMF ℕ) (hμ : meanGap gap ≠ ⊤) (d : ℕ) :
    (∑' a : ℕ, ageDelay gap hμ (a, d)) = forwardDelay gap hμ d := by
  simp [ageDelay_apply, ENNReal.tsum_mul_left, gapTail]

/-- Stationary probability of a renewal at an age at least the cutoff. -/
theorem ageDelay_terminal_one (gap : PMF ℕ) (hμ : meanGap gap ≠ ⊤) (cutoff : ℕ) :
    (∑' a : ℕ, ageDelay gap hμ (a + cutoff, 0)) = (meanGap gap)⁻¹ * gapTail gap cutoff := by
  simp [ageDelay_apply, ENNReal.tsum_mul_left, gapTail]

/-- Stationary total visit probability of the terminal age leaf. -/
theorem ageDelay_terminal_mass (gap : PMF ℕ) (hμ : meanGap gap ≠ ⊤) (cutoff : ℕ) :
    (∑' a : ℕ, ∑' d : ℕ, ageDelay gap hμ (a + cutoff, d)) =
      (meanGap gap)⁻¹ * ∑' a : ℕ, gapTail gap (a + cutoff) := by
  simp_rw [ageDelay_age_mass, forwardDelay_apply, ENNReal.tsum_mul_left]

end InfoTheory.PaperProofs.RenewalCtwRedundancy
