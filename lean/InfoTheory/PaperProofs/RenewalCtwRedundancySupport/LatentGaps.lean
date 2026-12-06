import InfoTheory.PaperProofs.RenewalCtwRedundancySupport.BlockLaw

/-! The stationary block law as a pushforward of a delay and independent gaps. -/

namespace InfoTheory.PaperProofs.RenewalCtwRedundancy

open scoped ENNReal

/-- The first `n` independent gap indices after the initial renewal. -/
noncomputable def iidGaps (gap : PMF ℕ) : (n : ℕ) → PMF (Fin n → ℕ)
  | 0 => PMF.pure Fin.elim0
  | n + 1 => gap.bind fun t => (iidGaps gap n).map (Fin.cons t)

private theorem init_cons_nat {n : ℕ} (t : ℕ) (x : Fin (n + 1) → ℕ) :
    Fin.init (α := fun _ => ℕ) (Fin.cons t x) =
      Fin.cons (α := fun _ => ℕ) t (Fin.init (α := fun _ => ℕ) x) := by
  funext i
  cases i using Fin.cases with
  | zero => simp [Fin.init]
  | succ i =>
    simp only [Fin.init, Fin.cons_succ]
    rw [Fin.castSucc_succ, Fin.cons_succ]

set_option maxHeartbeats 600000 in
theorem iidGaps_init (gap : PMF ℕ) (n : ℕ) :
    (iidGaps gap (n + 1)).map Fin.init = iidGaps gap n := by
  induction n with
  | zero =>
    have he : (Fin.init : (Fin 1 → ℕ) → Fin 0 → ℕ) = Function.const _ Fin.elim0 := by
      funext x i
      exact Fin.elim0 i
    rw [he, PMF.map_const]
    rfl
  | succ n ih =>
    change PMF.map (@Fin.init (n + 1) (fun _ => ℕ))
      (gap.bind (fun j => (iidGaps gap (n + 1)).map (@Fin.cons (n + 1) (fun _ => ℕ) j))) =
      gap.bind (fun j => (iidGaps gap n).map (@Fin.cons n (fun _ => ℕ) j))
    rw [PMF.map_bind]
    congr 1
    funext j
    rw [PMF.map_comp]
    have he : (@Fin.init (n + 1) (fun _ => ℕ)) ∘ Fin.cons j =
        Fin.cons j ∘ (@Fin.init n (fun _ => ℕ)) := by
      funext x
      exact init_cons_nat j x
    rw [he, ← PMF.map_comp, ih]

/-- Build the block from the delay and a list of future gaps fixed in advance.
Consume a sampled gap only when the current symbol is a renewal. -/
def emitGaps : (n : ℕ) → ℕ → (Fin n → ℕ) → Word n
  | 0, _, _ => Fin.elim0
  | n + 1, 0, z => Fin.cons true (emitGaps n (z 0) (Fin.tail z))
  | n + 1, k + 1, z => Fin.cons false (emitGaps n k (Fin.init z))

theorem iidGaps_emit (gap : PMF ℕ) (n k : ℕ) :
    (iidGaps gap n).map (emitGaps n k) = renewalFrom gap n k := by
  induction n generalizing k with
  | zero =>
    change (PMF.pure Fin.elim0).map (Function.const (Fin 0 → ℕ) Fin.elim0) = PMF.pure Fin.elim0
    exact PMF.map_const _ _
  | succ n ih =>
    cases k with
    | zero =>
      simp only [iidGaps, PMF.map_bind, PMF.map_comp, renewalFrom, nextDelay]
      congr 1
      funext t
      rw [← ih, PMF.map_comp]
      congr 1
    | succ k =>
      simp only [renewalFrom, nextDelay, PMF.pure_bind]
      rw [← ih, ← iidGaps_init gap n, PMF.map_comp, PMF.map_comp]
      rfl

/-- The joint latent law draws the stationary residual delay and independent fresh gaps. -/
noncomputable def latentLaw (gap : PMF ℕ) (hμ : meanGap gap ≠ ⊤) (n : ℕ) :
    PMF (ℕ × (Fin n → ℕ)) :=
  (forwardDelay gap hμ).bind fun delay => (iidGaps gap n).map (Prod.mk delay)

theorem renewalBlock_eq_latentLaw (gap : PMF ℕ) (hμ : meanGap gap ≠ ⊤) (n : ℕ) :
    renewalBlock gap hμ n = (latentLaw gap hμ n).map (fun z => emitGaps n z.1 z.2) := by
  simp only [latentLaw, renewalBlock, PMF.map_bind, PMF.map_comp, Function.comp_def,
    iidGaps_emit]

private theorem emitGaps_clip_separate (n k : ℕ) (z : Fin n → ℕ) {capD capG : ℕ}
    (hd : n ≤ capD) (hg : n ≤ capG) :
    emitGaps n (min k capD) (fun i => min (z i) capG) = emitGaps n k z := by
  induction n generalizing k capD capG with
  | zero => rfl
  | succ n ih =>
    cases k with
    | zero =>
      simp only [Nat.zero_min, emitGaps]
      congr 1
      exact ih (z 0) (Fin.tail z) (n.le_succ.trans hg) (n.le_succ.trans hg)
    | succ k =>
      cases capD with
      | zero => omega
      | succ capD =>
        rw [Nat.succ_min_succ, emitGaps, emitGaps]
        congr 1
        exact ih k (Fin.init z) (Nat.le_of_succ_le_succ hd) (n.le_succ.trans hg)

/-- Changing any latent gap that crosses the end of the block does not change the word. -/
theorem emitGaps_clip (n k : ℕ) (z : Fin n → ℕ) {cap : ℕ} (hn : n ≤ cap) :
    emitGaps n (min k cap) (fun i => min (z i) cap) = emitGaps n k z :=
  emitGaps_clip_separate n k z hn hn

/-- Pointwise domination passes through deterministic mappings of the latent law. -/
theorem map_mass_le {α β : Type*} (P Q : PMF α) (f : α → β) (factor : ℝ≥0∞)
    (h : ∀ x, P x ≤ factor * Q x) (y : β) :
    P.map f y ≤ factor * Q.map f y := by
  classical
  simp only [PMF.map_apply, ← ENNReal.tsum_mul_left, mul_ite, mul_zero]
  apply tsum_le_tsum
  intro x
  dsimp only
  split <;> simp [h]

end InfoTheory.PaperProofs.RenewalCtwRedundancy
