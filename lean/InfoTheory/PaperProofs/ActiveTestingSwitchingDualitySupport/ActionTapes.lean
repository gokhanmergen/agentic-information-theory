module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.PolicyRealization
public import Mathlib.Probability.ProductMeasure

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalPolicy

noncomputable section

universe u

variable {R Y : Type u} {A : Type*} [MeasurableSpace R] [MeasurableSpace Y] [MeasurableSpace A]
    [DecidableEq A] [Countable A] [MeasurableSingletonClass A]

variable (p : CausalPolicy R Y A)

/-- Number of samples previously taken at one action, evaluated from
the same finite history on which the next action is based. -/
def actionCount : (n : ℕ) → CausalHistory R Y n → A → ℕ
  | 0, _, _ => 0
  | n+1, x, a => actionCount n x.1 a + if p.next n x.1 = a then 1 else 0

theorem measurable_actionCount (a : A) : ∀ n, Measurable (fun x => p.actionCount n x a)
  | 0 => measurable_const
  | n+1 =>
    ((measurable_actionCount a n).comp measurable_fst).add
      (measurable_const.ite (((p.next_measurable n).comp measurable_fst) (measurableSet_singleton a))
        measurable_const)

/-- Replay a causal policy using one independent observation tape per
action. The address at each sample is the next unused address on the
selected action's tape. -/
def tapeHistory : (n : ℕ) → R × (A × ℕ → Y) → CausalHistory R Y n
  | 0 => Prod.fst
  | n+1 => fun z =>
    let x := tapeHistory n z
    let a := p.next n x
    (x,z.2 (a,p.actionCount n x a))

theorem measurable_tapeHistory : ∀ n, Measurable (p.tapeHistory n)
  | 0 => measurable_fst
  | n+1 => by
    let x := p.tapeHistory n
    let addr (z : R × (A × ℕ → Y)) := ((p.next n (x z)), p.actionCount n (x z) (p.next n (x z)))
    have hx : Measurable x := measurable_tapeHistory n
    have ha : Measurable (fun z => p.next n (x z)) := (p.next_measurable n).comp hx
    have hm : Measurable (fun z => p.actionCount n (x z) (p.next n (x z))) := by
      have hf : Measurable (fun q : A × CausalHistory R Y n => p.actionCount n q.2 q.1) :=
        measurable_from_prod_countable_right fun a => p.measurable_actionCount a n
      exact hf.comp (ha.prodMk hx)
    have hEval : Measurable (fun q : (A × ℕ) × ((A × ℕ) → Y) => q.2 q.1) :=
      measurable_from_prod_countable_right measurable_pi_apply
    exact hx.prodMk (hEval.comp ((ha.prodMk hm).prodMk measurable_snd))

def tapeTrace : CausalTrace (R × (A × ℕ → Y)) R Y where
  atTime := p.tapeHistory
  measurable_atTime := p.measurable_tapeHistory
  coherent := fun _ _ => rfl

/-- Given a fixed observation law, the seed and all indexed observations
have their product law before any adaptive sampling is performed. -/
def tapeLaw (P : Kernel A Y) [IsMarkovKernel P] : Measure (R × (A × ℕ → Y)) :=
  p.seed.prod (Measure.infinitePi (fun j : A × ℕ => P j.1))

theorem tape_addresses_injective (z : R × (A × ℕ → Y)) :
    Function.Injective (fun n : ℕ =>
      let x := p.tapeHistory n z
      let a := p.next n x
      (a,p.actionCount n x a)) := by
  intro m n h
  have hmono (b : A) : Monotone fun k => p.actionCount k (p.tapeHistory k z) b := by
    apply monotone_nat_of_le_succ
    intro k
    change p.actionCount k (p.tapeHistory k z) b ≤ p.actionCount k (p.tapeHistory k z) b +
      if p.next k (p.tapeHistory k z) = b then 1 else 0
    exact Nat.le_add_right _ _
  have hstrict (j k : ℕ) (hj : j < k)
      (he : p.next j (p.tapeHistory j z) = p.next k (p.tapeHistory k z)) :
      p.actionCount j (p.tapeHistory j z) (p.next j (p.tapeHistory j z)) <
        p.actionCount k (p.tapeHistory k z) (p.next k (p.tapeHistory k z)) := by
    rw [← he]
    let a := p.next j (p.tapeHistory j z)
    have hnext : p.actionCount (j+1) (p.tapeHistory (j+1) z) a =
        p.actionCount j (p.tapeHistory j z) a + 1 := by
      change p.actionCount j (p.tapeHistory j z) a + (if a = a then 1 else 0) = _
      simp
    have hs : p.actionCount j (p.tapeHistory j z) a <
        p.actionCount (j+1) (p.tapeHistory (j+1) z) a := by
      rw [hnext]
      exact Nat.lt_succ_self _
    exact hs.trans_le (hmono a (Nat.succ_le_of_lt hj))
  have hf := congrArg Prod.fst h
  have hs := congrArg Prod.snd h
  rcases lt_trichotomy m n with hl | he | hu
  · exact ((hstrict m n hl hf).ne hs).elim
  · exact he
  · exact ((hstrict n m hu hf.symm).ne hs.symm).elim

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalPolicy
