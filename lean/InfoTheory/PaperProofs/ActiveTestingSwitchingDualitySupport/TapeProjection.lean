module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.TapeSchedule
public import Mathlib.Probability.Independence.InfinitePi

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory BigOperators

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalPolicy

noncomputable section

universe u

variable {R Y : Type u} {A : Type*} [MeasurableSpace R] [MeasurableSpace Y] [MeasurableSpace A]
    [DecidableEq A] [Countable A] [MeasurableSingletonClass A]

def scheduledCount (act : ℕ → A) (n : ℕ) (a : A) : ℕ :=
  ∑ j ∈ Finset.range n, if act j = a then 1 else 0

theorem scheduledCount_mono (act : ℕ → A) (a : A) : Monotone fun n => scheduledCount act n a := by
  apply monotone_nat_of_le_succ
  intro n
  unfold scheduledCount
  rw [Finset.sum_range_succ]
  exact Nat.le_add_right _ _

theorem scheduledCount_succ_same (act : ℕ → A) (n : ℕ) :
    scheduledCount act (n+1) (act n) = scheduledCount act n (act n)+1 := by
  unfold scheduledCount
  rw [Finset.sum_range_succ,if_pos rfl]

def scheduledAddress (act : ℕ → A) (n : ℕ) : A × ℕ :=
  (act n,scheduledCount act n (act n))

theorem scheduledAddress_injective (act : ℕ → A) : Function.Injective (scheduledAddress act) := by
  have hstrict (n m : ℕ) (hlt : n < m) (hSame : act n = act m) :
      scheduledCount act n (act n) < scheduledCount act m (act m) := by
    rw [← hSame]
    refine lt_of_lt_of_le ?_ (scheduledCount_mono act (act n) (Nat.succ_le_of_lt hlt))
    change scheduledCount act n (act n) < scheduledCount act (n+1) (act n)
    rw [scheduledCount_succ_same]
    exact Nat.lt_succ_self _
  intro n m h
  have h₁ : act n = act m := congrArg Prod.fst h
  have h₂ : scheduledCount act n (act n) = scheduledCount act m (act m) := congrArg Prod.snd h
  rcases lt_trichotomy n m with hlt | he | hgt
  · exact ((hstrict n m hlt h₁).ne h₂).elim
  · exact he
  · exact ((hstrict m n hgt h₁.symm).ne h₂.symm).elim

variable (p : CausalPolicy R Y A)

theorem actionCount_schedulePolicy_eq (act : ℕ → A) (a : A) :
    ∀ n (x : CausalHistory R Y n),
      (p.schedulePolicy act).actionCount n x a = scheduledCount act n a
  | 0, _ => by simp [actionCount,scheduledCount]
  | n+1, x => by
    change (p.schedulePolicy act).actionCount n x.1 a + (if act n = a then 1 else 0) = _
    rw [actionCount_schedulePolicy_eq act a n x.1]
    unfold scheduledCount
    rw [Finset.sum_range_succ]

/-- Reading the successive deterministic tape addresses leaves the
seed unchanged and produces the product law of the scheduled action
observations. This applies to an entire trajectory as well as its
finite restrictions. -/
theorem tapeLaw_map_scheduled_sequence (P : Kernel A Y) [IsMarkovKernel P] (act : ℕ → A) :
    (p.tapeLaw P).map (fun z => (z.1,fun n => z.2 (scheduledAddress act n))) =
      p.seed.prod (Measure.infinitePi (fun n => P (act n))) := by
  let μ := Measure.infinitePi (fun j : A × ℕ => P j.1)
  let g (z : A × ℕ → Y) (n : ℕ) := z (scheduledAddress act n)
  have hg : Measurable g := Measurable.of_eval fun n => measurable_pi_apply (scheduledAddress act n)
  have hProj : μ.map g = Measure.infinitePi (fun n => P (act n)) := by
    exact Measure.map_infinitePi_infinitePi_of_inj (scheduledAddress_injective act)
  change (p.seed.prod μ).map (Prod.map id g) = _
  rw [← Measure.map_prod_map p.seed μ measurable_id hg,Measure.map_id,hProj]

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalPolicy
