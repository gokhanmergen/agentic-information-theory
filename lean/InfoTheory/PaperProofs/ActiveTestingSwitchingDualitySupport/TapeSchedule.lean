module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.ActionTapes
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.MacroProbe

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalPolicy

noncomputable section

universe u

variable {R Y : Type u} {A : Type*} [MeasurableSpace R] [MeasurableSpace Y] [MeasurableSpace A]
    [DecidableEq A] [Countable A] [MeasurableSingletonClass A]

variable (p : CausalPolicy R Y A)

theorem actionCount_eq_schedule_count (act : ℕ → A) (a : A) :
    ∀ n (x : CausalHistory R Y n), x ∈ p.followedSchedule act n →
      p.actionCount n x a = (p.schedulePolicy act).actionCount n x a
  | 0, _, _ => rfl
  | n+1, x, h => by
    change (x.1,x.2) ∈ (p.followedSchedule act n ∩ p.next n ⁻¹' {act n}) ×ˢ (Set.univ : Set Y) at h
    have hx : x.1 ∈ p.followedSchedule act n := h.1.1
    have he : p.next n x.1 = act n := h.1.2
    change p.actionCount n x.1 a + (if p.next n x.1 = a then 1 else 0) =
      (p.schedulePolicy act).actionCount n x.1 a + (if act n = a then 1 else 0)
    rw [he,actionCount_eq_schedule_count act a n x.1 hx]

/-- On each finite action-prefix event, replaying the adaptive strategy
and replaying the associated deterministic schedule on the same tapes
produces exactly the same observations and the same tape addresses. -/
theorem tapeHistory_eq_schedule (act : ℕ → A) (z : R × (A × ℕ → Y)) :
    ∀ n,
      (p.tapeHistory n z ∈ p.followedSchedule act n ↔
        (p.schedulePolicy act).tapeHistory n z ∈ p.followedSchedule act n) ∧
      (p.tapeHistory n z ∈ p.followedSchedule act n →
        p.tapeHistory n z = (p.schedulePolicy act).tapeHistory n z)
  | 0 => ⟨Iff.rfl,fun _ => rfl⟩
  | n+1 => by
    obtain ⟨hiff,heq⟩ := tapeHistory_eq_schedule act z n
    let x := p.tapeHistory n z
    let y := (p.schedulePolicy act).tapeHistory n z
    have hm : p.tapeHistory (n+1) z ∈ p.followedSchedule act (n+1) ↔
        x ∈ p.followedSchedule act n ∧ p.next n x = act n := by
      change (x,z.2 (p.next n x,p.actionCount n x (p.next n x))) ∈
        (p.followedSchedule act n ∩ p.next n ⁻¹' {act n}) ×ˢ (Set.univ : Set Y) ↔ _
      simp
    have ht : (p.schedulePolicy act).tapeHistory (n+1) z ∈ p.followedSchedule act (n+1) ↔
        y ∈ p.followedSchedule act n ∧ p.next n y = act n := by
      change (y,z.2 (act n,(p.schedulePolicy act).actionCount n y (act n))) ∈
        (p.followedSchedule act n ∩ p.next n ⁻¹' {act n}) ×ˢ (Set.univ : Set Y) ↔ _
      simp
    have hEqual (h : x ∈ p.followedSchedule act n ∧ p.next n x = act n) :
        p.tapeHistory (n+1) z = (p.schedulePolicy act).tapeHistory (n+1) z := by
      change (x,z.2 (p.next n x,p.actionCount n x (p.next n x))) =
        (y,z.2 (act n,(p.schedulePolicy act).actionCount n y (act n)))
      have hc := p.actionCount_eq_schedule_count act (act n) n x h.1
      have hxy : x = y := heq h.1
      rw [h.2,hc,hxy]
    refine ⟨?_,fun h => hEqual (hm.mp h)⟩
    rw [hm,ht]
    constructor
    · rintro ⟨hx,ha⟩
      exact ⟨hiff.mp hx,(congrArg (p.next n) (heq hx)).symm.trans ha⟩
    · rintro ⟨hy,ha⟩
      exact ⟨hiff.mpr hy,(congrArg (p.next n) (heq (hiff.mpr hy))).trans ha⟩

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalPolicy
