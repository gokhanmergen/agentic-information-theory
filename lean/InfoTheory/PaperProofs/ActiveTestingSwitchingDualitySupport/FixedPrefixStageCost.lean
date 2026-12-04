module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixStageClock

@[expose] public section

open MeasureTheory Set

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedPrefixPlan

noncomputable section

universe u
variable {Ω H : Type*} {A R Y : Type u} [MeasurableSpace Ω] [MeasurableSpace R]
    [MeasurableSpace Y] [MeasurableSpace H] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Countable A] [Countable H] [DecidableEq A]
    (T : FixedPrefixPlan H A) (tr : CausalTrace Ω R Y)
    (gain : A → H → Y → ℝ) (hGain : ∀ a j, Measurable (gain a j))
    (seed : Measure R) [IsProbabilityMeasure seed]

/-- Transitions between two actual core-stage samples charge the
directed tour edges exactly once as the controller advances, including
a zero charge at a stage boundary. -/
theorem stage_transition_cost_bound (ω : Ω) (e N : ℕ) (hr : 0 < T.core.length)
    (hFirst : (T.observedState tr gain hGain e ω).1 = .stage 0 0 0)
    (hInside : ∀ n ≤ N, ∃ k j s, (T.observedState tr gain hGain (e+n) ω).1 = .stage k j s)
    (w : A → A → ℝ) (hDiag : ∀ a, w a a = 0) (hPos : ∀ a b, 0 ≤ w a b) :
    let v : Fin T.core.length → A := fun j => T.core[j.val]
    let p := (T.controller gain hGain).policy seed
    (∑ n ∈ Finset.range N, w (tr.sampleAction p (e+n) ω) (tr.sampleAction p (e+n+1) ω)) ≤
      ((((T.core.length-1:ℕ):ℝ)/T.core.length)*T.stages+1) *
        ∑ n ∈ Finset.range T.core.length, w (cyclicTourAction hr v n) (cyclicTourAction hr v (n+1)) := by
  let r := T.core.length
  let v : Fin r → A := fun j => T.core[j.val]
  let p := (T.controller gain hGain).policy seed
  let f (n : ℕ) := (T.observedState tr gain hGain (e+n) ω).1
  let ix : FixedPrefixMode A → ℕ := fun m => match m with
    | .stage k j _ => k*(r-1)+j
    | _ => 0
  let s (n : ℕ) := ix (f n)
  have hStart : s 0 = 0 := by
    have h : f 0 = .stage 0 0 0 := by simpa [f] using hFirst
    simp [s,h,ix]
  have hAction (n : ℕ) (hn : n ≤ N) :
      tr.sampleAction p (e+n) ω = cyclicTourAction hr v (s n) := by
    obtain ⟨k,j,t,hm⟩ := hInside n hn
    change f n = .stage k j t at hm
    change T.phaseAction (f n) = _
    simp [s,hm,ix,phaseAction,stageAction,r,v,cyclicTourAction,listedSchedule,
      List.getElem?_eq_getElem (Nat.mod_lt _ hr)]
  have hAdvance (n : ℕ) (hn : n < N) : s (n+1) = s n ∨ s (n+1) = s n+1 := by
    obtain ⟨k,j,t,h0⟩ := hInside n hn.le
    obtain ⟨k',j',t',h1⟩ := hInside (n+1) (Nat.succ_le_of_lt hn)
    have hv := T.phaseAValid_observedMode tr gain hGain hr ω (e+n)
    rw [h0] at hv
    change k<T.stages ∧ j<r at hv
    rw [← Nat.add_assoc,T.observedState_succ tr gain hGain (e+n) ω] at h1
    change T.advanceMode (T.observedState tr gain hGain (e+n) ω).1 _ _ = _ at h1
    rw [h0] at h1
    have ht := (T.stage_tourIndex_step k j t k' j' t' _ _ hv.2 hv.1 h1).2.2
    change f n = .stage k j t at h0
    have hStep : f (n+1) = .stage k' j' t' := by
      dsimp only [f]
      rw [← Nat.add_assoc,T.observedState_succ tr gain hGain (e+n) ω]
      change T.advanceMode (T.observedState tr gain hGain (e+n) ω).1 _ _ = _
      rwa [show (T.observedState tr gain hGain (e+n) ω).1 = _ from h0]
    simpa only [s,h0,hStep,ix] using ht
  have hEnd : s N ≤ (r-1)*T.stages := by
    obtain ⟨k,j,t,hm⟩ := hInside N le_rfl
    have hv := T.phaseAValid_observedMode tr gain hGain hr ω (e+N)
    rw [hm] at hv
    change k<T.stages ∧ j<r at hv
    change f N = .stage k j t at hm
    simp only [s,hm,ix]
    have h := Nat.mul_le_mul_right (r-1) (show k+1 ≤ T.stages by omega)
    rw [Nat.add_mul,one_mul] at h
    rw [Nat.mul_comm (r-1)]
    omega
  dsimp only
  calc
    _ = ∑ n ∈ Finset.range N, w (cyclicTourAction hr v (s n)) (cyclicTourAction hr v (s (n+1))) := by
      apply Finset.sum_congr rfl
      intro n hn
      have hn' := Finset.mem_range.mp hn
      change w (tr.sampleAction p (e+n) ω) (tr.sampleAction p (e+(n+1)) ω) = _
      rw [hAction n hn'.le,hAction (n+1) (Nat.succ_le_of_lt hn')]
    _ ≤ _ := by
      rw [rotation_cost_of_unit_steps hr v w hDiag s N hStart hAdvance]
      exact phaseA_rotation_cost hr v w hPos T.stages (s N) hEnd

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedPrefixPlan
