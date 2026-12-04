module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.TapeHistoryLaw

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory ENNReal Function

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalPolicy

noncomputable section

universe u

variable {R Y : Type u} {A : Type*} [MeasurableSpace R] [MeasurableSpace Y] [MeasurableSpace A]
    [DecidableEq A] [Fintype A] [MeasurableSingletonClass A]

variable (p : CausalPolicy R Y A)

private theorem tape_law_restrict_schedule (P : Kernel A Y) [IsMarkovKernel P]
    (act : ℕ → A) (n : ℕ) :
    ((p.tapeLaw P).map (p.tapeHistory n)).restrict (p.followedSchedule act n) =
      (p.historyLaw P n).restrict (p.followedSchedule act n) := by
  let q := p.schedulePolicy act
  let E := p.followedSchedule act n
  have hE : MeasurableSet E := p.measurableSet_followedSchedule act n
  have h₁ : ((p.tapeLaw P).map (p.tapeHistory n)).restrict E =
      ((p.tapeLaw P).map (q.tapeHistory n)).restrict E := by
    ext S hS
    rw [Measure.restrict_apply hS,Measure.restrict_apply hS,
      Measure.map_apply (p.measurable_tapeHistory n) (hS.inter hE),
      Measure.map_apply (q.measurable_tapeHistory n) (hS.inter hE)]
    congr 1
    ext z
    obtain ⟨hBoth,hEq⟩ := p.tapeHistory_eq_schedule act z n
    change (p.tapeHistory n z ∈ S ∧ p.tapeHistory n z ∈ E) ↔
      (q.tapeHistory n z ∈ S ∧ q.tapeHistory n z ∈ E)
    constructor
    · rintro ⟨hS',he⟩
      exact ⟨hEq he ▸ hS',hBoth.mp he⟩
    · rintro ⟨hS',he⟩
      have h := hBoth.mpr he
      exact ⟨(hEq h).symm ▸ hS',h⟩
  have h₂ : (p.tapeLaw P).map (q.tapeHistory n) = q.historyLaw P n :=
    p.tapeHistory_schedulePolicy_map P act n
  have h₃ := p.restrict_historyLaw_followedSchedule_congr q P P act rfl (fun _ _ he => by
    change P (act _) = P (act _)
    rfl) n
  exact h₁.trans ((congrArg (fun μ => μ.restrict E) h₂).trans h₃.symm)

private def recordedAction (n : ℕ) (x : CausalHistory R Y n) (j : Fin n) : A :=
  p.next j.val (CausalHistory.truncateTo j.isLt.le x)

private theorem truncateTo_history_succ {n k : ℕ} (h : k ≤ n) (x : CausalHistory R Y (n+1)) :
    CausalHistory.truncateTo (Nat.le_succ_of_le h) x = CausalHistory.truncateTo h x.1 := by
  unfold CausalHistory.truncateTo
  rw [Nat.leRec_succ _ _ h]
  rfl

private theorem followedSchedule_iff_recordedAction (act : ℕ → A) :
    ∀ n (x : CausalHistory R Y n), x ∈ p.followedSchedule act n ↔
      ∀ k : Fin n, p.recordedAction n x k = act k.val
  | 0, _ => by simp [followedSchedule]
  | n+1, x => by
    change (x.1,x.2) ∈ (p.followedSchedule act n ∩ p.next n ⁻¹' {act n}) ×ˢ (Set.univ : Set Y) ↔ _
    simp only [Set.mem_prod,Set.mem_inter_iff,Set.mem_preimage,Set.mem_singleton_iff,
      Set.mem_univ,and_true,followedSchedule_iff_recordedAction act n x.1]
    have hprev (j : Fin n) :
        p.recordedAction (n+1) x j.castSucc = p.recordedAction n x.1 j := by
      unfold recordedAction
      exact congrArg (p.next j.val) (truncateTo_history_succ j.isLt.le x)
    have hlast : p.recordedAction (n+1) x (Fin.last n) = p.next n x.1 := by
      change p.next n (CausalHistory.truncateTo (Nat.le_succ n) x) = p.next n x.1
      exact congrArg (p.next n) ((truncateTo_history_succ (le_refl n) x).trans
        (congrFun (CausalHistory.truncateTo_self (R := R) (Y := Y) n) x.1))
    constructor
    · intro h j
      obtain ⟨a,rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last j
      · exact (hprev a).trans (h.1 a)
      · exact hlast.trans h.2
    · intro h
      exact ⟨fun j => (hprev j).symm.trans (h j.castSucc),hlast.symm.trans (h (Fin.last n))⟩

private def extendSchedule (a₀ : A) {n : ℕ} (schedule : Fin n → A) (k : ℕ) : A :=
  if hk : k<n then schedule ⟨k,hk⟩ else a₀

/-- Under every observation hypothesis, adaptive replay on independent
action tapes has exactly the law of the causal history at each finite
time. The proof partitions the history by the finitely many possible
action prefixes and compares the two laws on each piece. -/
theorem tapeHistory_map_historyLaw (P : Kernel A Y) [IsMarkovKernel P] (a₀ : A) (n : ℕ) :
    (p.tapeLaw P).map (p.tapeHistory n) = p.historyLaw P n := by
  classical
  let E (s : Fin n → A) := p.followedSchedule (extendSchedule a₀ s) n
  have hEm s : MeasurableSet (E s) := p.measurableSet_followedSchedule _ _
  have hCover : (⋃ s : Fin n → A, E s) = Set.univ := by
    ext x
    refine ⟨fun _ => Set.mem_univ _,fun _ => ?_⟩
    refine Set.mem_iUnion.mpr ⟨p.recordedAction n x,?_⟩
    apply (p.followedSchedule_iff_recordedAction _ _ _).mpr
    intro k
    simp [extendSchedule,k.isLt]
  have hDis : Pairwise (Disjoint on E) := by
    intro s q hne
    apply Set.disjoint_left.mpr
    intro x hs hq
    apply hne
    funext k
    have h₁ := (p.followedSchedule_iff_recordedAction _ _ _).mp hs k
    have h₂ := (p.followedSchedule_iff_recordedAction _ _ _).mp hq k
    simpa [extendSchedule,k.isLt] using h₁.symm.trans h₂
  let μ := (p.tapeLaw P).map (p.tapeHistory n)
  let ν := p.historyLaw P n
  ext S hS
  have he : S = ⋃ s, S ∩ E s := by
    rw [← Set.inter_iUnion,hCover,Set.inter_univ]
  have hPair : Pairwise (Disjoint on fun s => S ∩ E s) := by
    intro i j hij
    exact (hDis hij).mono Set.inter_subset_right Set.inter_subset_right
  change μ S = ν S
  calc
    μ S = ∑' s, μ (S ∩ E s) := by
      conv_lhs => rw [he]
      exact measure_iUnion hPair (fun s => hS.inter (hEm s))
    _ = ∑' s, ν (S ∩ E s) := by
      apply tsum_congr
      intro s
      have h := p.tape_law_restrict_schedule P (extendSchedule a₀ s) n
      have hmass := congrArg (fun μ : Measure (CausalHistory R Y n) => μ S) h
      simpa only [Measure.restrict_apply hS] using hmass
    _ = ν S := by
      conv_rhs => rw [he]
      exact (measure_iUnion hPair (fun s => hS.inter (hEm s))).symm

theorem tapeTrace_hasCausalLaw (P : Kernel A Y) [IsMarkovKernel P] (a₀ : A) :
    p.tapeTrace.HasCausalLaw (p.tapeLaw P) p P := by
  refine ⟨?_,fun n => ?_⟩
  · exact p.tapeHistory_map_historyLaw P a₀ 0
  · change (p.tapeLaw P).map (p.tapeHistory (n+1)) =
      ((p.tapeLaw P).map (p.tapeHistory n)) ⊗ₘ P.comap (p.next n) (p.next_measurable n)
    rw [p.tapeHistory_map_historyLaw P a₀ (n+1),p.tapeHistory_map_historyLaw P a₀ n]
    rfl

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalPolicy
