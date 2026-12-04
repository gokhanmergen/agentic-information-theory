module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.RouteSchedule

@[expose] public section

open scoped BigOperators

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

/-- If two routes agree for (k) nodes and disagree at the next node,
the observational requirement supplies a distinguishing probe among those
first (k) nodes. -/
theorem ObservableBranch.exists_distinguishing_in_prefix {test : ℕ → Prop}
    {p q : List ℕ} (h : ObservableBranch test p q) (k : ℕ)
    (heq : p.take k = q.take k) (hne : p.take (k+1) ≠ q.take (k+1)) :
    ∃ u ∈ p.take k, test u := by
  induction k generalizing p q with
  | zero =>
    cases p <;> cases q <;> simp [ObservableBranch] at h hne
    exact False.elim (hne h.1)
  | succ k ih =>
    cases p with
    | nil => cases q <;> simp [ObservableBranch] at h hne
    | cons u p =>
      cases q with
      | nil => simp [ObservableBranch] at h
      | cons v q =>
        obtain ⟨rfl,ht | hs⟩ := h
        · exact ⟨u,by simp,ht⟩
        · obtain ⟨w,hw,hwtest⟩ := ih hs (by simpa using heq) (by simpa using hne)
          exact ⟨w,by simp [hw],hwtest⟩

theorem TreeTopology.length_gt_of_shared_prefix {H A : Type*} {a₀ : A}
    (t : TreeTopology H A a₀) {i j : H} {n : ℕ} (hi : n < (t.path i).length)
    (heq : (t.path i).take n = (t.path j).take n) : n < (t.path j).length := by
  by_contra! hnj
  have he : (t.path i).take n = t.path j := heq.trans (List.take_of_length_le hnj)
  have hp : t.path j <+: t.path i := by rw [← he]; exact List.take_prefix _ _
  have hl := congrArg List.length (t.leaf j i hp)
  omega

/-- A route that contains a node contains its entire block of observations,
which yields at least that many factors in the affinity product. -/
theorem routeSamples_count_ge_of_mem {A U : Type*} [DecidableEq A]
    (action : U → A) (count : U → ℕ) (route : List U) {u : U} (hu : u ∈ route) :
    count u ≤ (routeSamples action count route).count (action u) := by
  induction route with
  | nil => simp at hu
  | cons v vs ih =>
    change count u ≤ (List.replicate (count v) (action v) ++
      routeSamples action count vs).count (action u)
    rw [List.count_append]
    rcases List.mem_cons.mp hu with rfl | hm
    · simp
    · exact (ih hm).trans (Nat.le_add_left _ _)

/-- Counting occurrences by the executable index stream agrees with
counting them directly in its finite sample list. -/
theorem listedSchedule_filter_card {A : Type*} [DecidableEq A]
    (initial a : A) (samples : List A) :
    ((Finset.range samples.length).filter (fun k => listedSchedule initial samples k = a)).card =
      samples.count a := by
  have hn : ((samples.map fun b => if b = a then (1:ℕ) else 0).sum) =
      samples.count a := by
    induction samples with
    | nil => simp
    | cons b bs ih =>
      by_cases h : b = a <;> simp [List.count_cons, h, ih, add_comm]
  have hf := (listedSchedule_sum initial samples (fun b => if b = a then (1:ℕ) else 0)).trans hn
  simpa [Finset.sum_boole] using hf

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
