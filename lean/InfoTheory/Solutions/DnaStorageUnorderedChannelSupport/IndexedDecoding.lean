import InfoTheory.Problems.DnaStorageUnorderedChannel

/-!
# Permutation-invariant indexed decoding

Each output index is assigned a payload only when exactly one trace bears that
index. An incorrect inner decision can affect its own coordinate and the
coordinate named by the decision.
-/

open scoped BigOperators

namespace InfoTheory.Solutions.DnaStorageUnorderedChannel

variable {M : ℕ} {A : Type*}

/-- Positions at which the inner decoder reports index `i`. -/
def indexHits (u : Fin M → Fin M × A) (i : Fin M) : Finset (Fin M) :=
  Finset.univ.filter fun j => (u j).1 = i

/-- Fill a position only when its index occurs exactly once. -/
noncomputable def indexedPayload (fallback : A) (u : Fin M → Fin M × A) (i : Fin M) : A :=
  if h : (indexHits u i).card = 1 then
    (u (Classical.choose (Finset.card_eq_one.mp h))).2
  else fallback

private theorem indexHits_eq_singleton_iff (u : Fin M → Fin M × A) (i j : Fin M) :
    indexHits u i = {j} ↔ (u j).1 = i ∧ ∀ k, (u k).1 = i → k = j := by
  simp only [Finset.ext_iff, indexHits, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  constructor
  · intro h
    exact ⟨(h j).2 rfl, fun k hk => (h k).1 hk⟩
  · rintro ⟨hj, h⟩ k
    exact ⟨h k, fun hk => hk ▸ hj⟩

theorem indexedPayload_of_single_hit (fallback : A) (u : Fin M → Fin M × A)
    (i j : Fin M) (hj : (u j).1 = i) (hu : ∀ k, (u k).1 = i → k = j) :
    indexedPayload fallback u i = (u j).2 := by
  have ht := (indexHits_eq_singleton_iff u i j).2 ⟨hj, hu⟩
  have hc : (indexHits u i).card = 1 := Finset.card_eq_one.mpr ⟨j, ht⟩
  unfold indexedPayload
  rw [dite_eq_left hc]
  have hs := Classical.choose_spec (Finset.card_eq_one.mp hc)
  exact congrArg (fun k => (u k).2) (Finset.singleton_inj.mp (hs.symm.trans ht))

theorem indexedPayload_reindex (fallback : A) (u : Fin M → Fin M × A)
    (σ : Fin M ≃ Fin M) :
    indexedPayload fallback (fun j => u (σ j)) = indexedPayload fallback u := by
  funext i
  by_cases h : (indexHits u i).card = 1
  · obtain ⟨j, hj⟩ := Finset.card_eq_one.mp h
    obtain ⟨hji, hu⟩ := (indexHits_eq_singleton_iff u i j).1 hj
    have hji' : (u (σ (σ.symm j))).1 = i := by simpa using hji
    rw [indexedPayload_of_single_hit fallback u i j hji hu,
      indexedPayload_of_single_hit fallback (fun j => u (σ j)) i (σ.symm j) hji']
    · simp
    · intro k hk
      exact σ.injective (by simpa using hu (σ k) hk)
  · have h' : (indexHits (fun j => u (σ j)) i).card ≠ 1 := by
      intro hc
      obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hc
      obtain ⟨hji, hu⟩ := (indexHits_eq_singleton_iff _ i j).1 hj
      apply h
      refine Finset.card_eq_one.mpr ⟨σ j, (indexHits_eq_singleton_iff u i (σ j)).2 ⟨hji, ?_⟩⟩
      intro k hk
      have hr := hu (σ.symm k) (by simpa using hk)
      simpa using congrArg σ hr
    simp only [indexedPayload, dite_eq_right h, dite_eq_right h']

/-- The exact permutation-invariance condition of the frozen decoder. -/
theorem indexedPayload_permutation_invariant (fallback : A) (u : Fin M → Fin M × A)
    (σ : Fin M → Fin M) (hσ : Function.Bijective σ) :
    indexedPayload fallback (fun j => u (σ j)) = indexedPayload fallback u :=
  indexedPayload_reindex fallback u (Equiv.ofBijective σ hσ)

/-- A wrong inner decision can affect at most two outer coordinates. -/
theorem indexedPayload_error_count [DecidableEq A] (fallback : A) (x : Fin M → A)
    (u : Fin M → Fin M × A) :
    (Finset.univ.filter (fun i => indexedPayload fallback u i ≠ x i)).card ≤
      2 * (Finset.univ.filter (fun j => u j ≠ (j, x j))).card := by
  classical
  let bad : Finset (Fin M) := Finset.univ.filter (fun j => u j ≠ (j, x j))
  let reported := bad.image (fun j => (u j).1)
  have hsub : Finset.univ.filter (fun i => indexedPayload fallback u i ≠ x i) ⊆
      bad ∪ reported := by
    intro i hi
    by_contra hout
    have hgood : u i = (i, x i) := by
      by_contra h
      exact hout (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    have huniq : ∀ j, (u j).1 = i → j = i := by
      intro j hj
      by_contra hji
      have hwrong : u j ≠ (j, x j) := by
        intro hjgood
        rw [hjgood] at hj
        exact hji hj
      have hmem : i ∈ reported := Finset.mem_image.mpr
        ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwrong⟩, hj⟩
      exact hout (Finset.mem_union_right _ hmem)
    have hhit : (u i).1 = i := by rw [hgood]
    have hvalue := indexedPayload_of_single_hit fallback u i i hhit huniq
    rw [hgood] at hvalue
    exact (Finset.mem_filter.mp hi).2 hvalue
  calc
    _ ≤ (bad ∪ reported).card := Finset.card_le_card hsub
    _ ≤ bad.card + reported.card := Finset.card_union_le _ _
    _ ≤ 2 * bad.card := by
      have hr : reported.card ≤ bad.card := Finset.card_image_le
      omega

run_cmd do
  for decl in [``indexHits, ``indexedPayload, ``indexedPayload_of_single_hit,
      ``indexedPayload_reindex, ``indexedPayload_permutation_invariant,
      ``indexedPayload_error_count] do
    let extra := (← Lean.collectAxioms decl).filter
      fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.DnaStorageUnorderedChannel
