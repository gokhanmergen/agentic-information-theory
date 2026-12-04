module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.Tree

@[expose] public section

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- Delete all vertices with no outgoing edge to the current induced graph. -/
def peelSinks (edge : A → A → Prop) (S : Finset A) : Finset A := by
  classical
  exact S.filter (fun a => ∃ b ∈ S, edge a b)

@[simp] theorem mem_peelSinks {edge : A → A → Prop} {S : Finset A} {a : A} :
    a ∈ peelSinks edge S ↔ a ∈ S ∧ ∃ b ∈ S, edge a b := by
  classical
  simp [peelSinks]

def peelingStage (edge : A → A → Prop) (S : Finset A) : ℕ → Finset A
  | 0 => S
  | n+1 => peelSinks edge (peelingStage edge S n)

theorem peelingStage_succ_subset (edge : A → A → Prop) (S : Finset A) (n : ℕ) :
    peelingStage edge S (n+1) ⊆ peelingStage edge S n :=
  fun _ h => mem_peelSinks.mp h |>.1

theorem peelingStage_antitone (edge : A → A → Prop) (S : Finset A) :
    Antitone (peelingStage edge S) :=
  antitone_nat_of_succ_le (peelingStage_succ_subset edge S)

theorem peelingStage_stays (edge : A → A → Prop) (S : Finset A) {n m : ℕ}
    (hn : peelingStage edge S (n+1) = peelingStage edge S n) (hm : n ≤ m) :
    peelingStage edge S (m+1) = peelingStage edge S m := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction d with
  | zero => exact hn
  | succ d ih => exact congrArg (peelSinks edge) ih

theorem peelingStage_stable (edge : A → A → Prop) (S : Finset A) :
    peelingStage edge S (S.card+1) = peelingStage edge S S.card := by
  by_contra h
  have hStrict (k : ℕ) (hk : k ≤ S.card) :
      (peelingStage edge S (k+1)).card < (peelingStage edge S k).card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨peelingStage_succ_subset edge S k,fun he => h (peelingStage_stays edge S he hk)⟩)
  have hbound (k : ℕ) (hk : k ≤ S.card+1) :
      (peelingStage edge S k).card + k ≤ S.card := by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      have hprev := ih (by omega)
      have hstep := hStrict k (by omega)
      omega
  have he := hbound (S.card+1) le_rfl
  omega

/-- The survivor set is exactly the stabilized simultaneous sink peeling. -/
def peelingCore (edge : A → A → Prop) (S : Finset A) : Finset A :=
  peelingStage edge S S.card

theorem peelingCore_subset (edge : A → A → Prop) (S : Finset A) :
    peelingCore edge S ⊆ S :=
  peelingStage_antitone edge S (Nat.zero_le S.card)

theorem peelingCore_every_vertex (edge : A → A → Prop) (S : Finset A) {a : A}
    (ha : a ∈ peelingCore edge S) : ∃ b ∈ peelingCore edge S, edge a b := by
  have h : a ∈ peelSinks edge (peelingCore edge S) := by
    change a ∈ peelingStage edge S (S.card+1)
    rw [peelingStage_stable]
    exact ha
  exact (mem_peelSinks.mp h).2

theorem subset_peelingCore_of_successor (edge : A → A → Prop) {S T : Finset A}
    (hs : T ⊆ S) (hNext : ∀ a ∈ T, ∃ b ∈ T, edge a b) :
    T ⊆ peelingCore edge S := by
  have hStage : ∀ n, T ⊆ peelingStage edge S n := by
    intro n
    induction n with
    | zero => exact hs
    | succ n ih =>
      intro a ha
      obtain ⟨b,hb,he⟩ := hNext a ha
      exact mem_peelSinks.mpr ⟨ih ha,b,ih hb,he⟩
  exact hStage S.card

/-- A removed action has no outgoing edge to any surviving core action.
It suffices to add action-coordinate noise within the peeled part. -/
theorem no_edge_from_peeled_to_core (edge : A → A → Prop) {S : Finset A} {a b : A}
    (ha : a ∈ S) (hn : a ∉ peelingCore edge S) (hb : b ∈ peelingCore edge S) :
    ¬ edge a b := by
  intro h
  apply hn
  have hStage (n : ℕ) (hn : n ≤ S.card) : a ∈ peelingStage edge S n := by
    induction n with
    | zero => exact ha
    | succ n ih =>
      exact mem_peelSinks.mpr ⟨ih (by omega),b,
        (peelingStage_antitone edge S (by omega : n ≤ S.card)) hb,h⟩
  exact hStage S.card le_rfl

/-- In the acyclic regime the removal stage gives a topological order:
every outgoing noise edge points to a vertex removed strictly earlier. -/
theorem exists_peeling_order (edge : A → A → Prop) (S : Finset A)
    (hEmpty : peelingCore edge S = ∅) :
    ∃ rank : A → ℕ, ∀ a ∈ S, ∀ b ∈ S, edge a b → rank b < rank a := by
  classical
  have hExists (a : A) : ∃ n, a ∉ peelingStage edge S n := by
    refine ⟨S.card,?_⟩
    change a ∉ peelingCore edge S
    simp [hEmpty]
  let rank (a : A) := Nat.find (hExists a)
  refine ⟨rank,fun a ha b hb hEdge => ?_⟩
  by_contra! hOrd
  have hDrop (x : A) : x ∉ peelingStage edge S (rank x) := Nat.find_spec (hExists x)
  have hAlive (x : A) (n : ℕ) (hn : n < rank x) : x ∈ peelingStage edge S n :=
    not_not.mp (Nat.find_min (hExists x) hn)
  have hpos : 0 < rank a := by
    by_contra! hn
    have he : rank a = 0 := by omega
    exact hDrop a (he.symm ▸ ha)
  let n := rank a-1
  have hFinal : n+1 = rank a := by dsimp [n]; omega
  have h₁ : n < rank a := by dsimp [n]; omega
  have h₂ : n < rank b := by omega
  have h : a ∈ peelingStage edge S (n+1) :=
    mem_peelSinks.mpr ⟨hAlive a n h₁,b,hAlive b n h₂,hEdge⟩
  exact hDrop a (hFinal ▸ h)

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
