import InfoTheory.PaperProofs.ZeroErrorBroadcastFreeLunch

/-!
# A swap-free perfect graph with an unsplit edge

`G10` is the complement of the line graph of the bipartite graph `B10 = K_{3,3} − u₁w₁ + u₁p + qw₁`.
Its vertices ("letters") are the ten edges of `B10`, numbered

  `0 = u₁w₂, 1 = u₁w₃, 2 = u₂w₁, 3 = u₂w₂, 4 = u₂w₃, 5 = u₃w₁, 6 = u₃w₂, 7 = u₃w₃, 8 = u₁p, 9 = qw₁`,

and two letters are adjacent (confusable) iff the edges are disjoint. We prove the finite facts
behind the counterexample to "Conjecture P" in
`attempts/zero-error-broadcast-channel/2026-12-06-claude-opus-5-5-split-letter.md`:

* `indep_card_le_three`: every independent set has at most three letters (`α(G10) ≤ 3`; the six
  stars show `α = 3`), via an explicit partition into three cliques (`col`);
* `no_swap`: no two independent 3-sets differ in exactly one letter (no `α`-critical edge);
* `forced`: every partition into three cliques puts the adjacent letters `8 = e` and `9 = f` in the
  same clique, so the edge `ef` is split by no minimum clique partition.

Perfection of `G10` (complement of a line graph of a bipartite graph) is a paper fact.
-/

namespace InfoTheory.PaperProofs.ZeroErrorBroadcastSplitLetter

/-- `U`-endpoint of each letter: `0 = u₁, 1 = u₂, 2 = u₃, 3 = q`. -/
def uEnd : Fin 10 → Fin 4 := ![0, 0, 1, 1, 1, 2, 2, 2, 0, 3]

/-- `W`-endpoint of each letter: `0 = w₁, 1 = w₂, 2 = w₃, 3 = p`. -/
def wEnd : Fin 10 → Fin 4 := ![1, 2, 0, 1, 2, 0, 1, 2, 3, 0]

/-- Confusability graph: distinct letters are adjacent iff the edges of `B10` are disjoint. -/
def G10 : SimpleGraph (Fin 10) where
  Adj a b := a ≠ b ∧ uEnd a ≠ uEnd b ∧ wEnd a ≠ wEnd b
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel G10.Adj := fun a b => by
  unfold G10; exact inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- An explicit partition into three cliques (a proper 3-edge-colouring of `B10`). -/
def col : Fin 10 → Fin 3 := ![0, 1, 0, 1, 2, 1, 2, 0, 2, 2]

theorem col_clique : ∀ a b : Fin 10, a ≠ b → col a = col b → G10.Adj a b := by decide

/-- `α(G10) ≤ 3`. -/
theorem indep_card_le_three (S : Finset (Fin 10))
    (hS : ∀ a ∈ S, ∀ b ∈ S, ¬ G10.Adj a b) : S.card ≤ 3 := by
  have hinj : Set.InjOn col S := by
    intro a ha b hb hab
    by_contra hne
    exact hS a ha b hb (col_clique a b hne hab)
  simpa using Finset.card_le_card_of_injOn col (fun _ _ => Finset.mem_univ _) hinj

/-- The stars at `u₁` and `w₁` are independent 3-sets containing `e = 8` and `f = 9`. -/
theorem stars_indep :
    (∀ a ∈ ({8, 0, 1} : Finset (Fin 10)), ∀ b ∈ ({8, 0, 1} : Finset (Fin 10)), ¬ G10.Adj a b) ∧
    (∀ a ∈ ({9, 2, 5} : Finset (Fin 10)), ∀ b ∈ ({9, 2, 5} : Finset (Fin 10)), ¬ G10.Adj a b) := by
  decide

/-- `e = 8` and `f = 9` are adjacent (confusable). -/
theorem adj_ef : G10.Adj 8 9 := by decide

/-- No swap: there are no adjacent `a, b` and an independent pair `{i, j}` (disjoint from `a, b`)
with both `{i, j, a}` and `{i, j, b}` independent. Since `α(G10) = 3`, this says that no two
maximum independent sets differ in exactly one letter. -/
theorem no_swap : ∀ a b i j : Fin 10, G10.Adj a b → i ≠ j → ¬ G10.Adj i j →
    i ≠ a → j ≠ a → i ≠ b → j ≠ b →
    ¬ G10.Adj i a → ¬ G10.Adj j a → ¬ G10.Adj i b → ¬ G10.Adj j b → False := by
  decide

lemma tri (x y z : Fin 3) (h1 : x ≠ y) (h2 : x ≠ z) (h3 : y ≠ z) :
    x.val + y.val + z.val = 3 := by
  revert x y z; decide

/-- Every partition of `G10` into three cliques puts `e = 8` and `f = 9` in the same clique. -/
theorem forced (c : Fin 10 → Fin 3)
    (hc : ∀ a b : Fin 10, a ≠ b → c a = c b → G10.Adj a b) : c 8 = c 9 := by
  have d : ∀ a b : Fin 10, a ≠ b → ¬ G10.Adj a b → c a ≠ c b :=
    fun a b hab hn h => hn (hc a b hab h)
  have s1 := tri _ _ _ (d 8 0 (by decide) (by decide)) (d 8 1 (by decide) (by decide))
    (d 0 1 (by decide) (by decide))
  have s2 := tri _ _ _ (d 2 3 (by decide) (by decide)) (d 2 4 (by decide) (by decide))
    (d 3 4 (by decide) (by decide))
  have s3 := tri _ _ _ (d 5 6 (by decide) (by decide)) (d 5 7 (by decide) (by decide))
    (d 6 7 (by decide) (by decide))
  have t1 := tri _ _ _ (d 9 2 (by decide) (by decide)) (d 9 5 (by decide) (by decide))
    (d 2 5 (by decide) (by decide))
  have t2 := tri _ _ _ (d 0 3 (by decide) (by decide)) (d 0 6 (by decide) (by decide))
    (d 3 6 (by decide) (by decide))
  have t3 := tri _ _ _ (d 1 4 (by decide) (by decide)) (d 1 7 (by decide) (by decide))
    (d 4 7 (by decide) (by decide))
  apply Fin.ext
  omega

end InfoTheory.PaperProofs.ZeroErrorBroadcastSplitLetter

run_cmd do
  for result in [
      ``InfoTheory.PaperProofs.ZeroErrorBroadcastSplitLetter.col_clique,
      ``InfoTheory.PaperProofs.ZeroErrorBroadcastSplitLetter.indep_card_le_three,
      ``InfoTheory.PaperProofs.ZeroErrorBroadcastSplitLetter.stars_indep,
      ``InfoTheory.PaperProofs.ZeroErrorBroadcastSplitLetter.adj_ef,
      ``InfoTheory.PaperProofs.ZeroErrorBroadcastSplitLetter.no_swap,
      ``InfoTheory.PaperProofs.ZeroErrorBroadcastSplitLetter.forced] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
