import InfoTheory.PaperProofs.ZeroErrorBroadcastFreeLunch

/-!
# No free lunch for `K_m` minus a matching

Let `G` be a graph whose vertex set splits into two cliques (`side : V → Fin 2`), and in which
every vertex has at most one non-neighbour on the other side. Equivalently, the complement of
`G` is a matching (plus isolated vertices), i.e. `G = K_m − M` for a matching `M`. These are
exactly the graphs with `α(G) = χ̄(G) = 2` (when `M ≠ ∅`) that have no *swap*, i.e. no two
maximum independent sets differing in exactly one vertex.

We exhibit `|V| + 1` partitions of `V` into two cliques that separate every pair of distinct
vertices, and conclude from `rate_gap_of_clique_covers` that every point `(R₁, R₂)` of
`C(K̄_V, G)` with `R₁ ≥ ρ > 0` has `R₂ ≤ 1 − μ(ρ)` with `μ(ρ) > 0`. Since `Θ(G) = 2` whenever
`M ≠ ∅`, this says `ρ*(G) = 0`.

The partitions: `none` is the original two-clique partition; `some v` moves `v` and its partner
(its unique non-neighbour on the other side, if any) across.
-/

open InfoTheory InfoTheory.PaperProofs.ZeroErrorBroadcastFreeLunch

namespace InfoTheory.PaperProofs.ZeroErrorBroadcastCoBipartite

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The other side. -/
def flipSide (s : Fin 2) : Fin 2 := if s = 0 then 1 else 0

lemma flipSide_eq_iff : ∀ s t : Fin 2, flipSide s = t ↔ s ≠ t := by decide

lemma flipSide_inj : ∀ s t : Fin 2, flipSide s = flipSide t ↔ s = t := by decide

lemma ne_ne_eq : ∀ s t u : Fin 2, s ≠ t → u ≠ t → s = u := by decide

/-- The family of two-clique partitions, indexed by `Option V`. -/
def part (G : SimpleGraph V) [DecidableRel G.Adj] (side : V → Fin 2) : Option V → V → Fin 2
  | none, x => side x
  | some v, x => if x = v ∨ (side x ≠ side v ∧ ¬ G.Adj x v) then flipSide (side x) else side x

variable (G : SimpleGraph V) [DecidableRel G.Adj] (side : V → Fin 2)

/-- Each partition in the family consists of cliques of `G`. -/
lemma part_clique
    (hside : ∀ a b, a ≠ b → side a = side b → G.Adj a b)
    (hmatch : ∀ a b c, side b ≠ side a → side c ≠ side a → ¬ G.Adj a b → ¬ G.Adj a c → b = c)
    (o : Option V) (a b : V) (hab : a ≠ b) (h : part G side o a = part G side o b) :
    G.Adj a b := by
  cases o with
  | none => exact hside a b hab h
  | some v =>
    simp only [part] at h
    by_cases ha : a = v ∨ (side a ≠ side v ∧ ¬ G.Adj a v) <;>
      by_cases hb : b = v ∨ (side b ≠ side v ∧ ¬ G.Adj b v) <;>
      simp only [ha, hb, ite_true, ite_false] at h
    · -- both moved
      rw [flipSide_inj] at h
      rcases ha with rfl | ⟨ha1, ha2⟩
      · rcases hb with rfl | ⟨hb1, _⟩
        · exact absurd rfl hab
        · exact absurd h.symm hb1
      · rcases hb with rfl | ⟨hb1, hb2⟩
        · exact absurd h ha1
        · exact absurd (hmatch v a b (fun e => ha1 e) (fun e => hb1 e)
            (fun e => ha2 e.symm) (fun e => hb2 e.symm)) hab
    · -- `a` moved, `b` stayed
      rw [flipSide_eq_iff] at h
      push Not at hb
      rcases ha with rfl | ⟨ha1, ha2⟩
      · exact (G.adj_comm _ _).mp (hb.2 (fun e => h e.symm))
      · by_contra hn
        have hbv : side v ≠ side a := fun e => ha1 e.symm
        exact hb.1 (hmatch a b v (fun e => h e.symm) hbv hn ha2)
    · -- `b` moved, `a` stayed
      rw [eq_comm, flipSide_eq_iff] at h
      push Not at ha
      rcases hb with rfl | ⟨hb1, hb2⟩
      · exact ha.2 (fun e => h e.symm)
      · by_contra hn
        have hav : side v ≠ side b := fun e => hb1 e.symm
        exact ha.1 (hmatch b a v (fun e => h e.symm) hav (fun e => hn ((G.adj_comm _ _).mp e)) hb2)
    · -- neither moved
      exact hside a b hab h

/-- The family separates every pair of distinct vertices. -/
lemma part_sep (a b : V) (hab : a ≠ b) : ∃ o, part G side o a ≠ part G side o b := by
  by_cases hs : side a = side b
  · refine ⟨some a, ?_⟩
    have hb : ¬ (b = a ∨ (side b ≠ side a ∧ ¬ G.Adj b a)) := by
      push Not; exact ⟨fun e => hab e.symm, fun e => absurd hs.symm e⟩
    simp only [part, true_or, ite_true, hb, ite_false]
    intro e
    exact (flipSide_eq_iff _ _).mp e hs
  · exact ⟨none, hs⟩

/-- **No free lunch for `K_m` minus a matching.** If `V` is covered by two cliques of `G` and every
vertex has at most one non-neighbour on the other side, then for every `ρ > 0` there is `μ > 0`
with `R₂ ≤ 1 − μ` at every point `(R₁, R₂)` of `C(K̄_V, G)` with `R₁ ≥ ρ`. -/
theorem rate_gap
    (hside : ∀ a b, a ≠ b → side a = side b → G.Adj a b)
    (hmatch : ∀ a b c, side b ≠ side a → side c ≠ side a → ¬ G.Adj a b → ¬ G.Adj a c → b = c)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ R₁ R₂ : ℝ, ρ ≤ R₁ → InRegion G R₁ R₂ → R₂ ≤ 1 - μ := by
  let e := Fintype.equivFin (Option V)
  have hr : 0 < Fintype.card (Option V) := Fintype.card_pos
  let f : Fin (Fintype.card (Option V)) → V → Fin 2 := fun j => part G side (e.symm j)
  have hcl : ∀ j a b, a ≠ b → f j a = f j b → G.Adj a b := fun j a b hab h =>
    part_clique G side hside hmatch (e.symm j) a b hab h
  have hsep : ∀ a b, a ≠ b → ∃ j, f j a ≠ f j b := by
    intro a b hab
    obtain ⟨o, ho⟩ := part_sep G side a b hab
    exact ⟨e o, by simpa [f] using ho⟩
  obtain ⟨μ, hμ, h⟩ := rate_gap_of_clique_covers (G := G) 2 _ f (by norm_num) hr hcl hsep hρ
  have hl : log2 ((2 : ℕ) : ℝ) = 1 := by
    unfold log2; push_cast; exact div_self (Real.log_pos (by norm_num)).ne'
  exact ⟨μ, hμ, fun R₁ R₂ h1 h2 => hl ▸ h R₁ R₂ h1 h2⟩

/-- Consequently `(ρ, 1) = (ρ, log₂ Θ(G))` is not in the region for any `ρ > 0`: `ρ*(G) = 0`. -/
theorem no_free_lunch
    (hside : ∀ a b, a ≠ b → side a = side b → G.Adj a b)
    (hmatch : ∀ a b c, side b ≠ side a → side c ≠ side a → ¬ G.Adj a b → ¬ G.Adj a c → b = c)
    {ρ : ℝ} (hρ : 0 < ρ) : ¬ InRegion G ρ 1 := by
  intro hreg
  obtain ⟨μ, hμ, h⟩ := rate_gap G side hside hmatch hρ
  have := h ρ 1 le_rfl hreg
  linarith

end InfoTheory.PaperProofs.ZeroErrorBroadcastCoBipartite

run_cmd do
  for result in [
      ``InfoTheory.PaperProofs.ZeroErrorBroadcastCoBipartite.part_clique,
      ``InfoTheory.PaperProofs.ZeroErrorBroadcastCoBipartite.part_sep,
      ``InfoTheory.PaperProofs.ZeroErrorBroadcastCoBipartite.rate_gap,
      ``InfoTheory.PaperProofs.ZeroErrorBroadcastCoBipartite.no_free_lunch] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
