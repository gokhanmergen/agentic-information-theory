module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.DwellLP
public import Mathlib.Data.List.Infix

@[expose] public section

open scoped BigOperators

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

/-- Two paths either agree, or there is a distinguishing node while they still agree.
This is evaluated on lists of nodes, including the root, and allows a zero-dwell
distinguishing node. -/
def ObservableBranch (test : ℕ → Prop) : List ℕ → List ℕ → Prop
  | [], [] => True
  | u :: p, v :: q => u = v ∧ (test u ∨ ObservableBranch test p q)
  | _, _ => False

/-- Topology of the used part of an adaptive switching tree. The union of the paths
is finite, each begins at node zero, a common node has a common preceding path, and no
leaf can be an internal node on another path. -/
structure TreeTopology (H A : Type*) (a₀ : A) where
  action : ℕ → A
  path : H → List ℕ
  root : ∀ i, (path i).head? = some 0
  initial : action 0 = a₀
  simple : ∀ i, (path i).Nodup
  ancestry : ∀ i j, ∀ u ∈ path i, u ∈ path j →
    (path i).takeWhile (· ≠ u) = (path j).takeWhile (· ≠ u)
  leaf : ∀ i j, path i <+: path j → path i = path j

structure AdaptiveTree {H A : Type*} (D : A → H → H → ℝ) (a₀ : A) where
  topology : TreeTopology H A a₀
  dwell : ℕ → ℝ
  nonnegative : ∀ u, 0 ≤ dwell u
  observable : ∀ i j, ObservableBranch (fun u => 0 < D (topology.action u) i j)
    (topology.path i) (topology.path j)
  feasible : ∀ i j, i ≠ j →
    1 ≤ ((topology.path i).map fun u => dwell u * D (topology.action u) i j).sum

/-- The used node set of a fixed topology. -/
def TreeTopology.nodes {H A : Type*} {a₀ : A} [Fintype H]
    (t : TreeTopology H A a₀) : Finset ℕ :=
  Finset.univ.biUnion fun i => (t.path i).toFinset

/-- The distinct leaves of a fixed topology, indexed via the last node of each path. -/
def TreeTopology.leaves {H A : Type*} {a₀ : A} [Fintype H]
    (t : TreeTopology H A a₀) : Finset ℕ :=
  Finset.univ.image fun i => (t.path i).getLastD 0

/-- Pruning away unused nodes leaves at most one leaf per hypothesis. -/
theorem tree_used_leaf_bound {H A : Type*} {a₀ : A} [Fintype H]
    (t : TreeTopology H A a₀) : t.leaves.card ≤ Fintype.card H := by
  simpa [TreeTopology.leaves] using
    (Finset.card_image_le (s := (Finset.univ : Finset H))
      (f := fun i => (t.path i).getLastD 0))

def directedSwitchCost {A : Type*} (c : A → A → ℝ) (a : A) : List A → ℝ
  | [] => 0
  | b :: bs => c a b + directedSwitchCost c b bs

/-- Path cost, including the initially zero edge from the fixed action to the root. -/
def AdaptiveTree.cost {H A : Type*} {D : A → H → H → ℝ} {a₀ : A}
    (t : AdaptiveTree D a₀) (s : A → ℝ) (c : A → A → ℝ) (κ : ℝ) (i : H) : ℝ :=
  ((t.topology.path i).map fun u => s (t.topology.action u) * t.dwell u).sum +
    κ * directedSwitchCost c a₀ ((t.topology.path i).map t.topology.action)

/-- Competitor row labels retain all ordered, unequal pairs. -/
abbrev Competitor (H : Type*) := {ij : H × H // ij.1 ≠ ij.2}

def TreeTopology.dwellCoefficient {H A : Type*} {a₀ : A} [Fintype H]
    (t : TreeTopology H A a₀) (D : A → H → H → ℝ)
    (u : t.nodes) (ij : Competitor H) : ℝ :=
  if u.val ∈ t.path ij.val.1 then D (t.action u.val) ij.val.1 ij.val.2 else 0

def TreeTopology.dwellObjective {H A : Type*} {a₀ : A} [Fintype H]
    (t : TreeTopology H A a₀) (prior : H → ℝ) (s : A → ℝ) (u : t.nodes) : ℝ :=
  (∑ i, if u.val ∈ t.path i then prior i else 0) * s (t.action u.val)

open Classical in
/-- The attained strong dual for a fixed topology in Lemma 1. The columns are the used
nodes and the rows are precisely the ordered pairs of distinct hypotheses. -/
theorem tree_dwell_strong_duality {H A : Type*} [Fintype H] {a₀ : A}
    (t : TreeTopology H A a₀) (D : A → H → H → ℝ) (prior : H → ℝ) (s : A → ℝ)
    (hp : ∀ i, 0 < prior i) (hs : ∀ a, 0 < s a)
    (hfeas : ∃ x, DwellFeasible (t.dwellCoefficient D) x) :
    ∃ x ν, DwellFeasible (t.dwellCoefficient D) x ∧
      DwellDualFeasible (t.dwellCoefficient D) (t.dwellObjective prior s) ν ∧
      IsMinOn (sampleObjective (t.dwellObjective prior s))
        {y | DwellFeasible (t.dwellCoefficient D) y} x ∧
      IsMaxOn (fun w : Competitor H → ℝ => ∑ k, w k)
        {w | DwellDualFeasible (t.dwellCoefficient D) (t.dwellObjective prior s) w} ν ∧
      sampleObjective (t.dwellObjective prior s) x = ∑ k, ν k := by
  refine dwell_strong_duality _ _ (fun u => ?_) hfeas
  have hmem := u.property
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hmem
  have hi' : u.val ∈ t.path i := List.mem_toFinset.mp hi
  have hsum := Finset.single_le_sum
    (f := fun k => if u.val ∈ t.path k then prior k else 0)
    (fun k _ => by split <;> first | exact (hp k).le | exact le_rfl)
    (Finset.mem_univ i)
  simp only [hi', ite_true] at hsum
  exact mul_pos ((hp i).trans_le hsum) (hs _)

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
