import InfoTheory.PaperProofs.RenewalCtwRedundancySupport.Coding
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Ring

/-! Finite restrictions of the binary stop/split prior, yielding the exact unbounded coding law. -/

namespace InfoTheory.PaperProofs.RenewalCtwRedundancy

open scoped BigOperators

/-- Binary trees stopped at a prescribed maximum depth, with no decision at the cutoff. -/
def TreeAt : ℕ → Type
  | 0 => Unit
  | d + 1 => Option (TreeAt d × TreeAt d)

instance treeAtFintype (d : ℕ) : Fintype (TreeAt d) := by
  induction d with
  | zero => unfold TreeAt; infer_instance
  | succ d ih => letI := ih; unfold TreeAt; infer_instance

def TreeAt.toTree : (d : ℕ) → TreeAt d → Tree
  | 0, _ => .leaf
  | d + 1, none => .leaf
  | d + 1, some (u, v) => .split (toTree d u) (toTree d v)

noncomputable def treeAtPrior : (d : ℕ) → TreeAt d → ℝ
  | 0, _ => 1
  | _ + 1, none => 1 / 2
  | d + 1, some (u, v) => treeAtPrior d u * treeAtPrior d v / 2

theorem treeAtPrior_nonneg (d : ℕ) (tree : TreeAt d) : 0 ≤ treeAtPrior d tree := by
  induction d with
  | zero => norm_num [treeAtPrior]
  | succ d ih =>
    change Option (TreeAt d × TreeAt d) at tree
    rcases tree with _ | ⟨u, v⟩
    · norm_num [treeAtPrior]
    · exact div_nonneg (mul_nonneg (ih u) (ih v)) (by norm_num)

theorem depthWeight_eq_mixture (d : ℕ) (rs : List Row) :
    depthWeight d rs = ∑ tree : TreeAt d, treeAtPrior d tree * treeWeight (TreeAt.toTree d tree) rs := by
  induction d generalizing rs with
  | zero =>
    change kt (rs.map Prod.snd) =
      ∑ tree : Unit, (1 : ℝ) * kt (rs.map Prod.snd)
    simp
  | succ d ih =>
    change depthWeight (d + 1) rs =
      ∑ tree : Option (TreeAt d × TreeAt d),
        treeAtPrior (d + 1) tree * treeWeight (TreeAt.toTree (d + 1) tree) rs
    rw [Fintype.sum_option]
    let z (u : TreeAt d) := treeAtPrior d u * treeWeight (TreeAt.toTree d u) (child false rs)
    let o (v : TreeAt d) := treeAtPrior d v * treeWeight (TreeAt.toTree d v) (child true rs)
    have h (u v : TreeAt d) :
        treeAtPrior d u * treeAtPrior d v / 2 *
            ((2⁻¹ : ℝ) ^ missing rs * treeWeight (TreeAt.toTree d u) (child false rs) *
              treeWeight (TreeAt.toTree d v) (child true rs)) =
          ((2⁻¹ : ℝ) ^ missing rs / 2) * (z u * o v) := by
      dsimp [z, o]
      ring
    simp only [Fintype.sum_prod_type, depthWeight, treeAtPrior, TreeAt.toTree, treeWeight, h]
    rw [ih (child false rs), ih (child true rs)]
    change (kt (rs.map Prod.snd) + (2⁻¹ : ℝ) ^ missing rs * (∑ u, z u) * (∑ v, o v)) / 2 =
      1 / 2 * kt (rs.map Prod.snd) +
        ∑ u, ∑ v, ((2⁻¹ : ℝ) ^ missing rs / 2) * (z u * o v)
    have hs :
        (∑ u, ∑ v, ((2⁻¹ : ℝ) ^ missing rs / 2) * (z u * o v)) =
          ((2⁻¹ : ℝ) ^ missing rs / 2) * (∑ u, z u) * (∑ v, o v) := by
      calc
        _ = ∑ u, (((2⁻¹ : ℝ) ^ missing rs / 2) * z u) * (∑ v, o v) := by
          apply Finset.sum_congr rfl
          intro u _
          rw [Finset.mul_sum]
          simp_rw [mul_assoc]
        _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum]
    rw [hs]
    ring

theorem treeAtPrior_sum (d : ℕ) : ∑ tree : TreeAt d, treeAtPrior d tree = 1 := by
  simpa only [depthWeight_nil, treeWeight_nil, mul_one] using (depthWeight_eq_mixture d []).symm

/-- An event estimate uniform over the tree components also holds for infinite-depth CTW. -/
theorem ctw_event_le_of_tree_event_le {n : ℕ} (event : Finset (Word n)) {bound : ℝ}
    (h : ∀ tree : Tree, ∑ w ∈ event, treeWeight tree (rows (List.ofFn w)) ≤ bound) :
    ∑ w ∈ event, ctwWeight (List.ofFn w) ≤ bound := by
  simp only [ctwWeight, List.length_ofFn, depthWeight_eq_mixture]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  calc
    _ ≤ ∑ tree : TreeAt n, treeAtPrior n tree * bound :=
      Finset.sum_le_sum fun tree _ => mul_le_mul_of_nonneg_left (h _) (treeAtPrior_nonneg _ _)
    _ = bound := by rw [← Finset.sum_mul, treeAtPrior_sum, one_mul]

end InfoTheory.PaperProofs.RenewalCtwRedundancy
