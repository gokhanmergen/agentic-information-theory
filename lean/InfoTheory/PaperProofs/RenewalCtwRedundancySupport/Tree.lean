import Mathlib.Basic.Real.Basic
import Mathlib.Data.List.Count
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The binary unknown-past KT model and Willems's stop/split recursion. -/

namespace InfoTheory.PaperProofs.RenewalCtwRedundancy

/-- Each row contains the available history, most recent bit first, and the next bit. -/
abbrev Row := List Bool × Bool

/-- The chronological rows of a word, starting with a specified reversed history. -/
def rowsFrom (history : List Bool) : List Bool → List Row
  | [] => []
  | b :: rest => (history, b) :: rowsFrom (b :: history) rest

def rows (word : List Bool) : List Row := rowsFrom [] word

def outcome (b : Bool) (zeros ones : ℕ) : ℕ := if b then ones else zeros

noncomputable def ktStep (zeros ones : ℕ) (b : Bool) : ℝ :=
  ((outcome b zeros ones : ℝ) + 1 / 2) / (zeros + ones + 1)

/-- KT predictions starting from given counts. -/
noncomputable def ktFrom (zeros ones : ℕ) : List Bool → ℝ
  | [] => 1
  | b :: rest => ktStep zeros ones b *
      ktFrom (zeros + if b then 0 else 1) (ones + if b then 1 else 0) rest

noncomputable def kt (bits : List Bool) : ℝ := ktFrom 0 0 bits

theorem ktStep_pos (a b : ℕ) (bit : Bool) : 0 < ktStep a b bit := by
  cases bit <;> simp [ktStep, outcome] <;> positivity

theorem ktStep_add (a b : ℕ) : ktStep a b false + ktStep a b true = 1 := by
  simp only [ktStep, outcome, Bool.false_eq_true, ↓reduceIte]
  rw [← add_div]
  have h : (a : ℝ) + b + 1 ≠ 0 := by positivity
  apply (div_eq_iff h).2
  ring

theorem ktFrom_pos (a b : ℕ) (bits : List Bool) : 0 < ktFrom a b bits := by
  induction bits generalizing a b with
  | nil => simp [ktFrom]
  | cons bit rest ih => exact mul_pos (ktStep_pos a b bit) (ih _ _)

theorem ktFrom_append_bit (a b : ℕ) (bits : List Bool) :
    ktFrom a b (bits ++ [false]) + ktFrom a b (bits ++ [true]) = ktFrom a b bits := by
  induction bits generalizing a b with
  | nil => simpa [ktFrom] using ktStep_add a b
  | cons bit rest ih =>
    simp only [List.cons_append, ktFrom, ← mul_add]
    rw [ih]

/-- Rows reaching the indicated binary child, with one bit of history consumed. -/
def child (bit : Bool) (rs : List Row) : List Row :=
  rs.filterMap fun r => match r.1 with
    | [] => none
    | b :: past => if b = bit then some (past, r.2) else none

def missing (rs : List Row) : ℕ := (rs.filter fun r => r.1.isEmpty).length

inductive Tree
  | leaf
  | split (zero one : Tree)

def Tree.nodes : Tree → ℕ
  | .leaf => 1
  | .split zero one => zero.nodes + one.nodes + 1

def Tree.leaves : Tree → ℕ
  | .leaf => 1
  | .split zero one => zero.leaves + one.leaves

def Tree.height : Tree → ℕ
  | .leaf => 0
  | .split zero one => max zero.height one.height + 1

theorem Tree.nodes_eq (tree : Tree) : tree.nodes + 1 = 2 * tree.leaves := by
  induction tree with
  | leaf => rfl
  | split zero one hzero hone => simp only [Tree.nodes, Tree.leaves]; omega

/-- Likelihood of a tree's independent KT estimators and fair missing-history predictions. -/
noncomputable def treeWeight : Tree → List Row → ℝ
  | .leaf, rs => kt (rs.map Prod.snd)
  | .split zero one, rs =>
    (2⁻¹ : ℝ) ^ missing rs * treeWeight zero (child false rs) *
      treeWeight one (child true rs)

theorem treeWeight_pos (tree : Tree) (rs : List Row) : 0 < treeWeight tree rs := by
  induction tree generalizing rs with
  | leaf => exact ktFrom_pos _ _ _
  | split zero one hzero hone =>
    simp only [treeWeight]
    exact mul_pos (mul_pos (by positivity) (hzero _)) (hone _)

theorem treeWeight_nil (tree : Tree) : treeWeight tree [] = 1 := by
  induction tree with
  | leaf => rfl
  | split zero one hzero hone => simp [treeWeight, child, missing, hzero, hone]

theorem child_append (bit : Bool) (rs ss : List Row) :
    child bit (rs ++ ss) = child bit rs ++ child bit ss := by
  simp [child]

theorem missing_append (rs ss : List Row) : missing (rs ++ ss) = missing rs + missing ss := by
  simp [missing]

@[simp] theorem child_singleton_nil (bit out : Bool) :
    child bit [([], out)] = [] := rfl

@[simp] theorem child_singleton_cons (bit head out : Bool) (past : List Bool) :
    child bit [(head :: past, out)] = if head = bit then [(past, out)] else [] := by
  cases bit <;> cases head <;> rfl

@[simp] theorem missing_singleton_nil (out : Bool) : missing [([], out)] = 1 := rfl

@[simp] theorem missing_singleton_cons (bit out : Bool) (past : List Bool) :
    missing [(bit :: past, out)] = 0 := rfl

/-- The likelihood is a sequential probability on adding any one next observation. -/
theorem treeWeight_append_bit (tree : Tree) (rs : List Row) (history : List Bool) :
    treeWeight tree (rs ++ [(history, false)]) +
      treeWeight tree (rs ++ [(history, true)]) = treeWeight tree rs := by
  induction tree generalizing rs history with
  | leaf =>
    simpa [treeWeight, kt] using ktFrom_append_bit 0 0 (rs.map Prod.snd)
  | split zero one hzero hone =>
    cases history with
    | nil =>
      simp [treeWeight, child_append, missing_append, pow_succ]
      ring
    | cons bit past =>
      cases bit
      · simp [treeWeight, child_append, missing_append]
        rw [← add_mul, ← mul_add, hzero]
      · simp [treeWeight, child_append, missing_append]
        rw [← mul_add, hone]

/-- A depth cutoff stops with probability one at the cutoff.
Above it, this is the equal stop/split recursion with the fair missing child. -/
noncomputable def depthWeight : ℕ → List Row → ℝ
  | 0, rs => kt (rs.map Prod.snd)
  | d + 1, rs =>
    (kt (rs.map Prod.snd) +
      (2⁻¹ : ℝ) ^ missing rs * depthWeight d (child false rs) *
        depthWeight d (child true rs)) / 2

theorem depthWeight_pos (d : ℕ) (rs : List Row) : 0 < depthWeight d rs := by
  induction d generalizing rs with
  | zero => exact ktFrom_pos _ _ _
  | succ d ih =>
    exact div_pos (add_pos (ktFrom_pos _ _ _) (mul_pos
      (mul_pos (by positivity) (ih _)) (ih _))) (by norm_num)

theorem depthWeight_nil (d : ℕ) : depthWeight d [] = 1 := by
  induction d with
  | zero => rfl
  | succ d ih => norm_num [depthWeight, kt, ktFrom, child, missing, ih]

theorem kt_singleton (bit : Bool) : kt [bit] = 1 / 2 := by
  cases bit <;> norm_num [kt, ktFrom, ktStep, outcome]

theorem depthWeight_singleton (d : ℕ) (r : Row) : depthWeight d [r] = 1 / 2 := by
  induction d generalizing r with
  | zero => exact kt_singleton r.2
  | succ d ih =>
    rcases r with ⟨history, bit⟩
    cases history with
    | nil => norm_num [depthWeight, depthWeight_nil, kt_singleton]
    | cons head past =>
      cases head <;> norm_num [depthWeight, depthWeight_nil, ih, kt_singleton]

theorem depthWeight_ge_treeWeight (tree : Tree) {d : ℕ} (h : tree.height ≤ d)
    (rs : List Row) : (2⁻¹ : ℝ) ^ tree.nodes * treeWeight tree rs ≤ depthWeight d rs := by
  induction tree generalizing d rs with
  | leaf =>
    cases d with
    | zero =>
      simp only [Tree.nodes, treeWeight, depthWeight, pow_one]
      have hk : 0 < kt (rs.map Prod.snd) := ktFrom_pos _ _ _
      linarith
    | succ d =>
      simp only [Tree.nodes, treeWeight, depthWeight, pow_one]
      have hp : 0 ≤ (2⁻¹ : ℝ) ^ missing rs *
          depthWeight d (child false rs) * depthWeight d (child true rs) :=
        mul_nonneg (mul_nonneg (by positivity) (depthWeight_pos _ _).le) (depthWeight_pos _ _).le
      linarith
  | split zero one hzero hone =>
    cases d with
    | zero => simp [Tree.height] at h
    | succ d =>
      have hz : zero.height ≤ d := by
        simpa [Tree.height] using (Nat.le_of_succ_le_succ h).trans' (le_max_left _ _)
      have ho : one.height ≤ d := by
        simpa [Tree.height] using (Nat.le_of_succ_le_succ h).trans' (le_max_right _ _)
      have hp := mul_le_mul (hzero hz (child false rs)) (hone ho (child true rs))
        (mul_nonneg (by positivity) (treeWeight_pos _ _).le) (depthWeight_pos _ _).le
      have hm := mul_le_mul_of_nonneg_left hp (show 0 ≤ (2⁻¹ : ℝ) ^ missing rs by positivity)
      have hk : 0 < kt (rs.map Prod.snd) := ktFrom_pos _ _ _
      simp only [Tree.nodes, pow_add, pow_one, treeWeight, depthWeight]
      calc
        _ = ((2⁻¹ : ℝ) ^ missing rs *
              ((2⁻¹ : ℝ) ^ zero.nodes * treeWeight zero (child false rs) *
                ((2⁻¹ : ℝ) ^ one.nodes * treeWeight one (child true rs)))) / 2 := by ring
        _ ≤ _ := by
          rw [mul_assoc]
          linarith

end InfoTheory.PaperProofs.RenewalCtwRedundancy
