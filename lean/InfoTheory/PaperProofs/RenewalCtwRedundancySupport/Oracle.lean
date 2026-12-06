import InfoTheory.PaperProofs.RenewalCtwRedundancySupport.Coding
import InfoTheory.PaperProofs.RenewalCtwRedundancySupport.KrichevskyTrofimov
import Mathlib.Topology.UnitInterval

/-! Pointwise comparison with a fixed-parameter context tree. -/

namespace InfoTheory.PaperProofs.RenewalCtwRedundancy

/-- A tree with Bernoulli parameters at its leaves. -/
inductive ParamTree
  | leaf (q : unitInterval)
  | split (zero one : ParamTree)

def ParamTree.shape : ParamTree → Tree
  | .leaf _ => .leaf
  | .split zero one => .split zero.shape one.shape

noncomputable def paramWeight : ParamTree → List Row → ℝ
  | .leaf q, rs => (1 - (q : ℝ)) ^ (rs.map Prod.snd).count false *
      (q : ℝ) ^ (rs.map Prod.snd).count true
  | .split zero one, rs =>
    (2⁻¹ : ℝ) ^ missing rs * paramWeight zero (child false rs) * paramWeight one (child true rs)

theorem paramWeight_nonneg (tree : ParamTree) (rs : List Row) : 0 ≤ paramWeight tree rs := by
  induction tree generalizing rs with
  | leaf q =>
    exact mul_nonneg (pow_nonneg (sub_nonneg.mpr q.2.2) _) (pow_nonneg q.2.1 _)
  | split zero one hz ho =>
    exact mul_nonneg (mul_nonneg (by positivity) (hz _)) (ho _)

noncomputable def leafFactor (n : ℕ) : ℝ := 2 / (Real.pi * ((n : ℝ) + 1))

/-- Multiplying the KT comparisons across the leaves gives a uniform block oracle bound. -/
theorem treeWeight_ge_parameters (tree : ParamTree) (rs : List Row) {n : ℕ}
    (hn : rs.length ≤ n) :
    leafFactor n ^ tree.shape.leaves * paramWeight tree rs ≤ treeWeight tree.shape rs := by
  induction tree generalizing rs with
  | leaf q =>
    have hc : leafFactor n ≤ leafFactor rs.length := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      have hn' : (rs.length : ℝ) ≤ n := by exact_mod_cast hn
      exact mul_le_mul_of_nonneg_left (by linarith) Real.pi_pos.le
    have hkt := kt_ge_bernoulli (rs.map Prod.snd) q.2.1 q.2.2
    simp only [List.length_map] at hkt
    simpa only [ParamTree.shape, Tree.leaves, pow_one, treeWeight] using
      (mul_le_mul_of_nonneg_right hc (paramWeight_nonneg (.leaf q) rs)).trans hkt
  | split zero one hz ho =>
    have hc (b : Bool) : (child b rs).length ≤ n :=
      (List.length_filterMap_le _ _).trans hn
    have h0 := hz (child false rs) (hc false)
    have h1 := ho (child true rs) (hc true)
    have hpair := mul_le_mul h0 h1
      (mul_nonneg (pow_nonneg (by unfold leafFactor; positivity) _) (paramWeight_nonneg _ _))
      (treeWeight_pos _ _).le
    have hm := mul_le_mul_of_nonneg_left hpair (pow_nonneg (show (0 : ℝ) ≤ 2⁻¹ by norm_num) (missing rs))
    simpa only [ParamTree.shape, Tree.leaves, pow_add, paramWeight, treeWeight,
      mul_mul_mul_comm, mul_assoc, mul_left_comm] using hm

private theorem rowsFrom_length (history word : List Bool) : (rowsFrom history word).length =
    word.length := by
  induction word generalizing history with
  | nil => rfl
  | cons b rest ih => simp [rowsFrom, ih]

/-- The exact unbounded model penalty and a uniform per-leaf parameter penalty. -/
theorem ctwWeight_ge_parameter_tree (tree : ParamTree) (word : List Bool) :
    (2⁻¹ : ℝ) ^ tree.shape.nodes * leafFactor word.length ^ tree.shape.leaves *
      paramWeight tree (rows word) ≤ ctwWeight word := by
  have hf := treeWeight_ge_parameters tree (rows word) (n := word.length)
    (by simp [rows, rowsFrom_length])
  have hprior : 0 ≤ (2⁻¹ : ℝ) ^ tree.shape.nodes :=
    pow_nonneg (by norm_num) _
  simpa only [mul_assoc] using
    (mul_le_mul_of_nonneg_left hf hprior).trans (ctwWeight_ge_tree tree.shape word)

end InfoTheory.PaperProofs.RenewalCtwRedundancy
