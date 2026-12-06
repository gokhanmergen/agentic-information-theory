import InfoTheory.Solutions.PolarCodeScalingExponentSupport.Bhattacharyya
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Data.Nat.Choose.Sum

/-! Finite Hamming-weight counts and the geometric tail used at both endpoints. -/

open scoped BigOperators

namespace InfoTheory.Solutions.PolarCodeScalingExponent

private def binarySupport {Ι : Type*} [Fintype Ι] (v : Ι → ZMod 2) : Finset Ι :=
  Finset.univ.filter fun i => v i ≠ 0

private theorem binarySupport_injective {Ι : Type*} [Fintype Ι] :
    Function.Injective (@binarySupport Ι _) := by
  intro v u h
  funext i
  have hh : v i ≠ 0 ↔ u i ≠ 0 := by
    simpa only [binarySupport, Finset.mem_filter, Finset.mem_univ, true_and] using
      (show i ∈ binarySupport v ↔ i ∈ binarySupport u by rw [h])
  rcases zmodTwo_eq_zero_or_one (v i) with hv | hv <;>
    rcases zmodTwo_eq_zero_or_one (u i) with hu | hu <;>
    simp_all [show (1 : ZMod 2) ≠ 0 by decide]

/-- Binary words of weight `d` inject into the `d`-element supports. -/
theorem binaryWeight_fiber_card_le {Ι : Type*} [Fintype Ι]
    (S : Finset (Ι → ZMod 2)) (d : ℕ) :
    (S.filter fun v => binaryWeight v = d).card ≤ (Fintype.card Ι).choose d := by
  classical
  rw [← Finset.card_univ, ← Finset.card_powersetCard]
  refine Finset.card_le_card_of_injOn binarySupport ?_ binarySupport_injective.injOn
  intro v hv
  exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hv).2⟩

/-- The weighted mass of any set of binary vectors of minimum weight
`d`, with a bound independent of the subspace or coset. -/
theorem binaryWeight_geometric_tail {Ι : Type*} [Fintype Ι]
    (S : Finset (Ι → ZMod 2)) (d : ℕ) (z : ℝ) (hz : 0 ≤ z)
    (hsmall : (Fintype.card Ι : ℝ) * z ≤ 1 / 2)
    (hd : ∀ v ∈ S, d ≤ binaryWeight v) :
    (∑ v ∈ S, z ^ binaryWeight v) ≤ 2 * ((Fintype.card Ι : ℝ) * z) ^ d := by
  classical
  let n := Fintype.card Ι
  let a : ℝ := (n : ℝ) * z
  have ha : 0 ≤ a := mul_nonneg (Nat.cast_nonneg _) hz
  let e : (Ι → ZMod 2) ↪ Finset Ι := ⟨binarySupport, binarySupport_injective⟩
  let f (k : ℕ) := if d ≤ k then z ^ k else 0
  calc
    _ = ∑ t ∈ S.map e, f t.card := by
      rw [Finset.sum_map]
      exact Finset.sum_congr rfl fun v hv => by
        change z ^ binaryWeight v = f (binaryWeight v)
        rw [show f (binaryWeight v) = z ^ binaryWeight v from ite_eq_left (hd v hv)]
    _ ≤ ∑ t ∈ (Finset.univ : Finset Ι).powerset, f t.card := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun t _ => Finset.mem_powerset.mpr (Finset.subset_univ _)) ?_
      intro t _ _
      unfold f
      split_ifs
      · exact pow_nonneg hz _
      · rfl
    _ = ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * f k := by
      rw [Finset.sum_powerset_apply_card]
      simp only [Finset.card_univ, nsmul_eq_mul, n]
    _ ≤ ∑ k ∈ Finset.range (n + 1), if d ≤ k then a ^ k else 0 := by
      refine Finset.sum_le_sum fun k _ => ?_
      by_cases hk : d ≤ k
      · have hn : (n.choose k : ℝ) ≤ (n : ℝ) ^ k := by exact_mod_cast Nat.choose_le_pow n k
        unfold f
        rw [ite_eq_left hk, ite_eq_left hk, mul_pow]
        exact mul_le_mul_of_nonneg_right hn (pow_nonneg hz _)
      · simp [f, hk]
    _ = ∑ k ∈ Finset.Ico d (n + 1), a ^ k := by
      rw [← Finset.sum_filter]
      congr 1
      ext k
      simp [and_comm]
    _ ≤ _ := by
      have ha₁ : a < 1 := lt_of_le_of_lt hsmall (by norm_num)
      refine (geom_sum_Ico_le_of_lt_one ha ha₁).trans ?_
      apply (div_le_iff₀ (sub_pos.mpr ha₁)).mpr
      nlinarith [pow_nonneg ha d, mul_nonneg (pow_nonneg ha d) (show 0 ≤ 1 - 2 * a by
        change a ≤ 1 / 2 at hsmall
        linarith)]

run_cmd do
  for decl in [``binaryWeight_fiber_card_le, ``binaryWeight_geometric_tail] do
    let extra := (← Lean.collectAxioms decl).filter
      fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.PolarCodeScalingExponent
