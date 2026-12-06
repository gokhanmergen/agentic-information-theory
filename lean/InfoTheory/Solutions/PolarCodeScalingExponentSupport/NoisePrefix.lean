import InfoTheory.Solutions.PolarCodeScalingExponentSupport.Conservation
import InfoTheory.Solutions.PolarCodeScalingExponentSupport.ChannelChild

/-! Entropy and fibers of successive prefixes of a finite binary word. -/

open scoped BigOperators

namespace InfoTheory.Solutions.PolarCodeScalingExponent

/-- The restriction to the first `k` bits. -/
def restrictWord {n k : ℕ} (hk : k ≤ n) (z : Fin n → ZMod 2) (i : Fin k) : ZMod 2 :=
  z (Fin.castLE hk i)

open Classical in
/-- The joint probability of a prefix and its following bit. -/
noncomputable def followingMass {n : ℕ} (P : ProbDist (Fin n → ZMod 2)) (a : Fin n)
    (pre : Fin a.val → ZMod 2) (b : ZMod 2) : ℝ :=
  ∑ z, if (∀ i, z (beforeIndex a i) = pre i) ∧ z a = b then P.pmf z else 0

theorem followingMass_nonneg {n : ℕ} (P : ProbDist (Fin n → ZMod 2)) (a : Fin n)
    (pre : Fin a.val → ZMod 2) (b : ZMod 2) : 0 ≤ followingMass P a pre b := by
  unfold followingMass
  exact Finset.sum_nonneg fun z _ => by split_ifs; exact P.nonneg _; rfl

theorem restrictWord_snoc {n : ℕ} (a : Fin n) (z : Fin n → ZMod 2) :
    restrictWord a.isLt z = Fin.snoc (restrictWord a.isLt.le z) (z a) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [restrictWord, Fin.castLE, Fin.eta]
  · simp [restrictWord, Fin.castLE]

private theorem followingMass_snoc {n : ℕ} (P : ProbDist (Fin n → ZMod 2)) (a : Fin n)
    (pre : Fin a.val → ZMod 2) (b : ZMod 2) :
    (P.map (restrictWord a.isLt)).pmf (Fin.snoc pre b) = followingMass P a pre b := by
  classical
  unfold followingMass ProbDist.map
  simp only
  refine Finset.sum_congr rfl fun z _ => ?_
  have hcond : restrictWord a.isLt z = Fin.snoc pre b ↔
      (∀ i, z (beforeIndex a i) = pre i) ∧ z a = b := by
    rw [restrictWord_snoc]
    constructor
    · intro h
      exact ⟨fun i => by
          change restrictWord a.isLt.le z i = _
          simpa only [Fin.snoc_castSucc] using congrFun h i.castSucc,
        by simpa using congrFun h (Fin.last a.val)⟩
    · rintro ⟨hp, hb⟩
      rw [hb]
      have hpre : restrictWord a.isLt.le z = pre := funext hp
      rw [hpre]
  by_cases h : restrictWord a.isLt z = Fin.snoc pre b
  · rw [ite_eq_left h, ite_eq_left (hcond.mp h)]
  · rw [ite_eq_right h, ite_eq_right (mt hcond.mpr h)]

theorem followingMass_sum {n : ℕ} (P : ProbDist (Fin n → ZMod 2)) (a : Fin n)
    (pre : Fin a.val → ZMod 2) :
    (P.map (restrictWord a.isLt.le)).pmf pre = followingMass P a pre 0 + followingMass P a pre 1 := by
  classical
  unfold ProbDist.map followingMass
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  have heq : restrictWord a.isLt.le z = pre ↔ ∀ i, z (beforeIndex a i) = pre i :=
    funext_iff
  by_cases h : restrictWord a.isLt.le z = pre
  · rw [ite_eq_left h]
    rcases zmodTwo_eq_zero_or_one (z a) with h0 | h1
    · rw [ite_eq_left ⟨heq.mp h, h0⟩, ite_eq_right (fun h => by
        have h01 : (0 : ZMod 2) ≠ 1 := by decide
        exact h01 (h0.symm.trans h.2)), add_zero]
    · have hn : ¬ ((∀ i, z (beforeIndex a i) = pre i) ∧ z a = 0) := by
        intro hz
        have h10 : (1 : ZMod 2) ≠ 0 := by decide
        exact h10 (h1.symm.trans hz.2)
      rw [ite_eq_right hn, ite_eq_left ⟨heq.mp h, h1⟩, zero_add]
  · simp [h, mt heq.mpr h]

/-- Prefix entropy increases by the mean entropy of the next binary bit. -/
theorem entropy_prefix_increment {n : ℕ} (P : ProbDist (Fin n → ZMod 2)) (a : Fin n) :
    shannonEntropy (P.map (restrictWord a.isLt)) - shannonEntropy (P.map (restrictWord a.isLt.le)) =
      ∑ pre, posteriorCellEntropy (followingMass P a pre 0) (followingMass P a pre 1) := by
  unfold shannonEntropy
  rw [← (Fin.snocEquiv (fun _ : Fin (a.val + 1) => ZMod 2)).sum_comp,
    Fintype.sum_prod_type_right, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun pre _ => ?_
  simp only [Fin.snocEquiv_apply, followingMass_snoc, followingMass_sum]
  rw [zmodTwo_sum]
  exact (posteriorCellEntropy_chain (followingMass_nonneg P a pre 0)
    (followingMass_nonneg P a pre 1)).symm

run_cmd do
  let decl := ``entropy_prefix_increment
  let extra := (← Lean.collectAxioms decl).filter
    fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.PolarCodeScalingExponent
