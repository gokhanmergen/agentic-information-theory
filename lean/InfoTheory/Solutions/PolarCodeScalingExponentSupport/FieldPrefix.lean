import InfoTheory.Solutions.PolarCodeScalingExponentSupport.FieldCollision
import InfoTheory.Solutions.PolarCodeScalingExponentSupport.LabeledPrefix

/-! The field ensemble acts on the actual initial segments of the raw word. -/

open scoped BigOperators Matrix

namespace InfoTheory.Solutions.PolarCodeScalingExponent

variable {F : Type} [Field F] [Algebra (ZMod 2) F] [Fintype F] [DecidableEq F] {ℓ k : ℕ}

local instance instFieldPrefixNonzeroScalar : Nonempty {a : F // a ≠ 0} := ⟨⟨1, one_ne_zero⟩⟩

/-- The indices preceding a prefix length. -/
def prefixIndices (ℓ k : ℕ) : Finset (Fin ℓ) := Finset.univ.filter fun i => i.val < k

private def prefixIndicesEquiv (hk : k ≤ ℓ) : Fin k ≃ prefixIndices ℓ k where
  toFun i := ⟨Fin.castLE hk i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩⟩
  invFun j := ⟨j.val.val, (Finset.mem_filter.mp j.property).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem prefixIndices_card (hk : k ≤ ℓ) : (prefixIndices ℓ k).card = k := by
  simpa using (Fintype.card_congr (prefixIndicesEquiv hk)).symm

/-- The hash taking the initial `k` raw coordinates under a field multiplier. -/
noncomputable def fieldPrefixHash (E : (Fin ℓ → ZMod 2) ≃ₗ[ZMod 2] F)
    (hk : k ≤ ℓ) (a : {a : F // a ≠ 0}) (x : Fin ℓ → ZMod 2) : Fin k → ZMod 2 :=
  restrictWord hk (kernelWord (multiplicationKernel E a.val) x)

theorem fieldPrefixHash_collision_le (hℓ : 0 < ℓ) (E : (Fin ℓ → ZMod 2) ≃ₗ[ZMod 2] F)
    (hk : k ≤ ℓ) {x y : Fin ℓ → ZMod 2} (hxy : x ≠ y) :
    hashCollision (ProbDist.uniform : ProbDist {a : F // a ≠ 0}) (fieldPrefixHash E hk) x y ≤
      1 / (Fintype.card (Fin k → ZMod 2) : ℝ) := by
  classical
  let A := prefixIndices ℓ k
  let e := prefixIndicesEquiv hk
  have h : hashCollision (ProbDist.uniform : ProbDist {a : F // a ≠ 0}) (fieldPrefixHash E hk) x y =
      hashCollision (ProbDist.uniform : ProbDist {a : F // a ≠ 0}) (fieldCoordinateHash E A) x y := by
    unfold hashCollision
    refine Finset.sum_congr rfl fun a _ => ?_
    have hpoint :
        fieldPrefixHash E hk a x = fieldPrefixHash E hk a y ↔
          fieldCoordinateHash E A a x = fieldCoordinateHash E A a y := by
      rw [funext_iff, funext_iff]
      constructor
      · intro hh j
        obtain ⟨i, rfl⟩ := e.surjective j
        exact hh i
      · exact fun hh i => hh (e i)
    by_cases h : fieldPrefixHash E hk a x = fieldPrefixHash E hk a y
    · rw [ite_eq_left h, ite_eq_left (hpoint.mp h)]
    · rw [ite_eq_right h, ite_eq_right (mt hpoint.mpr h)]
  rw [h]
  have hc : Fintype.card (Fin k → ZMod 2) = Fintype.card (A → ZMod 2) :=
    Fintype.card_congr (Equiv.arrowCongr e (Equiv.refl (ZMod 2)))
  rw [hc]
  exact fieldCoordinateHash_collision_le hℓ E A hxy

/-- The inverse of the chosen hash multiplier is the physical encoding kernel. -/
theorem fieldPrefixHash_encode_inverse (E : (Fin ℓ → ZMod 2) ≃ₗ[ZMod 2] F)
    (a : {a : F // a ≠ 0}) :
    Function.LeftInverse (kernelWord (multiplicationKernel E a.val))
      (kernelWord (multiplicationKernel E (a.val)⁻¹)) := by
  apply kernelWord_leftInverse
  intro i j
  have h : multiplicationKernel E (a.val)⁻¹ * multiplicationKernel E a.val = 1 := by
    rw [multiplicationKernel_mul, inv_mul_cancel₀ a.property, multiplicationKernel_one]
  simpa only [Matrix.mul_apply, Matrix.one_apply] using congrFun₂ h i j

run_cmd do
  for decl in [``fieldPrefixHash_collision_le, ``fieldPrefixHash_encode_inverse] do
    let extra := (← Lean.collectAxioms decl).filter
      fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.PolarCodeScalingExponent
