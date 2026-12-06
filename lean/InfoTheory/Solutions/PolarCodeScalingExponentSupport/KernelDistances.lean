import InfoTheory.Solutions.PolarCodeScalingExponentSupport.FieldPrefix
import InfoTheory.Solutions.PolarCodeScalingExponentSupport.FieldDistance
import InfoTheory.Solutions.PolarCodeScalingExponentSupport.HighEntropy
import InfoTheory.Solutions.PolarCodeScalingExponentSupport.LowEntropy

/-! From distance tests on one field multiplier to the two distance hypotheses. -/

open scoped Matrix

namespace InfoTheory.Solutions.PolarCodeScalingExponent
open ReliabilityLabels

variable {F : Type} [Field F] [Algebra (ZMod 2) F] [Fintype F] [DecidableEq F]
variable {ℓ : ℕ}

local notation "Scalars" => {a : F // a ≠ 0}

/-- Reindexing a uniform scalar sample by taking the inverse. -/
def scalarInverse : Scalars ≃ Scalars where
  toFun a := ⟨a.val⁻¹, inv_ne_zero a.property⟩
  invFun a := ⟨a.val⁻¹, inv_ne_zero a.property⟩
  left_inv a := Subtype.ext (inv_inv a.val)
  right_inv a := Subtype.ext (inv_inv a.val)

/-- Neither protected subspace contains a nonzero word below the distance. -/
def PassesDistances (E : (Fin ℓ → ZMod 2) ≃ₗ[ZMod 2] F) (b D : ℕ) (a : Scalars) : Prop :=
  (∀ v : Fin ℓ → ZMod 2, v ≠ 0 →
      (∀ i : Fin ℓ, i.val < b → (v ᵥ* multiplicationKernel E a.val⁻¹) i = 0) →
      D ≤ binaryWeight v) ∧
  (∀ v : Fin ℓ → ZMod 2, v ≠ 0 →
      (∀ i : Fin ℓ, ℓ - b ≤ i.val → (multiplicationKernel E a.val *ᵥ v) i = 0) →
      D ≤ binaryWeight v)

/-- A raw difference in a protected suffix coset has large Hamming weight. -/
theorem PassesDistances.row {E : (Fin ℓ → ZMod 2) ≃ₗ[ZMod 2] F} {b D : ℕ} {a : Scalars}
    (hp : PassesDistances E b D a) (i : Fin ℓ) (hi : b ≤ i.val) :
    ∀ d, laterCoset i d → D ≤ binaryWeight (kernelWord (multiplicationKernel E a.val) d) := by
  intro d hd
  have h := fieldPrefixHash_encode_inverse E (scalarInverse a)
  change Function.LeftInverse (kernelWord (multiplicationKernel E a.val⁻¹))
    (kernelWord (multiplicationKernel E (a.val⁻¹)⁻¹)) at h
  rw [inv_inv] at h
  apply hp.1
  · intro hz
    have hd₀ := h d
    rw [hz, show kernelWord (multiplicationKernel E a.val⁻¹) 0 = 0 from Matrix.zero_vecMul _] at hd₀
    have hh : d i = 0 := (congrFun hd₀ i).symm
    exact one_ne_zero (hd.2.symm.trans hh)
  · intro j hj
    change kernelWord (multiplicationKernel E a.val⁻¹)
      (kernelWord (multiplicationKernel E a.val) d) j = 0
    rw [h d]
    exact hd.1 ⟨j.val, hj.trans_le hi⟩

private def padPrefix {k : ℕ} (z : Fin k → ZMod 2) (i : Fin ℓ) : ZMod 2 :=
  if h : i.val < k then z ⟨i.val, h⟩ else 0

private theorem padPrefix_injective {k : ℕ} (hk : k ≤ ℓ) :
    Function.Injective (padPrefix (ℓ := ℓ) (k := k)) := by
  intro x y h
  funext j
  simpa [padPrefix, j.isLt] using congrFun h (Fin.castLE hk j)

private theorem prefixMatrix_mulVec_eq_pad {k : ℕ} (K : Matrix (Fin ℓ) (Fin ℓ) (ZMod 2))
    (hk : k ≤ ℓ) (z : Fin k → ZMod 2) :
    prefixMatrix K hk *ᵥ z = K *ᵥ padPrefix z := by
  funext i
  unfold Matrix.mulVec dotProduct
  simp only [prefixMatrix, padPrefix, mul_dite, mul_zero]
  rw [Finset.sum_dite]
  let e : Fin k ≃ ↥(Finset.univ.filter fun j : Fin ℓ => j.val < k) :=
    { toFun := fun j => ⟨Fin.castLE hk j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩⟩
      invFun := fun j => ⟨j.val.val, (Finset.mem_filter.mp j.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Finset.sum_const_zero, add_zero]
  exact Fintype.sum_equiv e (fun j => K i (Fin.castLE hk j) * z j)
    (fun j => K i j.val * z ⟨j.val.val, (Finset.mem_filter.mp j.property).2⟩) (fun _ => rfl)

/-- The inverse prefix column map is injective, and the protected prefix
has no nonzero image below the selected distance. -/
theorem PassesDistances.column {E : (Fin ℓ → ZMod 2) ≃ₗ[ZMod 2] F} {b D : ℕ} {a : Scalars}
    (hp : PassesDistances E b D a) :
    let K (i j : Fin ℓ) := multiplicationKernel E a.val⁻¹ i j
    let hk := Nat.sub_le ℓ b
    Function.Injective ((prefixMatrix K hk) *ᵥ ·) ∧
      ∀ z : Fin (ℓ - b) → ZMod 2, z ≠ 0 → D ≤ binaryWeight (prefixMatrix K hk *ᵥ z) := by
  dsimp only
  let G := multiplicationKernel E a.val
  let K := multiplicationKernel E a.val⁻¹
  have hGK : G * K = 1 := by
    dsimp [G, K]
    rw [multiplicationKernel_mul, mul_inv_cancel₀ a.property, multiplicationKernel_one]
  have hback (z : Fin (ℓ - b) → ZMod 2) :
      G *ᵥ (prefixMatrix (fun i j => K i j) (Nat.sub_le ℓ b) *ᵥ z) = padPrefix z := by
    rw [← show (fun i j => K i j) = K from rfl, prefixMatrix_mulVec_eq_pad K,
      Matrix.mulVec_mulVec, hGK, Matrix.one_mulVec]
  constructor
  · intro x y h
    apply padPrefix_injective (Nat.sub_le ℓ b)
    calc
      _ = G *ᵥ (prefixMatrix (fun i j => K i j) (Nat.sub_le ℓ b) *ᵥ x) := (hback x).symm
      _ = G *ᵥ (prefixMatrix (fun i j => K i j) (Nat.sub_le ℓ b) *ᵥ y) := congrArg (fun v => G *ᵥ v) h
      _ = _ := hback y
  · intro z hz
    apply hp.2
    · intro h
      have hh := hback z
      rw [h, Matrix.mulVec_zero] at hh
      apply hz
      apply padPrefix_injective (Nat.sub_le ℓ b)
      rw [← hh]
      funext i
      simp [padPrefix]
    · intro i hi
      change (G *ᵥ (prefixMatrix (fun i j => K i j) (Nat.sub_le ℓ b) *ᵥ z)) i = 0
      rw [hback]
      simp [padPrefix, not_lt.mpr hi]

run_cmd do
  for decl in [``PassesDistances.row, ``PassesDistances.column] do
    let extra := (← Lean.collectAxioms decl).filter
      fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.PolarCodeScalingExponent
