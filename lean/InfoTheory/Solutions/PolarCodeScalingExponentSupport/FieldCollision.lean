import InfoTheory.Solutions.PolarCodeScalingExponentSupport.FieldKernel
import InfoTheory.Solutions.PolarCodeScalingExponentSupport.PrefixHash
import InfoTheory.Solutions.PolarCodeScalingExponentSupport.SCError

/-!
# Collision and membership probabilities for the field ensemble

The estimates are for the same nonzero multiplier. They do not require
independence among prefixes or between the row and column tests.
-/

open scoped BigOperators Matrix

namespace InfoTheory.Solutions.PolarCodeScalingExponent

variable {F : Type*} [Field F] [Algebra (ZMod 2) F] [Fintype F] [DecidableEq F] {ℓ : ℕ}

local instance instFieldCollisionNonzeroScalar : Nonempty {a : F // a ≠ 0} := ⟨⟨1, one_ne_zero⟩⟩

/-- Restrict the image row to a chosen set of coordinates. Choosing an
initial segment gives the prefix hash in the polar argument. -/
noncomputable def fieldCoordinateHash (E : (Fin ℓ → ZMod 2) ≃ₗ[ZMod 2] F)
    (A : Finset (Fin ℓ)) (a : {a : F // a ≠ 0}) (x : Fin ℓ → ZMod 2) : A → ZMod 2 :=
  fun i => (x ᵥ* multiplicationKernel E a.val) i.val

private theorem card_nonzero_zeroOn (A : Finset (Fin ℓ)) :
    (Finset.univ.filter (fun v : {v : Fin ℓ → ZMod 2 // v ≠ 0} =>
      ∀ i ∈ A, v.val i = 0)).card = 2 ^ (ℓ - A.card) - 1 := by
  classical
  let e : {v : Fin ℓ → ZMod 2 // v ≠ 0} ↪ (Fin ℓ → ZMod 2) :=
    ⟨Subtype.val, Subtype.val_injective⟩
  have hmap :
      (Finset.univ.filter (fun v : {v : Fin ℓ → ZMod 2 // v ≠ 0} =>
        ∀ i ∈ A, v.val i = 0)).map e = (codeWords Aᶜ).erase 0 := by
    ext v
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
      mem_codeWords, Finset.mem_compl, not_not]
    constructor
    · rintro ⟨x, hx, h⟩
      change x.val = v at h
      exact ⟨h ▸ x.property, h ▸ hx⟩
    · rintro ⟨hv, hs⟩
      exact ⟨⟨v, hv⟩, hs, rfl⟩
  rw [← Finset.card_map e, hmap, Finset.card_erase_of_mem (by simp), codeWords_card]
  simp [Finset.card_compl]

open Classical in
/-- Exact probability of coordinate vanishing under any transitive field
orbit, including both the row and column actions. -/
theorem uniform_nonzeroOrbit_zeroOn
    (e : {a : F // a ≠ 0} ≃ {v : Fin ℓ → ZMod 2 // v ≠ 0})
    (A : Finset (Fin ℓ)) :
    (∑ a : {a : F // a ≠ 0}, if ∀ i ∈ A, (e a).val i = 0 then
      (ProbDist.uniform : ProbDist {a : F // a ≠ 0}).pmf a else 0) =
      ((2 ^ (ℓ - A.card) - 1 : ℕ) : ℝ) / ((2 ^ ℓ - 1 : ℕ) : ℝ) := by
  classical
  have hcard : Fintype.card {a : F // a ≠ 0} = 2 ^ ℓ - 1 := by
    rw [Fintype.card_congr e]
    have h := card_nonzero_zeroOn (∅ : Finset (Fin ℓ))
    simpa using h
  simp only [ProbDist.uniform, hcard]
  have h := e.sum_comp (fun v : {v : Fin ℓ → ZMod 2 // v ≠ 0} =>
    if ∀ i ∈ A, v.val i = 0 then (1 : ℝ) / ((2 ^ ℓ - 1 : ℕ) : ℝ) else 0)
  rw [h, ← Finset.sum_filter, Finset.sum_const, card_nonzero_zeroOn, nsmul_eq_mul, mul_one_div]

/-- The exact collision probability agrees with uniform invertible-matrix
sampling even though the sampled family has only (2^ℓ-1) members. -/
theorem fieldCoordinateHash_collision_eq
    (E : (Fin ℓ → ZMod 2) ≃ₗ[ZMod 2] F)
    (A : Finset (Fin ℓ)) {x y : Fin ℓ → ZMod 2} (hxy : x ≠ y) :
    hashCollision (ProbDist.uniform : ProbDist {a : F // a ≠ 0}) (fieldCoordinateHash E A) x y =
      ((2 ^ (ℓ - A.card) - 1 : ℕ) : ℝ) / ((2 ^ ℓ - 1 : ℕ) : ℝ) := by
  classical
  let e := multiplicationKernel_rowOrbit E (x - y) (sub_ne_zero.mpr hxy)
  rw [← uniform_nonzeroOrbit_zeroOn e A]
  unfold hashCollision
  refine Finset.sum_congr rfl fun a _ => ?_
  have heq : fieldCoordinateHash E A a x = fieldCoordinateHash E A a y ↔
      ∀ i ∈ A, (e a).val i = 0 := by
    rw [funext_iff]
    change (∀ i : A, (x ᵥ* multiplicationKernel E a.val) i.val =
      (y ᵥ* multiplicationKernel E a.val) i.val) ↔
        ∀ i ∈ A, ((x - y) ᵥ* multiplicationKernel E a.val) i = 0
    simp only [Matrix.sub_vecMul, Pi.sub_apply, sub_eq_zero]
    exact ⟨fun h i hi => h ⟨i, hi⟩, fun h i => h i.val i.property⟩
  by_cases h : fieldCoordinateHash E A a x = fieldCoordinateHash E A a y
  · rw [ite_eq_left h, ite_eq_left (heq.mp h)]
  · rw [ite_eq_right h, ite_eq_right (mt heq.mpr h)]

/-- The ordinary universal-hash upper bound used by the truncation estimates. -/
theorem fieldCoordinateHash_collision_le (hℓ : 0 < ℓ)
    (E : (Fin ℓ → ZMod 2) ≃ₗ[ZMod 2] F)
    (A : Finset (Fin ℓ)) {x y : Fin ℓ → ZMod 2} (hxy : x ≠ y) :
    hashCollision (ProbDist.uniform : ProbDist {a : F // a ≠ 0}) (fieldCoordinateHash E A) x y ≤
      1 / (Fintype.card (A → ZMod 2) : ℝ) := by
  rw [fieldCoordinateHash_collision_eq E A hxy]
  have hA : A.card ≤ ℓ := by simpa using Finset.card_le_univ A
  have hpow₀ (n : ℕ) : 1 ≤ (2 : ℕ) ^ n := Nat.succ_le_of_lt (by positivity)
  have hpos : 0 < (2 : ℝ) ^ ℓ - 1 := by
    have h := one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) hℓ.ne'
    linarith
  have hsplit : 2 ^ ℓ = (2 : ℝ) ^ (ℓ - A.card) * 2 ^ A.card := by
    rw [← pow_add, Nat.sub_add_cancel hA]
  have hA' : 1 ≤ (2 : ℝ) ^ A.card := by exact_mod_cast hpow₀ A.card
  have hcard : Fintype.card (A → ZMod 2) = 2 ^ A.card := by simp [Fintype.card_pi, ZMod.card]
  rw [hcard]
  push_cast [Nat.cast_sub (hpow₀ _)]
  apply (div_le_div_iff₀ hpos (by positivity)).mpr
  rw [sub_mul, one_mul, one_mul, ← hsplit]
  linarith

run_cmd do
  for decl in [``uniform_nonzeroOrbit_zeroOn, ``fieldCoordinateHash_collision_eq,
      ``fieldCoordinateHash_collision_le] do
    let extra := (← Lean.collectAxioms decl).filter
      fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.PolarCodeScalingExponent
