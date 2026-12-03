import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Data.Fintype.Card

namespace InfoTheory.Solutions.LinearNetworkCodingGapSupport

open scoped BigOperators

/-- A vector-linear broadcast that decodes with side information has at least
the blocklength required by a complement fitting matrix in factored form. -/
theorem vector_lower_bound_on {F I B : Type*} [Field F] [Fintype F]
    [Fintype I] [Fintype B] {k t : ℕ} (side : I → I → Bool)
    (encode : (I → Fin k → F) →ₗ[F] (Fin t → F))
    (decodes : ∀ i x y, encode x = encode y →
      (∀ j, side i j = true → x j = y j) → x i = y i)
    (u : I → B → F) (v : B → I → F)
    (diagonal : ∀ i, ∑ l, u i l * v l i = 1)
    (zeros : ∀ i j, side i j = true → ∑ l, u i l * v l j = 0) :
    Fintype.card I * k ≤ Fintype.card B * t := by
  classical
  let weight (l : B) (x : I → Fin k → F) : I → Fin k → F :=
    fun j b => v l j * x j b
  let extended (x : I → Fin k → F) : B → Fin t → F :=
    fun l => encode (weight l x)
  have injective : Function.Injective extended := by
    intro x y hxy
    have hzero : ∀ l, encode (weight l (x - y)) = 0 := by
      intro l
      have hdiff : weight l (x - y) = weight l x - weight l y := by
        ext j b
        simp [weight, mul_sub]
      rw [hdiff, map_sub, sub_eq_zero.mpr (congrFun hxy l)]
    have hsub : x - y = 0 := by
      ext i b
      let z : I → Fin k → F := ∑ l, u i l • weight l (x - y)
      have hz (j : I) (a : Fin k) :
          z j a = (∑ l, u i l * v l j) * (x j a - y j a) := by
        simp [z, weight, Finset.sum_mul, mul_assoc]
      have henc : encode z = encode 0 := by
        simp [z, hzero]
      have hside : ∀ j, side i j = true → z j = (0 : I → Fin k → F) j := by
        intro j hj
        ext a
        rw [hz, zeros i j hj, zero_mul]
        rfl
      have hi := congrFun (decodes i z 0 henc hside) b
      simpa [hz, diagonal i] using hi
    exact sub_eq_zero.mp hsub
  have card_le := Fintype.card_le_of_injective extended injective
  have powers : Fintype.card F ^ (k * Fintype.card I) ≤ Fintype.card F ^ (t * Fintype.card B) := by
    simpa only [Fintype.card_fun, Fintype.card_fin, ← pow_mul] using card_le
  rw [Nat.mul_comm k (Fintype.card I), Nat.mul_comm t (Fintype.card B)] at powers
  exact (Nat.pow_le_pow_iff_right Fintype.one_lt_card).mp powers

theorem vector_lower_bound {F : Type*} [Field F] [Fintype F]
    {n k t R : ℕ} (side : Fin n → Fin n → Bool)
    (encode : (Fin n → Fin k → F) →ₗ[F] (Fin t → F))
    (decodes : ∀ i x y, encode x = encode y →
      (∀ j, side i j = true → x j = y j) → x i = y i)
    (u : Fin n → Fin R → F) (v : Fin R → Fin n → F)
    (diagonal : ∀ i, ∑ l, u i l * v l i = 1)
    (zeros : ∀ i j, side i j = true → ∑ l, u i l * v l j = 0) :
    n * k ≤ R * t := by
  simpa using vector_lower_bound_on side encode decodes u v diagonal zeros

#print axioms vector_lower_bound_on
#print axioms vector_lower_bound

end InfoTheory.Solutions.LinearNetworkCodingGapSupport
