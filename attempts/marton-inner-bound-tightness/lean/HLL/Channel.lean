import InfoTheory.Core

/-!
# The Huang–Liu–Liu broadcast channel `T̃` (arXiv:2608.19869v1, §II-A and §III-D)

* `hllBase` — the ternary base channel `T` of HLL (14)–(15), with input `Fin 3` and outputs
  `Y, Z ∈ Fin 3`. HLL specify only the marginals `T_{Y|X}`, `T_{Z|X}`; we take the conditionally
  independent joint `T(y, z | x) = T_{Y|X}(y|x) T_{Z|X}(z|x)`. Marton's region only depends on
  the marginals, so any joint with these marginals would do for the Marton side; the capacity
  side uses only Marton achievability, valid for every joint.
* `mixtureBC` — the receiver-revealed mixture of HLL §II-A: input `(x, k) ∈ Fin d × Fin N`; a
  selector `Q` with `P(Q = base) = λ`, `P(Q = i) = δ_i` is revealed to both receivers; on the base
  branch the outputs are `(Y, Z) ~ T(·|x)`; on branch `i` both receivers see the same symbol
  `G_i(x, k) = k` if `x = ι i`, and an erasure otherwise.
* `hllT` — HLL's explicit instance (30)–(35): base `hllBase`, shaping components for the inputs
  `0, 1` (`ι = Fin.castSucc`), weights (32) and `N = 2^(2·10⁶)` labels.

All numbers are HLL's printed decimals read as exact rationals (the same transcription as
`code/independent-cert/model.py` and `code/lifting/lifted_instance_arb.py`).
-/

open scoped BigOperators

namespace InfoTheory.HLL

open InfoTheory

/-! ### The base channel `T` (HLL (14)–(15)) -/

/-- HLL (14): `T_{Y|X}(y | x)` (row `x`, column `y`). -/
noncomputable def hllTY : Fin 3 → Fin 3 → ℝ :=
  ![![385361043864 / 10 ^ 12, 358548005177 / 10 ^ 12, 256090950959 / 10 ^ 12],
    ![790302113033 / 10 ^ 12, 91025394735 / 10 ^ 12, 118672492232 / 10 ^ 12],
    ![113168779849 / 10 ^ 12, 520687239901 / 10 ^ 12, 366143980250 / 10 ^ 12]]

/-- HLL (15): `T_{Z|X}(z | x)` (row `x`, column `z`). -/
noncomputable def hllTZ : Fin 3 → Fin 3 → ℝ :=
  ![![390396602690 / 10 ^ 12, 207292393713 / 10 ^ 12, 402311003597 / 10 ^ 12],
    ![293627666338 / 10 ^ 12, 40944965497 / 10 ^ 12, 665427368165 / 10 ^ 12],
    ![396880111705 / 10 ^ 12, 507497881167 / 10 ^ 12, 95622007128 / 10 ^ 12]]

theorem hllTY_nonneg (x y : Fin 3) : 0 ≤ hllTY x y := by
  fin_cases x <;> fin_cases y <;> norm_num [hllTY]

theorem hllTZ_nonneg (x z : Fin 3) : 0 ≤ hllTZ x z := by
  fin_cases x <;> fin_cases z <;> norm_num [hllTZ]

theorem hllTY_sum (x : Fin 3) : ∑ y, hllTY x y = 1 := by
  fin_cases x <;> simp [Fin.sum_univ_three, hllTY] <;> norm_num

theorem hllTZ_sum (x : Fin 3) : ∑ z, hllTZ x z = 1 := by
  fin_cases x <;> simp [Fin.sum_univ_three, hllTZ] <;> norm_num

/-- HLL's ternary base broadcast channel `T`, with conditionally independent outputs. -/
noncomputable def hllBase : BroadcastChannel (Fin 3) (Fin 3) (Fin 3) where
  trans x y := hllTY x y.1 * hllTZ x y.2
  nonneg x y := mul_nonneg (hllTY_nonneg _ _) (hllTZ_nonneg _ _)
  sum_one x := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, hllTZ_sum, mul_one, hllTY_sum]

/-! ### The receiver-revealed mixture (HLL §II-A) -/

/-- Output alphabet of the receiver-revealed mixture: a base output, or a shaping output
    `(i, G_i)` with `G_i ∈ Option (Fin N)` (`none` is the erasure `e_i`). -/
abbrev MixOut (Y : Type) (s N : ℕ) : Type := Y ⊕ (Fin s × Option (Fin N))

/-- Shaping output `G_i(x, k)`: the label `k` if `x = ι i`, else the erasure. -/
def shapeOut {d s N : ℕ} (ι : Fin s → Fin d) (i : Fin s) (x : Fin d) (k : Fin N) :
    Option (Fin N) :=
  if x = ι i then some k else none

/-- Transition law of the receiver-revealed mixture. -/
noncomputable def mixTrans {d s N : ℕ} {Y Z : Type} [Fintype Y] [Fintype Z]
    (T : BroadcastChannel (Fin d) Y Z) (lam : ℝ) (δ : Fin s → ℝ) (ι : Fin s → Fin d)
    (xk : Fin d × Fin N) : MixOut Y s N × MixOut Z s N → ℝ
  | (Sum.inl y, Sum.inl z) => lam * T.trans xk.1 (y, z)
  | (Sum.inr q, Sum.inr q') => if q = q' ∧ q.2 = shapeOut ι q.1 xk.1 xk.2 then δ q.1 else 0
  | (Sum.inl _, Sum.inr _) => 0
  | (Sum.inr _, Sum.inl _) => 0

/-- **The receiver-revealed mixture `T̃`** of a base channel `T` (HLL §II-A). -/
noncomputable def mixtureBC {d s N : ℕ} {Y Z : Type} [Fintype Y] [Fintype Z]
    (T : BroadcastChannel (Fin d) Y Z) (lam : ℝ) (δ : Fin s → ℝ) (ι : Fin s → Fin d)
    (hlam : 0 ≤ lam) (hδ : ∀ i, 0 ≤ δ i) (hsum : lam + ∑ i, δ i = 1) :
    BroadcastChannel (Fin d × Fin N) (MixOut Y s N) (MixOut Z s N) where
  trans xk yz := mixTrans T lam δ ι xk yz
  nonneg xk yz := by
    rcases yz with ⟨y | q, z | q'⟩
    · exact mul_nonneg hlam (T.nonneg _ _)
    · exact le_refl 0
    · exact le_refl 0
    · simp only [mixTrans]
      split_ifs
      · exact hδ _
      · exact le_refl 0
  sum_one xk := by
    classical
    rw [Fintype.sum_prod_type, Fintype.sum_sum_type]
    simp only [Fintype.sum_sum_type, mixTrans, Finset.sum_const_zero, add_zero, zero_add]
    have hbase : ∑ y : Y, ∑ z : Z, lam * T.trans xk.1 (y, z) = lam := by
      simp_rw [← Finset.mul_sum]
      rw [← Fintype.sum_prod_type, T.sum_one, mul_one]
    have hshape : ∑ q : Fin s × Option (Fin N), ∑ q' : Fin s × Option (Fin N),
        (if q = q' ∧ q.2 = shapeOut ι q.1 xk.1 xk.2 then δ q.1 else 0) = ∑ i, δ i := by
      have h1 : ∀ q : Fin s × Option (Fin N), ∑ q' : Fin s × Option (Fin N),
          (if q = q' ∧ q.2 = shapeOut ι q.1 xk.1 xk.2 then δ q.1 else 0) =
          if q.2 = shapeOut ι q.1 xk.1 xk.2 then δ q.1 else 0 := by
        intro q
        simp_rw [ite_and]
        rw [Finset.sum_ite_eq]
        simp
      simp_rw [h1]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only
      rw [Finset.sum_ite_eq']
      simp
    rw [hbase, hshape, hsum]

/-! ### HLL's explicit instance (30)–(35) -/

/-- HLL (30): `N = 2^M` labels, `M = 2·10⁶`. -/
def hllN : ℕ := 2 ^ 2000000

/-- HLL (32): `λ`. -/
noncomputable def hllLam : ℝ := 99999977198527428838942 / 10 ^ 23

/-- HLL (32): `(δ₀, δ₁)`, for the shaping components of the inputs `0` and `1`. -/
noncomputable def hllDelta : Fin 2 → ℝ := ![20970790337007940 / 10 ^ 23, 1830682234153118 / 10 ^ 23]

theorem hllLam_nonneg : 0 ≤ hllLam := by norm_num [hllLam]

theorem hllDelta_nonneg (i : Fin 2) : 0 ≤ hllDelta i := by
  fin_cases i <;> norm_num [hllDelta]

theorem hllWeights_sum : hllLam + ∑ i, hllDelta i = 1 := by
  simp [Fin.sum_univ_two, hllLam, hllDelta]
  norm_num

/-- Output alphabet of `T̃` (the same for both receivers). -/
abbrev HllOut : Type := MixOut (Fin 3) 2 hllN

/-- **HLL's explicit channel `T̃`** (30)–(35): input alphabet `Fin 3 × Fin (2^(2·10⁶))`. -/
noncomputable def hllT : BroadcastChannel (Fin 3 × Fin hllN) HllOut HllOut :=
  mixtureBC hllBase hllLam hllDelta Fin.castSucc hllLam_nonneg hllDelta_nonneg hllWeights_sum

end InfoTheory.HLL
