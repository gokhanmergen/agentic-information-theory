import InfoTheory.Solutions.CommonInformationExactVsWyner
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Uniform excess bound for the exact common information of `SBES(3/4)`

Paper results for the note on finite-blocklength non-attainment of exact common information.
Let `P = SBES(3/4)` (`sbes`), `G₁ = exactCommonInfoSingle` and `h = binaryEntropy`.

* `sbes_uniform_excess`: for every `n ≥ 1`,
  `G₁(P) + (n - 1) h(3/4) ≤ G₁(P^{⊗ n})`.
  Proof (chain argument): split a coupling `(X^n, Y^n, W)` of `P^{⊗ n}` into the first letter
  and the tail `Z = (X_2^n, Y_2^n)`. Then `H(W) = H(W | Z) + H(Z) - H(Z | W)`.
  (i) The tail with `W` is a coupling of `P^{⊗ (n-1)}`, so `H(Z | W) ≤ n - 1` (Lemma 2,
  `sbes_cond_entropy_le_n`), while `H(Z) = (n - 1)(1 + h(3/4))`.
  (ii) For each tail value `z` of positive probability, the conditional law of
  `(X_1, Y_1, W)` given `Z = z` is a coupling of `P`: its `(X_1, Y_1)`-marginal is `P` by the
  product structure, and it factorizes in `(X_1, Y_1)` given `W` because the joint pmf of
  `(X^n, Y^n, W)` factorizes. Hence `H(W | Z) ≥ G₁(P)`.
* `exactCommonInfoSingle_bipartitePower_one_le`: `G₁(P^{⊗ 1}) ≤ G₁(P)` for every source.
* `sbes_single_letter_lower_bound`: `h(3/4) + 1 / (512 ln 2) ≤ G₁(P)`.
* `sbes_excess_ge_const`, `sbes_uniform_excess_pos`: for every `n ≥ 1`,
  `n h(3/4) + 1 / (512 ln 2) ≤ G₁(P^{⊗ n})`.
* `sbes_exactCommonInfo_eq`: `G(P) = h(3/4)`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Problems.CommonInformationExactVsWyner
open InfoTheory.Solutions.CommonInformationExactVsWyner

namespace InfoTheory.PaperProofs.ExactCommonInformationNonattainment

/-! ### Generic finite-sum and factorization helpers -/

section Generic

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Splitting the first letter off a block. -/
def firstLetterEquiv (m : ℕ) (α : Type*) : α × (Fin m → α) ≃ (Fin (m + 1) → α) where
  toFun p := Fin.cons p.1 p.2
  invFun x := (x 0, Fin.tail x)
  left_inv p := by rcases p with ⟨a, x⟩; simp
  right_inv x := by simp

theorem sum_fun_succ {α : Type*} [Fintype α] {m : ℕ} (F : (Fin (m + 1) → α) → ℝ) :
    ∑ x, F x = ∑ x' : Fin m → α, ∑ a : α, F (Fin.cons a x') := by
  rw [← Fintype.sum_equiv (firstLetterEquiv m α) (fun p => F (Fin.cons p.1 p.2)) F
    (fun _ => rfl), Fintype.sum_prod_type]
  exact Finset.sum_comm

theorem sum_comm3 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (F : α → β → γ → ℝ) :
    ∑ a, ∑ b, ∑ c, F a b c = ∑ c, ∑ a, ∑ b, F a b c := by
  calc ∑ a, ∑ b, ∑ c, F a b c = ∑ a, ∑ c, ∑ b, F a b c :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, F a b c := Finset.sum_comm

theorem bipartitePower_succ_pmf (P : ProbDist (X × Y)) (m : ℕ) (a : X) (b : Y)
    (x : Fin m → X) (y : Fin m → Y) :
    (bipartitePower P (m + 1)).pmf (Fin.cons a x, Fin.cons b y) =
      P.pmf (a, b) * (bipartitePower P m).pmf (x, y) := by
  change ∏ i : Fin (m + 1), P.pmf ((Fin.cons a x : Fin (m + 1) → X) i,
      (Fin.cons b y : Fin (m + 1) → Y) i) = P.pmf (a, b) * ∏ i : Fin m, P.pmf (x i, y i)
  rw [Fin.prod_univ_succ]
  simp

theorem map_xy_pmf {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (R : ProbDist (α × β × γ)) (a : α) (b : β) :
    (R.map (fun t => (t.1, t.2.1))).pmf (a, b) = ∑ c, R.pmf (a, b, c) := by
  classical
  unfold ProbDist.map
  dsimp only
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro b' _ hb
      exact Finset.sum_eq_zero fun c _ => by simp [hb]
    · simp
  · intro a' _ ha
    exact Finset.sum_eq_zero fun b' _ => Finset.sum_eq_zero fun c _ => by simp [ha]
  · simp

theorem sum_sum_pmf_eq_one {α β : Type*} [Fintype α] [Fintype β] (P : ProbDist (α × β)) :
    ∑ a, ∑ b, P.pmf (a, b) = 1 := by
  rw [← Fintype.sum_prod_type']
  exact P.sum_one

/-- A pmf on `α × β × γ` that factorizes as `f(a, c) g(b, c)` has `I(A; B | C) = 0`. -/
theorem condMutualInfo_eq_zero_of_factor {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (R : ProbDist (α × β × γ)) (f : α → γ → ℝ) (g : β → γ → ℝ)
    (h : ∀ a b c, R.pmf (a, b, c) = f a c * g b c) :
    condMutualInfo R = 0 := by
  classical
  rw [condMutualInfo_eq_zero_iff]
  refine probDist_ext fun ⟨a, b, c⟩ => ?_
  change R.pmf (a, b, c) =
    if (R.map (fun t => t.2.2)).pmf c = 0 then 0 else
      (R.map (fun t => (t.1, t.2.2))).pmf (a, c) *
      (R.map (fun t => (t.2.1, t.2.2))).pmf (b, c) /
      (R.map (fun t => t.2.2)).pmf c
  rw [InfoTheory.Known.map_xz_pmf, InfoTheory.Known.map_yz_pmf, InfoTheory.Known.map_z_pmf]
  have hz : ∑ a', ∑ b', R.pmf (a', b', c) = (∑ a', f a' c) * (∑ b', g b' c) := by
    rw [Finset.sum_mul_sum]
    simp_rw [h]
  have hxz : ∑ b', R.pmf (a, b', c) = f a c * ∑ b', g b' c := by
    rw [Finset.mul_sum]
    simp_rw [h]
  have hyz : ∑ a', R.pmf (a', b, c) = (∑ a', f a' c) * g b c := by
    rw [Finset.sum_mul]
    simp_rw [h]
  split_ifs with h0
  · have hle : R.pmf (a, b, c) ≤ ∑ a', ∑ b', R.pmf (a', b', c) := by
      calc R.pmf (a, b, c) ≤ ∑ b', R.pmf (a, b', c) :=
            Finset.single_le_sum (f := fun b' => R.pmf (a, b', c))
              (fun b' _ => R.nonneg _) (Finset.mem_univ b)
        _ ≤ ∑ a', ∑ b', R.pmf (a', b', c) :=
            Finset.single_le_sum (f := fun a' => ∑ b', R.pmf (a', b', c))
              (fun a' _ => Finset.sum_nonneg fun b' _ => R.nonneg _) (Finset.mem_univ a)
    linarith [R.nonneg (a, b, c)]
  · rw [hz] at h0 ⊢
    rw [hxz, hyz, h]
    have hF : (∑ a', f a' c) ≠ 0 := left_ne_zero_of_mul h0
    have hG : (∑ b', g b' c) ≠ 0 := right_ne_zero_of_mul h0
    field_simp

/-- Conversely, `I(A; B | C) = 0` gives a factorization `R(a, b, c) = f(a, c) g(b, c)`. -/
theorem factor_of_condMutualInfo_eq_zero {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (R : ProbDist (α × β × γ)) (hR : condMutualInfo R = 0) :
    ∃ f : α → γ → ℝ, ∃ g : β → γ → ℝ, ∀ a b c, R.pmf (a, b, c) = f a c * g b c := by
  classical
  have hci := (condMutualInfo_eq_zero_iff R).mp hR
  refine ⟨fun a c => if (R.map (fun t => t.2.2)).pmf c = 0 then 0 else
      (R.map (fun t => (t.1, t.2.2))).pmf (a, c) / (R.map (fun t => t.2.2)).pmf c,
    fun b c => (R.map (fun t => (t.2.1, t.2.2))).pmf (b, c), fun a b c => ?_⟩
  have hQeq : R.pmf (a, b, c) = (condIndepDist R).pmf (a, b, c) :=
    congrArg (fun S : ProbDist (α × β × γ) => S.pmf (a, b, c)) hci
  rw [hQeq]
  change (if (R.map (fun t => t.2.2)).pmf c = 0 then 0 else
      (R.map (fun t => (t.1, t.2.2))).pmf (a, c) *
      (R.map (fun t => (t.2.1, t.2.2))).pmf (b, c) /
      (R.map (fun t => t.2.2)).pmf c) = _
  by_cases hc : (R.map (fun t => t.2.2)).pmf c = 0
  · simp only [hc, ↓reduceIte, zero_mul]
  · simp only [hc, ↓reduceIte]
    ring

end Generic

/-! ### Tail block and first-letter conditional couplings -/

section Chain

variable {X Y : Type*} [Fintype X] [Fintype Y] {m kW : ℕ}

/-- Joint pmf of the tail block `Z = (X_2^n, Y_2^n)` and `W`. -/
noncomputable def tailWFun (Q : ProbDist ((Fin (m + 1) → X) × (Fin (m + 1) → Y) × Fin kW)) :
    ((Fin m → X) × (Fin m → Y)) × Fin kW → ℝ :=
  fun zw => ∑ a, ∑ b, Q.pmf (Fin.cons a zw.1.1, Fin.cons b zw.1.2, zw.2)

theorem sum_tailWFun (Q : ProbDist ((Fin (m + 1) → X) × (Fin (m + 1) → Y) × Fin kW))
    (w : Fin kW) :
    ∑ z, tailWFun Q (z, w) = (Q.map (fun t => t.2.2)).pmf w := by
  rw [InfoTheory.Known.map_z_pmf, Fintype.sum_prod_type, sum_fun_succ]
  refine Finset.sum_congr rfl fun x' _ => ?_
  unfold tailWFun
  dsimp only
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sum_fun_succ]

/-- The law of `(Z, W)`. -/
noncomputable def tailW (Q : ProbDist ((Fin (m + 1) → X) × (Fin (m + 1) → Y) × Fin kW)) :
    ProbDist (((Fin m → X) × (Fin m → Y)) × Fin kW) where
  pmf := tailWFun Q
  nonneg zw := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Q.nonneg _
  sum_one := by
    rw [Fintype.sum_prod_type_right]
    simp_rw [sum_tailWFun]
    exact (Q.map (fun t => t.2.2)).sum_one

/-- The law of `(W, Z)`. -/
noncomputable def wTail (Q : ProbDist ((Fin (m + 1) → X) × (Fin (m + 1) → Y) × Fin kW)) :
    ProbDist (Fin kW × ((Fin m → X) × (Fin m → Y))) where
  pmf wz := tailWFun Q (wz.2, wz.1)
  nonneg wz := (tailW Q).nonneg (wz.2, wz.1)
  sum_one := by
    rw [← (tailW Q).sum_one]
    exact Fintype.sum_equiv (Equiv.prodComm _ _) _ _ (fun _ => rfl)

/-- The law of `(X_2^n, Y_2^n, W)` as a triple. -/
noncomputable def tailTriple (Q : ProbDist ((Fin (m + 1) → X) × (Fin (m + 1) → Y) × Fin kW)) :
    ProbDist ((Fin m → X) × (Fin m → Y) × Fin kW) where
  pmf t := tailWFun Q ((t.1, t.2.1), t.2.2)
  nonneg t := (tailW Q).nonneg ((t.1, t.2.1), t.2.2)
  sum_one := by
    rw [← (tailW Q).sum_one]
    exact (Fintype.sum_equiv (Equiv.prodAssoc _ _ _) _ _ (fun _ => rfl)).symm

theorem tailW_snd (Q : ProbDist ((Fin (m + 1) → X) × (Fin (m + 1) → Y) × Fin kW)) :
    (tailW Q).snd = Q.map (fun t => t.2.2) :=
  probDist_ext fun w => sum_tailWFun Q w

theorem shannonEntropy_wTail (Q : ProbDist ((Fin (m + 1) → X) × (Fin (m + 1) → Y) × Fin kW)) :
    shannonEntropy (wTail Q) = shannonEntropy (tailW Q) := by
  unfold shannonEntropy
  exact Fintype.sum_equiv (Equiv.prodComm _ _) _ _ (fun _ => rfl)

theorem wTail_snd (Q : ProbDist ((Fin (m + 1) → X) × (Fin (m + 1) → Y) × Fin kW)) :
    (wTail Q).snd = (tailW Q).fst :=
  probDist_ext fun _ => rfl

theorem sum_pmf_eq_bipartitePower_succ (P : ProbDist (X × Y))
    (Q : ProbDist ((Fin (m + 1) → X) × (Fin (m + 1) → Y) × Fin kW))
    (hXY : Q.map (fun t => (t.1, t.2.1)) = bipartitePower P (m + 1)) (a : X) (b : Y)
    (x : Fin m → X) (y : Fin m → Y) :
    ∑ w, Q.pmf (Fin.cons a x, Fin.cons b y, w) = P.pmf (a, b) * (bipartitePower P m).pmf (x, y) := by
  rw [← map_xy_pmf, hXY, bipartitePower_succ_pmf]

/-- The tail block is distributed as `P^{⊗ m}`. -/
theorem tailW_fst (P : ProbDist (X × Y))
    (Q : ProbDist ((Fin (m + 1) → X) × (Fin (m + 1) → Y) × Fin kW))
    (hXY : Q.map (fun t => (t.1, t.2.1)) = bipartitePower P (m + 1)) :
    (tailW Q).fst = bipartitePower P m := by
  refine probDist_ext fun ⟨x, y⟩ => ?_
  change ∑ w, ∑ a, ∑ b, Q.pmf (Fin.cons a x, Fin.cons b y, w) = _
  rw [← sum_comm3]
  simp_rw [sum_pmf_eq_bipartitePower_succ P Q hXY, ← Finset.sum_mul]
  rw [sum_sum_pmf_eq_one, one_mul]

/-- `(Z, W)` is a coupling of `P^{⊗ m}`: correct marginal. -/
theorem tailTriple_marginal (P : ProbDist (X × Y))
    (Q : ProbDist ((Fin (m + 1) → X) × (Fin (m + 1) → Y) × Fin kW))
    (hXY : Q.map (fun t => (t.1, t.2.1)) = bipartitePower P (m + 1)) :
    (tailTriple Q).map (fun t => (t.1, t.2.1)) = bipartitePower P m := by
  rw [← tailW_fst P Q hXY]
  refine probDist_ext fun ⟨x, y⟩ => ?_
  rw [map_xy_pmf]
  rfl

/-- `(Z, W)` is a coupling of `P^{⊗ m}`: marginalization preserves `X^n ⊥ Y^n | W`. -/
theorem tailTriple_condMutualInfo
    (Q : ProbDist ((Fin (m + 1) → X) × (Fin (m + 1) → Y) × Fin kW))
    (hcmi : condMutualInfo Q = 0) :
    condMutualInfo (tailTriple Q) = 0 := by
  obtain ⟨f, g, hfg⟩ := factor_of_condMutualInfo_eq_zero Q hcmi
  refine condMutualInfo_eq_zero_of_factor (tailTriple Q)
    (fun x w => ∑ a, f (Fin.cons a x) w) (fun y w => ∑ b, g (Fin.cons b y) w) fun x y w => ?_
  change ∑ a, ∑ b, Q.pmf (Fin.cons a x, Fin.cons b y, w) = _
  rw [Finset.sum_mul_sum]
  simp_rw [hfg]

/-- Conditional law of `(X_1, Y_1, W)` given `Z = z`. -/
noncomputable def firstGiven (Q : ProbDist ((Fin (m + 1) → X) × (Fin (m + 1) → Y) × Fin kW))
    (z : (Fin m → X) × (Fin m → Y)) (hz : 0 < (wTail Q).snd.pmf z) :
    ProbDist (X × Y × Fin kW) where
  pmf t := Q.pmf (Fin.cons t.1 z.1, Fin.cons t.2.1 z.2, t.2.2) / (wTail Q).snd.pmf z
  nonneg t := div_nonneg (Q.nonneg _) hz.le
  sum_one := by
    rw [← Finset.sum_div, div_eq_one_iff_eq hz.ne']
    simp only [Fintype.sum_prod_type]
    rw [sum_comm3]
    rfl

theorem firstGiven_map_w (Q : ProbDist ((Fin (m + 1) → X) × (Fin (m + 1) → Y) × Fin kW))
    (z : (Fin m → X) × (Fin m → Y)) (hz : 0 < (wTail Q).snd.pmf z) :
    (firstGiven Q z hz).map (fun t => t.2.2) = condDist (wTail Q) z hz := by
  refine probDist_ext fun w => ?_
  rw [InfoTheory.Known.map_z_pmf]
  change ∑ a, ∑ b, Q.pmf (Fin.cons a z.1, Fin.cons b z.2, w) / (wTail Q).snd.pmf z =
    tailWFun Q (z, w) / (wTail Q).snd.pmf z
  simp_rw [← Finset.sum_div]
  rfl

theorem firstGiven_marginal (P : ProbDist (X × Y))
    (Q : ProbDist ((Fin (m + 1) → X) × (Fin (m + 1) → Y) × Fin kW))
    (hXY : Q.map (fun t => (t.1, t.2.1)) = bipartitePower P (m + 1))
    (z : (Fin m → X) × (Fin m → Y)) (hz : 0 < (wTail Q).snd.pmf z) :
    (firstGiven Q z hz).map (fun t => (t.1, t.2.1)) = P := by
  have hc : (wTail Q).snd.pmf z = (bipartitePower P m).pmf z := by
    rw [wTail_snd, tailW_fst P Q hXY]
  refine probDist_ext fun ⟨a, b⟩ => ?_
  rw [map_xy_pmf]
  change ∑ w, Q.pmf (Fin.cons a z.1, Fin.cons b z.2, w) / (wTail Q).snd.pmf z = _
  rw [← Finset.sum_div, sum_pmf_eq_bipartitePower_succ P Q hXY, ← hc]
  field_simp [hz.ne']

theorem firstGiven_condMutualInfo
    (Q : ProbDist ((Fin (m + 1) → X) × (Fin (m + 1) → Y) × Fin kW))
    (hcmi : condMutualInfo Q = 0)
    (z : (Fin m → X) × (Fin m → Y)) (hz : 0 < (wTail Q).snd.pmf z) :
    condMutualInfo (firstGiven Q z hz) = 0 := by
  obtain ⟨f, g, hfg⟩ := factor_of_condMutualInfo_eq_zero Q hcmi
  refine condMutualInfo_eq_zero_of_factor (firstGiven Q z hz)
    (fun a w => f (Fin.cons a z.1) w / (wTail Q).snd.pmf z) (fun b w => g (Fin.cons b z.2) w)
    fun a b w => ?_
  change Q.pmf (Fin.cons a z.1, Fin.cons b z.2, w) / (wTail Q).snd.pmf z = _
  rw [hfg]
  ring

theorem le_exactCommonInfoSingle_of_coupling {kW' : ℕ} (P : ProbDist (X × Y))
    (R : ProbDist (X × Y × Fin kW')) (hR : R.map (fun t => (t.1, t.2.1)) = P)
    (hRc : condMutualInfo R = 0) :
    exactCommonInfoSingle P ≤ shannonEntropy (R.map (fun t => t.2.2)) := by
  unfold exactCommonInfoSingle
  refine csInf_le ⟨0, ?_⟩ ⟨kW', R, hR, hRc, rfl⟩
  rintro r ⟨_, Q, _, _, rfl⟩
  exact shannonEntropy_nonneg _

/-- Step (ii): `H(W | Z) ≥ G₁(P)`. -/
theorem condEntropy_wTail_ge (P : ProbDist (X × Y))
    (Q : ProbDist ((Fin (m + 1) → X) × (Fin (m + 1) → Y) × Fin kW))
    (hXY : Q.map (fun t => (t.1, t.2.1)) = bipartitePower P (m + 1))
    (hcmi : condMutualInfo Q = 0) :
    exactCommonInfoSingle P ≤ condEntropy (wTail Q) := by
  rw [condEntropy_eq_sum_condDist]
  have hterm : ∀ z, (wTail Q).snd.pmf z * exactCommonInfoSingle P ≤
      (if h : 0 < (wTail Q).snd.pmf z then
        (wTail Q).snd.pmf z * shannonEntropy (condDist (wTail Q) z h) else 0) := by
    intro z
    split_ifs with h
    · refine mul_le_mul_of_nonneg_left ?_ h.le
      rw [← firstGiven_map_w Q z h]
      exact le_exactCommonInfoSingle_of_coupling P _ (firstGiven_marginal P Q hXY z h)
        (firstGiven_condMutualInfo Q hcmi z h)
    · have h0 : (wTail Q).snd.pmf z = 0 := le_antisymm (not_lt.mp h) ((wTail Q).snd.nonneg z)
      rw [h0, zero_mul]
  calc exactCommonInfoSingle P = ∑ z, (wTail Q).snd.pmf z * exactCommonInfoSingle P := by
        rw [← Finset.sum_mul, (wTail Q).snd.sum_one, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun z _ => hterm z

/-- Chain identity: `H(W) = H(W | Z) + H(P^{⊗ m}) - H(Z | W) ≥ G₁(P) + H(P^{⊗ m}) - H(Z | W)`. -/
theorem chain_entropy_bound (P : ProbDist (X × Y))
    (Q : ProbDist ((Fin (m + 1) → X) × (Fin (m + 1) → Y) × Fin kW))
    (hXY : Q.map (fun t => (t.1, t.2.1)) = bipartitePower P (m + 1))
    (hcmi : condMutualInfo Q = 0) :
    exactCommonInfoSingle P + shannonEntropy (bipartitePower P m) - condEntropy (tailW Q) ≤
      shannonEntropy (Q.map (fun t => t.2.2)) := by
  have h1 := condEntropy_wTail_ge P Q hXY hcmi
  have hW : shannonEntropy (Q.map (fun t => t.2.2)) =
      condEntropy (wTail Q) + shannonEntropy (bipartitePower P m) - condEntropy (tailW Q) := by
    unfold condEntropy
    rw [wTail_snd, tailW_fst P Q hXY, shannonEntropy_wTail, tailW_snd]
    ring
  linarith

end Chain

/-! ### The uniform excess bound for `SBES(3/4)` -/

/-- Averaged form of Lemma 2: `H(X^n, Y^n | W) ≤ n` for every finite coupling of
    `SBES(3/4)^{⊗ n}`. -/
theorem sbes_condEntropy_le_n {n kW : ℕ}
    (Q : ProbDist ((Fin n → Fin 2) × (Fin n → Fin 3) × Fin kW))
    (hXY : Q.map (fun t => (t.1, t.2.1)) = bipartitePower sbes n)
    (hcmi : condMutualInfo Q = 0)
    (Q_XY_W : ProbDist (((Fin n → Fin 2) × (Fin n → Fin 3)) × Fin kW))
    (hQXYW : ∀ x y w', Q_XY_W.pmf ((x, y), w') = Q.pmf (x, y, w')) :
    condEntropy Q_XY_W ≤ (n : ℝ) := by
  rw [condEntropy_eq_sum_condDist]
  calc (∑ w, if h : 0 < Q_XY_W.snd.pmf w then
          Q_XY_W.snd.pmf w * shannonEntropy (condDist Q_XY_W w h) else 0)
      ≤ ∑ w, Q_XY_W.snd.pmf w * (n : ℝ) := Finset.sum_le_sum fun w _ => by
        split_ifs with h
        · exact mul_le_mul_of_nonneg_left
            (sbes_cond_entropy_le_n Q hXY hcmi w Q_XY_W hQXYW h) h.le
        · exact mul_nonneg (Q_XY_W.snd.nonneg w) (Nat.cast_nonneg n)
    _ = (n : ℝ) := by rw [← Finset.sum_mul, Q_XY_W.snd.sum_one, one_mul]

/-- Chain lower bound: `G₁(P) + m h(3/4) ≤ G₁(P^{⊗ (m+1)})` for `P = SBES(3/4)`. -/
theorem sbes_chain_lower_bound (m : ℕ) :
    exactCommonInfoSingle sbes + (m : ℝ) * binaryEntropy (3 / 4) ≤
      exactCommonInfoSingle (bipartitePower sbes (m + 1)) := by
  apply le_csInf (exactCommonInfoSingle_set_nonempty _)
  rintro r ⟨kW, Q, hXY, hcmi, rfl⟩
  have h1 := chain_entropy_bound sbes Q hXY hcmi
  have h2 : condEntropy (tailW Q) ≤ (m : ℝ) :=
    sbes_condEntropy_le_n (tailTriple Q) (tailTriple_marginal sbes Q hXY)
      (tailTriple_condMutualInfo Q hcmi) (tailW Q) (fun _ _ _ => rfl)
  rw [shannonEntropy_bipartitePower, shannonEntropy_sbes] at h1
  have hexp : (m : ℝ) * (1 + binaryEntropy (3 / 4)) = m + m * binaryEntropy (3 / 4) := by ring
  linarith

/-- **Uniform excess bound.** For `P = SBES(3/4)` and every `n ≥ 1`,
    `G₁(P) + (n - 1) h(3/4) ≤ G₁(P^{⊗ n})`. -/
theorem sbes_uniform_excess (n : ℕ) (hn : 1 ≤ n) :
    exactCommonInfoSingle sbes + ((n : ℝ) - 1) * binaryEntropy (3 / 4) ≤
      exactCommonInfoSingle (bipartitePower sbes n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hcast : ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) := by push_cast; ring
  rw [hcast]
  exact sbes_chain_lower_bound m

/-! ### One-letter comparison and explicit constant -/

/-- `G₁(P^{⊗ 1}) ≤ G₁(P)` for every finite source: a coupling of `P` relabels to a coupling
    of the one-letter block source with the same `W`. -/
theorem exactCommonInfoSingle_bipartitePower_one_le {X Y : Type*} [Fintype X] [Fintype Y]
    (P : ProbDist (X × Y)) :
    exactCommonInfoSingle (bipartitePower P 1) ≤ exactCommonInfoSingle P := by
  apply le_csInf (exactCommonInfoSingle_set_nonempty P)
  rintro r ⟨kW, R, hR, hRc, rfl⟩
  let eX : (Fin 1 → X) ≃ X := Equiv.funUnique (Fin 1) X
  let eY : (Fin 1 → Y) ≃ Y := Equiv.funUnique (Fin 1) Y
  let E : (Fin 1 → X) × (Fin 1 → Y) × Fin kW ≃ X × Y × Fin kW :=
    Equiv.prodCongr eX (Equiv.prodCongr eY (Equiv.refl _))
  let R1 : ProbDist ((Fin 1 → X) × (Fin 1 → Y) × Fin kW) :=
    { pmf := fun t => R.pmf (E t)
      nonneg := fun t => R.nonneg _
      sum_one := by
        rw [← R.sum_one]
        exact Fintype.sum_equiv E _ _ (fun _ => rfl) }
  have hR1 : ∀ x y w, R1.pmf (x, y, w) = R.pmf (eX x, eY y, w) := fun _ _ _ => rfl
  have hmarg : R1.map (fun t => (t.1, t.2.1)) = bipartitePower P 1 := by
    refine probDist_ext fun ⟨x, y⟩ => ?_
    rw [map_xy_pmf]
    simp_rw [hR1]
    rw [← map_xy_pmf, hR]
    change P.pmf (eX x, eY y) = ∏ i : Fin 1, P.pmf (x i, y i)
    rw [Fintype.prod_unique]
    rfl
  have hcmi : condMutualInfo R1 = 0 := by
    obtain ⟨f, g, hfg⟩ := factor_of_condMutualInfo_eq_zero R hRc
    exact condMutualInfo_eq_zero_of_factor R1 (fun x w => f (eX x) w) (fun y w => g (eY y) w)
      fun x y w => by rw [hR1, hfg]
  have hW : R1.map (fun t => t.2.2) = R.map (fun t => t.2.2) := by
    refine probDist_ext fun w => ?_
    rw [InfoTheory.Known.map_z_pmf, InfoTheory.Known.map_z_pmf]
    simp_rw [hR1]
    rw [Fintype.sum_equiv eX (fun x => ∑ y, R.pmf (eX x, eY y, w))
      (fun a => ∑ y, R.pmf (a, eY y, w)) (fun _ => rfl)]
    exact Finset.sum_congr rfl fun a _ =>
      Fintype.sum_equiv eY (fun y => R.pmf (a, eY y, w)) (fun b => R.pmf (a, b, w)) (fun _ => rfl)
  rw [← hW]
  exact le_exactCommonInfoSingle_of_coupling _ R1 hmarg hcmi

/-- `c(1) ≥ 1 / (512 ln 2)` for the explicit Pinsker constant at blocklength one. -/
theorem sbesPinskerConst_one_ge : 1 / (512 * Real.log 2) ≤ sbesPinskerConst 1 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hm : min ((1 / 8 : ℝ) ^ 1 / 2) (((3 / 8 : ℝ) ^ 1 - (1 / 8 : ℝ) ^ 1) / 2) = 1 / 16 := by
    norm_num [min_def]
  unfold sbesPinskerConst
  rw [hm]
  have hc1 : (1 / 16 : ℝ) ^ 2 / (2 * Real.log 2) = 1 / (512 * Real.log 2) := by
    field_simp; ring
  have hlog56 : Real.log (5 / 6 : ℝ) ≤ -(1 / 6) := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 5 / 6 by norm_num)
    linarith
  have hc2 : 1 / (512 * Real.log 2) ≤
      (3 / 8 : ℝ) ^ 1 * (-log2 (1 - 1 / 16 / (3 / 8 : ℝ) ^ 1)) := by
    have h56 : (1 - 1 / 16 / (3 / 8 : ℝ) ^ 1) = 5 / 6 := by norm_num
    rw [h56]
    unfold log2
    rw [div_le_iff₀ (by positivity)]
    have hexpr : (3 / 8 : ℝ) ^ 1 * -(Real.log (5 / 6) / Real.log 2) * (512 * Real.log 2) =
        -192 * Real.log (5 / 6) := by
      field_simp
      ring
    rw [hexpr]
    linarith
  rw [hc1]
  exact le_min le_rfl hc2

/-- `1 / (512 ln 2) > 1 / 355 > 0.0028`. -/
theorem sbes_const_gt : (1 : ℝ) / 355 < 1 / (512 * Real.log 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h := Real.log_two_lt_d9
  rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
  norm_num at h ⊢
  linarith

/-- `1 / (512 ln 2) > 0.0028`. -/
theorem sbes_const_gt_decimal : (0.0028 : ℝ) < 1 / (512 * Real.log 2) := by
  have h := sbes_const_gt
  norm_num at h ⊢
  linarith

/-- One-letter strict gap: `h(3/4) + 1 / (512 ln 2) ≤ G₁(P)` for `P = SBES(3/4)`. -/
theorem sbes_single_letter_lower_bound :
    binaryEntropy (3 / 4) + 1 / (512 * Real.log 2) ≤ exactCommonInfoSingle sbes := by
  obtain ⟨_, h⟩ := sbes_finite_n_lower_bound_explicit 1 one_pos
  have h1 := exactCommonInfoSingle_bipartitePower_one_le sbes
  have hc := sbesPinskerConst_one_ge
  rw [Nat.cast_one, one_mul] at h
  linarith

theorem sbes_single_letter_gt : binaryEntropy (3 / 4) < exactCommonInfoSingle sbes := by
  have h := sbes_single_letter_lower_bound
  have hpos : 0 < 1 / (512 * Real.log 2) := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  linarith

/-- **Uniform positive excess.** For `P = SBES(3/4)` and every `n ≥ 1`,
    `n h(3/4) + 1 / (512 ln 2) ≤ G₁(P^{⊗ n})`; equivalently
    `G₁(P^{⊗ n}) - n h(3/4) ≥ G₁(P) - h(3/4) ≥ 1 / (512 ln 2)`. -/
theorem sbes_excess_ge_const (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * binaryEntropy (3 / 4) + 1 / (512 * Real.log 2) ≤
      exactCommonInfoSingle (bipartitePower sbes n) := by
  have h1 := sbes_uniform_excess n hn
  have h2 := sbes_single_letter_lower_bound
  have hexp : ((n : ℝ) - 1) * binaryEntropy (3 / 4) =
      (n : ℝ) * binaryEntropy (3 / 4) - binaryEntropy (3 / 4) := by ring
  linarith

/-- The excess `G₁(P^{⊗ n}) - n h(3/4)` is bounded below by a positive constant
    independent of `n`. -/
theorem sbes_uniform_excess_pos :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) * binaryEntropy (3 / 4) + c ≤ exactCommonInfoSingle (bipartitePower sbes n) := by
  refine ⟨1 / (512 * Real.log 2), ?_, sbes_excess_ge_const⟩
  have : 0 < Real.log 2 := Real.log_pos (by norm_num)
  positivity

/-- Per-letter form: `G₁(P^{⊗ n}) / n ≥ h(3/4) + 1 / (512 n ln 2)`. -/
theorem sbes_per_letter_excess (n : ℕ) (hn : 1 ≤ n) :
    binaryEntropy (3 / 4) + 1 / (512 * Real.log 2) / (n : ℝ) ≤
      exactCommonInfoSingle (bipartitePower sbes n) / (n : ℝ) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have h := sbes_excess_ge_const n hn
  rw [le_div_iff₀ hnpos, add_mul, div_mul_cancel₀ _ hnpos.ne']
  linarith

/-- `G(SBES(3/4)) = h(3/4)`. -/
theorem sbes_exactCommonInfo_eq : exactCommonInfo sbes = binaryEntropy (3 / 4) := by
  refine le_antisymm sbes_exactCommonInfo_le ?_
  unfold exactCommonInfo
  refine le_csInf ⟨_, 1, one_pos, rfl⟩ ?_
  rintro r ⟨n, hn, rfl⟩
  exact (sbes_finite_n_strict_lower_bound n hn).le

end InfoTheory.PaperProofs.ExactCommonInformationNonattainment

/-! ### Axiom guard -/

run_cmd do
  for result in [
      ``InfoTheory.PaperProofs.ExactCommonInformationNonattainment.condMutualInfo_eq_zero_of_factor,
      ``InfoTheory.PaperProofs.ExactCommonInformationNonattainment.factor_of_condMutualInfo_eq_zero,
      ``InfoTheory.PaperProofs.ExactCommonInformationNonattainment.tailTriple_marginal,
      ``InfoTheory.PaperProofs.ExactCommonInformationNonattainment.tailTriple_condMutualInfo,
      ``InfoTheory.PaperProofs.ExactCommonInformationNonattainment.firstGiven_marginal,
      ``InfoTheory.PaperProofs.ExactCommonInformationNonattainment.firstGiven_condMutualInfo,
      ``InfoTheory.PaperProofs.ExactCommonInformationNonattainment.condEntropy_wTail_ge,
      ``InfoTheory.PaperProofs.ExactCommonInformationNonattainment.chain_entropy_bound,
      ``InfoTheory.PaperProofs.ExactCommonInformationNonattainment.sbes_condEntropy_le_n,
      ``InfoTheory.PaperProofs.ExactCommonInformationNonattainment.sbes_chain_lower_bound,
      ``InfoTheory.PaperProofs.ExactCommonInformationNonattainment.sbes_uniform_excess,
      ``InfoTheory.PaperProofs.ExactCommonInformationNonattainment.exactCommonInfoSingle_bipartitePower_one_le,
      ``InfoTheory.PaperProofs.ExactCommonInformationNonattainment.sbesPinskerConst_one_ge,
      ``InfoTheory.PaperProofs.ExactCommonInformationNonattainment.sbes_const_gt,
      ``InfoTheory.PaperProofs.ExactCommonInformationNonattainment.sbes_const_gt_decimal,
      ``InfoTheory.PaperProofs.ExactCommonInformationNonattainment.sbes_single_letter_lower_bound,
      ``InfoTheory.PaperProofs.ExactCommonInformationNonattainment.sbes_single_letter_gt,
      ``InfoTheory.PaperProofs.ExactCommonInformationNonattainment.sbes_excess_ge_const,
      ``InfoTheory.PaperProofs.ExactCommonInformationNonattainment.sbes_uniform_excess_pos,
      ``InfoTheory.PaperProofs.ExactCommonInformationNonattainment.sbes_per_letter_excess,
      ``InfoTheory.PaperProofs.ExactCommonInformationNonattainment.sbes_exactCommonInfo_eq] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
