import InfoTheory.Solutions.HypercontractivityRibbonDiscrete
import InfoTheory.Solutions.HypercontractivityRibbonDiscreteOneCoordinate

/-!
# Paper notation for "Two-Valued Extremality and Operator-Norm Dichotomy for the m-ary
# Symmetric Channel"

The paper's operator `T_λ f = λ f + (1 - λ) f̄`, normalized norms `‖f‖_r`, objective
`Φ = ‖T_λ f‖_q / ‖f‖_p` and simplex `S` are the definitions `Tlam`, `normR`, `Phi`,
`simplex` of the formal solution `InfoTheory.Solutions.HypercontractivityRibbonDiscrete`.
This file adds the single-partition test families of the paper, the bridge to the frozen
channel (`qarySC` and its uniform-input joint law), and the two-valued reduction.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Problems.HypercontractivityRibbonDiscrete
open InfoTheory.Solutions.HypercontractivityRibbonDiscrete

namespace InfoTheory.PaperProofs.QscTwoValuedHypercontractivity

noncomputable section

/-- The paper's eigenvalue `λ = 1 - m α / (m - 1)` of `QSC(m, α)`. -/
def qscLam (m : ℕ) (α : ℝ) : ℝ := 1 - (m : ℝ) / ((m : ℝ) - 1) * α

/-- The vector equal to `a` at the coordinate `i` and to `c` elsewhere. -/
def single {m : ℕ} (i : Fin m) (a c : ℝ) : Fin m → ℝ := fun j => if j = i then a else c

/-- The paper's partition `k = m - 1`: the vector `(t, …, t, 1)` with the `1` at `i`. -/
def topOne {m : ℕ} (i : Fin m) (t : ℝ) : Fin m → ℝ := single i 1 t

/-- The paper's partition `k = 1`: the vector `(t, 1, …, 1)` with the `t` at `i`. -/
def botOne {m : ℕ} (i : Fin m) (t : ℝ) : Fin m → ℝ := single i t 1

/-- The single-partition test `k = m - 1`: `‖T_λ f‖_q ≤ ‖f‖_p` for `f = (t, …, t, 1)`,
`t ∈ [0, 1]`. -/
def TestTop (m : ℕ) (lam p q : ℝ) (i : Fin m) : Prop :=
  ∀ t : ℝ, 0 ≤ t → t ≤ 1 → normR q (Tlam lam (topOne i t)) ≤ normR p (topOne i t)

/-- The single-partition test `k = 1`: `‖T_λ f‖_q ≤ ‖f‖_p` for `f = (t, 1, …, 1)`,
`t ∈ [0, 1]`. -/
def TestBot (m : ℕ) (lam p q : ℝ) (i : Fin m) : Prop :=
  ∀ t : ℝ, 0 ≤ t → t ≤ 1 → normR q (Tlam lam (botOne i t)) ≤ normR p (botOne i t)

/-- The full nonnegative operator bound `‖T_λ f‖_q ≤ ‖f‖_p`, i.e. `‖T_λ‖_{p → q} ≤ 1`. -/
def OpBound (m : ℕ) (lam p q : ℝ) : Prop :=
  ∀ f : Fin m → ℝ, (∀ i, 0 ≤ f i) → normR q (Tlam lam f) ≤ normR p f

/-- The two-valued operator bound. -/
def OpBound2 (m : ℕ) (lam p q : ℝ) : Prop :=
  ∀ f : Fin m → ℝ, (∀ i, 0 ≤ f i) → IsTwoValued f → normR q (Tlam lam f) ≤ normR p f

/-! ### Elementary facts about `qscLam` -/

lemma qscLam_bounds {m : ℕ} (hm : 2 ≤ m) {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    -(1 / ((m : ℝ) - 1)) ≤ qscLam m α ∧ qscLam m α ≤ 1 := by
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm; linarith
  constructor
  · unfold qscLam
    have hle : (m : ℝ) / ((m : ℝ) - 1) * α ≤ (m : ℝ) / ((m : ℝ) - 1) * 1 :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have hident : 1 - (m : ℝ) / ((m : ℝ) - 1) * 1 = -(1 / ((m : ℝ) - 1)) := by
      field_simp [ne_of_gt hm1]; ring
    linarith
  · unfold qscLam
    have : 0 ≤ (m : ℝ) / ((m : ℝ) - 1) * α := by positivity
    linarith

/-- `qscLam` agrees with the eigenvalue used by the one-coordinate support files. -/
lemma qscLam_eq_eigenvalue {m : ℕ} (hm : 2 ≤ m) (α : ℝ) :
    qscLam m α = InfoTheory.HypercontractivityRibbonDiscreteSupport.eigenvalue m α := by
  have hm1 : (m : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm; linarith
  unfold qscLam InfoTheory.HypercontractivityRibbonDiscreteSupport.eigenvalue
  field_simp
  ring

/-! ### Sums over vectors with one exceptional coordinate -/

lemma sum_single {m : ℕ} (hm : 1 ≤ m) (i : Fin m) (g : ℝ → ℝ) (a c : ℝ) :
    ∑ j : Fin m, g (single i a c j) = g a + ((m : ℝ) - 1) * g c := by
  classical
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  have hi : g (single i a c i) = g a := by simp [single]
  have hrest : ∑ j ∈ Finset.univ.erase i, g (single i a c j) = ∑ _j ∈ Finset.univ.erase i, g c :=
    Finset.sum_congr rfl fun j hj => by simp [single, Finset.ne_of_mem_erase hj]
  rw [hi, hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hm, Nat.cast_one]

lemma avg_single {m : ℕ} (hm : 1 ≤ m) (i : Fin m) (a c : ℝ) :
    avg (single i a c) = (a + ((m : ℝ) - 1) * c) / (m : ℝ) := by
  unfold avg
  have h := sum_single hm i (fun x : ℝ => x) a c
  rw [h]
  ring

lemma meanPow_single {m : ℕ} (hm : 1 ≤ m) (i : Fin m) (r a c : ℝ) :
    meanPow r (single i a c) = (a ^ r + ((m : ℝ) - 1) * c ^ r) / (m : ℝ) := by
  unfold meanPow
  have h := sum_single hm i (fun x : ℝ => x ^ r) a c
  rw [h]
  ring

lemma Tlam_single {m : ℕ} (lam : ℝ) (i : Fin m) (a c : ℝ) :
    Tlam lam (single i a c) =
      single i (lam * a + (1 - lam) * avg (single i a c))
        (lam * c + (1 - lam) * avg (single i a c)) := by
  funext j
  unfold Tlam single
  split_ifs <;> rfl

lemma single_smul {m : ℕ} (i : Fin m) (k a c : ℝ) :
    single i (k * a) (k * c) = fun j => k * single i a c j := by
  funext j
  unfold single
  split_ifs <;> rfl

lemma Tlam_smul {m : ℕ} (lam k : ℝ) (f : Fin m → ℝ) :
    Tlam lam (fun j => k * f j) = fun j => k * Tlam lam f j := by
  funext y
  unfold Tlam avg
  rw [← Finset.mul_sum]
  ring

lemma single_nonneg {m : ℕ} {i : Fin m} {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) :
    ∀ j, 0 ≤ single i a c j := fun j => by unfold single; split_ifs <;> assumption

lemma single_twoValued {m : ℕ} (i : Fin m) (a c : ℝ) : IsTwoValued (single i a c) :=
  ⟨a, c, fun j => by unfold single; split_ifs <;> simp⟩

lemma normR_zero_fun {m : ℕ} {r : ℝ} (hr : 0 < r) : normR r (fun _ : Fin m => (0 : ℝ)) = 0 := by
  unfold normR meanPow
  simp [Real.zero_rpow (ne_of_gt hr), Real.zero_rpow (inv_ne_zero (ne_of_gt hr))]

/-- Positive homogeneity of a single operator inequality. -/
lemma bound_smul {m : ℕ} (hm : 2 ≤ m) {lam p q : ℝ}
    (hlo : -(1 / ((m : ℝ) - 1)) ≤ lam) (hhi : lam ≤ 1) (hp : 0 < p) (hq : 0 < q)
    {k : ℝ} (hk : 0 ≤ k) {f : Fin m → ℝ} (hf : ∀ i, 0 ≤ f i)
    (h : normR q (Tlam lam f) ≤ normR p f) :
    normR q (Tlam lam (fun j => k * f j)) ≤ normR p (fun j => k * f j) := by
  rw [Tlam_smul, normR_smul hq hk (Tlam_nonneg hm hlo hhi hf), normR_smul hp hk hf]
  exact mul_le_mul_of_nonneg_left h hk

/-- The `k = m - 1` test controls every vector `(c, …, c, a)` with `0 ≤ c ≤ a`. -/
lemma bound_single_of_testTop {m : ℕ} (hm : 2 ≤ m) {lam p q : ℝ}
    (hlo : -(1 / ((m : ℝ) - 1)) ≤ lam) (hhi : lam ≤ 1) (hp : 0 < p) (hq : 0 < q)
    {i : Fin m} (htest : TestTop m lam p q i) {a c : ℝ} (hc : 0 ≤ c) (hca : c ≤ a) :
    normR q (Tlam lam (single i a c)) ≤ normR p (single i a c) := by
  rcases (hc.trans hca).eq_or_lt with ha0 | hapos
  · have hc0 : c = 0 := le_antisymm (ha0 ▸ hca) hc
    have hz : single i a c = fun _ => (0 : ℝ) := by
      funext j; unfold single; split_ifs <;> simp [← ha0, hc0]
    have hTz : Tlam lam (fun _ : Fin m => (0 : ℝ)) = fun _ => 0 := by
      funext y; simp [Tlam, avg]
    rw [hz, hTz, normR_zero_fun hq, normR_zero_fun hp]
  · have ht0 : 0 ≤ c / a := div_nonneg hc hapos.le
    have ht1 : c / a ≤ 1 := (div_le_one hapos).mpr hca
    have heq : single i a c = fun j => a * topOne i (c / a) j := by
      unfold topOne
      rw [← single_smul]
      congr 1
      · ring
      · field_simp
    rw [heq]
    exact bound_smul hm hlo hhi hp hq hapos.le (single_nonneg zero_le_one ht0)
      (htest (c / a) ht0 ht1)

/-- The `k = 1` test controls every vector `(a, c, …, c)` with `0 ≤ a ≤ c`. -/
lemma bound_single_of_testBot {m : ℕ} (hm : 2 ≤ m) {lam p q : ℝ}
    (hlo : -(1 / ((m : ℝ) - 1)) ≤ lam) (hhi : lam ≤ 1) (hp : 0 < p) (hq : 0 < q)
    {i : Fin m} (htest : TestBot m lam p q i) {a c : ℝ} (ha : 0 ≤ a) (hac : a ≤ c) :
    normR q (Tlam lam (single i a c)) ≤ normR p (single i a c) := by
  rcases (ha.trans hac).eq_or_lt with hc0 | hcpos
  · have ha0 : a = 0 := le_antisymm (hc0 ▸ hac) ha
    have hz : single i a c = fun _ => (0 : ℝ) := by
      funext j; unfold single; split_ifs <;> simp [← hc0, ha0]
    have hTz : Tlam lam (fun _ : Fin m => (0 : ℝ)) = fun _ => 0 := by
      funext y; simp [Tlam, avg]
    rw [hz, hTz, normR_zero_fun hq, normR_zero_fun hp]
  · have ht0 : 0 ≤ a / c := div_nonneg ha hcpos.le
    have ht1 : a / c ≤ 1 := (div_le_one hcpos).mpr hac
    have heq : single i a c = fun j => c * botOne i (a / c) j := by
      unfold botOne
      rw [← single_smul]
      congr 1
      · field_simp
      · ring
    rw [heq]
    exact bound_smul hm hlo hhi hp hq hcpos.le (single_nonneg ht0 zero_le_one)
      (htest (a / c) ht0 ht1)

/-! ### Bridge to the frozen channel -/

section Bridge

open InfoTheory.HypercontractivityRibbonDiscreteSupport

lemma uniformNorm_eq_normR {m : ℕ} [Nonempty (Fin m)] (r : ℝ) (f : Fin m → ℝ) :
    uniformNorm r f = normR r f := by
  unfold uniformNorm normR meanPow
  simp only [ProbDist.uniform, Fintype.card_fin]
  rw [← Finset.mul_sum]

lemma qscApply_eq_Tlam {m : ℕ} (hm : 2 ≤ m) {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1)
    (f : Fin m → ℝ) : qscApply hm h0 h1 f = Tlam (qscLam m α) f := by
  funext y
  exact (Tlam_eq_sum_trans hm α h0 h1 f y).symm

/-- The paper's three equivalent descriptions of `(p, q) ∈ R(P_XY)` for the uniform-input
`QSC(m, α)`: Nair's KL inequality, the full nonnegative bilinear inequality (1), and the
operator bound `‖T_λ‖_{p → q} ≤ 1`. -/
theorem ribbon_iff_opBound {m : ℕ} [Nonempty (Fin m)] (hm : 2 ≤ m) {α : ℝ}
    (h0 : 0 ≤ α) (h1 : α ≤ 1) {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q) :
    inFullHypercontractivityRibbon (qscJoint hm h0 h1) p q ↔ OpBound m (qscLam m α) p q := by
  rw [ribbon_iff_norm hm h0 h1 p q hp hpq]
  simp only [uniformNorm_eq_normR, qscApply_eq_Tlam hm h0 h1, OpBound]

theorem bilinear_iff_opBound {m : ℕ} [Nonempty (Fin m)] (hm : 2 ≤ m) {α : ℝ}
    (h0 : 0 ≤ α) (h1 : α ≤ 1) {p q : ℝ} (hq : 1 < q) :
    (∀ f g : Fin m → ℝ, (∀ x, 0 ≤ f x) → (∀ y, 0 ≤ g y) →
      (∑ xy : Fin m × Fin m, (qscJoint hm h0 h1).pmf xy * f xy.1 * g xy.2) ≤
        (∑ x, (qscJoint hm h0 h1).fst.pmf x * (f x) ^ p) ^ (1 / p) *
        (∑ y, (qscJoint hm h0 h1).snd.pmf y * (g y) ^ (q / (q - 1))) ^
          (1 / (q / (q - 1)))) ↔ OpBound m (qscLam m α) p q := by
  rw [fullTest_iff hm h0 h1 p q hq]
  simp only [uniformNorm_eq_normR, qscApply_eq_Tlam hm h0 h1, OpBound]

theorem twoValuedTest_iff_opBound2 {m : ℕ} [Nonempty (Fin m)] (hm : 2 ≤ m) {α : ℝ}
    (h0 : 0 ≤ α) (h1 : α ≤ 1) {p q : ℝ} (hq : 1 < q) :
    passesTwoValuedHCTest (qscJoint hm h0 h1) p q ↔ OpBound2 m (qscLam m α) p q := by
  rw [twoValuedTest_iff hm h0 h1 p q hq]
  simp only [uniformNorm_eq_normR, qscApply_eq_Tlam hm h0 h1, OpBound2]

end Bridge

end

end InfoTheory.PaperProofs.QscTwoValuedHypercontractivity
