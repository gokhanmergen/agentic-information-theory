import InfoTheory.Solutions.PrimitiveRelayChannelBscSupport.Transfer
import InfoTheory.Solutions.PrimitiveRelayChannelBscSupport.Ceiling

/-!
# The witness block channel: weight statistics and exact transition probabilities

Destination statistic: the number of `true`s among the `L` destination outputs, quantized into
four bins (`binOf`); relay statistic: the majority bit of the `L` relay outputs (`L` odd).
`blockChannel_pair` factorizes the block channel over destination and relay, and
`weight_sum` / `cnt_eq` turn each factor into a binomial sum with an exact natural-number
numerator `cnt` over `25 ^ L` (for `p = 12/25`), which the kernel evaluates.
-/

open scoped BigOperators

namespace InfoTheory.Solutions.PrimitiveRelayChannelBscSupport

open InfoTheory InfoTheory.Problems.PrimitiveRelayChannelBsc

/-- Number of `true` coordinates. -/
def wt {L : ℕ} (a : Fin L → Bool) : ℕ := (Finset.univ.filter (fun l => a l = true)).card

/-- `(Fin L → Bool) ≃ Finset (Fin L)`. -/
def boolFunEquiv (L : ℕ) : (Fin L → Bool) ≃ Finset (Fin L) where
  toFun a := Finset.univ.filter (fun l => a l = true)
  invFun s l := decide (l ∈ s)
  left_inv a := by funext l; simp
  right_inv s := by ext l; simp

theorem prod_bool_eq {L : ℕ} (α β : ℝ) (a : Fin L → Bool) :
    ∏ l, (if a l = true then α else β) = α ^ wt a * β ^ (L - wt a) := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  congr 2
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun l : Fin L => a l = true)
  simp only [Finset.card_univ, Fintype.card_fin] at h
  unfold wt
  omega

/-- Binomial weight sum. -/
theorem weight_sum {L : ℕ} (α β : ℝ) (F : ℕ → ℝ) :
    ∑ a : Fin L → Bool, F (wt a) * ∏ l, (if a l = true then α else β) =
      ∑ w ∈ Finset.range (L + 1), (L.choose w : ℝ) * F w * α ^ w * β ^ (L - w) := by
  simp_rw [prod_bool_eq]
  rw [← (boolFunEquiv L).symm.sum_comp]
  have hwt : ∀ s : Finset (Fin L), wt ((boolFunEquiv L).symm s) = s.card := by
    intro s; unfold wt boolFunEquiv; simp
  simp only [hwt]
  rw [← Finset.powerset_univ, Finset.sum_powerset_apply_card
    (fun m => F m * (α ^ m * β ^ (L - m)))]
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine Finset.sum_congr rfl fun w _ => ?_
  ring

/-- Fast binomial coefficient (kernel-friendly). -/
def chooseFast (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => chooseFast n k * (n - k) / (k + 1)

theorem chooseFast_eq (n k : ℕ) : chooseFast n k = n.choose k := by
  induction k with
  | zero => simp [chooseFast]
  | succ k ih =>
    simp only [chooseFast, ih]
    rw [← Nat.choose_succ_right_eq]
    exact Nat.mul_div_cancel _ (Nat.succ_pos k)

/-- Exact numerator of a binomial bin sum with `p = a / (a + b)`, `a + b = 25`. -/
def cnt (L a b : ℕ) (F : ℕ → Bool) : ℕ :=
  ∑ w ∈ Finset.range (L + 1), if F w then chooseFast L w * a ^ w * b ^ (L - w) else 0

theorem cnt_eq (L a b : ℕ) (F : ℕ → Bool) :
    ∑ w ∈ Finset.range (L + 1), (L.choose w : ℝ) * (if F w then 1 else 0) *
        ((a : ℝ) / 25) ^ w * ((b : ℝ) / 25) ^ (L - w) =
      (cnt L a b F : ℝ) / 25 ^ L := by
  unfold cnt
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun w hw => ?_
  have hwL : w ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hw)
  split_ifs
  · rw [chooseFast_eq, div_pow, div_pow]
    have h25 : (25 : ℝ) ^ L = 25 ^ w * 25 ^ (L - w) := by
      rw [← pow_add, Nat.add_sub_cancel' hwL]
    rw [h25]
    field_simp
  · simp

section Pair

variable {T : Type*} [Fintype T] [DecidableEq T]

/-- Factorization of the block channel over destination and relay. -/
theorem blockChannel_pair (p : ℝ) (h10 : 0 ≤ p) (h11 : p ≤ 1) (h20 : 0 ≤ p) (h21 : p ≤ 1)
    {L : ℕ} (sd : (Fin L → Bool) → T) (sr : (Fin L → Bool) → Bool) (x : Bool) (t : T)
    (j : Bool) :
    (blockChannel (bscRelayBroadcast p p h10 h11 h20 h21) L (pairStat sd sr)).trans x (t, j) =
      (∑ a : Fin L → Bool, if sd a = t then ∏ l, wf p x (a l) else 0) *
        (∑ b : Fin L → Bool, if sr b = j then ∏ l, wf p x (b l) else 0) := by
  show (∑ v : Fin L → Bool × Bool, if pairStat sd sr v = (t, j) then
      ∏ l, (bscRelayBroadcast p p h10 h11 h20 h21).trans x (v l) else 0) = _
  rw [← (Equiv.arrowProdEquivProdArrow (Fin L) (fun _ => Bool) (fun _ => Bool)).symm.sum_comp, Fintype.sum_prod_type,
    Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have hv : ∀ l, (Equiv.arrowProdEquivProdArrow (Fin L) (fun _ => Bool) (fun _ => Bool)).symm (a, b) l = (a l, b l) :=
    fun l => rfl
  have hst : pairStat sd sr ((Equiv.arrowProdEquivProdArrow (Fin L) (fun _ => Bool) (fun _ => Bool)).symm (a, b)) =
      (sd a, sr b) := rfl
  rw [hst]
  have hprod : ∏ l, (bscRelayBroadcast p p h10 h11 h20 h21).trans x
      ((Equiv.arrowProdEquivProdArrow (Fin L) (fun _ => Bool) (fun _ => Bool)).symm (a, b) l) =
      (∏ l, wf p x (a l)) * ∏ l, wf p x (b l) := by
    rw [← Finset.prod_mul_distrib]
    rfl
  rw [hprod]
  by_cases h1 : sd a = t <;> by_cases h2 : sr b = j <;> simp [h1, h2]

/-- One factor as a binomial sum. -/
theorem factor_eq {L : ℕ} (p : ℝ) (x : Bool) (F : ℕ → Bool) :
    (∑ a : Fin L → Bool, if F (wt a) then ∏ l, wf p x (a l) else 0) =
      ∑ w ∈ Finset.range (L + 1), (L.choose w : ℝ) * (if F w then 1 else 0) *
        (wf p x true) ^ w * (wf p x false) ^ (L - w) := by
  have h : ∀ a : Fin L → Bool, (if F (wt a) then ∏ l, wf p x (a l) else 0) =
      (if F (wt a) then (1 : ℝ) else 0) *
        ∏ l, (if a l = true then wf p x true else wf p x false) := by
    intro a
    have hp : ∏ l, wf p x (a l) = ∏ l, (if a l = true then wf p x true else wf p x false) :=
      Finset.prod_congr rfl fun l _ => by cases a l <;> simp
    rw [hp]; split_ifs <;> simp
  simp_rw [h]
  exact weight_sum (wf p x true) (wf p x false) (fun w => if F w then (1 : ℝ) else 0)

end Pair

end InfoTheory.Solutions.PrimitiveRelayChannelBscSupport
