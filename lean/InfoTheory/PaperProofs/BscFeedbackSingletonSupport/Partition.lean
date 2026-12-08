import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Order
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace InfoTheory.PaperProofs.BscFeedbackSingleton

open Finset
open scoped BigOperators

set_option linter.unusedSectionVars false

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- BSC probability of output `y` for input `x`. -/
def transition (p : ℝ) (x y : Bool) : ℝ := if x = y then 1 - p else p

theorem transition_nonneg {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (x y : Bool) :
    0 ≤ transition p x y := by
  unfold transition
  split <;> linarith

@[simp] theorem transition_sum (p : ℝ) (x : Bool) :
    transition p x false + transition p x true = 1 := by cases x <;> simp [transition]

private theorem transition_le_one {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (x y : Bool) :
    transition p x y ≤ 1 := by
  unfold transition
  split <;> linarith

/-- The original feedback tree, with each question marked as retained or omitted.
An omitted question is specified by its default input and exceptional labels. -/
inductive PartitionTree (α : Type*) : ℕ → Type _
  | leaf (answer : α) : PartitionTree α 0
  | send {n : ℕ} (question : α → Bool) (left right : PartitionTree α n) :
      PartitionTree α (n + 1)
  | skip {n : ℕ} (exception : Finset α) (default : Bool) (left right : PartitionTree α n) :
      PartitionTree α (n + 1)

/-- A fixed-depth feedback code whose leaves decode to lists. -/
inductive ListCode (α : Type*) : ℕ → Type _
  | leaf (answer : Finset α) : ListCode α 0
  | ask {n : ℕ} (question : α → Bool) (left right : ListCode α n) : ListCode α (n + 1)

def ListCode.bound : {n : ℕ} → ListCode α n → ℕ
  | _, .leaf answer => answer.card
  | _, .ask _ left right => max left.bound right.bound

def ListCode.constant : (n : ℕ) → Finset α → ListCode α n
  | 0, answer => .leaf answer
  | n + 1, answer => .ask (fun _ => false) (constant n answer) (constant n answer)

def ListCode.addToLists (extra : Finset α) : {n : ℕ} → ListCode α n → ListCode α n
  | _, .leaf answer => .leaf (extra ∪ answer)
  | _, .ask q left right => .ask q (addToLists extra left) (addToLists extra right)

def ListCode.failure (p : ℝ) (i : α) : {n : ℕ} → ListCode α n → ℝ
  | _, .leaf answer => if i ∈ answer then 0 else 1
  | _, .ask q left right =>
    transition p (q i) false * failure p i left + transition p (q i) true * failure p i right

def PartitionTree.failure (p : ℝ) (i : α) : {n : ℕ} → PartitionTree α n → ℝ
  | _, .leaf answer => if i = answer then 0 else 1
  | _, .send q left right =>
    transition p (q i) false * failure p i left + transition p (q i) true * failure p i right
  | _, .skip exception default left right =>
    let bit := if i ∈ exception then !default else default
    transition p bit false * failure p i left + transition p bit true * failure p i right

def PartitionTree.budget : {n : ℕ} → PartitionTree α n → ℕ → ℕ → Prop
  | _, .leaf _, _, _ => True
  | _, .send _ left right, B, S =>
    ∃ B', B = B' + 1 ∧ left.budget B' S ∧ right.budget B' S
  | _, .skip exception _ left right, B, S =>
    ∃ S', exception.card + S' ≤ S ∧ left.budget B S' ∧ right.budget B S'

private theorem ListCode.bound_constant (n : ℕ) (answer : Finset α) :
    (ListCode.constant n answer).bound = answer.card := by
  induction n <;> simp [constant, bound, *]

private theorem ListCode.failure_constant (p : ℝ) (n : ℕ) (answer : Finset α) (i : α) :
    (ListCode.constant n answer).failure p i = if i ∈ answer then 0 else 1 := by
  induction n with
  | zero => rfl
  | succ n ih => by_cases hi : i ∈ answer <;> simp [constant, failure, ih, hi]

private theorem ListCode.bound_addToLists (extra : Finset α) {n : ℕ} (T : ListCode α n) :
    (T.addToLists extra).bound ≤ extra.card + T.bound := by
  induction T with
  | leaf answer => exact card_union_le _ _
  | ask q left right hl hr =>
    exact max_le (hl.trans (Nat.add_le_add_left (le_max_left ..) _))
      (hr.trans (Nat.add_le_add_left (le_max_right ..) _))

private theorem ListCode.failure_addToLists (p : ℝ) {n : ℕ} (T : ListCode α n)
    (extra : Finset α) (i : α) :
    (T.addToLists extra).failure p i = if i ∈ extra then 0 else T.failure p i := by
  induction T with
  | leaf answer =>
    by_cases hi : i ∈ extra <;> simp [addToLists, failure, hi]
  | ask q left right hl hr =>
    by_cases hi : i ∈ extra <;> simp [addToLists, failure, hl, hr, hi]

private theorem PartitionTree.failure_nonneg {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    {n : ℕ} (T : PartitionTree α n) (i : α) : 0 ≤ T.failure p i := by
  induction T with
  | leaf a => simp only [failure]; split <;> norm_num
  | send q left right hl hr =>
    exact add_nonneg (mul_nonneg (transition_nonneg hp hp' _ _) hl)
      (mul_nonneg (transition_nonneg hp hp' _ _) hr)
  | skip e b left right hl hr =>
    exact add_nonneg (mul_nonneg (transition_nonneg hp hp' _ _) hl)
      (mul_nonneg (transition_nonneg hp hp' _ _) hr)

/-- Pathwise shortening. The weighted list error is at most the original unique-decoding error.
At an omitted question the exceptional labels are already on the list, so one can fix
the output with smaller residual error under the weights of the other labels. -/
theorem shorten_partition_budget {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) {n B S : ℕ}
    (T : PartitionTree α n) (h : T.budget B S) (w : α → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ C : ListCode α B, C.bound ≤ S + 1 ∧
      ∑ i, w i * C.failure p i ≤ ∑ i, w i * T.failure p i := by
  induction T generalizing B S w with
  | leaf answer =>
    refine ⟨ListCode.constant B {answer}, ?_, le_of_eq ?_⟩
    · simp [ListCode.bound_constant]
    · simp [ListCode.failure_constant, PartitionTree.failure]
  | send q left right hl hr =>
    obtain ⟨B', rfl, hLeft, hRight⟩ := h
    obtain ⟨L, hL, hLf⟩ := hl hLeft (fun i => w i * transition p (q i) false)
      (fun i => mul_nonneg (hw i) (transition_nonneg hp hp' _ _))
    obtain ⟨R, hR, hRf⟩ := hr hRight (fun i => w i * transition p (q i) true)
      (fun i => mul_nonneg (hw i) (transition_nonneg hp hp' _ _))
    refine ⟨.ask q L R, max_le hL hR, ?_⟩
    simpa only [ListCode.failure, PartitionTree.failure, mul_add, sum_add_distrib, mul_assoc]
      using add_le_add hLf hRf
  | skip extra b left right hl hr =>
    obtain ⟨S', hS, hLeft, hRight⟩ := h
    let w' i := if i ∈ extra then 0 else w i
    have hw' i : 0 ≤ w' i := by by_cases hi : i ∈ extra <;> simp [w', hi, hw]
    obtain ⟨L, hL, hLf⟩ := hl hLeft w' hw'
    obtain ⟨R, hR, hRf⟩ := hr hRight w' hw'
    let ℓ := ∑ i, w' i * left.failure p i
    let r := ∑ i, w' i * right.failure p i
    let total := ∑ i, w i * (PartitionTree.skip extra b left right).failure p i
    have hmix : transition p b false * ℓ + transition p b true * r ≤ total := by
      simp only [ℓ, r, total, mul_sum, ← sum_add_distrib]
      apply sum_le_sum
      intro i _
      by_cases hi : i ∈ extra
      · simpa [w', hi] using mul_nonneg (hw i)
          ((PartitionTree.skip extra b left right).failure_nonneg hp hp' i)
      · simp only [PartitionTree.failure, hi, w', ite_false]
        ring_nf
        rfl
    have hfinish (C : ListCode α B) (hc : C.bound ≤ S' + 1)
        (hf : ∑ i, w' i * C.failure p i ≤ total) :
        ∃ C' : ListCode α B, C'.bound ≤ S + 1 ∧
          ∑ i, w i * C'.failure p i ≤ total := by
      refine ⟨C.addToLists extra, (C.bound_addToLists extra).trans (by omega), ?_⟩
      convert hf using 1
      apply sum_congr rfl
      intro i _
      by_cases hi : i ∈ extra <;> simp [ListCode.failure_addToLists, w', hi]
    by_cases horder : ℓ ≤ r
    · refine hfinish L hL (hLf.trans (?_ : ℓ ≤ total))
      calc
        ℓ = (transition p b false + transition p b true) * ℓ := by simp
        _ ≤ transition p b false * ℓ + transition p b true * r := by
          rw [add_mul]
          exact add_le_add_right (mul_le_mul_of_nonneg_left horder (transition_nonneg hp hp' b true)) _
        _ ≤ total := hmix
    · refine hfinish R hR (hRf.trans (?_ : r ≤ total))
      calc
        r = (transition p b false + transition p b true) * r := by simp
        _ ≤ transition p b false * ℓ + transition p b true * r := by
          rw [add_mul]
          exact add_le_add_left
            (mul_le_mul_of_nonneg_left (le_of_not_ge horder) (transition_nonneg hp hp' b false)) _
        _ ≤ total := hmix

private theorem ListCode.total_success_le {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    {B : ℕ} (C : ListCode α B) :
    ∑ i, (1 - C.failure p i) ≤ (2 : ℝ)^B * C.bound := by
  induction C with
  | leaf answer =>
    have h (i : α) : 1 - (ListCode.leaf answer).failure p i = if i ∈ answer then 1 else 0 := by
      by_cases hi : i ∈ answer <;> simp [ListCode.failure, hi]
    simp only [h, ListCode.bound, pow_zero, one_mul, sum_boole]
    simp
  | @ask B q left right hl hr =>
    have he (i : α) : 1 - (ListCode.ask q left right).failure p i =
        transition p (q i) false * (1 - left.failure p i) +
        transition p (q i) true * (1 - right.failure p i) := by
      dsimp only [ListCode.failure]
      linarith [transition_sum p (q i)]
    have hn {n : ℕ} (T : ListCode α n) (i : α) : 0 ≤ 1 - T.failure p i := by
      induction T with
      | leaf a => by_cases h : i ∈ a <;> simp [ListCode.failure, h]
      | ask q left right hL hR =>
        have ht := transition_sum p (q i)
        simp only [ListCode.failure]
        nlinarith [mul_nonneg (transition_nonneg hp hp' (q i) false) hL,
          mul_nonneg (transition_nonneg hp hp' (q i) true) hR]
    calc
      _ ≤ (∑ i, (1 - left.failure p i)) + ∑ i, (1 - right.failure p i) := by
        rw [← sum_add_distrib]
        refine sum_le_sum fun i _ => ?_
        rw [he]
        exact add_le_add
          (mul_le_of_le_one_left (hn left i) (transition_le_one hp hp' ..))
          (mul_le_of_le_one_left (hn right i) (transition_le_one hp hp' ..))
      _ ≤ (2 : ℝ)^B * left.bound + (2 : ℝ)^B * right.bound := add_le_add hl hr
      _ ≤ _ := by
        rw [ListCode.bound, pow_succ, mul_assoc, two_mul, mul_add]
        exact add_le_add
          (mul_le_mul_of_nonneg_left (by exact_mod_cast le_max_left left.bound right.bound) (by positivity))
          (mul_le_mul_of_nonneg_left (by exact_mod_cast le_max_right left.bound right.bound) (by positivity))

/-- Finite success bound for unique decoding under the partition budget.
Dividing by the number of messages gives the bound for a uniform prior. -/
theorem partition_budget_success_le {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    {n B S : ℕ} (T : PartitionTree α n) (h : T.budget B S) :
    ∑ i, (1 - T.failure p i) ≤ (2 : ℝ)^B * (S+1) := by
  obtain ⟨C, hc, hf⟩ := shorten_partition_budget hp hp' T h (fun _ => 1) (fun _ => zero_le_one)
  simp only [one_mul] at hf
  calc
    _ ≤ ∑ i, (1 - C.failure p i) := by simp only [sum_sub_distrib]; linarith
    _ ≤ (2 : ℝ)^B * C.bound := C.total_success_le hp hp'
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact_mod_cast hc

end InfoTheory.PaperProofs.BscFeedbackSingleton
