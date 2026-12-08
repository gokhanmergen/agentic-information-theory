import InfoTheory.PaperProofs.BscFeedbackSingletonSupport.Partition
import InfoTheory.PaperProofs.BscUndetectedZeroRateSqrtSupport.Noise

namespace InfoTheory.PaperProofs.BscFeedbackSingleton

open Finset BscUndetectedZeroRateSqrt

set_option linter.unusedSectionVars false

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- List acceptance, using the channel noise word as the input to the simulator. -/
def ListCode.accept (i : α) : {B : ℕ} → ListCode α B → Word B → ℝ
  | _, .leaf answer, _ => if i ∈ answer then 1 else 0
  | _, .ask q left right, z =>
    if (if z 0 then !(q i) else q i) then right.accept i (Fin.tail z)
    else left.accept i (Fin.tail z)

private theorem accept_bounds {B : ℕ} (C : ListCode α B) (i : α) (z : Word B) :
    0 ≤ C.accept i z ∧ C.accept i z ≤ 1 := by
  induction C with
  | leaf answer =>
    simp only [ListCode.accept]
    split <;> norm_num
  | ask q left right hl hr =>
    simp only [ListCode.accept]
    split <;> split <;> first | exact hl _ | exact hr _

private theorem accept_mean {B : ℕ} (C : ListCode α B) (i : α) (p : ℝ) :
    noiseMean p (C.accept i) = 1 - C.failure p i := by
  induction C with
  | leaf answer =>
    simp only [ListCode.accept, ListCode.failure, noiseMean_const]
    split <;> norm_num
  | ask q left right hl hr =>
    rw [noiseMean_cons]
    cases hq : q i <;>
      simp [ListCode.accept, ListCode.failure, transition, hq, hl, hr] <;> ring

private theorem fair_list_sum {B : ℕ} (C : ListCode α B) :
    ∑ i, (1 - C.failure (1/2) i) ≤ C.bound := by
  induction C with
  | leaf answer =>
    have h (i : α) : 1 - (ListCode.leaf answer).failure (1/2) i =
        if i ∈ answer then 1 else 0 := by by_cases hi : i ∈ answer <;> simp [ListCode.failure, hi]
    simp only [h, ListCode.bound, sum_boole]
    simp
  | ask q left right hl hr =>
    have he (i : α) : 1 - (ListCode.ask q left right).failure (1/2) i =
        (1/2) * ((1 - left.failure (1/2) i) + (1 - right.failure (1/2) i)) := by
      cases hq : q i <;> simp [ListCode.failure, transition, hq] <;> ring
    simp only [he, ← mul_sum, sum_add_distrib, ListCode.bound]
    have hL : (left.bound : ℝ) ≤ ((max left.bound right.bound : ℕ) : ℝ) := by
      exact_mod_cast le_max_left left.bound right.bound
    have hR : (right.bound : ℝ) ≤ ((max left.bound right.bound : ℕ) : ℝ) := by
      exact_mod_cast le_max_right left.bound right.bound
    linarith

/-- The partition-budget code is bounded by binary hypothesis testing on its
shortened noise word. The test has null acceptance at most `(S+1)/M` and power
at least the original code's success. Since the two likelihoods depend only on
Hamming weight, the corresponding testing problem is the binomial one. -/
theorem partition_budget_test {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    {n B S M : ℕ} (hM : 0 < M) (T : PartitionTree (Fin M) n) (h : T.budget B S) :
    ∃ g : Word B → ℝ, (∀ z, 0 ≤ g z ∧ g z ≤ 1) ∧
      noiseMean (1/2) g ≤ (S+1)/(M : ℝ) ∧
      (∑ i, (1 - T.failure p i)) / (M : ℝ) ≤ noiseMean p g := by
  obtain ⟨C, hc, hf⟩ :=
    shorten_partition_budget hp hp' T h (fun _ => 1) (fun _ => zero_le_one)
  have hMp : 0 < (M : ℝ) := by exact_mod_cast hM
  let g (z : Word B) := (M : ℝ)⁻¹ * ∑ i, C.accept i z
  have hg (s : ℝ) : noiseMean s g = (∑ i, (1 - C.failure s i)) / (M : ℝ) := by
    unfold g
    rw [noiseMean_smul, noiseMean_sum]
    simp only [accept_mean, div_eq_mul_inv, mul_comm]
  refine ⟨g, fun z => ⟨mul_nonneg (inv_nonneg.mpr hMp.le) (sum_nonneg fun i _ =>
    (accept_bounds C i z).1), ?_⟩, ?_, ?_⟩
  · change (M : ℝ)⁻¹ * ∑ i, C.accept i z ≤ 1
    calc
      _ ≤ (M : ℝ)⁻¹ * ∑ _ : Fin M, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => (accept_bounds C i z).2) (by positivity)
      _ = 1 := by simp [hMp.ne']
  · rw [hg]
    exact div_le_div_of_nonneg_right ((fair_list_sum C).trans (by exact_mod_cast hc)) hMp.le
  · rw [hg]
    apply div_le_div_of_nonneg_right _ hMp.le
    simp only [one_mul] at hf
    simp only [sum_sub_distrib]
    linarith

end InfoTheory.PaperProofs.BscFeedbackSingleton
