import InfoTheory.PaperProofs.RenewalCtwRedundancySupport.GapHypercube
import InfoTheory.PaperProofs.RenewalCtwRedundancySupport.GapEventSource
import InfoTheory.PaperProofs.RenewalCtwRedundancySupport.PriorEventConverse

/-! Reading pair choices from completed gaps and bounding their posterior compatibility. -/

namespace InfoTheory.PaperProofs.RenewalCtwRedundancy

open scoped BigOperators ENNReal

/-- The set of pair indices for which either member appears as a completed gap. -/
def observedPairs {L : ℕ} (w : List Bool) : Finset (Fin L) :=
  Finset.univ.filter fun i => ∃ b, 0 < completed (pairedGapIndex i b + 1) (rows w)

def pairCompatible {L : ℕ} (θ : Word L) (w : List Bool) : Prop :=
  ∀ i b, 0 < completed (pairedGapIndex i b + 1) (rows w) → θ i = b

/-- The word reveals at least `m` pair choices, all consistent with the parameter. -/
noncomputable def pairedEvent {L n : ℕ} (m : ℕ) (z : Word L × Word n) : Bool := by
  classical
  exact decide (m ≤ (observedPairs (L := L) (List.ofFn z.2)).card ∧ pairCompatible z.1 (List.ofFn z.2))

theorem pairCompatible_emitGaps {L n : ℕ} (θ : Word L) (z : Fin n → ℕ)
    (hz : ∀ i, z i = 0 ∨ ∃ j, z i = pairedGapIndex j (θ j)) :
    pairCompatible θ (List.ofFn (emitGaps n 0 z)) := by
  intro i b hi
  by_contra hn
  have h (j : Fin n) : z j + 1 ≠ pairedGapIndex i b + 1 := by
    intro he
    have he' : z j = pairedGapIndex i b := by omega
    rcases hz j with h0 | ⟨l, hl⟩
    · have := pairedGapIndex_pos i b
      omega
    · obtain ⟨rfl, hb⟩ := pairedGapIndex_inj (hl.symm.trans he')
      exact hn hb
  rw [completed_emitGaps_eq_zero_of_absent z (by omega) h] at hi
  omega

/-- The compatible parameters are determined by their restriction to the
unobserved pairs. -/
theorem pairedEvent_card_le {L n m : ℕ} (w : Word n) :
    (Finset.univ.filter fun θ : Word L => pairedEvent m (θ, w)).card ≤ 2 ^ (L - m) := by
  classical
  let S := observedPairs (L := L) (List.ofFn w)
  let T := sdiff Finset.univ S
  let A := Finset.univ.filter fun θ : Word L => pairedEvent m (θ, w)
  by_cases hs : m ≤ S.card
  · let f (θ : A) (i : T) : Bool := θ.val i.val
    have hf : Function.Injective f := by
      intro θ θ' he
      apply Subtype.ext
      funext i
      by_cases hi : i ∈ S
      · obtain ⟨b, hb⟩ := (Finset.mem_filter.mp hi).2
        have hcomp (η : A) : pairCompatible η.val (List.ofFn w) := by
          have he := (Finset.mem_filter.mp η.property).2
          exact (of_decide_eq_true he).2
        exact (hcomp θ _ _ hb).trans (hcomp θ' _ _ hb).symm
      · have hh : i ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩
        exact congrFun he ⟨i, hh⟩
    have hcard := Fintype.card_le_of_injective f hf
    rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin] at hcard
    exact hcard.trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left hs _))
  · have he : A = ∅ := Finset.filter_eq_empty_iff.mpr (fun θ _ h =>
      hs (of_decide_eq_true h).1)
    change A.card ≤ _
    simp [he]

theorem pairedEvent_independent_le {L n m : ℕ} (hm : m ≤ L) (Q : ProbDist (Word n)) :
    ((parameterJoint (ProbDist.uniform (α := Word L)) (fun _ => Q)).map
      (pairedEvent m)).pmf true ≤ ((2 : ℝ) ^ m)⁻¹ := by
  classical
  unfold ProbDist.map parameterJoint ProbDist.uniform
  dsimp only
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  have hcard : (Fintype.card (Word L) : ℝ) = (2 : ℝ) ^ L := by
    simp [Fintype.card_fun]
  simp only [hcard]
  have hbound : (2 : ℝ) ^ (L - m) * (1 / (2 : ℝ) ^ L) = ((2 : ℝ) ^ m)⁻¹ := by
    rw [show L = (L - m) + m from (Nat.sub_add_cancel hm).symm, pow_add]
    have hn : (2 : ℝ) ^ (L - m) ≠ 0 := by positivity
    field_simp
    rw [show L - m + m - m = L - m by omega]
  calc
    _ = ∑ w : Word n,
        (((Finset.univ.filter fun θ : Word L => pairedEvent m (θ, w)).card : ℝ) *
          (1 / (2 : ℝ) ^ L)) * Q.pmf w := by
      apply Finset.sum_congr rfl
      intro w _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_assoc]
    _ ≤ ∑ w : Word n, ((2 : ℝ) ^ m)⁻¹ * Q.pmf w := by
      apply Finset.sum_le_sum
      intro w _
      rw [← hbound]
      have h : ((Finset.univ.filter fun θ : Word L => pairedEvent m (θ, w)).card : ℝ) ≤
          (2 : ℝ) ^ (L - m) := by exact_mod_cast pairedEvent_card_le (L := L) (m := m) w
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity)) (Q.nonneg _)
    _ = _ := by rw [← Finset.mul_sum, Q.sum_one, mul_one]

end InfoTheory.PaperProofs.RenewalCtwRedundancy
