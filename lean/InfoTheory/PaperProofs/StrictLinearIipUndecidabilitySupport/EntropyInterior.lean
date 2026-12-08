import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.Cone
import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.BooleanWeights

/-! An explicit rational ball in the normalized entropy slice. -/

namespace InfoTheory.PaperProofs.StrictLinearIipUndecidability

open Finset InfoTheory.Known InfoTheory.Bridge

private def fairBitRay {n : ℕ} (U : Finset (Fin n)) : Vector n :=
  fun S => if Disjoint U S then 0 else 1

private theorem entropic_fairBitRay {n : ℕ} (U : Finset (Fin n)) :
    IsEntropicVector n (fairBitRay U) := by
  classical
  let P : ProbDist (Fin 2) := ProbDist.uniform
  let f (b : Fin 2) (i : Fin n) : Fin 2 := if i ∈ U then b else 0
  convert entropic_of_rows P f using 1
  ext S
  by_cases hd : Disjoint U S
  · rw [show fairBitRay U S = 0 by simp [fairBitRay, hd]]
    symm
    apply MapEntropy.entropy_map_eq_zero_of_const
    intro x y
    funext i
    have hi : i.val ∉ U := fun hi => Finset.disjoint_left.mp hd hi i.property
    simp [f, hi]
  · obtain ⟨i, hi⟩ := Finset.not_disjoint_iff_nonempty_inter.mp hd
    obtain ⟨hU, hS⟩ := mem_inter.mp hi
    rw [show fairBitRay U S = 1 by simp [fairBitRay, hd]]
    rw [InfoTheory.Bridge.shannonEntropy_map_injective]
    · simp [P, shannonEntropy_uniform, log2]
      norm_num
    · intro a b h
      have hi : f a i = f b i := congrFun h ⟨i, hS⟩
      simpa only [f, if_pos hU] using hi

private theorem fairBitRay_sum {n : ℕ} (a : Vector n) (S : Finset (Fin n)) :
    (∑ U : Finset (Fin n), a U * fairBitRay U S) =
      (∑ U : Finset (Fin n), a U) - ∑ U ∈ Sᶜ.powerset, a U := by
  classical
  have hs : Sᶜ.powerset = univ.filter (fun U => Disjoint U S) := by
    ext U
    simp [subset_compl_iff_disjoint_right]
  rw [hs, sum_filter, ← sum_sub_distrib]
  apply sum_congr rfl
  intro U _
  by_cases h : Disjoint U S <;> simp [fairBitRay, h]

private theorem zeta_injective {n : ℕ} :
    Function.Injective (fun a : Vector n => fun S : Finset (Fin n) => ∑ U ∈ S.powerset, a U) := by
  classical
  intro a b h
  funext S
  induction hN : S.card using Nat.strong_induction_on generalizing S with
  | ind N ih =>
    have hs := congrFun h S
    change (∑ U ∈ S.powerset, a U) = ∑ U ∈ S.powerset, b U at hs
    have hS : S ∈ S.powerset := mem_powerset.mpr Subset.rfl
    rw [← sum_erase_add _ _ hS, ← sum_erase_add _ _ hS] at hs
    have he : (∑ U ∈ S.powerset.erase S, a U) = ∑ U ∈ S.powerset.erase S, b U := by
      apply sum_congr rfl
      intro U hU
      obtain ⟨hne, hsub⟩ := mem_erase.mp hU
      have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hsub, hne⟩)
      exact ih U.card (by omega) U rfl
    linarith only [hs, he]

private theorem almostEntropic_fairBitSum {n : ℕ} (a : Vector n) (ha : ∀ U, 0 ≤ a U) :
    InAlmostEntropicCone n (fun S => ∑ U : Finset (Fin n), a U * fairBitRay U S) := by
  classical
  have aux (T : Finset (Finset (Fin n))) :
      InAlmostEntropicCone n (fun S => ∑ U ∈ T, a U * fairBitRay U S) := by
    induction T using Finset.induction_on with
    | empty =>
      simp only [sum_empty]
      exact almostEntropic_zero n
    | @insert U s hU ih =>
      simp only [sum_insert hU]
      exact almostEntropic_add
        (almostEntropic_smul (entropic_almostEntropic (entropic_fairBitRay U)) (ha U)) ih
  exact aux univ

private noncomputable def entropyWeights {n : ℕ} (v : Vector n) : Vector n :=
  booleanWeight (fun T => 1 - v Tᶜ)

private theorem entropyWeights_sum {n : ℕ} (v : Vector n) (hv : v ∅ = 0) :
    (∑ U : Finset (Fin n), entropyWeights v U) = 1 := by
  have he := sum_booleanWeight (fun T : Finset (Fin n) => 1 - v Tᶜ) univ
  simpa [entropyWeights, hv] using he

private theorem entropyWeights_recovers {n : ℕ} (v : Vector n) (hv : v ∅ = 0) :
    (fun S => ∑ U : Finset (Fin n), entropyWeights v U * fairBitRay U S) = v := by
  funext S
  rw [fairBitRay_sum, entropyWeights_sum v hv, entropyWeights, sum_booleanWeight, compl_compl]
  ring

/-- Number of nonempty subsets of the ground set. -/
def entropySliceDimension (n : ℕ) : ℕ := 2 ^ n - 1

private noncomputable def uniformWeights (n : ℕ) : Vector n :=
  fun U => if U = ∅ then 0 else (entropySliceDimension n : ℝ)⁻¹

/-- Barycenter of the nonempty shared-bit rays, with rational coordinates. -/
noncomputable def entropyBarycenter (n : ℕ) : Vector n :=
  fun S => ∑ U : Finset (Fin n), uniformWeights n U * fairBitRay U S

private theorem entropySliceDimension_pos {n : ℕ} (hn : 0 < n) :
    0 < (entropySliceDimension n : ℝ) := by
  apply Nat.cast_pos.mpr
  have h : 1 < 2 ^ n := Nat.one_lt_pow (by omega) (by decide)
  unfold entropySliceDimension
  omega

private theorem uniformWeights_sum {n : ℕ} (hn : 0 < n) :
    (∑ U : Finset (Fin n), uniformWeights n U) = 1 := by
  classical
  have he : (univ : Finset (Finset (Fin n))).erase ∅ =
      univ.filter (fun U : Finset (Fin n) => U ≠ ∅) := by ext U; simp
  calc
    _ = ∑ _U ∈ (univ : Finset (Finset (Fin n))).erase ∅,
        (entropySliceDimension n : ℝ)⁻¹ := by
          rw [he, sum_filter]
          exact sum_congr rfl fun U _ => by by_cases hu : U = ∅ <;> simp [uniformWeights, hu]
    _ = 1 := by
      rw [sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ _),
        card_univ, Fintype.card_finset, Fintype.card_fin]
      exact mul_inv_cancel₀ (entropySliceDimension_pos hn).ne'

private theorem entropyBarycenter_empty (n : ℕ) : entropyBarycenter n ∅ = 0 := by
  simp [entropyBarycenter, fairBitRay]

private theorem entropyBarycenter_top {n : ℕ} (hn : 0 < n) : entropyBarycenter n univ = 1 := by
  rw [entropyBarycenter, fairBitRay_sum, uniformWeights_sum hn]
  simp [uniformWeights]

private theorem weights_entropyBarycenter {n : ℕ} (hn : 0 < n) :
    entropyWeights (entropyBarycenter n) = uniformWeights n := by
  apply zeta_injective
  funext T
  change (∑ U ∈ T.powerset,
    booleanWeight (fun S => 1 - entropyBarycenter n Sᶜ) U) = ∑ U ∈ T.powerset, uniformWeights n U
  rw [sum_booleanWeight]
  simp only [entropyBarycenter]
  rw [fairBitRay_sum, uniformWeights_sum hn, compl_compl]
  ring

/-- The normalized almost-entropic slice contains a ball of radius
`(2^n - 1)⁻²` in the affine hyperplane of normalized entropy vectors. -/
theorem entropyBarycenter_closedBall {n : ℕ} (hn : 0 < n) (v : Vector n)
    (hv₀ : v ∅ = 0) (hv₁ : v univ = 1)
    (hclose : ‖v - entropyBarycenter n‖ ≤ (entropySliceDimension n : ℝ)⁻¹ ^ 2) :
    v ∈ slice n := by
  classical
  let A : Finset (Finset (Fin n)) := (univ.erase (∅ : Finset (Fin n))).erase univ
  have hnu : (univ : Finset (Fin n)) ≠ ∅ := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact univ_nonempty.ne_empty
  have hcard : A.card + 1 = entropySliceDimension n := by
    unfold A
    rw [card_erase_add_one (mem_erase.mpr ⟨hnu, mem_univ _⟩),
      card_erase_of_mem (mem_univ _), card_univ, Fintype.card_finset, Fintype.card_fin]
    rfl
  have ha (U : Finset (Fin n)) : 0 ≤ entropyWeights v U := by
    by_cases hU : U = ∅
    · subst U
      simp [entropyWeights, booleanWeight, hv₁]
    · have hbound := booleanWeight_perturbation (fun T : Finset (Fin n) => 1 - v Tᶜ)
        (fun T => 1 - entropyBarycenter n Tᶜ) U A
        (sq_nonneg ((entropySliceDimension n : ℝ)⁻¹)) ?_ ?_
      · change |entropyWeights v U - entropyWeights (entropyBarycenter n) U| ≤ _ at hbound
        rw [weights_entropyBarycenter hn, uniformWeights, if_neg hU] at hbound
        have hpos := entropySliceDimension_pos hn
        have hmul : (A.card : ℝ) * (entropySliceDimension n : ℝ)⁻¹ ^ 2 ≤
            (entropySliceDimension n : ℝ)⁻¹ := by
          have hc : (A.card : ℝ) ≤ entropySliceDimension n := by
            exact_mod_cast (show A.card ≤ entropySliceDimension n by omega)
          calc
            _ ≤ (entropySliceDimension n : ℝ) * (entropySliceDimension n : ℝ)⁻¹ ^ 2 :=
              mul_le_mul_of_nonneg_right hc (sq_nonneg _)
            _ = _ := by field_simp
        linarith only [(abs_le.mp (hbound.trans hmul)).1]
      · intro T _
        have hd := (norm_le_pi_norm (v - entropyBarycenter n) Tᶜ).trans hclose
        rw [show (1 - v Tᶜ) - (1 - entropyBarycenter n Tᶜ) =
            -((v - entropyBarycenter n) Tᶜ) by simp only [Pi.sub_apply]; ring, abs_neg]
        simpa only [Real.norm_eq_abs] using hd
      · intro T _ hT
        have hT' : T = ∅ ∨ T = univ := by
          by_contra! hne
          exact hT (by simp [A, hne.1.ne_empty, hne.2])
        rcases hT' with rfl | rfl
        · simp [hv₁, entropyBarycenter_top hn]
        · simp [hv₀, entropyBarycenter_empty]
  refine ⟨?_, hv₁⟩
  rw [← entropyWeights_recovers v hv₀]
  exact almostEntropic_fairBitSum (entropyWeights v) ha

/-- The barycenter itself belongs to the normalized slice. -/
theorem entropyBarycenter_mem_slice {n : ℕ} (hn : 0 < n) : entropyBarycenter n ∈ slice n := by
  apply entropyBarycenter_closedBall hn _ (entropyBarycenter_empty n) (entropyBarycenter_top hn)
  simpa only [sub_self, norm_zero] using sq_nonneg ((entropySliceDimension n : ℝ)⁻¹)

end InfoTheory.PaperProofs.StrictLinearIipUndecidability

open Lean Elab Command in
run_cmd do
  let theoremName :=
    ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.entropyBarycenter_closedBall
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for dependency in ← collectAxioms theoremName do
    unless allowed.contains dependency do
      throwError "{theoremName} depends on nonstandard axiom {dependency}"
