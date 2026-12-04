import InfoTheory.PaperProofs.CascadeRateDistortionSupport.CoordinateReduction
import InfoTheory.PaperProofs.CascadeRateDistortionSupport.FiniteTimeSharing
import InfoTheory.Problems.CascadeRateDistortionSideInfo

/-!
# Tensorization of the cascade outer region

Time-sharing the coordinate witnesses retains the iid source marginal and
the averaged distortion, and yields both block-normalized rate bounds.
-/

open scoped BigOperators
open InfoTheory.Bridge InfoTheory.Problems.CascadeRateDistortionSideInfo

namespace InfoTheory.PaperProofs.CascadeRateDistortion

variable {S X Y U Z : Type*} [Fintype S] [Fintype X] [Fintype Y] [Fintype U] [Fintype Z]

set_option maxHeartbeats 1000000 in
/-- Tensorization of the outer region with the exact joint source,
two Markov constraints, average distortion, and two normalized rates. -/
theorem cascade_outer_tensorization [Nonempty Y] [Nonempty U]
    (P : ProbDist (X × Y)) (dist : Distortion X Z) (D : ℝ)
    {n : ℕ} (hn : 0 < n) (Q : ProbDist S)
    (x : S → Fin n → X) (y : S → Fin n → Y) (u : S → U) (z : S → Fin n → Z)
    (hQ : Q.map (fun s j => (x s j,y s j)) = iidDist P n)
    (hM₁ : cascadeConditionalInformation Q u y x = 0)
    (hM₂ : cascadeConditionalInformation Q x z (fun s => (u s,y s)) = 0)
    (hD : (∑ i, cascadeExpectation Q (fun s => dist.dist (x s i) (z s i))) / n ≤ D) :
    (cascadeConditionalInformation Q x u y / n,
      cascadeInformation Q (fun s => (x s,y s)) z / n) ∈ cascadeOuterBound P dist D := by
  classical
  letI : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  let p : ProbDist (Fin n) := ProbDist.uniform
  let T := cascadeTaggedDist p (fun _ : Fin n => Q)
  let Ω := Σ _ : Fin n, S
  let A : Fin n → Type _ := fun i => U × (CascadeOther i → Y)
  let W := Sigma A
  let x₀ : Ω → X := fun s => x s.2 s.1
  let y₀ : Ω → Y := fun s => y s.2 s.1
  let z₀ : Ω → Z := fun s => z s.2 s.1
  let u₀ : Ω → W := fun s => ⟨s.1,cascadeCoordinateAux y u s.1 s.2⟩
  have hP : T.map (fun s => (x₀ s,y₀ s)) = P :=
    cascadeTaggedDist_const_marginal p (fun _ => Q) (fun i s => (x s i,y s i)) P
      (cascade_coordinate_marginal P Q x y hQ)
  have hPX : cascadeConditionalEntropy T x₀ y₀ = condEntropy P := by
    rw [cascadeConditionalEntropy_eq, hP]
  have hPY : cascadeConditionalEntropy T y₀ x₀ = condEntropy (P.map Prod.swap) := by
    rw [cascadeConditionalEntropy_eq, ← hP, map_comp_eq]
    rfl
  have hPXi (i : Fin n) : cascadeConditionalEntropy Q (fun s => x s i) (fun s => y s i) =
      condEntropy P := by
    rw [cascadeConditionalEntropy_eq, cascade_coordinate_marginal P Q x y hQ i]
  have hPYi (i : Fin n) : cascadeConditionalEntropy Q (fun s => y s i) (fun s => x s i) =
      condEntropy (P.map Prod.swap) := by
    rw [cascadeConditionalEntropy_eq, ← cascade_coordinate_marginal P Q x y hQ i, map_comp_eq]
    rfl
  have h₁i := cascade_coordinate_first_markov P Q x y u hQ hM₁
  have h₂i := cascade_coordinate_second_markov Q x y u z hM₂
  have hCEy : cascadeConditionalEntropy T y₀ (fun s => (u₀ s,x₀ s)) =
      ∑ i, p.pmf i * cascadeConditionalEntropy Q (fun s => y s i)
        (fun s => (cascadeCoordinateAux y u i s,x s i)) :=
    cascadeConditionalEntropy_timeShare_right p (fun _ => Q) (fun i s => y s i)
      (cascadeCoordinateAux y u) (fun i s => x s i)
  have hCEx : cascadeConditionalEntropy T x₀ (fun s => (u₀ s,y₀ s)) =
      ∑ i, p.pmf i * cascadeConditionalEntropy Q (fun s => x s i)
        (fun s => (cascadeCoordinateAux y u i s,y s i)) :=
    cascadeConditionalEntropy_timeShare_right p (fun _ => Q) (fun i s => x s i)
      (cascadeCoordinateAux y u) (fun i s => y s i)
  have hCExz : cascadeConditionalEntropy T x₀ (fun s => (z₀ s,u₀ s,y₀ s)) =
      ∑ i, p.pmf i * cascadeConditionalEntropy Q (fun s => x s i)
        (fun s => (z s i,cascadeCoordinateAux y u i s,y s i)) :=
    cascadeConditionalEntropy_timeShare_middle p (fun _ => Q) (fun i s => x s i)
      (cascadeCoordinateAux y u) (fun i s => z s i) (fun i s => y s i)
  have h₁ : cascadeConditionalInformation T u₀ y₀ x₀ = 0 := by
    rw [cascadeConditionalInformation_swap]
    unfold cascadeConditionalInformation
    rw [hPY, hCEy]
    have hi (i : Fin n) : cascadeConditionalEntropy Q (fun s => y s i)
        (fun s => (cascadeCoordinateAux y u i s,x s i)) = condEntropy (P.map Prod.swap) := by
      have hi := (cascadeConditionalInformation_swap Q (cascadeCoordinateAux y u i)
        (fun s => y s i) (fun s => x s i)).symm.trans (h₁i i)
      unfold cascadeConditionalInformation at hi
      rw [hPYi] at hi
      linarith
    simp_rw [hi]
    rw [← Finset.sum_mul, p.sum_one, one_mul, sub_self]
  have h₂ : cascadeConditionalInformation T x₀ z₀ (fun s => (u₀ s,y₀ s)) = 0 := by
    unfold cascadeConditionalInformation
    rw [hCEx, hCExz, ← Finset.sum_sub_distrib]
    simp_rw [← mul_sub]
    change (∑ i, p.pmf i * cascadeConditionalInformation Q (fun s => x s i) (fun s => z s i)
      (fun s => (cascadeCoordinateAux y u i s,y s i))) = 0
    simp [h₂i]
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hMean (f : Fin n → ℝ) :
      (∑ i, p.pmf i * f i) = (∑ i, f i) / (n : ℝ) := by
    simp only [p, ProbDist.uniform, Fintype.card_fin, one_div]
    rw [div_eq_inv_mul, Finset.mul_sum]
  have hFirst : cascadeConditionalInformation T x₀ u₀ y₀ ≤
      cascadeConditionalInformation Q x u y / n := by
    have hsame : cascadeConditionalInformation T x₀ u₀ y₀ =
        ∑ i, p.pmf i * cascadeConditionalInformation Q (fun s => x s i)
          (cascadeCoordinateAux y u i) (fun s => y s i) := by
      unfold cascadeConditionalInformation
      rw [hPX, hCEx]
      simp_rw [hPXi, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, p.sum_one, one_mul]
    rw [hsame, hMean]
    exact div_le_div_of_nonneg_right (cascade_coordinate_first_rate P Q x y u hQ) hnR.le
  have hSecond : cascadeInformation T (fun s => (x₀ s,y₀ s)) z₀ ≤
      cascadeInformation Q (fun s => (x s,y s)) z / n := by
    let taggedZ : Ω → Sigma (fun _ : Fin n => Z) := fun w => ⟨w.1,z₀ w⟩
    have hm := cascadeInformation_coarsen T (fun w => (x₀ w,y₀ w)) taggedZ (fun z => z.2)
    refine hm.trans ?_
    have hCE := cascadeConditionalEntropy_timeShare p (fun _ => Q)
      (fun i s => (x s i,y s i)) (fun i s => z s i)
    have hsame : cascadeInformation T (fun w => (x₀ w,y₀ w)) taggedZ =
        ∑ i, p.pmf i * cascadeInformation Q (fun s => (x s i,y s i)) (fun s => z s i) := by
      unfold cascadeInformation
      rw [show cascadeEntropy T (fun s => (x₀ s,y₀ s)) = shannonEntropy P from congrArg shannonEntropy hP,
        hCE]
      have hEi (i : Fin n) : cascadeEntropy Q (fun s => (x s i,y s i)) = shannonEntropy P :=
        congrArg shannonEntropy (cascade_coordinate_marginal P Q x y hQ i)
      simp_rw [hEi, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, p.sum_one, one_mul]
    rw [hsame, hMean]
    exact div_le_div_of_nonneg_right (cascade_coordinate_second_rate P Q x y z hQ) hnR.le
  have hDist : cascadeExpectation T (fun s => dist.dist (x₀ s) (z₀ s)) ≤ D := by
    change cascadeExpectation (cascadeTaggedDist p (fun _ => Q))
      (fun s => dist.dist (x s.2 s.1) (z s.2 s.1)) ≤ D
    rw [cascadeExpectation_tagged p (fun _ : Fin n => Q) (fun i w => dist.dist (x w i) (z w i)),
      hMean]
    exact hD
  letI : Nonempty W := ⟨⟨Classical.choice ‹Nonempty (Fin n)›, Classical.choice ‹Nonempty U›,
    fun _ => Classical.choice ‹Nonempty Y›⟩⟩
  let e := Fintype.equivFin W
  let f : Ω → X × Y × Fin (Fintype.card W) × Z := fun s => (x₀ s,y₀ s,e (u₀ s),z₀ s)
  refine ⟨div_nonneg (cascadeConditionalInformation_nonneg Q x u y) hnR.le,
    div_nonneg (cascadeInformation_nonneg Q (fun s => (x s,y s)) z) hnR.le,
    Fintype.card W, T.map f, Fintype.card_pos, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [map_comp_eq]
    exact hP
  · rw [map_comp_eq, ← cascadeConditionalInformation_eq]
    change cascadeConditionalInformation T (e ∘ u₀) y₀ x₀ = 0
    rw [cascadeConditionalInformation_swap, cascadeConditionalInformation_right_reorder,
      ← cascadeConditionalInformation_swap]
    exact h₁
  · rw [map_comp_eq, ← cascadeConditionalInformation_eq]
    change cascadeConditionalInformation T x₀ z₀
      (((e.prodCongr (Equiv.refl Y))) ∘ (fun s => (u₀ s,y₀ s))) = 0
    rw [cascadeConditionalInformation_condition_reorder]
    exact h₂
  · change cascadeExpectation (T.map f) (fun s => dist.dist s.1 s.2.2.2) ≤ D
    rw [cascadeExpectation_map]
    exact hDist
  · rw [map_comp_eq, ← cascadeConditionalInformation_eq]
    change cascadeConditionalInformation T x₀ (e ∘ u₀) y₀ ≤ _
    rw [cascadeConditionalInformation_right_reorder]
    exact hFirst
  · rw [map_comp_eq, ← cascadeInformation_eq]
    exact hSecond

end InfoTheory.PaperProofs.CascadeRateDistortion
