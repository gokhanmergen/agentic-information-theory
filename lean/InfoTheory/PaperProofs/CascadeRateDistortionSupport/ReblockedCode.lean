import InfoTheory.PaperProofs.CascadeRateDistortionSupport.FiniteBlockLaws
import InfoTheory.Core.SourceCoding

/-!
# Concatenating the two lossless stages of a deterministic cascade

The first stage compresses a word of super-letter messages with side
information. The second compresses the resulting reconstruction word.
A bound by the sum of the two error probabilities covers the case in
which a decoding error changes the second encoder's input.
-/

open scoped BigOperators Classical
open InfoTheory.Bridge

namespace InfoTheory.PaperProofs.CascadeRateDistortion

variable {X Y Z U : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype U]

/-- The noiseless super-letter reconstruction attached to a pair of encoders. -/
def cascadeBlockReconstruction {n : ℕ} (f : (Fin n → X) → U)
    (g : U → (Fin n → Y) → (Fin n → Z)) (w : Fin n → X × Y) : Fin n → Z :=
  g (f (fun i => (w i).1)) (fun i => (w i).2)

/-- The unnormalized distortion of a block reconstruction. -/
def cascadeBlockLoss {n : ℕ} (d : Distortion X Z) (w : Fin n → X)
    (z : Fin n → Z) : ℝ :=
  ∑ i, d.dist (w i) (z i)

private theorem cascadeBlockLoss_nonneg {n : ℕ} (d : Distortion X Z)
    (w : Fin n → X) (z : Fin n → Z) :
    0 ≤ cascadeBlockLoss d w z :=
  Finset.sum_nonneg fun i _ => d.nonneg (w i) (z i)

private theorem cascadeBlockLoss_le {n : ℕ} (d : Distortion X Z)
    (w : Fin n → X) (z : Fin n → Z) {C : ℝ} (hC : ∀ x y, d.dist x y ≤ C) :
    cascadeBlockLoss d w z ≤ (n : ℝ) * C := by
  calc
    _ ≤ ∑ _ : Fin n, C := Finset.sum_le_sum fun i _ => hC (w i) (z i)
    _ = _ := by simp

/-- Assemble a finite cascade code from two lossless compressors. The
distortion overhead is one full-block loss on either of the two bad events,
plus the maximal suffix loss. -/
theorem cascade_reblocked_code (P : ProbDist (X × Y)) (d : Distortion X Z)
    {k n r L₁ L₂ : ℕ} {D C δ₁ δ₂ : ℝ} (z₀ : Z) (hC₀ : 0 ≤ C)
    (hC : ∀ x y, d.dist x y ≤ C)
    (f : (Fin n → X) → U) (g : U → (Fin n → Y) → (Fin n → Z))
    (enc₁ : (Fin k → U) → Fin L₁)
    (dec₁ : Fin L₁ → (Fin k → (Fin n → Y)) → (Fin k → U))
    (enc₂ : (Fin k → (Fin n → Z)) → Fin L₂)
    (dec₂ : Fin L₂ → Fin k → (Fin n → Z))
    (hbase : cascadeExpectation (iidDist P n) (fun w => cascadeBlockLoss d
      (fun i => (w i).1) (cascadeBlockReconstruction f g w)) ≤ (n : ℝ) * D)
    (h₁ : cascadeExpectation (iidDist (iidDist P n) k) (fun w =>
      cascadeDecodeFailure (dec₁ (enc₁ (fun j => f (fun i => (w j i).1))) (fun j i => (w j i).2))
        (fun j => f (fun i => (w j i).1))) ≤ δ₁)
    (h₂ : cascadeExpectation (iidDist (iidDist P n) k) (fun w =>
      cascadeDecodeFailure (dec₂ (enc₂ (fun j => cascadeBlockReconstruction f g (w j))))
        (fun j => cascadeBlockReconstruction f g (w j))) ≤ δ₂) :
    ∃ (F : (Fin (k*n+r) → X) → Fin L₁)
      (G : Fin L₁ → (Fin (k*n+r) → Y) → Fin L₂)
      (H : Fin L₂ → (Fin (k*n+r) → Z)),
      cascadeExpectation (iidDist P (k*n+r)) (fun w =>
        cascadeBlockLoss d (fun i => (w i).1)
          (H (G (F (fun i => (w i).1)) (fun i => (w i).2)))) ≤
        (k : ℝ) * n * D + (k : ℝ) * n * C * (δ₁ + δ₂) + (r : ℝ) * C := by
  classical
  let e := cascadeBlockIndices k n r
  let Q := iidDist (iidDist P n) k
  let original := iidDist P (k*n+r)
  let blocks : (Fin (k*n+r) → X × Y) → (Fin k → Fin n → X × Y) := cascadeGroup k n r
  let Uword : (Fin k → Fin n → X × Y) → (Fin k → U) := fun w j => f (fun i => (w j i).1)
  let Yword : (Fin k → Fin n → X × Y) → (Fin k → Fin n → Y) := fun w j i => (w j i).2
  let ideal : (Fin k → Fin n → X × Y) → (Fin k → Fin n → Z) :=
    fun w j => cascadeBlockReconstruction f g (w j)
  let actual : (Fin k → Fin n → X × Y) → (Fin k → Fin n → Z) := fun w =>
    dec₂ (enc₂ (fun j => g (dec₁ (enc₁ (Uword w)) (Yword w) j) (Yword w j)))
  let F : (Fin (k*n+r) → X) → Fin L₁ := fun w => enc₁ (fun j => f (cascadeGroup k n r w j))
  let G : Fin L₁ → (Fin (k*n+r) → Y) → Fin L₂ := fun m w =>
    enc₂ (fun j => g (dec₁ m (cascadeGroup k n r w) j) (cascadeGroup k n r w j))
  let H : Fin L₂ → (Fin (k*n+r) → Z) := fun m i =>
    Sum.elim (fun p => dec₂ m p.1 p.2) (fun _ => z₀) (e.symm i)
  let B₁ : (Fin k → Fin n → X × Y) → ℝ := fun w =>
    cascadeDecodeFailure (dec₁ (enc₁ (Uword w)) (Yword w)) (Uword w)
  let B₂ : (Fin k → Fin n → X × Y) → ℝ := fun w =>
    cascadeDecodeFailure (dec₂ (enc₂ (ideal w))) (ideal w)
  let baseLoss : (Fin n → X × Y) → ℝ :=
    fun w => cascadeBlockLoss d (fun i => (w i).1) (cascadeBlockReconstruction f g w)
  let goodLoss : (Fin k → Fin n → X × Y) → ℝ := fun w => ∑ j, baseLoss (w j)
  let realLoss : (Fin (k*n+r) → X × Y) → ℝ := fun w =>
    cascadeBlockLoss d (fun i => (w i).1) (H (G (F (fun i => (w i).1)) (fun i => (w i).2)))
  have hScale : 0 ≤ (k : ℝ) * n * C := by positivity
  have hPrefix (w : Fin k → Fin n → X × Y) :
      (∑ j, cascadeBlockLoss d (fun i => (w j i).1) (actual w j)) ≤
        goodLoss w + (B₁ w + B₂ w) * ((k : ℝ) * n * C) := by
    have hmax : (∑ j, cascadeBlockLoss d (fun i => (w j i).1) (actual w j)) ≤
        (k : ℝ) * n * C := by
      calc
        _ ≤ ∑ _ : Fin k, (n : ℝ) * C :=
          Finset.sum_le_sum fun j _ => cascadeBlockLoss_le d _ _ hC
        _ = _ := by simp [mul_assoc]
    have hgood : 0 ≤ goodLoss w :=
      Finset.sum_nonneg fun j _ => cascadeBlockLoss_nonneg d _ _
    by_cases he₁ : dec₁ (enc₁ (Uword w)) (Yword w) = Uword w
    · by_cases he₂ : dec₂ (enc₂ (ideal w)) = ideal w
      · have hEq : actual w = ideal w := by
          dsimp only [actual]
          rw [he₁]
          exact he₂
        simp [hEq, goodLoss, baseLoss, ideal, B₁, B₂, cascadeDecodeFailure, he₁, he₂]
      · simpa [B₁, B₂, cascadeDecodeFailure, he₁, he₂] using hmax.trans (le_add_of_nonneg_left hgood)
    · by_cases he₂ : dec₂ (enc₂ (ideal w)) = ideal w
      · simpa [B₁, B₂, cascadeDecodeFailure, he₁, he₂] using hmax.trans (le_add_of_nonneg_left hgood)
      · have hsum : (k : ℝ) * n * C ≤ goodLoss w + (1 + 1) * ((k : ℝ) * n * C) := by
          linarith
        simpa [B₁, B₂, cascadeDecodeFailure, he₁, he₂] using hmax.trans hsum
  have hPoint (w : Fin (k*n+r) → X × Y) :
      realLoss w ≤ goodLoss (blocks w) + (B₁ (blocks w) + B₂ (blocks w)) *
          ((k : ℝ) * n * C) + (r : ℝ) * C := by
    have hOut (j : Fin k) (i : Fin n) :
        H (G (F (fun i => (w i).1)) (fun i => (w i).2)) (e (.inl (j,i))) =
          actual (blocks w) j i := by
      simp only [H, e.symm_apply_apply, Sum.elim_inl, actual, blocks, G, F, Uword, Yword]
      rfl
    dsimp only [realLoss, cascadeBlockLoss]
    rw [cascade_block_sum k n r]
    change (∑ j, ∑ i, d.dist (w (e (.inl (j,i)))).1
      (H (G (F (fun i => (w i).1)) (fun i => (w i).2)) (e (.inl (j,i))))) + _ ≤ _
    simp_rw [hOut]
    apply add_le_add (hPrefix (blocks w))
    calc
      _ ≤ ∑ _ : Fin r, C := Finset.sum_le_sum fun _ _ => hC _ _
      _ = _ := by simp
  have hL : cascadeExpectation Q goodLoss ≤ (k : ℝ) * n * D := by
    change cascadeExpectation Q (fun w => ∑ j, baseLoss (w j)) ≤ _
    rw [cascadeExpectation_sum]
    have hcoord (j : Fin k) : cascadeExpectation Q (fun w => baseLoss (w j)) =
        cascadeExpectation (iidDist P n) baseLoss := iidDist_sum_coord _ _ j
    simp_rw [hcoord]
    calc
      _ ≤ ∑ _ : Fin k, (n : ℝ) * D := Finset.sum_le_sum fun _ _ => hbase
      _ = _ := by simp [mul_assoc]
  have hGroup (q : (Fin k → Fin n → X × Y) → ℝ) :
      cascadeExpectation original (fun w => q (blocks w)) = cascadeExpectation Q q := by
    change cascadeExpectation original (q ∘ blocks) = _
    rw [← cascadeExpectation_map, cascade_group_iid]
  have hE : cascadeExpectation Q ((fun w => (B₁ w + B₂ w) * ((k : ℝ) * n * C))) ≤
      (k : ℝ) * n * C * (δ₁ + δ₂) := by
    rw [cascadeExpectation_mul_const, cascadeExpectation_add, mul_comm]
    exact mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hScale
  refine ⟨F, G, H, (cascadeExpectation_le original hPoint).trans ?_⟩
  rw [cascadeExpectation_add, cascadeExpectation_add, cascadeExpectation_const,
    hGroup goodLoss, hGroup (fun w => (B₁ w + B₂ w) * ((k : ℝ) * n * C))]
  exact add_le_add (add_le_add hL hE) le_rfl

end InfoTheory.PaperProofs.CascadeRateDistortion
