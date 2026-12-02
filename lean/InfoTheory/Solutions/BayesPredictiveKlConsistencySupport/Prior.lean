import InfoTheory.Solutions.BayesPredictiveKlConsistencySupport.Components

/-!
# Countable priors for the Bayesian predictive counterexample

The frozen model uses natural-number component indices. This module embeds
an arbitrary countable model family in those indices, preserving raw-weight
ratios, and accounts for the blockwise subdivision of prior mass.
-/

open scoped BigOperators ENNReal
open Filter

namespace InfoTheory.Solutions.BayesPredictiveKlConsistency

open InfoTheory.Problems.BayesPredictiveKlConsistency
open InfoTheory.Known.Certificates.BayesPredictiveKlConsistency

section Encoding

variable {ι : Type*} [Countable ι]

/-- Choose a natural-number code for every countable component index. -/
noncomputable def priorCode (ι : Type*) [Countable ι] : ι ↪ ℕ :=
  ⟨(exists_injective_nat ι).choose, (exists_injective_nat ι).choose_spec⟩

/-- Normalize a finite positive raw prior and assign weight zero to unused codes. -/
noncomputable def encodedPrior (raw : ι → ℝ≥0∞) (h0 : (∑' i, raw i) ≠ 0)
    (hfin : (∑' i, raw i) ≠ ⊤) : PMF ℕ :=
  PMF.normalize (Function.extend (priorCode ι) raw 0)
    (by rw [tsum_extend_zero (priorCode ι).injective]; exact h0)
    (by rw [tsum_extend_zero (priorCode ι).injective]; exact hfin)

/-- Extend the model family to all codes. The fallback model receives no weight. -/
noncomputable def encodedModels (Q : ι → PMF ℕ) (fallback : PMF ℕ) : ℕ → PMF ℕ :=
  Function.extend (priorCode ι) Q (fun _ => fallback)

variable (raw : ι → ℝ≥0∞) (h0 : (∑' i, raw i) ≠ 0) (hfin : (∑' i, raw i) ≠ ⊤)

@[simp] theorem encodedPrior_apply (i : ι) :
    encodedPrior raw h0 hfin (priorCode ι i) = raw i * (∑' j, raw j)⁻¹ := by
  rw [encodedPrior, PMF.normalize_apply, tsum_extend_zero (priorCode ι).injective,
    (priorCode ι).injective.extend_apply]

@[simp] theorem encodedModels_apply (Q : ι → PMF ℕ) (fallback : PMF ℕ) (i : ι) :
    encodedModels Q fallback (priorCode ι i) = Q i :=
  (priorCode ι).injective.extend_apply Q _ i

theorem encodedPrior_apply_eq_zero_of_notMem_range {n : ℕ}
    (hn : n ∉ Set.range (priorCode ι)) : encodedPrior raw h0 hfin n = 0 := by
  rw [encodedPrior, PMF.normalize_apply, Function.extend_apply' _ _ _ hn]
  simp

theorem encodedPrior_apply_ne_zero {i : ι} (hi : raw i ≠ 0) :
    encodedPrior raw h0 hfin (priorCode ι i) ≠ 0 := by
  rw [encodedPrior_apply]
  exact mul_ne_zero hi (by simpa using hfin)

theorem encodedPrior_tsum_mul (f : ℕ → ℝ≥0∞) :
    (∑' k, encodedPrior raw h0 hfin k * f k) =
      (∑' i, raw i * f (priorCode ι i)) * (∑' i, raw i)⁻¹ := by
  have hs : Function.support (fun k => encodedPrior raw h0 hfin k * f k) ⊆
      Set.range (priorCode ι) := by
    intro k hk
    by_contra hn
    apply hk
    change encodedPrior raw h0 hfin k * f k = 0
    rw [encodedPrior_apply_eq_zero_of_notMem_range raw h0 hfin hn, zero_mul]
  rw [← (priorCode ι).injective.tsum_eq hs, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun i => ?_
  rw [encodedPrior_apply]
  ac_rfl

theorem encodedPrior_hasKLSupport (P : PMF ℕ) (Q : ι → PMF ℕ) (fallback : PMF ℕ)
    (h : ∀ ε : ℝ≥0∞, 0 < ε → ∃ i, raw i ≠ 0 ∧ klNat P (Q i) < ε) :
    HasKLSupport P (encodedPrior raw h0 hfin) (encodedModels Q fallback) := by
  intro ε hε
  obtain ⟨i, hi, hKL⟩ := h ε hε
  exact ⟨priorCode ι i, encodedPrior_apply_ne_zero raw h0 hfin hi,
    by simpa only [encodedModels_apply] using hKL⟩

theorem encodedMixLik_eq (Q : ι → PMF ℕ) (fallback : PMF ℕ) {n : ℕ}
    (xs : Fin n → ℕ) :
    mixLik (encodedPrior raw h0 hfin) (encodedModels Q fallback) xs =
      (∑' i, raw i * ∏ t, Q i (xs t)) * (∑' i, raw i)⁻¹ := by
  rw [mixLik, encodedPrior_tsum_mul]
  simp_rw [encodedModels_apply]

/-- The normalization of raw weights cancels in the predictive ratio. -/
theorem encodedPredictive_apply (Q : ι → PMF ℕ) (fallback : PMF ℕ) {n : ℕ}
    (xs : Fin n → ℕ) (hLik : (∑' i, raw i * ∏ t, Q i (xs t)) ≠ 0) (x : ℕ) :
    predictive (encodedPrior raw h0 hfin) (encodedModels Q fallback) xs x =
      (∑' i, raw i * (∏ t, Q i (xs t)) * Q i x) / (∑' i, raw i * ∏ t, Q i (xs t)) := by
  have hinv0 : (∑' i, raw i)⁻¹ ≠ 0 := by simpa using hfin
  have hn : mixLik (encodedPrior raw h0 hfin) (encodedModels Q fallback) xs ≠ 0 := by
    rw [encodedMixLik_eq]
    exact mul_ne_zero hLik hinv0
  rw [predictive_apply_of_ne hn, encodedMixLik_eq]
  simp_rw [mul_assoc, encodedPrior_tsum_mul, encodedModels_apply, ← mul_assoc]
  exact ENNReal.mul_div_mul_right _ _ hinv0 (by simpa using h0)

end Encoding

section Blocks

variable (K : ℕ → ℕ)

/-- A component is either a contamination or one of the finite fitted models
assigned to a block. -/
abbrev BlockComponent :=
  ℕ ⊕ (Σ j : ℕ, Fin (K j))

/-- Give each contamination its specified mass and split a fitted block's
specified mass uniformly among its components. -/
noncomputable def blockRawWeight (c g : ℕ → ℝ≥0∞) : BlockComponent K → ℝ≥0∞
  | .inl j => c j
  | .inr ⟨j, _⟩ => g j / (K j : ℝ≥0∞)

/-- Assemble arbitrary contamination and fitted-model families. -/
def blockModels (G : ℕ → PMF ℕ)
    (F : ∀ j : ℕ, Fin (K j) → PMF ℕ) : BlockComponent K → PMF ℕ
  | .inl j => G j
  | .inr ⟨j, i⟩ => F j i

@[simp] theorem blockModels_inl (G : ℕ → PMF ℕ)
    (F : ∀ j : ℕ, Fin (K j) → PMF ℕ) (j : ℕ) :
    blockModels K G F (.inl j) = G j := rfl

@[simp] theorem blockModels_inr (G : ℕ → PMF ℕ)
    (F : ∀ j : ℕ, Fin (K j) → PMF ℕ) (j : ℕ) (i : Fin (K j)) :
    blockModels K G F (.inr ⟨j, i⟩) = F j i := rfl

variable (c g : ℕ → ℝ≥0∞)

/-- Resolve a raw weighted sum into contamination terms and finite fitted
averages within the blocks. -/
theorem blockRawWeight_tsum_mul (f : BlockComponent K → ℝ≥0∞) :
    (∑' i, blockRawWeight K c g i * f i) =
      (∑' j, c j * f (.inl j)) +
        ∑' j, (g j / (K j : ℝ≥0∞)) * ∑ i : Fin (K j), f (.inr ⟨j, i⟩) := by
  rw [CompleteLattice.summable.tsum_sum CompleteLattice.summable, tsum_sigma']
  refine congrArg ((∑' j, c j * f (.inl j)) + ·) (tsum_congr fun j => ?_)
  rw [tsum_fintype, Finset.mul_sum]
  rfl

theorem blockRawWeight_tsum (hK : ∀ j, 0 < K j) :
    (∑' i, blockRawWeight K c g i) = (∑' j, c j) + ∑' j, g j := by
  have hone (j : ℕ) :
      (g j / (K j : ℝ≥0∞)) * (∑ _ : Fin (K j), (1 : ℝ≥0∞)) = g j := by
    have hK₀ : (K j : ℝ≥0∞) ≠ 0 := by exact_mod_cast (hK j).ne'
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Fintype.card_fin]
    exact ENNReal.div_mul_cancel hK₀ (ENNReal.natCast_ne_top _)
  simpa only [mul_one, hone] using blockRawWeight_tsum_mul K c g (fun _ => 1)

theorem blockRawWeight_tsum_ne_zero {j : ℕ} (hc : c j ≠ 0) :
    (∑' i, blockRawWeight K c g i) ≠ 0 := by
  intro h
  exact hc (tsum_eq_zero_iff.mp h (.inl j))

theorem blockRawWeight_tsum_ne_top (hK : ∀ j, 0 < K j)
    (hc : (∑' j, c j) ≠ ⊤) (hg : (∑' j, g j) ≠ ⊤) :
    (∑' i, blockRawWeight K c g i) ≠ ⊤ := by
  rw [blockRawWeight_tsum K c g hK]
  exact ENNReal.add_ne_top.mpr ⟨hc, hg⟩

/-- The positive contamination weights establish KL support whenever the
retained fraction of the truth tends to one. -/
theorem blockPrior_hasKLSupport (P : PMF ℕ) {z : ℕ} (hz : P z = 0)
    (a : ℕ → ℝ) (ha₀ : ∀ j, 0 < a j) (ha₁ : ∀ j, a j ≤ 1)
    (ha : Tendsto a atTop (nhds 1)) (hc : ∀ j, c j ≠ 0)
    (F : ∀ j : ℕ, Fin (K j) → PMF ℕ)
    (hfin : (∑' i, blockRawWeight K c g i) ≠ ⊤) :
    HasKLSupport P
      (encodedPrior (blockRawWeight K c g) (blockRawWeight_tsum_ne_zero K c g (hc 0)) hfin)
      (encodedModels (blockModels K (fun j => contaminated P z (a j) (ha₀ j).le (ha₁ j)) F) P) := by
  apply hasKLSupport_of_contaminated P _ _ hz
    (fun j => priorCode (BlockComponent K) (.inl j)) a ha₀ ha₁ ha
  · intro j
    exact encodedPrior_apply_ne_zero _ _ _ (hc j)
  · intro j
    simp

end Blocks

end InfoTheory.Solutions.BayesPredictiveKlConsistency
