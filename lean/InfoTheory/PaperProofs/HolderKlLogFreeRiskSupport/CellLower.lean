import InfoTheory.PaperProofs.HolderKlLogFreeRiskSupport.PredictorRisk
import InfoTheory.PaperProofs.HolderKlLogFreeRiskSupport.SampleRestriction

open MeasureTheory Set
open scoped ENNReal BigOperators Function

namespace InfoTheory.PaperProofs.HolderKlLogFreeRisk

open InfoTheory.Problems.NonparametricHolderKlRiskLogGap (klIntegrand)

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

abbrev Mask (m : ℕ) := Fin m → Bool

def flip {m : ℕ} (j : Fin m) (b : Mask m) : Mask m :=
  Function.update b j (!b j)

private theorem flip_flip {m : ℕ} (j : Fin m) (b : Mask m) : flip j (flip j b) = b := by
  funext i
  by_cases h : i = j
  · subst i
    simp [flip]
  · simp [flip, Function.update_of_ne h]

/-- Each cell carries the same mass in either choice. Flipping its bit changes
only that cell, and the two choices put their mass on disjoint subsets. -/
structure DisjointCellFamily (μ : Measure X) (m : ℕ) (p : ℝ≥0∞) where
  cell : Fin m → Set X
  measurable_cell : ∀ j, MeasurableSet (cell j)
  disjoint : Pairwise (Disjoint on cell)
  f : Mask m → X → ℝ
  density : ∀ b, IsDensity μ (f b)
  mass : ∀ b j, densityMeasure μ (f b) (cell j) = p
  eq_off : ∀ b j, EqOn (f b) (f (flip j b)) (cell j)ᶜ
  zero_on : ∀ b j x, x ∈ cell j → f b x = 0 ∨ f (flip j b) x = 0

variable {m n : ℕ} {p : ℝ≥0∞} (H : DisjointCellFamily μ m p)
variable {e : Word X n → X → ℝ}

private noncomputable def loss (b : Mask m) (j : Fin m) (w : Word X n) : ℝ≥0∞ :=
  ∫⁻ x in H.cell j, klIntegrand (H.f b x) (e w x) ∂μ

private theorem loss_measurable (he : IsEstimator μ n e) (b : Mask m) (j : Fin m) :
    Measurable (loss H (e := e) b j) :=
  (measurable_klIntegrand ((H.density b).measurable.comp measurable_snd)
    he.measurable).lintegral_prod_right'

private noncomputable abbrev samples (b : Mask m) := iid (densityMeasure μ (H.f b)) n

private noncomputable def unseenLoss (b : Mask m) (j : Fin m) : ℝ≥0∞ :=
  ∫⁻ w in allIn (H.cell j)ᶜ n, loss H (e := e) b j w ∂samples (n := n) H b

private noncomputable abbrev logTwo := ENNReal.ofReal (Real.log 2)

private theorem paired_loss (he : IsEstimator μ n e) (b : Mask m) (j : Fin m) (w : Word X n) :
    p * logTwo + p * logTwo ≤ loss H (e := e) b j w + loss H (e := e) (flip j b) j w := by
  let f := H.f b
  let g := H.f (flip j b)
  let q := e w
  have hf := H.density b
  have hg := H.density (flip j b)
  have hq := he.density w
  have hmass (c : Mask m) : (∫⁻ x in H.cell j, ENNReal.ofReal (H.f c x) ∂μ) = p := by
    rw [← withDensity_apply _ (H.measurable_cell j)]
    exact H.mass c j
  have hfactor (c : Mask m) :
      (∫⁻ x in H.cell j, ENNReal.ofReal (H.f c x * Real.log 2) ∂μ) = p * logTwo := by
    simp_rw [ENNReal.ofReal_mul ((H.density c).nonneg _), mul_comm _ logTwo]
    rw [lintegral_const_mul _ (H.density c).measurable.ennreal_ofReal, hmass, mul_comm]
  refine (congrArg₂ (· + ·) (hfactor b) (hfactor (flip j b))).ge.trans ?_
  unfold loss
  rw [← lintegral_add_left (hf.measurable.mul_const _).ennreal_ofReal,
    ← lintegral_add_left (measurable_klIntegrand hf.measurable hq.measurable)]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (H.measurable_cell j)] with x hx
  rcases H.zero_on b j x hx with hz | hz
  · simp only [hz, zero_mul, ENNReal.ofReal_zero, zero_add]
    simpa only [add_comm] using pair_klIntegrand_lower (hg.nonneg x) (hq.nonneg x)
  · simp only [hz, zero_mul, ENNReal.ofReal_zero, add_zero]
    exact pair_klIntegrand_lower (hf.nonneg x) (hq.nonneg x)

private theorem paired_unseenLoss (he : IsEstimator μ n e) (b : Mask m) (j : Fin m) :
    (p * logTwo + p * logTwo) * (1-p)^n ≤
      unseenLoss H (e := e) b j + unseenLoss H (e := e) (flip j b) j := by
  letI := densityMeasure_isProbability (H.density b)
  have hSame := restricted_samples_eq_of_eqOn (H.density b) (H.density (flip j b))
    (H.measurable_cell j).compl (H.eq_off b j) n
  have hm : densityMeasure μ (H.f b) (H.cell j)ᶜ = 1-p := by
    rw [prob_compl_eq_one_sub (H.measurable_cell j), H.mass]
  have hS : samples (n := n) H b (allIn (H.cell j)ᶜ n) = (1-p)^n := by
    rw [iid_allIn, hm]
  unfold unseenLoss
  rw [← hSame, ← lintegral_add_left (loss_measurable H he b j)]
  have hl := lintegral_mono (μ := (samples H b).restrict (allIn (H.cell j)ᶜ n)) (paired_loss H he b j)
  rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter, hS] at hl
  exact hl

private theorem sum_unseenLoss_le (he : IsEstimator μ n e) (b : Mask m) :
    ∑ j, unseenLoss H (e := e) b j ≤ forwardRisk μ n (H.f b) e := by
  calc
    _ ≤ ∑ j : Fin m, ∫⁻ w, loss H (e := e) b j w ∂samples H b :=
      Finset.sum_le_sum fun j _ => lintegral_mono' Measure.restrict_le_self le_rfl
    _ = ∫⁻ w, ∑ j : Fin m, loss H (e := e) b j w ∂samples H b :=
      (lintegral_finsetSum _ fun j _ => loss_measurable H he b j).symm
    _ ≤ _ := by
      apply lintegral_mono
      intro w
      change (∑ j, loss H (e := e) b j w) ≤ forwardKL μ (H.f b) (e w)
      have hd : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin m))) H.cell :=
        fun _ _ _ _ hij => H.disjoint hij
      rw [show (∑ j, loss H (e := e) b j w) = ∫⁻ x in ⋃ j ∈ (Finset.univ : Finset (Fin m)),
          H.cell j, klIntegrand (H.f b x) (e w x) ∂μ from
        (lintegral_biUnion_finset hd (fun j _ => H.measurable_cell j) _).symm]
      exact lintegral_mono' Measure.restrict_le_self le_rfl

/-- Hypercube lower bound with an explicit probability that a cell is unobserved.
No positivity assumption is made on the estimator or the true density. -/
theorem minimaxRisk_ge_disjointCells {F : Set (X → ℝ)} (hF : ∀ b, H.f b ∈ F) (n : ℕ) :
    (m : ℝ≥0∞) * (p * logTwo) * (1-p)^n ≤ minimaxForwardRisk μ F n := by
  classical
  unfold minimaxForwardRisk
  refine le_iInf fun e => le_iInf fun he => ?_
  let B := ⨆ f : F, forwardRisk μ n f e
  let c := p * logTwo * (1-p)^n
  have hOne (j : Fin m) :
      (Fintype.card (Mask m) : ℝ≥0∞) * (c+c) ≤
        (∑ b : Mask m, unseenLoss H (e := e) b j) +
        (∑ b : Mask m, unseenLoss H (e := e) b j) := by
    let swap : Mask m ≃ Mask m := (show Function.Involutive (flip j) from flip_flip j).toPerm
    have hPerm := swap.sum_comp (fun b => unseenLoss H (e := e) b j)
    calc
      _ = ∑ _ : Mask m, (c+c) := by simp [nsmul_eq_mul, mul_add]
      _ ≤ ∑ b : Mask m, (unseenLoss H (e := e) b j + unseenLoss H (e := e) (flip j b) j) :=
        Finset.sum_le_sum (s := Finset.univ) fun b _ => by
          simpa only [c, add_mul] using paired_unseenLoss H he b j
      _ = _ := by rw [Finset.sum_add_distrib]; congr 1
  have hBound : (m : ℝ≥0∞) * c + (m : ℝ≥0∞) * c ≤ B+B := by
    have h2 : (Fintype.card (Mask m) : ℝ≥0∞) * ((m : ℝ≥0∞)*c+(m : ℝ≥0∞)*c) ≤
        (Fintype.card (Mask m) : ℝ≥0∞) * (B+B) := by
      calc
        _ = ∑ _ : Fin m, (Fintype.card (Mask m) : ℝ≥0∞) * (c+c) := by
          simp [nsmul_eq_mul, mul_add, mul_left_comm]
        _ ≤ ∑ j : Fin m, ((∑ b : Mask m, unseenLoss H (e := e) b j) +
            (∑ b : Mask m, unseenLoss H (e := e) b j)) := Finset.sum_le_sum fun j _ => hOne j
        _ = ∑ b : Mask m, ((∑ j, unseenLoss H (e := e) b j) +
            (∑ j, unseenLoss H (e := e) b j)) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
            Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
        _ ≤ ∑ _ : Mask m, (B+B) := by
          apply Finset.sum_le_sum
          intro b _
          have hb : forwardRisk μ n (H.f b) e ≤ B :=
            le_iSup (fun f : F => forwardRisk μ n f e) ⟨H.f b, hF b⟩
          have h := (sum_unseenLoss_le H he b).trans hb
          exact add_le_add h h
        _ = _ := by simp [nsmul_eq_mul, mul_add]
    exact (ENNReal.mul_le_mul_iff_right (by positivity) (by finiteness)).mp h2
  rw [← two_mul, ← two_mul] at hBound
  simpa only [c, mul_assoc] using (ENNReal.mul_le_mul_iff_right (by norm_num) (by finiteness)).mp hBound

end InfoTheory.PaperProofs.HolderKlLogFreeRisk
