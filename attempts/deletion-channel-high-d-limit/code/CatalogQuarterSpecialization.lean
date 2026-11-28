import InfoTheory.Problems.DeletionChannelHighDLimit
import InfoTheory.Known.Channels
import CatalogQuarterBridge

namespace DeletionCatalogSpecialization

open DeletionCatalogTransfer DeletionKernelTransfer DeletionQuarterTransfer

private theorem count_eq (xs ys : List Bool) :
    InfoTheory.subseqCount xs ys = subseqCount xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons a xs ih => cases ys <;> simp [InfoTheory.subseqCount, subseqCount, ih]

private theorem kernel_eq (d : ℝ) (xs ys : List Bool) :
    InfoTheory.deletionProb d xs ys = catalogProb d xs ys := by
  simp only [InfoTheory.deletionProb, catalogProb, count_eq]

private theorem negPLogP_eq_of_nonneg {p : ℝ} (hp : 0 ≤ p) :
    InfoTheory.negPLogP p = Real.negMulLog p / Real.log 2 := by
  rcases hp.eq_or_lt with h | h
  · simp [← h, InfoTheory.negPLogP]
  · simp only [InfoTheory.negPLogP, ite_eq_right (not_le.mpr h), InfoTheory.log2,
      Real.negMulLog, mul_div_assoc]

private theorem kernel_nonneg {d : ℝ} (h₀ : 0 ≤ d) (h₁ : d ≤ 1) (xs ys : List Bool) :
    0 ≤ catalogProb d xs ys := by
  have hSurvival : 0 ≤ 1 - d := sub_nonneg.mpr h₁
  unfold catalogProb
  split_ifs <;> positivity

/-- The catalog and the reference formulation assign the same information in bits to every
input law at a valid deletion probability. -/
theorem channelMI_eq_referenceMI_div_log {d : ℝ} (h₀ : 0 ≤ d) (h₁ : d ≤ 1)
    (n : ℕ) (P : InfoTheory.ProbDist (Fin n → Bool)) :
    InfoTheory.deletionChannelMI d n P = referenceMI n d P.pmf / Real.log 2 := by
  rw [← catalogMI_eq_referenceMI_div_log]
  unfold InfoTheory.deletionChannelMI catalogMI
  simp only [kernel_eq]
  have hRow (x : Fin n → Bool) (y : CatalogOutput n) :
      0 ≤ catalogProb d (List.ofFn x) (List.ofFn y.2) :=
    kernel_nonneg h₀ h₁ _ _
  have hOutput (y : CatalogOutput n) :
      0 ≤ ∑ x : Fin n → Bool, P.pmf x * catalogProb d (List.ofFn x) (List.ofFn y.2) :=
    Finset.sum_nonneg fun x _ => mul_nonneg (P.nonneg x) (hRow x y)
  simp_rw [negPLogP_eq_of_nonneg (hRow _ _), negPLogP_eq_of_nonneg (hOutput _)]

private theorem maxMI_eq_sSup {d : ℝ} (h₀ : 0 ≤ d) (h₁ : d ≤ 1) (n : ℕ) :
    InfoTheory.binaryDeletionMaxMI d n =
      sSup (Set.range (fun P : InfoTheory.ProbDist (Fin n → Bool) => catalogMI n d P.pmf)) := by
  unfold InfoTheory.binaryDeletionMaxMI
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_range]
  simp_rw [channelMI_eq_referenceMI_div_log h₀ h₁ n, catalogMI_eq_referenceMI_div_log, eq_comm]

/-- Specializes the finite-block transfer to the catalog's original frozen proposition. The
finite-block converse at deletion probability 13/20 is the only remaining premise. -/
theorem statement_of_reference_converse
    (hConverse : ∀ n > 0, ∀ P : InfoTheory.ProbDist (Fin n → Bool),
      referenceMI n (13 / 20) P.pmf / Real.log 2 / (n : ℝ) ≤
        (1 - (13 / 20 : ℝ)) / 4 + blockError n) :
    InfoTheory.Problems.DeletionChannelHighDLimit.Statement := by
  have h₀ : (0 : ℝ) ≤ 13 / 20 := by norm_num
  have h₁ : (13 / 20 : ℝ) ≤ 1 := by norm_num
  unfold InfoTheory.Problems.DeletionChannelHighDLimit.Statement
    InfoTheory.Problems.DeletionChannelHighDLimit.highDeletionLimit
  apply quarter_of_reference_converse InfoTheory.binaryDeletionCapacity
    (fun n => InfoTheory.ProbDist (Fin n → Bool)) (fun _ P => P.pmf)
  · intro n
    exact ⟨InfoTheory.ProbDist.uniform⟩
  · intro n _
    rw [← maxMI_eq_sSup h₀ h₁]
    exact InfoTheory.Known.binaryDeletionMaxMI_nonneg _ _
  · simp only [InfoTheory.binaryDeletionCapacity, maxMI_eq_sSup h₀ h₁]
  · intro d _ _
    exact InfoTheory.Known.binaryDeletionCapacity_nonneg d
  · exact hConverse

end DeletionCatalogSpecialization

#print axioms DeletionCatalogSpecialization.channelMI_eq_referenceMI_div_log
#print axioms DeletionCatalogSpecialization.statement_of_reference_converse
