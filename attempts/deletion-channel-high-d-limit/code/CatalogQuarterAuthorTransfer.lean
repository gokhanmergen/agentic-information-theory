import CatalogQuarterSpecialization
import BDCFormal.DeletionChannel

namespace DeletionAuthorTransfer

open DeletionCatalogTransfer DeletionKernelTransfer

/-- The author and catalog use the same normalization for the input law. -/
def toAuthorLaw {n : ℕ} (P : InfoTheory.ProbDist (Fin n → Bool)) :
    BDCFormal.Law (BDCFormal.BitWord n) where
  mass := P.pmf
  nonneg := P.nonneg
  total := P.sum_one

private theorem authorKernel_eq_maskProbability {n : ℕ} {d : ℝ} (hd : 0 ≤ d) (hd₁ : d ≤ 1)
    (x : BDCFormal.BitWord n) (y : BDCFormal.Output n) :
    (BDCFormal.deletionChannel n d hd hd₁ x).mass y = maskProbability d x y.val := by
  rw [BDCFormal.deletion_probability, maskProbability]
  apply Finset.sum_congr rfl
  intro e _
  have h : BDCFormal.delete x e = y ↔ maskOutput x e = y.val := by
    exact Subtype.ext_iff
  by_cases he : maskOutput x e = y.val
  · simp [he, h.mpr he]
  · have he' : BDCFormal.delete x e ≠ y := fun hxy => he (h.mp hxy)
    simp [he, he']

/-- The reference information used by the transfer equals the author's concrete mutual
information before converting nats to bits. -/
theorem authorMI_eq_referenceMI (n : ℕ) {d : ℝ} (hd : 0 ≤ d) (hd₁ : d ≤ 1)
    (P : InfoTheory.ProbDist (Fin n → Bool)) :
    BDCFormal.mutualInformation (toAuthorLaw P) (BDCFormal.deletionChannel n d hd hd₁)
      = referenceMI n d P.pmf := by
  unfold BDCFormal.mutualInformation BDCFormal.Law.entropy referenceMI
  simp only [BDCFormal.Law.mix, toAuthorLaw, authorKernel_eq_maskProbability]

/-- Accepts the exact type of the published closed finite-block theorem and obtains the
catalog's frozen statement. The certificate is needed to supply that theorem. -/
theorem statement_of_author_converse
    (hAuthor : ∀ (n : ℕ), 0 < n → ∀ (P : BDCFormal.Law (BDCFormal.BitWord n))
      (d : ℝ) (hd : 13 / 20 ≤ d) (hd₁ : d < 1),
      BDCFormal.mutualInformation P (BDCFormal.deletionChannel n d (by linarith) hd₁.le)
        / Real.log 2 / (n : ℝ) ≤ (1 - d) / 4 + (Real.log ((n : ℝ) + 1) / Real.log 2 + 1) / (n : ℝ)) :
    InfoTheory.Problems.DeletionChannelHighDLimit.Statement := by
  apply DeletionCatalogSpecialization.statement_of_reference_converse
  intro n hn P
  have hd : (13 / 20 : ℝ) < 1 := by norm_num
  have h₀ : (0 : ℝ) ≤ 13 / 20 := by norm_num
  rw [← authorMI_eq_referenceMI n h₀ hd.le P]
  exact hAuthor n hn (toAuthorLaw P) _ le_rfl hd

end DeletionAuthorTransfer

#print axioms DeletionAuthorTransfer.authorMI_eq_referenceMI
#print axioms DeletionAuthorTransfer.statement_of_author_converse
