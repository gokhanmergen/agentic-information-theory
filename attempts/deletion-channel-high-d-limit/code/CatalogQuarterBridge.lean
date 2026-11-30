import DeletionKernelTransfer
import FiniteBlockTransfer
import Mathlib.Data.Set.Finite.List

namespace DeletionCatalogTransfer

open DeletionKernelTransfer DeletionQuarterTransfer

abbrev CatalogOutput (n : ℕ) := Σ k : Fin (n + 1), Fin k.val → Bool
abbrev ReferenceOutput (n : ℕ) := {y : List Bool // y.length ≤ n}

noncomputable instance (n : ℕ) : Fintype (ReferenceOutput n) := by
  classical
  exact (List.finite_length_le Bool n).fintype

noncomputable def catalogMI (n : ℕ) (d : ℝ) (p : (Fin n → Bool) → ℝ) : ℝ :=
  let P : CatalogOutput n → ℝ := fun y =>
    ∑ x : Fin n → Bool, p x * catalogProb d (List.ofFn x) (List.ofFn y.2)
  (∑ y : CatalogOutput n, Real.negMulLog (P y) / Real.log 2) -
    ∑ x : Fin n → Bool, p x *
      ∑ y : CatalogOutput n, Real.negMulLog (catalogProb d (List.ofFn x) (List.ofFn y.2)) / Real.log 2

noncomputable def referenceMI (n : ℕ) (d : ℝ) (p : (Fin n → Bool) → ℝ) : ℝ :=
  let P : ReferenceOutput n → ℝ := fun y => ∑ x : Fin n → Bool, p x * maskProbability d x y.val
  (-(∑ y : ReferenceOutput n, P y * Real.log (P y))) -
    ∑ x : Fin n → Bool, p x * (-(∑ y : ReferenceOutput n,
      maskProbability d x y.val * Real.log (maskProbability d x y.val)))

/-- Under the two finite channel formulas, the same input law gives the same mutual information
when both are measured in bits. -/
theorem catalogMI_eq_referenceMI_div_log (n : ℕ) (d : ℝ) (p : (Fin n → Bool) → ℝ) :
    catalogMI n d p = referenceMI n d p / Real.log 2 := by
  unfold catalogMI referenceMI
  simp only [catalogProb_eq_maskProbability]
  exact information_reindex_bits (outputEquiv n) p (fun x y => maskProbability d x y.val)

/-- Takes the published finite-block inequality in nats and returns the quarter benchmark for
capacity defined as the infimum of normalized maximal block mutual information. -/
theorem quarter_of_reference_converse (capacity : ℝ → ℝ)
    (InputLaw : ℕ → Type) (mass : (n : ℕ) → InputLaw n → (Fin n → Bool) → ℝ)
    (hNonempty : ∀ n, Nonempty (InputLaw n))
    (hRateNonneg : ∀ n > 0, 0 ≤ sSup (Set.range (fun P : InputLaw n => catalogMI n (13 / 20) (mass n P))))
    (hCapacity : capacity (13 / 20) = sInf {r : ℝ | ∃ n : ℕ, 0 < n ∧ r =
      sSup (Set.range (fun P : InputLaw n => catalogMI n (13 / 20) (mass n P))) / (n : ℝ)})
    (hCapacityNonneg : ∀ d : ℝ, 0 < d → d < 1 → 0 ≤ capacity d)
    (hConverse : ∀ n > 0, ∀ P : InputLaw n,
      referenceMI n (13 / 20) (mass n P) / Real.log 2 / (n : ℝ) ≤
        (1 - (13 / 20 : ℝ)) / 4 + blockError n) :
    sInf {r : ℝ | ∃ d : ℝ, 0 < d ∧ d < 1 ∧ r = capacity d / (1 - d)} ≤ 1 / 4 := by
  apply quarter_of_pointwise_information_converse capacity InputLaw
    (fun n P => catalogMI n (13 / 20) (mass n P)) hNonempty hRateNonneg hCapacity hCapacityNonneg
  intro n hn P
  rw [catalogMI_eq_referenceMI_div_log]
  exact hConverse n hn P

end DeletionCatalogTransfer

#print axioms DeletionCatalogTransfer.catalogMI_eq_referenceMI_div_log
#print axioms DeletionCatalogTransfer.quarter_of_reference_converse
