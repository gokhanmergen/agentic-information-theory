import InfoTheory.PaperProofs.EssentialMIFixedReductionSupport.GeneralQuantizerLoss
import Mathlib.Data.Fintype.EquivFin

/-! # A single nonsingleton cell realizes the weighted merge loss -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.EssentialMIFixedReduction

open InfoTheory.Problems.EssentialAverageMutualInformation
open InfoTheory.Known.Certificates.EssentialAverageMutualInformation

/-- Natural-log loss of merging exactly the specified rows. -/
noncomputable def singleMergeLoss {N M : ℕ} (P : ProbDist (Fin N × Fin M))
    (U : Finset (Fin N)) : ℝ :=
  ∑ c, weightedColumnGap (fun i : U => P.fst.pmf i.val)
    (fun i : U => P.pmf (i.val, c) / P.fst.pmf i.val)

private theorem singleMergeLoss_singleton {N M : ℕ} (P : ProbDist (Fin N × Fin M))
    (i : Fin N) :
    singleMergeLoss P {i} = 0 := by
  unfold singleMergeLoss weightedColumnGap entropyMergeGap
  apply Finset.sum_eq_zero
  intro c _
  rw [Finset.sum_coe_sort ({i} : Finset (Fin N)) (fun j =>
    P.fst.pmf j * (P.pmf (j, c) / P.fst.pmf j * Real.log (P.pmf (j, c) / P.fst.pmf j))),
    Finset.sum_coe_sort ({i} : Finset (Fin N)) (fun j => P.fst.pmf j * (P.pmf (j, c) / P.fst.pmf j)),
    Finset.sum_coe_sort ({i} : Finset (Fin N)) (fun j => P.fst.pmf j)]
  simp only [Finset.sum_singleton]
  rw [row_mul_posterior_eq, sub_self]

/-- Merging \(r+1\) rows and retaining the others as singletons gives a
surjective \((N-r)\)-level quantizer. Its loss is exactly the merge gap. -/
theorem exists_structured_single_merge_quantizer {N M r : ℕ} (P : ProbDist (Fin N × Fin M))
    (U : Finset (Fin N)) (hU : U.card = r + 1) :
    ∃ f : Fin N → Fin (N - r), Function.Surjective f ∧
      (∃ u : Fin (N - r), quantizerCell f u = U ∧
        ∀ v ≠ u, ∃ i, quantizerCell f v = {i}) ∧
      Real.log 2 * (mutualInfo P - mutualInfo (P.map (fun z => (f z.1, z.2)))) =
        singleMergeLoss P U := by
  classical
  have hCard : Fintype.card (Option (Uᶜ : Finset (Fin N))) = N - r := by
    have h := Finset.card_compl_add_card U
    rw [Fintype.card_fin, hU] at h
    rw [Fintype.card_option, Fintype.card_coe]
    omega
  let e : Option (Uᶜ : Finset (Fin N)) ≃ Fin (N - r) := Fintype.equivFinOfCardEq hCard
  let g (i : Fin N) : Option (Uᶜ : Finset (Fin N)) :=
    if h : i ∈ U then none else some ⟨i, Finset.mem_compl.mpr h⟩
  let f := e ∘ g
  have hUN : U.Nonempty := Finset.card_pos.mp (by rw [hU]; omega)
  have hgsurj : Function.Surjective g := by
    intro v
    cases v with
    | none =>
      obtain ⟨i, hi⟩ := hUN
      exact ⟨i, by simp [g, hi]⟩
    | some i =>
      exact ⟨i.val, by simp [g, Finset.mem_compl.mp i.property]⟩
  have hfsurj : Function.Surjective f := e.surjective.comp hgsurj
  have hcenter : quantizerCell f (e none) = U := by
    ext i
    simp only [quantizerCell, Finset.mem_filter, Finset.mem_univ, true_and, f, Function.comp_apply,
      e.injective.eq_iff]
    by_cases hi : i ∈ U <;> simp [g, hi]
  have hout (u : (Uᶜ : Finset (Fin N))) : quantizerCell f (e (some u)) = {u.val} := by
    ext i
    simp only [quantizerCell, Finset.mem_filter, Finset.mem_univ, true_and, f, Function.comp_apply,
      e.injective.eq_iff, Finset.mem_singleton]
    by_cases hi : i ∈ U
    · have hn : i ≠ u.val := fun h => (Finset.mem_compl.mp u.property) (h ▸ hi)
      simp [g, hi, hn]
    · simp [g, hi, Subtype.ext_iff]
  refine ⟨f, hfsurj, ⟨e none, hcenter, ?_⟩, ?_⟩
  · intro v hv
    obtain ⟨o, rfl⟩ := e.surjective v
    cases o with
    | none => exact (hv rfl).elim
    | some u => exact ⟨u.val, hout u⟩
  rw [mutualInfo_loss_eq_weighted_cells P f]
  change ∑ u, singleMergeLoss P (quantizerCell f u) = _
  rw [← e.sum_comp (fun u => singleMergeLoss P (quantizerCell f u)), Fintype.sum_option, hcenter]
  have hs : ∑ u : (Uᶜ : Finset (Fin N)), singleMergeLoss P (quantizerCell f (e (some u))) = 0 := by
    exact Finset.sum_eq_zero fun u _ => by rw [hout, singleMergeLoss_singleton P]
  rw [hs, add_zero]

/-- The natural-log loss of a single-cell quantizer equals its cell merge loss. -/
theorem exists_single_merge_quantizer {N M r : ℕ} (P : ProbDist (Fin N × Fin M))
    (U : Finset (Fin N)) (hU : U.card = r + 1) :
    ∃ f : Fin N → Fin (N - r), Function.Surjective f ∧
      Real.log 2 * (mutualInfo P - mutualInfo (P.map (fun z => (f z.1, z.2)))) =
        singleMergeLoss P U := by
  obtain ⟨f, hf, _, hL⟩ := exists_structured_single_merge_quantizer P U hU
  exact ⟨f, hf, hL⟩

/-- A loss estimate for one set of rows bounds the actual optimal retention
ratio in the catalog setting. -/
theorem bestQuantizerLoss_le_of_cell {N M r : ℕ} (P : ProbDist (Fin N × Fin M))
    (hM : M = N - r) (hI : 0 < mutualInfo P)
    (U : Finset (Fin N)) (hU : U.card = r + 1) :
    1 - bestQuantizerRatio P ≤ singleMergeLoss P U / (Real.log 2 * mutualInfo P) := by
  subst M
  obtain ⟨f, _, hf⟩ := exists_single_merge_quantizer P U hU
  change Real.log 2 * (mutualInfo P - quantizedInfo P f) = singleMergeLoss P U at hf
  have hopt : quantizedInfo P f / mutualInfo P ≤ bestQuantizerRatio P := by
    unfold bestQuantizerRatio
    exact div_le_div_of_nonneg_right (le_ciSup (bddAbove_range_quantizedInfo P) f) hI.le
  calc
    1 - bestQuantizerRatio P ≤ 1 - quantizedInfo P f / mutualInfo P := sub_le_sub_left hopt _
    _ = _ := by rw [← hf]; field_simp [(Real.log_pos one_lt_two).ne', hI.ne']

end InfoTheory.PaperProofs.EssentialMIFixedReduction
