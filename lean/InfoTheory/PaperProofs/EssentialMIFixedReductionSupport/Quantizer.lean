import InfoTheory.Known.Certificates.EssentialAverageMutualInformation
import Mathlib.Data.Finset.Max

/-! # Refinement to surjective quantizers -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.EssentialMIFixedReduction

open InfoTheory.Bridge InfoTheory.Problems.EssentialAverageMutualInformation
open InfoTheory.Known.Certificates.EssentialAverageMutualInformation

theorem quantizedInfo_le_of_factors {N M : ℕ} (P : ProbDist (Fin N × Fin M))
    {f g : Fin N → Fin M} (h : Fin M → Fin M) (hf : ∀ x, h (g x) = f x) :
    quantizedInfo P f ≤ quantizedInfo P g := by
  have hle := mutualInfo_map_fst_le (P.map (fun x => (g x.1, x.2))) h
  rw [map_comp_eq] at hle
  have heq : ((fun ab : Fin M × Fin M => (h ab.1, ab.2)) ∘
      fun x : Fin N × Fin M => (g x.1, x.2)) = fun x => (f x.1, x.2) := by
    funext x
    change (h (g x.1), x.2) = (f x.1, x.2)
    rw [hf x.1]
  rw [heq] at hle
  exact hle

/-- Refining a partition to use every available output cannot reduce its
mutual information, provided there are at least as many input symbols. -/
theorem exists_surjective_quantizer_ge {N M : ℕ} (hMN : M ≤ N)
    (P : ProbDist (Fin N × Fin M)) (f : Fin N → Fin M) :
    ∃ g : Fin N → Fin M, Function.Surjective g ∧ quantizedInfo P f ≤ quantizedInfo P g := by
  classical
  let F : Finset (Fin N → Fin M) := Finset.univ.filter (fun g => quantizedInfo P f ≤ quantizedInfo P g)
  let cells (g : Fin N → Fin M) := Finset.univ.image g
  have hF : F.Nonempty := ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ f, le_rfl⟩⟩
  obtain ⟨g, hg, hmax⟩ := F.exists_max_image (fun g => (cells g).card) hF
  have hginfo := (Finset.mem_filter.mp hg).2
  refine ⟨g, ?_, hginfo⟩
  by_contra hsurj
  have hmiss : ∃ u, ∀ x, g x ≠ u := by
    unfold Function.Surjective at hsurj
    push Not at hsurj
    exact hsurj
  obtain ⟨u, hu⟩ := hmiss
  have hu' : u ∉ cells g := by simpa [cells, Finset.mem_image] using hu
  have hlt : (cells g).card < M := by
    have hss : cells g ⊂ Finset.univ := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, ?_⟩
      intro he
      exact hu' (he.symm ▸ Finset.mem_univ u)
    simpa using Finset.card_lt_card hss
  have hninj : ¬ Function.Injective g := by
    intro h
    have he : (cells g).card = N := by
      change (Finset.univ.image g).card = N
      rw [Finset.card_image_of_injective _ h]
      simp
    omega
  obtain ⟨x, y, hxy, hne⟩ := Function.not_injective_iff.mp hninj
  let j : Fin N → Fin M := fun z => if z = x then u else g z
  let b : Fin M → Fin M := fun v => if v = u then g x else v
  have hfact : ∀ z, b (j z) = g z := by
    intro z
    by_cases hz : z = x
    · simp [j, b, hz]
    · simp [j, b, hz, hu z]
  have hj : j ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    hginfo.trans (quantizedInfo_le_of_factors P b hfact)⟩
  have hsub : cells g ⊆ cells j := by
    intro v hv
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hv
    apply Finset.mem_image.mpr
    by_cases hz : z = x
    · exact ⟨y, Finset.mem_univ _, by simp [j, hne.symm, hz, ← hxy]⟩
    · exact ⟨z, Finset.mem_univ _, by simp [j, hz]⟩
  have huj : u ∈ cells j := Finset.mem_image.mpr ⟨x, Finset.mem_univ _, by simp [j]⟩
  have hss : cells g ⊂ cells j :=
    Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun he => hu' (he.symm ▸ huj)⟩
  exact (not_lt_of_ge (hmax j hj)) (Finset.card_lt_card hss)

end InfoTheory.PaperProofs.EssentialMIFixedReduction
