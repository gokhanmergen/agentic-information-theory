import InfoTheory.PaperProofs.ShannonUnionProductAntiflagSupport.Antiflag

/-! Projective point–hyperplane incidence counts over a finite field. -/

namespace InfoTheory.PaperProofs.ShannonUnionProductAntiflag

open scoped LinearAlgebra.Projectivization
open Matrix

variable {F : Type*} [Field F] [Finite F] {r : ℕ}

/-- The same projective space indexes points and hyperplane normals. -/
abbrev ProjectivePoint (F : Type*) [Field F] (r : ℕ) := ℙ F (Fin r → F)

omit [Finite F] in
theorem incident_comm (p h : ProjectivePoint F r) : incident p h ↔ incident h p := by
  unfold incident
  rw [dotProduct_comm]

/-- Number of projective points in a vector space of dimension `n`. -/
noncomputable def projectiveCount (F : Type*) [Field F] (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, Nat.card F ^ i

private noncomputable def projectiveKernelEquiv {ι : Type*} [Fintype ι]
    (M : Matrix ι (Fin r) F) :
    ℙ F (LinearMap.ker M.mulVecLin) ≃ {p : ProjectivePoint F r // M *ᵥ p.rep = 0} := by
  classical
  let K := LinearMap.ker M.mulVecLin
  let map := Projectivization.map K.subtype Subtype.val_injective
  have hmem (v : K) (hv : v ≠ 0) :
      M *ᵥ (map (Projectivization.mk F v hv)).rep = 0 := by
    rw [show map (Projectivization.mk F v hv) =
        Projectivization.mk F (v : Fin r → F) (fun h => hv (Subtype.ext h)) by rfl]
    obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep F
      (v : Fin r → F) (fun h => hv (Subtype.ext h))
    rw [← ha]
    change M.mulVecLin (a • (v : Fin r → F)) = 0
    rw [Units.smul_def, map_smul]
    simp [show M.mulVecLin v = 0 from v.2]
  refine Equiv.ofBijective (fun p => ⟨map p, ?_⟩) ⟨?_, ?_⟩
  · induction p using Projectivization.ind with
    | h v hv => exact hmem v hv
  · intro p q he
    exact (Projectivization.map_injective (τ := RingHom.id F) K.subtype
      Subtype.val_injective) (congrArg Subtype.val he)
  · intro p
    let v : K := ⟨p.val.rep, p.property⟩
    have hv : v ≠ 0 := fun he => p.val.rep_ne_zero (congrArg Subtype.val he)
    refine ⟨Projectivization.mk F v hv, Subtype.ext ?_⟩
    exact p.val.mk_rep

private theorem card_projectiveKernel {ι : Type*} [Fintype ι]
    (M : Matrix ι (Fin r) F) (hM : LinearIndependent F M.row) :
    Nat.card {p : ProjectivePoint F r // M *ᵥ p.rep = 0} =
      projectiveCount F (r - Fintype.card ι) := by
  rw [← Nat.card_congr (projectiveKernelEquiv M)]
  apply Projectivization.card_of_finrank
  have hr := M.mulVecLin.finrank_range_add_finrank_ker
  change M.rank + Module.finrank F (LinearMap.ker M.mulVecLin) = _ at hr
  simp [hM.rank_matrix] at hr
  omega

theorem card_projectivePoint :
    Nat.card (ProjectivePoint F r) = projectiveCount F r :=
  Projectivization.card_of_finrank F _ (by simp)

theorem card_incident (p : ProjectivePoint F r) :
    Nat.card {h : ProjectivePoint F r // incident p h} = projectiveCount F (r - 1) := by
  let M : Matrix (Fin 1) (Fin r) F := fun _ => p.rep
  have hM : LinearIndependent F M.row :=
    linearIndependent_unique_iff.mpr p.rep_ne_zero
  rw [← Fintype.card_fin 1]
  refine (Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl _) fun h => ?_)).trans
    (card_projectiveKernel M hM)
  change p.rep ⬝ᵥ h.rep = 0 ↔ M *ᵥ h.rep = 0
  exact ⟨fun hz => funext fun _ => hz, fun hz => congrFun hz 0⟩

theorem card_common_incident {p q : ProjectivePoint F r} (hne : p ≠ q) :
    Nat.card {h : ProjectivePoint F r // incident p h ∧ incident q h} =
      projectiveCount F (r - 2) := by
  let M : Matrix (Fin 2) (Fin r) F := Matrix.of ![p.rep, q.rep]
  have hM : LinearIndependent F M.row := Projectivization.linearIndependent_pair_iff_ne.2 hne
  rw [← Fintype.card_fin 2]
  refine (Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl _) fun h => ?_)).trans
    (card_projectiveKernel M hM)
  change (p.rep ⬝ᵥ h.rep = 0 ∧ q.rep ⬝ᵥ h.rep = 0) ↔ M *ᵥ h.rep = 0
  constructor
  · rintro ⟨hp, hq⟩
    ext i
    fin_cases i
    · exact hp
    · exact hq
  · exact fun h => ⟨congrFun h 0, congrFun h 1⟩

end InfoTheory.PaperProofs.ShannonUnionProductAntiflag
