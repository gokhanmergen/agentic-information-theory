import InfoTheory.PaperProofs.ShannonUnionProductAntiflagSupport.Capacity
import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-! The universal projective antiflag graph for finite-field fitting matrices. -/

namespace InfoTheory.PaperProofs.ShannonUnionProductAntiflag

open InfoTheory.Known
open HaemersQuantumFunctionalBarrier
open WitsenhausenForestSubadditivity (MatrixFits haemersMinrank)
open scoped LinearAlgebra.Projectivization

variable {F : Type*} [Field F] {r : ℕ}

/-- Incidence of a point with the hyperplane represented by a projective normal. -/
def incident (p h : ℙ F (Fin r → F)) : Prop := p.rep ⬝ᵥ h.rep = 0

private theorem incident_mk {a b : Fin r → F} (ha : a ≠ 0) (hb : b ≠ 0) :
    incident (Projectivization.mk F a ha) (Projectivization.mk F b hb) ↔ a ⬝ᵥ b = 0 := by
  obtain ⟨s, hs⟩ := Projectivization.exists_smul_eq_mk_rep F a ha
  obtain ⟨t, ht⟩ := Projectivization.exists_smul_eq_mk_rep F b hb
  unfold incident
  rw [← hs, ← ht]
  change ((s : F) • a) ⬝ᵥ ((t : F) • b) = 0 ↔ _
  rw [smul_dotProduct, dotProduct_smul]
  simp [smul_eq_mul, Units.ne_zero]

/-- A projective point together with a hyperplane that misses it. -/
def Antiflag (F : Type*) [Field F] (r : ℕ) :=
  {a : ℙ F (Fin r → F) × ℙ F (Fin r → F) // ¬ incident a.1 a.2}

noncomputable instance [Finite F] : Fintype (Antiflag F r) := by
  classical
  unfold Antiflag
  exact Fintype.ofFinite _

/-- The complement of the graph of mutual cross-incidence. -/
def antiflagGraph (F : Type*) [Field F] (r : ℕ) : SimpleGraph (Antiflag F r) where
  Adj x y := x ≠ y ∧ ¬ (incident x.val.1 y.val.2 ∧ incident y.val.1 x.val.2)
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun k => h.2 k.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- A factorization of a fitting matrix induces a cohomomorphism into the antiflag graph. -/
theorem antiflag_map_of_fitting_factor {V : Type*} {G : SimpleGraph V}
    {L : Matrix V (Fin r) F} {R : Matrix (Fin r) V F} (h : MatrixFits G (L * R)) :
    ∃ f : V → Antiflag F r, ∀ v w, v ≠ w → ¬ G.Adj v w →
      f v ≠ f w ∧ ¬ (antiflagGraph F r).Adj (f v) (f w) := by
  let a (v : V) : Fin r → F := L v
  let b (v : V) : Fin r → F := fun i => R i v
  have hdiag (v : V) : a v ⬝ᵥ b v ≠ 0 := h.1 v
  have ha (v : V) : a v ≠ 0 := by
    intro he
    exact hdiag v (by simp [he])
  have hb (v : V) : b v ≠ 0 := by
    intro he
    exact hdiag v (by simp [he])
  let f (v : V) : Antiflag F r :=
    ⟨(Projectivization.mk F _ (ha v), Projectivization.mk F _ (hb v)),
      fun he => hdiag v ((incident_mk (ha v) (hb v)).mp he)⟩
  refine ⟨f, fun v w hne hn => ?_⟩
  have h₁ : incident (f v).val.1 (f w).val.2 :=
    (incident_mk (ha v) (hb w)).mpr (h.2 _ _ hne hn)
  have h₂ : incident (f w).val.1 (f v).val.2 :=
    (incident_mk (ha w) (hb v)).mpr (h.2 _ _ hne.symm (fun he => hn he.symm))
  refine ⟨?_, fun he => he.2 ⟨h₁, h₂⟩⟩
  intro he
  rw [← he] at h₁
  exact (f v).property h₁

/-- Every graph of minrank at most `r` has a cohomomorphism into the projective antiflag graph. -/
theorem antiflag_universal {V : Type*} [Fintype V] (G : SimpleGraph V)
    (h : haemersMinrank F G ≤ r) :
    ∃ f : V → Antiflag F r, ∀ v w, v ≠ w → ¬ G.Adj v w →
      f v ≠ f w ∧ ¬ (antiflagGraph F r).Adj (f v) (f w) := by
  classical
  obtain ⟨M, hm, hr⟩ := matrixFits_minrank (F := F) G
  obtain ⟨L, R, hLR⟩ := matrix_rank_factor M
  have hdim : M.rank ≤ r := hr ▸ h
  let e : Fin M.rank ↪ Fin r := ⟨Fin.castLE hdim, Fin.castLE_injective hdim⟩
  let L' : Matrix V (Fin r) F := fun v i => if he : ∃ j, e j = i then L v he.choose else 0
  let R' : Matrix (Fin r) V F := fun i v => if he : ∃ j, e j = i then R he.choose v else 0
  have hf : L' * R' = M := by
    ext v w
    rw [← hLR, Matrix.mul_apply, Matrix.mul_apply]
    let S : Finset (Fin r) := Finset.univ.image e
    calc
      (∑ i : Fin r, L' v i * R' i w) = ∑ i ∈ S, L' v i * R' i w := by
        symm
        apply Finset.sum_subset (Finset.subset_univ S)
        intro i _ hi
        have h : ¬ ∃ j, e j = i := fun ⟨j, hj⟩ => hi (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩)
        simp [L', h]
      _ = ∑ j : Fin M.rank, L v j * R j w := by
        rw [Finset.sum_image (fun _ _ _ _ he => e.injective he)]
        apply Finset.sum_congr rfl
        intro i _
        have he : ∃ j, e j = e i := ⟨i, rfl⟩
        have hs : he.choose = i := e.injective he.choose_spec
        simp [L', R']
  apply antiflag_map_of_fitting_factor (L := L') (R := R')
  simpa only [hf] using hm

variable [Finite F]

private theorem antiflag_minrank_le : haemersMinrank F (antiflagGraph F r) ≤ r := by
  let L : Matrix (Antiflag F r) (Fin r) F := fun a i => a.val.1.rep i
  let R : Matrix (Fin r) (Antiflag F r) F := fun i a => a.val.2.rep i
  have hM : MatrixFits (antiflagGraph F r) (L * R) := by
    refine ⟨fun a => a.property, fun a b hne hno => ?_⟩
    have h : incident a.val.1 b.val.2 ∧ incident b.val.1 a.val.2 := by
      classical
      exact not_not.mp (fun he => hno ⟨hne, he⟩)
    exact h.1
  exact (minrank_le_matrixRank hM).trans <|
    (Matrix.rank_mul_le_left L R).trans (by simpa using Matrix.rank_le_card_width L)

private theorem antiflag_indep_ge : r ≤ indepNumber (antiflagGraph F r) := by
  classical
  let e (i : Fin r) : Fin r → F := Pi.single i 1
  have hne (i : Fin r) : e i ≠ 0 := by
    intro h
    have hi := congrFun h i
    simp [e] at hi
  have hdot (i j : Fin r) : e i ⬝ᵥ e j = if i = j then 1 else 0 := by
    rw [show e i = Pi.single i 1 by rfl, single_dotProduct]
    by_cases h : i = j
    · subst j
      simp [e]
    · simp [e, h]
  let f (i : Fin r) : Antiflag F r :=
    ⟨(Projectivization.mk F _ (hne i), Projectivization.mk F _ (hne i)), by
      intro h
      have he := (incident_mk (hne i) (hne i)).mp h
      simp only [hdot, if_true] at he
      exact one_ne_zero he⟩
  have hcross {i j : Fin r} (hij : i ≠ j) : incident (f i).val.1 (f j).val.2 :=
    (incident_mk (hne i) (hne j)).mpr (by simp [hdot, hij])
  have hinj : Function.Injective f := by
    intro i j h
    by_contra hij
    have hi := hcross hij
    rw [← h] at hi
    exact (f i).property hi
  apply le_indepNumber_iff.2
  refine ⟨Finset.univ.image f, ?_, by simp [Finset.card_image_of_injective _ hinj]⟩
  intro x hx y hy h
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
  have hij : i ≠ j := fun he => h.1 (congrArg f he)
  exact h.2 ⟨hcross hij, hcross hij.symm⟩

/-- Independence number, capacity, and Haemers minrank all equal the dimension. -/
theorem antiflag_exact_parameters :
    indepNumber (antiflagGraph F r) = r ∧
      shannonCapacity (antiflagGraph F r) = r ∧
      haemersMinrank F (antiflagGraph F r) = r := by
  have h₁ : r ≤ indepNumber (antiflagGraph F r) := antiflag_indep_ge
  have h₂ := le_shannonCapacity (antiflagGraph F r)
  have h₃ := capacity_le_haemers F (antiflagGraph F r)
  have h₄ : haemersMinrank F (antiflagGraph F r) ≤ r := antiflag_minrank_le
  have h₁' : (r : ℝ) ≤ indepNumber (antiflagGraph F r) := Nat.cast_le.mpr h₁
  have h₄' : (haemersMinrank F (antiflagGraph F r) : ℝ) ≤ r := Nat.cast_le.mpr h₄
  exact ⟨h₁.antisymm' (Nat.cast_le.mp (h₂.trans (h₃.trans h₄'))),
    (h₃.trans h₄').antisymm (h₁'.trans h₂),
    h₄.antisymm (Nat.cast_le.mp (h₁'.trans (h₂.trans h₃)))⟩

end InfoTheory.PaperProofs.ShannonUnionProductAntiflag
