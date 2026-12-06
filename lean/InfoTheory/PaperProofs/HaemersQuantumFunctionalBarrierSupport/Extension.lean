import InfoTheory.PaperProofs.HaemersQuantumFunctionalBarrierSupport.Elimination
import Mathlib.FieldTheory.Finite.Extension

/-! Extending the coefficients preserves partition decompositions. A normalized
matrix over an extension of degree `b` descends with a factor of at most `b`. -/

namespace InfoTheory.PaperProofs.HaemersQuantumFunctionalBarrier

open WitsenhausenForestSubadditivity (MatrixFits haemersMinrank)
open scoped BigOperators

theorem cliqueFits_map {F K V : Type*} [Field F] [Field K] (f : F →+* K)
    {d : ℕ} {G : SimpleGraph V} {T : Tensor d V F} (hT : CliqueFits G T) :
    CliqueFits G (f ∘ T) := by
  refine ⟨fun v => (map_ne_zero f).mpr (hT.1 v), ?_⟩
  exact fun x hx => hT.2 x (fun he => hx (by simp [he]))

theorem partitionRank_map_le {F K V : Type*} [Field F] [Field K] [Fintype V]
    (f : F →+* K) {d : ℕ} (T : Tensor (d + 2) V F) :
    partitionRank (f ∘ T) ≤ partitionRank T := by
  obtain ⟨terms, h⟩ := hasPartitionDecomp_partitionRank T
  let mapped (i : Fin (partitionRank T)) : CutTerm (d + 1) V K :=
    ⟨(terms i).cut, (terms i).first_mem, (terms i).other,
      f ∘ (terms i).left, f ∘ (terms i).right,
      by intro x y he; exact congrArg f ((terms i).left_dep he),
      by intro x y he; exact congrArg f ((terms i).right_dep he)⟩
  apply Nat.sInf_le (s := {r | HasPartitionDecomp (f ∘ T) r})
  refine ⟨mapped, fun x => ?_⟩
  simp [Function.comp_apply, h x, map_sum, CutTerm.eval, mapped]

theorem minrank_le_extension_degree_mul {F K V : Type*} [Field F] [Field K]
    [Algebra F K] [FiniteDimensional F K] [Fintype V] (G : SimpleGraph V) :
    haemersMinrank F G ≤ Module.finrank F K * haemersMinrank K G := by
  classical
  obtain ⟨A, hA, hr⟩ := matrixFits_minrank (F := K) G
  obtain ⟨L, R, hLR⟩ := matrix_rank_factor A
  obtain ⟨tau, _, htau⟩ := LinearMap.exists_extend_of_notMem
    (0 : (⊥ : Submodule F K) →ₗ[F] F) (v := 1) (by simp) 1
  let b := Module.finBasis F K
  let I := Fin A.rank × Fin (Module.finrank F K)
  let left (v : V) (i : Fin A.rank) : K := (A v v)⁻¹ * L v i
  let P : Matrix V I F := fun v i => b.repr (left v i.1) i.2
  let Q : Matrix I V F := fun i w => tau (b i.2 * R i.1 w)
  let B : Matrix V V F := P * Q
  have he (v w : V) : B v w = tau ((A v v)⁻¹ * A v w) := by
    calc
      B v w = ∑ i : Fin A.rank, ∑ j : Fin (Module.finrank F K),
          b.repr (left v i) j * tau (b j * R i w) := by
        change (P * Q) v w = _
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
      _ = ∑ i : Fin A.rank, tau (left v i * R i w) := by
        apply Finset.sum_congr rfl
        intro i _
        conv_rhs => rw [← b.sum_repr (left v i), Finset.sum_mul, map_sum]
        simp only [Algebra.smul_mul_assoc, map_smul, smul_eq_mul]
      _ = tau ((A v v)⁻¹ * A v w) := by
        rw [← map_sum, show A v w = ∑ i, L v i * R i w from
          (congrArg (fun M : Matrix V V K => M v w) hLR).symm, Finset.mul_sum]
        simp only [left, mul_assoc]
  have hB : MatrixFits G B := by
    refine ⟨fun v => ?_, fun v w hne hbad => ?_⟩
    · rw [he, inv_mul_cancel₀ (hA.1 v), htau]
      exact one_ne_zero
    · simp [he, hA.2 _ _ hne hbad]
  apply (minrank_le_matrixRank hB).trans
  calc
    B.rank ≤ Fintype.card I :=
      (Matrix.rank_mul_le_left P Q).trans (Matrix.rank_le_card_width P)
    _ = _ := by simp [I, hr, mul_comm]

theorem exists_finiteFieldExtension (F : Type*) [Field F] [Fintype F]
    {b : ℕ} (hb : 0 < b) :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : Algebra F K),
      Module.finrank F K = b ∧ Fintype.card K = Fintype.card F ^ b := by
  let p := ringChar F
  let : Fact p.Prime := ⟨CharP.prime_ringChar F⟩
  let : NeZero b := ⟨hb.ne'⟩
  let K := FiniteField.Extension F p b
  let : Fintype K := Fintype.ofFinite K
  exact ⟨K, inferInstance, inferInstance, inferInstance,
    FiniteField.finrank_extension F p b, by
      simpa only [Fintype.card_eq_nat_card] using FiniteField.natCard_extension F p b⟩

/-- A chosen extension of positive degree with enough scalars gives the
finite-field descent bound. -/
theorem minrank_le_degree_mul_partitionRank {F V : Type*} [Field F] [Fintype F]
    [Fintype V] {b d : ℕ} (hb : 0 < b) (hsize : Fintype.card V < Fintype.card F ^ b)
    {G : SimpleGraph V} {T : Tensor (d + 2) V F} (hT : CliqueFits G T) :
    haemersMinrank F G ≤ b * partitionRank T := by
  obtain ⟨K, hField, hFintype, hAlgebra, hdeg, hcard⟩ := exists_finiteFieldExtension F hb
  let : Field K := hField
  let : Fintype K := hFintype
  let : Algebra F K := hAlgebra
  let : FiniteDimensional F K := .of_finite
  have hlarge : EnoughScalars K (Fintype.card V) := enoughScalars_finite (hcard ▸ hsize)
  have hdescent := minrank_le_extension_degree_mul (F := F) (K := K) G
  rw [show Module.finrank F K = b from hdeg] at hdescent
  exact hdescent.trans (Nat.mul_le_mul_left b
    ((minrank_le_partitionRank hlarge (cliqueFits_map (algebraMap F K) hT)).trans
      (partitionRank_map_le (algebraMap F K) T)))

end InfoTheory.PaperProofs.HaemersQuantumFunctionalBarrier
