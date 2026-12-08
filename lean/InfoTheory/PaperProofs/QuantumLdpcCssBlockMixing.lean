import InfoTheory.Known.Coding
import InfoTheory.PaperProofs.QuantumLdpcCssTransport
import InfoTheory.Solutions.QuantumLdpcRateDistanceSupport.ScalarOrbit
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.Trace.Basic

/-!
# Reciprocal scalar mixing for binary CSS codes

The two sectors use trace-dual bases of a binary extension field. Multiplying each
block by a unit in one sector and its reciprocal in the other preserves CSS
commutation. The existing exact-support and scalar orbit counts then give a finite
distance criterion in the frozen matrix model.
-/

open scoped BigOperators Matrix

namespace InfoTheory.PaperProofs.QuantumLdpcCssBlockMixing

open InfoTheory.Problems.QuantumLdpcRateDistance
open InfoTheory.PaperProofs.QuantumLdpcCssTransport
open InfoTheory.Solutions.QuantumLdpcRateDistanceSupport

noncomputable section

variable {B m : ℕ} {K : Type*} [Field K] [Algebra (ZMod 2) K]

/-- Interpret consecutive binary blocks in a common field basis. -/
def blockCoordinates (b : Module.Basis (Fin m) (ZMod 2) K) :
    (Fin (B * m) → ZMod 2) ≃ₗ[ZMod 2] (Fin B → K) where
  toFun v i := b.equivFun.symm (fun j => v (finProdFinEquiv (i, j)))
  invFun u t := b.equivFun (u (finProdFinEquiv.symm t).1) (finProdFinEquiv.symm t).2
  left_inv v := by
    funext t
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective t
    simp only [Equiv.symm_apply_apply, LinearEquiv.apply_symm_apply]
  right_inv u := by
    funext i
    simp
  map_add' v w := by
    funext i
    exact b.equivFun.symm.map_add _ _
  map_smul' c v := by
    funext i
    exact b.equivFun.symm.map_smul c _

private def scaleLinear (a : Fin B → Kˣ) : (Fin B → K) →ₗ[ZMod 2] (Fin B → K) where
  toFun := scaleBlocks a
  map_add' x y := by ext i; simp [scaleBlocks, mul_add]
  map_smul' c x := by ext i; simp [scaleBlocks, Algebra.smul_def, mul_left_comm]

/-- Binary matrix of blockwise scalar multiplication in the indicated basis. -/
def scalarMatrix (b : Module.Basis (Fin m) (ZMod 2) K) (a : Fin B → Kˣ) :
    Matrix (Fin (B * m)) (Fin (B * m)) (ZMod 2) :=
  LinearMap.toMatrix' ((blockCoordinates b).symm.toLinearMap ∘ₗ scaleLinear a ∘ₗ
    (blockCoordinates b).toLinearMap)

@[simp] theorem blockCoordinates_scalarMatrix_mulVec
    (b : Module.Basis (Fin m) (ZMod 2) K) (a : Fin B → Kˣ)
    (v : Fin (B * m) → ZMod 2) :
    blockCoordinates b (scalarMatrix b a *ᵥ v) = scaleBlocks a (blockCoordinates b v) := by
  simp [scalarMatrix, scaleLinear]

private theorem scalarMatrix_zero_of_ne_block
    (b : Module.Basis (Fin m) (ZMod 2) K) (a : Fin B → Kˣ) (t u : Fin (B * m))
    (h : (finProdFinEquiv.symm t).1 ≠ (finProdFinEquiv.symm u).1) :
    scalarMatrix b a t u = 0 := by
  classical
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective t
  obtain ⟨⟨i', j'⟩, rfl⟩ := finProdFinEquiv.surjective u
  have hij : i ≠ i' := by simpa using h
  let v : Fin (B * m) → ZMod 2 := Pi.single (finProdFinEquiv (i', j')) 1
  have hz : (fun k : Fin m => v (finProdFinEquiv (i, k))) = 0 := by
    funext k
    dsimp only [v]
    rw [Pi.single_eq_of_ne]
    · rfl
    intro he
    have hp : (i, k) = (i', j') := finProdFinEquiv.injective he
    exact hij (congrArg Prod.fst hp)
  rw [scalarMatrix, LinearMap.toMatrix'_apply]
  change b.equivFun
    (scaleBlocks a (blockCoordinates b v) (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1)
    (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2 = 0
  simp only [Equiv.symm_apply_apply]
  change b.equivFun ((a i : K) * b.equivFun.symm (fun k => v (finProdFinEquiv (i, k)))) j = 0
  rw [hz]
  simp

private theorem block_card (i : Fin B) :
    (Finset.univ.filter fun t : Fin (B * m) => (finProdFinEquiv.symm t).1 = i).card ≤ m := by
  classical
  refine (Finset.card_le_card_of_injOn (fun t => (finProdFinEquiv.symm t).2)
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _) ?_).trans_eq (by simp)
  intro t ht u hu h
  apply finProdFinEquiv.symm.injective
  exact Prod.ext ((Finset.mem_filter.mp ht).2.trans (Finset.mem_filter.mp hu).2.symm) h

section Trace

variable [FiniteDimensional (ZMod 2) K] [Algebra.IsSeparable (ZMod 2) K]

private theorem trace_eq_dot (b : Module.Basis (Fin m) (ZMod 2) K) (x z : K) :
    Algebra.trace (ZMod 2) K (x * z) =
      ∑ j, b.equivFun x j * b.traceDual.equivFun z j := by
  have hz : ∑ j, b.traceDual.equivFun z j • b.traceDual j = z := b.traceDual.sum_equivFun z
  conv_lhs =>
    rw [← Algebra.traceForm_apply, ← hz]
  simp only [map_sum, map_smul, smul_eq_mul, Module.Basis.equivFun_apply,
    Module.Basis.traceDual_repr_apply]
  congr 1
  funext j
  have hj := b.traceDual.traceDual_repr_apply x j
  rw [Module.Basis.traceDual_traceDual] at hj
  rw [← hj, mul_comm]

private theorem dot_eq_block_trace (b : Module.Basis (Fin m) (ZMod 2) K)
    (x z : Fin (B * m) → ZMod 2) :
    x ⬝ᵥ z = ∑ i, Algebra.trace (ZMod 2) K
      (blockCoordinates b x i * blockCoordinates b.traceDual z i) := by
  unfold dotProduct
  rw [← finProdFinEquiv.sum_comp (fun t => x t * z t), Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [trace_eq_dot b]
  change _ = ∑ j, b.equivFun (b.equivFun.symm (fun k => x (finProdFinEquiv (i, k)))) j *
    b.traceDual.equivFun (b.traceDual.equivFun.symm (fun k => z (finProdFinEquiv (i, k)))) j
  simp only [LinearEquiv.apply_symm_apply]

/-- Reciprocal scalar matrices in trace-dual bases have inverse transpose pairing. -/
theorem scalarMatrix_mul_reciprocal_transpose (b : Module.Basis (Fin m) (ZMod 2) K)
    (a : Fin B → Kˣ) :
    scalarMatrix b a * (scalarMatrix b.traceDual fun i => (a i)⁻¹)ᵀ = 1 := by
  let P := scalarMatrix b a
  let Q := scalarMatrix b.traceDual fun i => (a i)⁻¹
  have h (x z : Fin (B * m) → ZMod 2) : (P *ᵥ x) ⬝ᵥ (Q *ᵥ z) = x ⬝ᵥ z := by
    rw [dot_eq_block_trace b, dot_eq_block_trace b x z]
    dsimp only [P, Q]
    simp only [blockCoordinates_scalarMatrix_mulVec, scaleBlocks]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    rw [mul_mul_mul_comm, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
  have hPQ : Pᵀ * Q = 1 := by
    ext i j
    have he := h (Pi.single i 1) (Pi.single j 1)
    rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec] at he
    simpa [Matrix.mulVec_single_one, Matrix.one_apply, Pi.single_apply, eq_comm] using he
  have hQP : Qᵀ * P = 1 := by
    simpa using congrArg Matrix.transpose hPQ
  exact mul_eq_one_comm.mp hQP

end Trace

omit [Algebra (ZMod 2) K] in
open Classical in
/-- Number of scalar exclusions is bounded in terms of the low-block-weight
stabilizers and the outer pure logical block distance. -/
theorem scalarExclusionCount_logical_le [Fintype K]
    (tests : Finset (Fin B → K)) (normalizer stabilizer : AddSubgroup (Fin B → K))
    {D : ℕ} (hD : 0 < D)
    (hshort : ∀ u ∈ normalizer, (blockSupport u).card < D → u ∈ stabilizer) :
    scalarExclusionCount tests (Finset.univ.filter fun u => u ∈ normalizer ∧ u ∉ stabilizer) ≤
      tests.card * ((Finset.univ.filter fun u => u ∈ stabilizer ∧
        (blockSupport u).card < D).card * Fintype.card K ^ (B + 1 - D)) := by
  let q := Fintype.card K
  let L := (Finset.univ.filter fun u => u ∈ stabilizer ∧ (blockSupport u).card < D).card
  unfold scalarExclusionCount
  change _ ≤ tests.card * (L * q ^ (B + 1 - D))
  rw [← Nat.nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro v _
  let J := blockSupport v
  let targets := (Finset.univ.filter fun u => u ∈ normalizer ∧ u ∉ stabilizer).filter
    fun u => blockSupport u = J
  rw [Fintype.card_fin]
  suffices targets.card * (q - 1) ^ (B - J.card) ≤ L * q ^ (B + 1 - D) by
    convert this using 3
    ext u
    simp [targets, J]
  by_cases hJ : J.card < D
  · suffices targets = ∅ by simp [this]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro u hu
    have ht : (u ∈ normalizer ∧ u ∉ stabilizer) ∧ blockSupport u = J := by
      simpa [targets] using hu
    exact ht.1.2 (hshort u ht.1.1 (ht.2 ▸ hJ))
  · have hjB : J.card ≤ B := by simpa using Finset.card_le_univ J
    have hcount : targets.card ≤ q ^ (J.card + 1 - D) * L := by
      apply le_trans _ (exactSupportNormalizers_card_le normalizer stabilizer J D hD hshort)
      apply Finset.card_le_card
      intro u hu
      have ht : (u ∈ normalizer ∧ u ∉ stabilizer) ∧ blockSupport u = J := by
        simpa [targets] using hu
      simpa using And.intro ht.1.1 ht.2
    calc
      targets.card * (q - 1) ^ (B - J.card)
          ≤ (q ^ (J.card + 1 - D) * L) * q ^ (B - J.card) :=
        Nat.mul_le_mul hcount (Nat.pow_le_pow_left (Nat.sub_le q 1) _)
      _ = L * q ^ (B + 1 - D) := by
        rw [mul_comm (q ^ _ ) L, mul_assoc, ← pow_add]
        congr 2
        omega

/-- Read a binary subspace in the given field coordinates, retaining its additive
structure. Field-linearity of the original subspace is unnecessary. -/
def blockSpace (b : Module.Basis (Fin m) (ZMod 2) K)
    (V : Submodule (ZMod 2) (Fin (B * m) → ZMod 2)) : AddSubgroup (Fin B → K) :=
  (V.comap (blockCoordinates b).symm.toLinearMap).toAddSubgroup

@[simp] theorem blockCoordinates_mem_blockSpace (b : Module.Basis (Fin m) (ZMod 2) K)
    (V : Submodule (ZMod 2) (Fin (B * m) → ZMod 2)) (v : Fin (B * m) → ZMod 2) :
    blockCoordinates b v ∈ blockSpace b V ↔ v ∈ V := by
  change (blockCoordinates b).symm (blockCoordinates b v) ∈ V ↔ v ∈ V
  rw [LinearEquiv.symm_apply_apply]

/-- Binary words of weight strictly below a target distance. -/
def lightBinaryWords (n d : ℕ) : Finset (Fin n → ZMod 2) :=
  Finset.univ.filter fun u => binWeight u < d

open Classical in
/-- The low-block-weight vectors of a binary subspace, in field coordinates. -/
def shortBlockWords [Fintype K] (b : Module.Basis (Fin m) (ZMod 2) K)
    (V : Submodule (ZMod 2) (Fin (B * m) → ZMod 2)) (D : ℕ) : Finset (Fin B → K) :=
  Finset.univ.filter fun u => u ∈ blockSpace b V ∧ (blockSupport u).card < D

/-- The strict binary ball has the exact binomial volume, including radius zero. -/
theorem card_lightBinaryWords (n d : ℕ) :
    (lightBinaryWords n d).card = ∑ i ∈ Finset.range d, n.choose i := by
  classical
  cases d with
  | zero => simp [lightBinaryWords]
  | succ r =>
    let e : (Fin n → ZMod 2) ≃ (Fin n → Fin 2) :=
      Equiv.piCongrRight fun _ => (ZMod.finEquiv 2).symm.toEquiv
    have hweight (v : Fin n → ZMod 2) :
        InfoTheory.hammingDistVec 0 (e v) = binWeight v := by
      unfold InfoTheory.hammingDistVec binWeight
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change (0 : Fin 2) ≠ (ZMod.finEquiv 2).symm (v i) ↔ v i ≠ 0
      rw [ne_comm]
      exact (ZMod.finEquiv 2).symm.injective.ne_iff
    have hmap : (lightBinaryWords n (r + 1)).map e.toEmbedding =
        InfoTheory.Known.hammingBall (0 : Fin n → Fin 2) r := by
      ext u
      obtain ⟨v, rfl⟩ := e.surjective u
      simp [lightBinaryWords, InfoTheory.Known.hammingBall, hweight]
    rw [← Finset.card_map e.toEmbedding, hmap, InfoTheory.Known.card_hammingBall]
    simp

/-- The binary entropy estimate for the strict ball used in the finite criterion. -/
theorem lightBinaryWords_mul_exp_le_one {δ : ℝ} (hδ : 0 < δ) (hhalf : δ ≤ 1 / 2)
    {n d : ℕ} (hd : ((d - 1 : ℕ) : ℝ) ≤ δ * n) :
    ((lightBinaryWords n d).card : ℝ) *
        Real.exp (n * (δ * Real.log δ + (1 - δ) * Real.log (1 - δ))) ≤ 1 := by
  cases d with
  | zero => simp [card_lightBinaryWords]
  | succ r =>
    rw [card_lightBinaryWords, Nat.cast_sum]
    exact InfoTheory.Known.sum_choose_mul_exp_le_one hδ hhalf n r (by simpa using hd)

/-- An extension-field basis exists for every positive binary block size. -/
def binaryExtensionBasis {m : ℕ} (hm : 0 < m) : Module.Basis (Fin m) (ZMod 2) (GaloisField 2 m) :=
  Module.finBasisOfFinrankEq _ _ (GaloisField.finrank 2 hm.ne')

/-- Any field with a binary basis indexed by `Fin m` has `2^m` elements. -/
theorem card_of_binary_basis [Fintype K] (b : Module.Basis (Fin m) (ZMod 2) K) :
    Fintype.card K = 2 ^ m := by
  simpa using Fintype.card_congr b.equivFun.toEquiv

variable [FiniteDimensional (ZMod 2) K] [Algebra.IsSeparable (ZMod 2) K]

open Classical in
/-- Finite distance amplification by reciprocal scalar mixing. The outer input has
pure logical block distances at least `DZ` and `DX` and at most `SZ` and `SX` short
stabilizers respectively. The explicit integer inequality ensures that one common
choice of scalars eliminates all binary logical operators below `d`. -/
theorem exists_css_of_block_distance [Fintype K] {mX mZ k w d DZ DX SZ SX : ℕ}
    (b : Module.Basis (Fin m) (ZMod 2) K)
    (Hx : Matrix (Fin mX) (Fin (B * m)) (ZMod 2))
    (Hz : Matrix (Fin mZ) (Fin (B * m)) (ZMod 2))
    (hcomm : ∀ i j, ∑ t, Hx i t * Hz j t = 0)
    (hxr : ∀ i, binWeight (fun t => Hx i t) ≤ w)
    (hxc : ∀ t, binWeight (fun i => Hx i t) ≤ w)
    (hzr : ∀ j, binWeight (fun t => Hz j t) ≤ w)
    (hzc : ∀ t, binWeight (fun j => Hz j t) ≤ w)
    (hk : k + Module.finrank (ZMod 2) (rowSpace Hx) +
      Module.finrank (ZMod 2) (rowSpace Hz) ≤ B * m)
    (hDZ : 0 < DZ) (hDX : 0 < DX)
    (hshortZ : ∀ u : Fin (B * m) → ZMod 2, Hx *ᵥ u = 0 →
      (blockSupport (blockCoordinates b u)).card < DZ → u ∈ rowSpace Hz)
    (hshortX : ∀ u : Fin (B * m) → ZMod 2, Hz *ᵥ u = 0 →
      (blockSupport (blockCoordinates b.traceDual u)).card < DX → u ∈ rowSpace Hx)
    (hSZ : (shortBlockWords b (rowSpace Hz) DZ).card ≤ SZ)
    (hSX : (shortBlockWords b.traceDual (rowSpace Hx) DX).card ≤ SX)
    (hcount : (lightBinaryWords (B * m) d).card *
      (SZ * Fintype.card K ^ (B + 1 - DZ) + SX * Fintype.card K ^ (B + 1 - DX)) <
        (Fintype.card K - 1) ^ B) :
    ExistsQLDPCCSSCode (B * m) k d (w * m) := by
  let q := Fintype.card K
  let light := lightBinaryWords (B * m) d
  let NZ := blockSpace b (LinearMap.ker Hx.mulVecLin)
  let NX := blockSpace b.traceDual (LinearMap.ker Hz.mulVecLin)
  let blocksZ := blockSpace b (rowSpace Hz)
  let blocksX := blockSpace b.traceDual (rowSpace Hx)
  let testZ := light.map (blockCoordinates b).toEquiv.toEmbedding
  let testX := light.map (blockCoordinates b.traceDual).toEquiv.toEmbedding
  let targetZ := Finset.univ.filter fun u => u ∈ NZ ∧ u ∉ blocksZ
  let targetX := Finset.univ.filter fun u => u ∈ NX ∧ u ∉ blocksX
  have hsZ : ∀ u ∈ NZ, (blockSupport u).card < DZ → u ∈ blocksZ := by
    intro u hu hs
    obtain ⟨v, rfl⟩ := (blockCoordinates b).surjective u
    exact (blockCoordinates_mem_blockSpace ..).mpr
      (hshortZ v ((blockCoordinates_mem_blockSpace ..).mp hu) hs)
  have hsX : ∀ u ∈ NX, (blockSupport u).card < DX → u ∈ blocksX := by
    intro u hu hs
    obtain ⟨v, rfl⟩ := (blockCoordinates b.traceDual).surjective u
    exact (blockCoordinates_mem_blockSpace ..).mpr
      (hshortX v ((blockCoordinates_mem_blockSpace ..).mp hu) hs)
  have hcZ : scalarExclusionCount testZ targetZ ≤ light.card * (SZ * q ^ (B + 1 - DZ)) := by
    refine (scalarExclusionCount_logical_le testZ NZ blocksZ hDZ hsZ).trans ?_
    rw [show testZ.card = light.card from Finset.card_map _]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hSZ)
  have hcX : scalarExclusionCount testX targetX ≤ light.card * (SX * q ^ (B + 1 - DX)) := by
    refine (scalarExclusionCount_logical_le testX NX blocksX hDX hsX).trans ?_
    rw [show testX.card = light.card from Finset.card_map _]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hSX)
  obtain ⟨a, haZ, haX⟩ := exists_reciprocal_scalars_avoiding testZ testX targetZ targetX (by
    rw [Fintype.card_fin]
    exact (Nat.add_le_add hcZ hcX).trans_lt (by rwa [← Nat.mul_add]))
  let P := scalarMatrix b a
  let Q := scalarMatrix b.traceDual fun i => (a i)⁻¹
  have hPQ : P * Qᵀ = 1 := scalarMatrix_mul_reciprocal_transpose b a
  have hQP : Q * Pᵀ = 1 := by
    simpa [P, Q] using congrArg Matrix.transpose hPQ
  let block (t : Fin (B * m)) := (finProdFinEquiv.symm t).1
  have hP t u (h : P t u ≠ 0) : block t = block u :=
    not_not.mp fun he => h (scalarMatrix_zero_of_ne_block b a t u he)
  have hQ t u (h : Q t u ≠ 0) : block t = block u :=
    not_not.mp fun he => h (scalarMatrix_zero_of_ne_block b.traceDual _ t u he)
  refine css_transport Hx Hz P Q hPQ hcomm hxr hxc hzr hzc hk
    (binWeight_row_le_of_blocks block block_card P hP)
    (binWeight_col_le_of_blocks block block_card P hP)
    (binWeight_row_le_of_blocks block block_card Q hQ)
    (binWeight_col_le_of_blocks block block_card Q hQ) ?_ ?_
  · intro u hu hnot
    by_contra! hlt
    have hback : P *ᵥ (u ᵥ* Q) = u := by
      rw [Matrix.mulVec_vecMul, hPQ, Matrix.one_mulVec]
    have ht : blockCoordinates b (u ᵥ* Q) ∈ testZ :=
      Finset.mem_map.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
    apply haZ _ ht
    rw [← blockCoordinates_scalarMatrix_mulVec, ← show P = scalarMatrix b a from rfl, hback]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (blockCoordinates_mem_blockSpace ..).mpr hu,
      fun hn => hnot ((blockCoordinates_mem_blockSpace ..).mp hn)⟩
  · intro u hu hnot
    by_contra! hlt
    have hback : Q *ᵥ (u ᵥ* P) = u := by
      rw [Matrix.mulVec_vecMul, hQP, Matrix.one_mulVec]
    have ht : blockCoordinates b.traceDual (u ᵥ* P) ∈ testX :=
      Finset.mem_map.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
    apply haX _ ht
    rw [← blockCoordinates_scalarMatrix_mulVec, ← show Q = scalarMatrix b.traceDual _ from rfl,
      hback]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (blockCoordinates_mem_blockSpace ..).mpr hu,
      fun hn => hnot ((blockCoordinates_mem_blockSpace ..).mp hn)⟩

end

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let ns : Name := `InfoTheory.PaperProofs.QuantumLdpcCssBlockMixing
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked := 0
  for (name, info) in env.constants.toList do
    if ns.isPrefixOf (Lean.privateToUserName name) && (info matches .thmInfo _) then
      let axioms ← Lean.collectAxioms name
      let extra := axioms.filter (!allowed.contains ·)
      unless extra.isEmpty do
        throwError "{name} depends on disallowed axioms: {extra}"
      checked := checked + 1
  if checked == 0 then
    throwError "The CSS block mixing axiom guard found no theorems."
  logInfo m!"CSS block mixing axiom guard passed for {checked} theorems."

end InfoTheory.PaperProofs.QuantumLdpcCssBlockMixing
