import InfoTheory.Problems.QuantumLdpcRateDistance
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# CSS-preserving sparse changes of basis (support for `quantum-ldpc-rate-distance`)

This file formalizes the "final randomization" glue step of the AEL-type construction
recorded in `attempts/quantum-ldpc-rate-distance/` (CSS Gilbert–Varshamov for qLDPC codes),
stated directly against the frozen predicate `ExistsQLDPCCSSCode`.

Given a CSS pair `(Hx, Hz)` on `n` bits and square matrices `P, Q` with `P * Qᵀ = 1`
(so `Q = P⁻ᵀ`), the transported pair is `(Hx * P, Hz * Q)`.

* `css_transport`: the transported pair commutes, has the **same** ranks (hence the same `k`),
  has row and column weights at most `w * m` when every row and column of `P` and `Q` has
  weight at most `m`, and its CSS distance is at least `d'` as soon as every old pure
  logical, mapped by `u ↦ u ᵥ* Q` (Z sector) or `u ↦ u ᵥ* P` (X sector), has weight
  at least `d'`. The new logical classes are exactly these images
  (`zLogical_transport_iff`, `xLogical_transport_iff`).
* `exists_good_transport`: the finite union bound over an ensemble of such pairs: if the
  number of (old logical, ensemble member) pairs in which the image is light is smaller
  than the ensemble, some member yields `ExistsQLDPCCSSCode n k d' (w * m)`.
* `binWeight_row_le_of_blocks`, `binWeight_col_le_of_blocks`: a block-diagonal matrix with
  blocks of size at most `m` (e.g. independent `GL_m(𝔽₂)` blocks, or multiplication by field
  scalars in `𝔽_{2^m}` written in a binary basis) satisfies the weight hypothesis.
* `ExistsQLDPCCSSCode.mono`: monotonicity in `k`, `d`, `w`.
-/

open scoped BigOperators Matrix

namespace InfoTheory.PaperProofs.QuantumLdpcCssTransport

open InfoTheory.Problems.QuantumLdpcRateDistance

/-! ### Weights of matrix products -/

theorem binWeight_le_of_subset {n : ℕ} {v : Fin n → ZMod 2} {S : Finset (Fin n)}
    (h : ∀ t, v t ≠ 0 → t ∈ S) : binWeight v ≤ S.card := by
  unfold binWeight
  exact Finset.card_le_card fun t ht => h t (Finset.mem_filter.mp ht).2

/-- Row `i` of `A * B` has weight at most `wt(row i of A) · m` if all rows of `B` have
weight at most `m`. -/
theorem binWeight_row_mul_le {a b c m : ℕ} (A : Matrix (Fin a) (Fin b) (ZMod 2))
    (B : Matrix (Fin b) (Fin c) (ZMod 2)) (hB : ∀ t, binWeight (fun u => B t u) ≤ m)
    (i : Fin a) :
    binWeight (fun u => (A * B) i u) ≤ binWeight (fun t => A i t) * m := by
  classical
  let S := Finset.univ.filter fun t : Fin b => A i t ≠ 0
  let T := S.biUnion fun t => Finset.univ.filter fun u : Fin c => B t u ≠ 0
  have hsub : ∀ u, (A * B) i u ≠ 0 → u ∈ T := by
    intro u hu
    rw [Matrix.mul_apply] at hu
    obtain ⟨t, -, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
    refine Finset.mem_biUnion.mpr ⟨t, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, left_ne_zero_of_mul ht⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, right_ne_zero_of_mul ht⟩
  refine (binWeight_le_of_subset hsub).trans ?_
  refine (Finset.card_biUnion_le).trans ?_
  calc ∑ t ∈ S, (Finset.univ.filter fun u : Fin c => B t u ≠ 0).card
      ≤ ∑ _t ∈ S, m := Finset.sum_le_sum fun t _ => hB t
    _ = binWeight (fun t => A i t) * m := by
      rw [Finset.sum_const, smul_eq_mul]; rfl

/-- Column `u` of `A * B` has weight at most `wt(column u of B) · w` if all columns of `A`
have weight at most `w`. -/
theorem binWeight_col_mul_le {a b c w : ℕ} (A : Matrix (Fin a) (Fin b) (ZMod 2))
    (B : Matrix (Fin b) (Fin c) (ZMod 2)) (hA : ∀ t, binWeight (fun i => A i t) ≤ w)
    (u : Fin c) :
    binWeight (fun i => (A * B) i u) ≤ binWeight (fun t => B t u) * w := by
  classical
  let S := Finset.univ.filter fun t : Fin b => B t u ≠ 0
  let T := S.biUnion fun t => Finset.univ.filter fun i : Fin a => A i t ≠ 0
  have hsub : ∀ i, (A * B) i u ≠ 0 → i ∈ T := by
    intro i hi
    rw [Matrix.mul_apply] at hi
    obtain ⟨t, -, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
    refine Finset.mem_biUnion.mpr ⟨t, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, right_ne_zero_of_mul ht⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, left_ne_zero_of_mul ht⟩
  refine (binWeight_le_of_subset hsub).trans ?_
  refine (Finset.card_biUnion_le).trans ?_
  calc ∑ t ∈ S, (Finset.univ.filter fun i : Fin a => A i t ≠ 0).card
      ≤ ∑ _t ∈ S, w := Finset.sum_le_sum fun t _ => hA t
    _ = binWeight (fun t => B t u) * w := by
      rw [Finset.sum_const, smul_eq_mul]; rfl

/-! ### Block-diagonal matrices -/

/-- A matrix whose nonzero entries stay inside blocks of size at most `m` has row weight
at most `m`. -/
theorem binWeight_row_le_of_blocks {n b m : ℕ} (blk : Fin n → Fin b)
    (hblk : ∀ j, (Finset.univ.filter fun t => blk t = j).card ≤ m)
    (P : Matrix (Fin n) (Fin n) (ZMod 2)) (hP : ∀ t u, P t u ≠ 0 → blk t = blk u)
    (t : Fin n) : binWeight (fun u => P t u) ≤ m := by
  classical
  refine (binWeight_le_of_subset (S := Finset.univ.filter fun u => blk u = blk t)
    fun u hu => ?_).trans (hblk _)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hP t u hu).symm⟩

/-- Column version of `binWeight_row_le_of_blocks`. -/
theorem binWeight_col_le_of_blocks {n b m : ℕ} (blk : Fin n → Fin b)
    (hblk : ∀ j, (Finset.univ.filter fun t => blk t = j).card ≤ m)
    (P : Matrix (Fin n) (Fin n) (ZMod 2)) (hP : ∀ t u, P t u ≠ 0 → blk t = blk u)
    (u : Fin n) : binWeight (fun t => P t u) ≤ m := by
  classical
  refine (binWeight_le_of_subset (S := Finset.univ.filter fun t => blk t = blk u)
    fun t ht => ?_).trans (hblk _)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP t u ht⟩

/-! ### Row spaces and kernels under the transport -/

theorem rowSpace_mul {mR n : ℕ} (H : Matrix (Fin mR) (Fin n) (ZMod 2))
    (P : Matrix (Fin n) (Fin n) (ZMod 2)) :
    rowSpace (H * P) = (rowSpace H).map P.vecMulLinear := by
  unfold rowSpace
  rw [Submodule.map_span]
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨fun t => H i t, ⟨i, rfl⟩, ?_⟩
    funext u
    simp [Matrix.vecMul, dotProduct, Matrix.mul_apply]
  · rintro ⟨s, ⟨i, rfl⟩, rfl⟩
    refine ⟨i, ?_⟩
    funext u
    simp [Matrix.vecMul, dotProduct, Matrix.mul_apply]

theorem vecMul_injective_of_mul_eq_one {n : ℕ} {P Q : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hPQ : P * Qᵀ = 1) : Function.Injective (fun v : Fin n → ZMod 2 => v ᵥ* P) := by
  intro x y hxy
  have := congrArg (fun v => v ᵥ* Qᵀ) hxy
  simpa [Matrix.vecMul_vecMul, hPQ] using this

theorem finrank_rowSpace_mul {mR n : ℕ} (H : Matrix (Fin mR) (Fin n) (ZMod 2))
    {P Q : Matrix (Fin n) (Fin n) (ZMod 2)} (hPQ : P * Qᵀ = 1) :
    Module.finrank (ZMod 2) (rowSpace (H * P)) = Module.finrank (ZMod 2) (rowSpace H) := by
  rw [rowSpace_mul]
  exact (Submodule.equivMapOfInjective P.vecMulLinear
    (vecMul_injective_of_mul_eq_one hPQ) (rowSpace H)).finrank_eq.symm

theorem ker_iff_mulVec {mR n : ℕ} (H : Matrix (Fin mR) (Fin n) (ZMod 2)) (v : Fin n → ZMod 2) :
    (∀ i : Fin mR, ∑ t : Fin n, H i t * v t = 0) ↔ H *ᵥ v = 0 := by
  constructor
  · intro h; funext i; exact h i
  · intro h i; exact congrFun h i

/-- The new Z-type logical operators are exactly the images `u ᵥ* Q` of the old ones. -/
theorem zLogical_transport_iff {mX mZ n : ℕ} (Hx : Matrix (Fin mX) (Fin n) (ZMod 2))
    (Hz : Matrix (Fin mZ) (Fin n) (ZMod 2)) {P Q : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hPQ : P * Qᵀ = 1) (v : Fin n → ZMod 2) :
    ((Hx * P) *ᵥ v = 0 ∧ v ∉ rowSpace (Hz * Q)) ↔
      (Hx *ᵥ (P *ᵥ v) = 0 ∧ P *ᵥ v ∉ rowSpace Hz) := by
  have hQP : Qᵀ * P = 1 := mul_eq_one_comm.mp hPQ
  have hv : (P *ᵥ v) ᵥ* Q = v := by
    rw [← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hQP, Matrix.one_mulVec]
  rw [Matrix.mulVec_mulVec, rowSpace_mul]
  refine and_congr Iff.rfl (not_congr ⟨?_, ?_⟩)
  · rintro ⟨r, hr, hrv⟩
    have : P *ᵥ v = r := by
      rw [← hrv]
      change P *ᵥ (r ᵥ* Q) = r
      rw [← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hPQ, Matrix.one_mulVec]
    exact this ▸ hr
  · intro h
    exact ⟨P *ᵥ v, h, hv⟩

/-- The new X-type logical operators are exactly the images `u ᵥ* P` of the old ones. -/
theorem xLogical_transport_iff {mX mZ n : ℕ} (Hx : Matrix (Fin mX) (Fin n) (ZMod 2))
    (Hz : Matrix (Fin mZ) (Fin n) (ZMod 2)) {P Q : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hPQ : P * Qᵀ = 1) (v : Fin n → ZMod 2) :
    ((Hz * Q) *ᵥ v = 0 ∧ v ∉ rowSpace (Hx * P)) ↔
      (Hz *ᵥ (Q *ᵥ v) = 0 ∧ Q *ᵥ v ∉ rowSpace Hx) := by
  have hQP' : Q * Pᵀ = 1 := by
    have : (P * Qᵀ)ᵀ = 1 := by rw [hPQ, Matrix.transpose_one]
    simpa [Matrix.transpose_mul] using this
  have h2 : Pᵀ * Q = 1 := mul_eq_one_comm.mp hQP'
  have hv : (Q *ᵥ v) ᵥ* P = v := by
    rw [← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, h2, Matrix.one_mulVec]
  rw [Matrix.mulVec_mulVec, rowSpace_mul]
  refine and_congr Iff.rfl (not_congr ⟨?_, ?_⟩)
  · rintro ⟨r, hr, hrv⟩
    have : Q *ᵥ v = r := by
      rw [← hrv]
      change Q *ᵥ (r ᵥ* P) = r
      rw [← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hQP', Matrix.one_mulVec]
    exact this ▸ hr
  · intro h
    exact ⟨Q *ᵥ v, h, hv⟩

/-! ### The transport theorem -/

/-- **CSS transport.** A sparse CSS-preserving change of basis `(Hx, Hz) ↦ (Hx P, Hz Q)`
with `P Qᵀ = 1` keeps commutation and `k`, multiplies the LDPC weight by at most `m`, and
gives CSS distance `d'` whenever all transported old logicals have weight `≥ d'`. -/
theorem css_transport {n mX mZ k w m d' : ℕ}
    (Hx : Matrix (Fin mX) (Fin n) (ZMod 2)) (Hz : Matrix (Fin mZ) (Fin n) (ZMod 2))
    (P Q : Matrix (Fin n) (Fin n) (ZMod 2)) (hPQ : P * Qᵀ = 1)
    (hcomm : ∀ (i : Fin mX) (j : Fin mZ), ∑ t : Fin n, Hx i t * Hz j t = 0)
    (hxr : ∀ i : Fin mX, binWeight (fun t : Fin n => Hx i t) ≤ w)
    (hxc : ∀ t : Fin n, binWeight (fun i : Fin mX => Hx i t) ≤ w)
    (hzr : ∀ j : Fin mZ, binWeight (fun t : Fin n => Hz j t) ≤ w)
    (hzc : ∀ t : Fin n, binWeight (fun j : Fin mZ => Hz j t) ≤ w)
    (hk : k + Module.finrank (ZMod 2) (rowSpace Hx) + Module.finrank (ZMod 2) (rowSpace Hz) ≤ n)
    (hPr : ∀ t, binWeight (fun u => P t u) ≤ m) (hPc : ∀ u, binWeight (fun t => P t u) ≤ m)
    (hQr : ∀ t, binWeight (fun u => Q t u) ≤ m) (hQc : ∀ u, binWeight (fun t => Q t u) ≤ m)
    (hZ : ∀ u : Fin n → ZMod 2, Hx *ᵥ u = 0 → u ∉ rowSpace Hz → d' ≤ binWeight (u ᵥ* Q))
    (hX : ∀ u : Fin n → ZMod 2, Hz *ᵥ u = 0 → u ∉ rowSpace Hx → d' ≤ binWeight (u ᵥ* P)) :
    ExistsQLDPCCSSCode n k d' (w * m) := by
  have hQP : Qᵀ * P = 1 := mul_eq_one_comm.mp hPQ
  refine ⟨mX, mZ, Hx * P, Hz * Q, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- commutation: `(Hx P)(Hz Q)ᵀ = Hx (P Qᵀ) Hzᵀ = Hx Hzᵀ = 0`
    intro i j
    have h0 : Hx * Hzᵀ = 0 := by
      ext i j; rw [Matrix.mul_apply]; simpa [Matrix.transpose_apply] using hcomm i j
    have : (Hx * P) * (Hz * Q)ᵀ = 0 := by
      rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc P, hPQ,
        Matrix.one_mul, h0]
    have := congrFun (congrFun this i) j
    rw [Matrix.mul_apply] at this
    simpa [Matrix.transpose_apply] using this
  · intro i
    exact (binWeight_row_mul_le Hx P hPr i).trans (Nat.mul_le_mul_right _ (hxr i))
  · intro u
    exact (binWeight_col_mul_le Hx P hxc u).trans
      ((Nat.mul_le_mul_right w (hPc u)).trans (Nat.mul_comm m w).le)
  · intro j
    exact (binWeight_row_mul_le Hz Q hQr j).trans (Nat.mul_le_mul_right _ (hzr j))
  · intro u
    exact (binWeight_col_mul_le Hz Q hzc u).trans
      ((Nat.mul_le_mul_right w (hQc u)).trans (Nat.mul_comm m w).le)
  · rw [finrank_rowSpace_mul Hx hPQ]
    have hQP' : Q * Pᵀ = 1 := by
      have : (P * Qᵀ)ᵀ = 1 := by rw [hPQ, Matrix.transpose_one]
      simpa [Matrix.transpose_mul] using this
    rw [finrank_rowSpace_mul Hz hQP']
    exact hk
  · intro v hv hnot
    have hv' : (Hx * P) *ᵥ v = 0 := (ker_iff_mulVec _ v).mp hv
    obtain ⟨h1, h2⟩ := (zLogical_transport_iff Hx Hz hPQ v).mp ⟨hv', hnot⟩
    have hback : (P *ᵥ v) ᵥ* Q = v := by
      rw [← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hQP, Matrix.one_mulVec]
    simpa [hback] using hZ _ h1 h2
  · intro v hv hnot
    have hv' : (Hz * Q) *ᵥ v = 0 := (ker_iff_mulVec _ v).mp hv
    obtain ⟨h1, h2⟩ := (xLogical_transport_iff Hx Hz hPQ v).mp ⟨hv', hnot⟩
    have hQP' : Q * Pᵀ = 1 := by
      have : (P * Qᵀ)ᵀ = 1 := by rw [hPQ, Matrix.transpose_one]
      simpa [Matrix.transpose_mul] using this
    have hback : (Q *ᵥ v) ᵥ* P = v := by
      rw [← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, mul_eq_one_comm.mp hQP',
        Matrix.one_mulVec]
    simpa [hback] using hX _ h1 h2

/-! ### Union bound over an ensemble of transports -/

open Classical in
/-- **Probabilistic-method endgame.** Let `(P c, Q c)` range over a finite ensemble of sparse
CSS-preserving changes of basis. If the total number of (old logical, ensemble member)
pairs for which the transported logical has weight `< d'` is smaller than the ensemble,
some member yields a `w·m`-LDPC CSS code with the same `k` and distance `≥ d'`. -/
theorem exists_good_transport {n mX mZ k w m d' : ℕ} {ι : Type*} [Fintype ι]
    (Hx : Matrix (Fin mX) (Fin n) (ZMod 2)) (Hz : Matrix (Fin mZ) (Fin n) (ZMod 2))
    (P Q : ι → Matrix (Fin n) (Fin n) (ZMod 2)) (hPQ : ∀ c, P c * (Q c)ᵀ = 1)
    (hcomm : ∀ (i : Fin mX) (j : Fin mZ), ∑ t : Fin n, Hx i t * Hz j t = 0)
    (hxr : ∀ i : Fin mX, binWeight (fun t : Fin n => Hx i t) ≤ w)
    (hxc : ∀ t : Fin n, binWeight (fun i : Fin mX => Hx i t) ≤ w)
    (hzr : ∀ j : Fin mZ, binWeight (fun t : Fin n => Hz j t) ≤ w)
    (hzc : ∀ t : Fin n, binWeight (fun j : Fin mZ => Hz j t) ≤ w)
    (hk : k + Module.finrank (ZMod 2) (rowSpace Hx) + Module.finrank (ZMod 2) (rowSpace Hz) ≤ n)
    (hPr : ∀ c t, binWeight (fun u => P c t u) ≤ m) (hPc : ∀ c u, binWeight (fun t => P c t u) ≤ m)
    (hQr : ∀ c t, binWeight (fun u => Q c t u) ≤ m) (hQc : ∀ c u, binWeight (fun t => Q c t u) ≤ m)
    (hcount :
      (∑ u ∈ Finset.univ.filter (fun u : Fin n → ZMod 2 => Hx *ᵥ u = 0 ∧ u ∉ rowSpace Hz),
          (Finset.univ.filter fun c : ι => binWeight (u ᵥ* Q c) < d').card) +
        (∑ u ∈ Finset.univ.filter (fun u : Fin n → ZMod 2 => Hz *ᵥ u = 0 ∧ u ∉ rowSpace Hx),
          (Finset.univ.filter fun c : ι => binWeight (u ᵥ* P c) < d').card) <
        Fintype.card ι) :
    ExistsQLDPCCSSCode n k d' (w * m) := by
  classical
  let LZ := Finset.univ.filter (fun u : Fin n → ZMod 2 => Hx *ᵥ u = 0 ∧ u ∉ rowSpace Hz)
  let LX := Finset.univ.filter (fun u : Fin n → ZMod 2 => Hz *ᵥ u = 0 ∧ u ∉ rowSpace Hx)
  let badZ := LZ.biUnion fun u => Finset.univ.filter fun c : ι => binWeight (u ᵥ* Q c) < d'
  let badX := LX.biUnion fun u => Finset.univ.filter fun c : ι => binWeight (u ᵥ* P c) < d'
  have hbad : (badZ ∪ badX).card < Fintype.card ι :=
    (Finset.card_union_le _ _).trans_lt
      ((Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le).trans_lt hcount)
  obtain ⟨c, hc⟩ : ∃ c, c ∉ badZ ∪ badX := by
    obtain ⟨c, -, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := badZ ∪ badX) (t := Finset.univ) (by simpa using hbad)
    exact ⟨c, hc⟩
  rw [Finset.mem_union, not_or] at hc
  refine css_transport Hx Hz (P c) (Q c) (hPQ c) hcomm hxr hxc hzr hzc hk (hPr c) (hPc c)
    (hQr c) (hQc c) ?_ ?_
  · intro u hu hnot
    by_contra hlt
    exact hc.1 (Finset.mem_biUnion.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, hnot⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_of_not_le hlt⟩⟩)
  · intro u hu hnot
    by_contra hlt
    exact hc.2 (Finset.mem_biUnion.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, hnot⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_of_not_le hlt⟩⟩)

/-! ### Monotonicity -/

theorem ExistsQLDPCCSSCode.mono {n k d w k' d' w' : ℕ} (h : ExistsQLDPCCSSCode n k d w)
    (hk : k' ≤ k) (hd : d' ≤ d) (hw : w ≤ w') : ExistsQLDPCCSSCode n k' d' w' := by
  obtain ⟨mX, mZ, Hx, Hz, hc, h1, h2, h3, h4, hr, hZ, hX⟩ := h
  exact ⟨mX, mZ, Hx, Hz, hc, fun i => (h1 i).trans hw, fun t => (h2 t).trans hw,
    fun j => (h3 j).trans hw, fun t => (h4 t).trans hw, by omega,
    fun v hv hn => hd.trans (hZ v hv hn), fun v hv hn => hd.trans (hX v hv hn)⟩

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let ns : Name := `InfoTheory.PaperProofs.QuantumLdpcCssTransport
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked := 0
  for (name, info) in env.constants.toList do
    if ns.isPrefixOf name && (info matches .thmInfo _) then
      let axioms ← Lean.collectAxioms name
      let extra := axioms.filter (!allowed.contains ·)
      unless extra.isEmpty do
        throwError "{name} depends on disallowed axioms: {extra}"
      checked := checked + 1
  if checked == 0 then
    throwError "The CSS transport axiom guard found no theorems."
  logInfo m!"CSS transport axiom guard passed for {checked} public theorems."

end InfoTheory.PaperProofs.QuantumLdpcCssTransport
