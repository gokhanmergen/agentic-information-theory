import InfoTheory.Problems.NptBoundEntanglement

open scoped BigOperators Matrix ComplexOrder
open InfoTheory Matrix

/-!
Transfer positive semidefiniteness, the partial transpose and the all-copy
Schmidt-rank-two criterion from a party-major matrix to the frozen proposition.
The external Werner matrix certificate is a hypothesis of the final theorem.
-/

namespace InfoTheory.Attempts.NptBoundEntanglement

/-- Fixed-length base-`d` digits in the same order as `kronPowerMat`. -/
private def digits (d : ℕ) : (n : ℕ) → Fin (d ^ n) ≃ (Fin n → Fin d)
  | 0 =>
    { toFun := fun _ i => Fin.elim0 i
      invFun := fun _ => 0
      left_inv := fun x => by
        have : Subsingleton (Fin (d ^ 0)) := by rw [pow_zero]; infer_instance
        exact Subsingleton.elim _ _
      right_inv := fun _ => by funext i; exact Fin.elim0 i }
  | n + 1 =>
    finProdFinEquiv.symm.trans ((Equiv.prodCongr (digits d n) (Equiv.refl _)).trans
      ((Equiv.prodComm _ _).trans (Fin.snocEquiv (fun _ => Fin d))))

private theorem digits_last {d n : ℕ} (x : Fin (d ^ (n + 1))) :
    digits d (n + 1) x (Fin.last n) = x.modNat := by
  change Fin.snoc (α := fun _ => Fin d) (digits d n x.divNat) x.modNat (Fin.last n) = _
  exact Fin.snoc_last _ _

private theorem digits_castSucc {d n : ℕ} (x : Fin (d ^ (n + 1))) (i : Fin n) :
    digits d (n + 1) x i.castSucc = digits d n x.divNat i := by
  change Fin.snoc (α := fun _ => Fin d) (digits d n x.divNat) x.modNat i.castSucc = _
  exact Fin.snoc_castSucc _ _ _

private theorem digits_val {d n : ℕ} (x : Fin (d ^ n)) (i : Fin n) :
    (digits d n x i).val = x.val / d ^ (n - 1 - i.val) % d := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [digits_last]
      simp [Fin.modNat]
    · rw [digits_castSucc, ih]
      change x.val / d / d ^ (n - 1 - j.val) % d =
         x.val / d ^ (n + 1 - 1 - j.val) % d
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
      congr 3
      omega

private def partyBasis (dA dB n : ℕ) :
    Fin ((dA * dB) ^ n) ≃ (Fin n → Fin dA) × (Fin n → Fin dB) :=
  (digits (dA * dB) n).trans
    ((Equiv.piCongrRight (fun _ => finProdFinEquiv.symm)).trans
      (Equiv.arrowProdEquivProdArrow _ _ _))

private theorem kronPower_entry {d n : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (x y : Fin (d ^ n)) :
    kronPowerMat n (fun _ => A) x y =
      ∏ i : Fin n, A (digits d n x i) (digits d n y i) := by
  induction n with
  | zero => rw [Fin.prod_univ_zero]; rfl
  | succ n ih =>
    rw [kronPowerMat, Fin.prod_univ_castSucc]
    simp only [digits_castSucc, digits_last]
    change kronPowerMat n (fun _ => A) x.divNat y.divNat * A x.modNat y.modNat = _
    rw [ih]


private def label {d n : ℕ} (word : Fin n → Fin d) : ℕ :=
  ∑ i : Fin n, (word i).val * d ^ (n - 1 - i.val)

private theorem alice_label {dA dB n : ℕ} (x : Fin ((dA * dB) ^ n)) :
    label (partyBasis dA dB n x).1 = extractAliceCopyIdx dA dB n x.val := by
  unfold label extractAliceCopyIdx
  apply Finset.sum_congr rfl
  intro i hi
  change ((digits (dA * dB) n x i).val / dB) * _ = _
  rw [digits_val]

private theorem bob_label {dA dB n : ℕ} (x : Fin ((dA * dB) ^ n)) :
    label (partyBasis dA dB n x).2 = extractBobCopyIdx dA dB n x.val := by
  unfold label extractBobCopyIdx
  apply Finset.sum_congr rfl
  intro i hi
  change ((digits (dA * dB) n x i).val % dB) * _ = _
  rw [digits_val]

abbrev BipartiteIndex (dA dB : ℕ) := Fin dA × Fin dB

/-- A single-copy matrix expressed in the external party-indexed basis. -/
def toPartyMatrix {dA dB : ℕ} (ρ : DensityMatrix (dA * dB)) :
    Matrix (BipartiteIndex dA dB) (BipartiteIndex dA dB) ℂ :=
  ρ.mat.submatrix finProdFinEquiv finProdFinEquiv

private theorem partialTransposeB_split {dA dB : ℕ}
    (ρ : DensityMatrix (dA * dB)) (x y : Fin (dA * dB)) :
    partialTransposeB ρ.mat x y =
       toPartyMatrix ρ (x.divNat, y.modNat) (y.divNat, x.modNat) := by
  unfold partialTransposeB toPartyMatrix
  apply congrArg₂ ρ.mat <;> apply Fin.ext <;> simp [Fin.divNat, Fin.modNat]
  all_goals ac_rfl

abbrev PartyWords (dA dB n : ℕ) := (Fin n → Fin dA) × (Fin n → Fin dB)

def testVector {dA dB n : ℕ}
    (a₀ a₁ : (Fin n → Fin dA) → ℂ) (b₀ b₁ : (Fin n → Fin dB) → ℂ)
    (x : PartyWords dA dB n) : ℂ :=
  a₀ x.1 * b₀ x.2 + a₁ x.1 * b₁ x.2

private def bobTransposeOfCopies {dA dB : ℕ} (ρ : DensityMatrix (dA * dB)) (n : ℕ) :
    Matrix (PartyWords dA dB n) (PartyWords dA dB n) ℂ :=
  Matrix.of fun x y => ∏ i : Fin n, toPartyMatrix ρ (x.1 i, y.2 i) (y.1 i, x.2 i)

private theorem kronPower_eq_partyTranspose {dA dB n : ℕ} (ρ : DensityMatrix (dA * dB))
    (x y : Fin ((dA * dB) ^ n)) :
    kronPowerMat n (fun _ => partialTransposeB ρ.mat) x y =
      bobTransposeOfCopies ρ n (partyBasis dA dB n x) (partyBasis dA dB n y) := by
  rw [kronPower_entry]
  change (∏ i : Fin n, partialTransposeB ρ.mat (digits (dA * dB) n x i)
      (digits (dA * dB) n y i)) = ∏ i : Fin n, _
  apply Finset.prod_congr rfl
  intro i hi
  rw [partialTransposeB_split]
  rfl

/-- Party-major nonnegativity of rank-two tests implies the frozen undistillability
predicate, with no restriction on normalization of the Schmidt vectors. -/
theorem not_distillable_of_party_major {dA dB : ℕ} (ρ : DensityMatrix (dA * dB))
    (h : ∀ n : ℕ, 0 < n →
      ∀ (a₀ a₁ : (Fin n → Fin dA) → ℂ) (b₀ b₁ : (Fin n → Fin dB) → ℂ),
      0 ≤ (∑ x : PartyWords dA dB n, ∑ y : PartyWords dA dB n,
        star (testVector a₀ a₁ b₀ b₁ x) * bobTransposeOfCopies ρ n x y *
          testVector a₀ a₁ b₀ b₁ y).re) :
    ¬ @IsDistillable dA dB ρ := by
  rintro ⟨n, hn, a₀, a₁, b₀, b₁, hw⟩
  let ψ (x : PartyWords dA dB n) :=
    testVector (a₀ ∘ label) (a₁ ∘ label) (b₀ ∘ label) (b₁ ∘ label) x
  let ψf (x : Fin ((dA * dB) ^ n)) :=
    a₀ (extractAliceCopyIdx dA dB n x.val) * b₀ (extractBobCopyIdx dA dB n x.val) +
    a₁ (extractAliceCopyIdx dA dB n x.val) * b₁ (extractBobCopyIdx dA dB n x.val)
  have hw' : (∑ x, ∑ y, star (ψf x) *
      kronPowerMat n (fun _ => partialTransposeB ρ.mat) x y * ψf y).re < 0 := hw
  have hv (x) : ψf x = ψ (partyBasis dA dB n x) := by
    simp only [ψf, ψ, testVector, Function.comp_apply, alice_label, bob_label]
  have hr : (∑ x, ∑ y, star (ψf x) *
      kronPowerMat n (fun _ => partialTransposeB ρ.mat) x y * ψf y) =
      ∑ x : PartyWords dA dB n, ∑ y : PartyWords dA dB n,
        star (ψ x) * bobTransposeOfCopies ρ n x y * ψ y := by
    apply Fintype.sum_equiv (partyBasis dA dB n)
    intro x
    apply Fintype.sum_equiv (partyBasis dA dB n)
    intro y
    rw [hv x, hv y, kronPower_eq_partyTranspose]
  rw [hr] at hw'
  exact (not_lt_of_ge (h n hn (a₀ ∘ label) (a₁ ∘ label) (b₀ ∘ label) (b₁ ∘ label))) hw'


/-- Reindex a party-major density matrix to the flattened local declaration. -/
def fromPartyMatrix {dA dB : ℕ}
    (R : Matrix (BipartiteIndex dA dB) (BipartiteIndex dA dB) ℂ)
    (hR : R.PosSemidef) (ht : R.trace = 1) : DensityMatrix (dA * dB) where
  mat := R.submatrix finProdFinEquiv.symm finProdFinEquiv.symm
  posSemidef := hR.submatrix _
  trace_one := by
    rw [← ht]
    exact Fintype.sum_equiv finProdFinEquiv.symm
      (fun i : Fin (dA * dB) => R (finProdFinEquiv.symm i) (finProdFinEquiv.symm i))
      (fun i => R i i) (fun _ => rfl)

@[simp] theorem toPartyMatrix_fromPartyMatrix {dA dB : ℕ}
    (R : Matrix (BipartiteIndex dA dB) (BipartiteIndex dA dB) ℂ)
    (hR : R.PosSemidef) (ht : R.trace = 1) :
    toPartyMatrix (fromPartyMatrix R hR ht) = R := by
  ext x y
  simp [toPartyMatrix, fromPartyMatrix]

/-- Bob partial transpose of a party-major single-copy matrix. -/
def bobPartialTranspose {dA dB : ℕ}
    (R : Matrix (BipartiteIndex dA dB) (BipartiteIndex dA dB) ℂ) :
    Matrix (BipartiteIndex dA dB) (BipartiteIndex dA dB) ℂ :=
  Matrix.of fun x y => R (x.1, y.2) (y.1, x.2)

theorem partialTransposeB_fromPartyMatrix {dA dB : ℕ}
    (R : Matrix (BipartiteIndex dA dB) (BipartiteIndex dA dB) ℂ)
    (hR : R.PosSemidef) (ht : R.trace = 1) :
    @partialTransposeB dA dB (fromPartyMatrix R hR ht).mat =
      (bobPartialTranspose R).submatrix finProdFinEquiv.symm finProdFinEquiv.symm := by
  ext x y
  rw [partialTransposeB_split, toPartyMatrix_fromPartyMatrix]
  rfl

/-- Exact implication from an external party-major witness to the frozen proposition. -/
theorem statement_of_party_major {dA dB : ℕ} (ha : 0 < dA) (hb : 0 < dB)
    (R : Matrix (BipartiteIndex dA dB) (BipartiteIndex dA dB) ℂ)
    (hR : R.PosSemidef) (ht : R.trace = 1) (hnpt : ¬ (bobPartialTranspose R).PosSemidef)
    (hall : ∀ n : ℕ, 0 < n →
      ∀ (a₀ a₁ : (Fin n → Fin dA) → ℂ) (b₀ b₁ : (Fin n → Fin dB) → ℂ),
        0 ≤ (∑ x : PartyWords dA dB n, ∑ y : PartyWords dA dB n,
          star (testVector a₀ a₁ b₀ b₁ x) *
            (∏ i : Fin n, R (x.1 i, y.2 i) (y.1 i, x.2 i)) *
            testVector a₀ a₁ b₀ b₁ y).re) :
    InfoTheory.Problems.NptBoundEntanglement.Statement := by
  refine ⟨dA, dB, fromPartyMatrix R hR ht, ha, hb, ?_, ?_⟩
  · unfold IsPPT
    rw [partialTransposeB_fromPartyMatrix, Matrix.posSemidef_submatrix_equiv]
    exact hnpt
  · apply not_distillable_of_party_major
    intro n hn a₀ a₁ b₀ b₁
    simpa [bobTransposeOfCopies] using hall n hn a₀ a₁ b₀ b₁

end InfoTheory.Attempts.NptBoundEntanglement

#print axioms InfoTheory.Attempts.NptBoundEntanglement.statement_of_party_major
