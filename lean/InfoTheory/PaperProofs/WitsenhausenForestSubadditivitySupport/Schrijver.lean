import InfoTheory.PaperProofs.WitsenhausenForestSubadditivitySupport.CoordinateCeiling
import InfoTheory.PaperProofs.WitsenhausenForestSubadditivitySupport.Theta
import InfoTheory.PaperProofs.WitsenhausenForestSubadditivitySupport.TransitiveFractional
import InfoTheory.PaperProofs.WitsenhausenForestSubadditivitySupport.CliqueIteration
import Mathlib.Analysis.Matrix.Order
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Tactic.Module

open InfoTheory InfoTheory.Known Matrix
open scoped BigOperators Kronecker

namespace InfoTheory.PaperProofs.WitsenhausenForestSubadditivity

section OrPower

variable {V W : Type*}

/-- Splitting off one letter in a co-normal power. -/
def orPowerSuccIso (G : SimpleGraph V) (n : ℕ) :
    orPower G (n + 1) ≃g orProd G (orPower G n) :=
  ⟨(Fin.consEquiv (fun _ : Fin (n + 1) => V)).symm, by
    intro x y
    change G.Adj (x 0) (y 0) ∨ (∃ i : Fin n, G.Adj (x i.succ) (y i.succ)) ↔
      ∃ i, G.Adj (x i) (y i)
    exact (Fin.exists_fin_succ (P := fun i => G.Adj (x i) (y i))).symm⟩

/-- Co-normal powers of a vertex-transitive graph are vertex-transitive. -/
theorem orPower_vertexTransitive {G : SimpleGraph V} (hG : VertexTransitive G) (n : ℕ) :
    VertexTransitive (orPower G n) := by
  intro x y
  choose e he using fun i => hG (x i) (y i)
  let E : orPower G n ≃g orPower G n :=
    ⟨Equiv.piCongrRight (fun i => (e i).toEquiv), by
      intro a b
      change (∃ i, G.Adj ((e i) (a i)) ((e i) (b i))) ↔ ∃ i, G.Adj (a i) (b i)
      simp only [SimpleGraph.Iso.map_adj_iff]⟩
  exact ⟨E, funext he⟩

/-- For a self-complementary graph, the complement of a co-normal power
is the corresponding strong power. -/
def orPowerComplStrongPowerIso {G : SimpleGraph V} (e : G ≃g Gᶜ) (n : ℕ) :
    (orPower G n)ᶜ ≃g strongPower G n :=
  ⟨Equiv.piCongrRight fun _ => e.symm.toEquiv, by
    intro x y
    change ((fun i => e.symm (x i)) ≠ (fun i => e.symm (y i)) ∧
      ∀ i, e.symm (x i) = e.symm (y i) ∨ G.Adj (e.symm (x i)) (e.symm (y i))) ↔
      x ≠ y ∧ ¬(∃ i, G.Adj (x i) (y i))
    have hfun : ((fun i => e.symm (x i)) ≠ (fun i => e.symm (y i))) ↔ x ≠ y :=
      ⟨fun h hxy => h (congrArg (fun z : Fin n → V => fun i => e.symm (z i)) hxy),
        fun h he => h (funext fun i => e.symm.injective (congrFun he i))⟩
    rw [hfun]
    simp only [e.symm.injective.eq_iff, e.symm.map_adj_iff, SimpleGraph.compl_adj, not_exists]
    constructor
    · rintro ⟨hne, h⟩
      refine ⟨hne, fun i hi => ?_⟩
      exact (h i).elim (fun hxy => hi.ne hxy) (fun hh => hh.2 hi)
    · rintro ⟨hne, h⟩
      refine ⟨hne, fun i => ?_⟩
      by_cases hi : x i = y i
      · exact Or.inl hi
      · exact Or.inr ⟨hi, h i⟩⟩

theorem fractionalChromatic_relabel [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) : fractionalChromatic G = fractionalChromatic H :=
  le_antisymm (fractionalChromatic_mono_hom e.toHom) (fractionalChromatic_mono_hom e.symm.toHom)

theorem indepNumber_relabel [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) : indepNumber G = indepNumber H :=
  le_antisymm
    (indepNumber_le_of_injective e e.injective fun _ _ => e.map_adj_iff.mp)
    (indepNumber_le_of_injective e.symm e.symm.injective fun _ _ => e.symm.map_adj_iff.mp)

theorem indepNumber_orPower [Fintype V] (G : SimpleGraph V) (n : ℕ) :
    indepNumber (orPower G n) = indepNumber G ^ n := by
  induction n with
  | zero =>
    rw [pow_zero]
    have h : (Fintype.card (Fin 0 → V)) = 1 := by simp
    apply le_antisymm
    · exact (indepNumber_le_card _).trans_eq h
    · have : Nonempty (Fin 0 → V) := ⟨fun i => i.elim0⟩
      exact one_le_indepNumber _
  | succ n ih =>
    rw [indepNumber_relabel (orPowerSuccIso G n), orProd_indepNumber, ih, pow_succ, mul_comm]

end OrPower

noncomputable section

variable {V W : Type*} [Fintype V] [Fintype W]

/-- The feasible set in Lovász's primal semidefinite formulation. -/
def ThetaFeasible (G : SimpleGraph V) (X : Matrix V V ℝ) : Prop :=
  X.PosSemidef ∧ X.trace = 1 ∧ ∀ x y, G.Adj x y → X x y = 0

/-- L. Lovász, "On the Shannon capacity of a graph," IEEE Trans. Inf. Theory 25(1),
1979, p. 3, Theorem 4, equations (3)–(4), in the equivalent real PSD form.
The objective `Tr(BJ)` is the sum of all the entries of `B`. -/
def LovaszSDP (V : Type*) [Fintype V] [Nonempty V] : Prop :=
  ∀ (G : SimpleGraph V), IsGreatest
    {r : ℝ | ∃ X : Matrix V V ℝ, ThetaFeasible G X ∧ r = ∑ i, ∑ j, X i j}
    (lovaszTheta G)

/-- A. Schrijver, "A comparison of the Delsarte and Lovász bounds," IEEE Trans.
Inf. Theory 25(4), 1979, p. 428, equation (23), with `Tr(BJ)` expanded.
The extra inequalities are entrywise. -/
def schrijverTheta (G : SimpleGraph V) : ℝ :=
  sSup {r : ℝ | ∃ X : Matrix V V ℝ, ThetaFeasible G X ∧
    (∀ x y, 0 ≤ X x y) ∧ r = ∑ i, ∑ j, X i j}

private def pentagonComplementInt : Matrix Pentagon Pentagon ℤ := pentagonᶜ.adjMatrix ℤ

private def onesInt : Matrix Pentagon Pentagon ℤ := Matrix.of fun _ _ => 1

private def pentagonComplementReal : Matrix Pentagon Pentagon ℝ :=
  (Int.castRingHom ℝ).mapMatrix pentagonComplementInt

private def onesReal : Matrix Pentagon Pentagon ℝ :=
  (Int.castRingHom ℝ).mapMatrix onesInt

private theorem pentagonComplementReal_apply (i j : Pentagon) :
    pentagonComplementReal i j = if pentagonᶜ.Adj i j then 1 else 0 := by
  change ((pentagonComplementInt i j : ℤ) : ℝ) = _
  rw [pentagonComplementInt, SimpleGraph.adjMatrix_apply]
  split_ifs <;> norm_num

private theorem onesReal_apply (i j : Pentagon) : onesReal i j = 1 := by
  change (((1 : ℤ)) : ℝ) = 1
  norm_num

private theorem pentagonComplement_square :
    pentagonComplementReal * pentagonComplementReal =
      1 + onesReal - pentagonComplementReal := by
  have h : pentagonComplementInt * pentagonComplementInt = 1 + onesInt - pentagonComplementInt := by
    ext i j
    have hfin : ∀ x y : Pentagon, (pentagonComplementInt * pentagonComplementInt) x y =
        (if x = y then 1 else 0) + 1 - pentagonComplementInt x y := by decide
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply]
    exact hfin i j
  have he := congrArg ((Int.castRingHom ℝ).mapMatrix : Matrix Pentagon Pentagon ℤ →+*
    Matrix Pentagon Pentagon ℝ) h
  simpa only [map_mul, map_one, map_add, map_sub, pentagonComplementReal, onesReal] using he

private theorem pentagonComplement_mul_ones :
    pentagonComplementReal * onesReal = (2 : ℝ) • onesReal := by
  have h : pentagonComplementInt * onesInt = (2 : ℤ) • onesInt := by
    ext i j
    exact (show ∀ i j : Pentagon, (pentagonComplementInt * onesInt) i j =
      ((2 : ℤ) • onesInt) i j by decide) i j
  have he := congrArg ((Int.castRingHom ℝ).mapMatrix : Matrix Pentagon Pentagon ℤ →+*
    Matrix Pentagon Pentagon ℝ) h
  rw [map_mul] at he
  change pentagonComplementReal * onesReal = _ at he
  rw [he]
  ext i j
  change ((((2 : ℤ) • onesInt i j) : ℤ) : ℝ) = _
  norm_num [onesInt, onesReal_apply]

private theorem ones_mul_pentagonComplement :
    onesReal * pentagonComplementReal = (2 : ℝ) • onesReal := by
  have h : onesInt * pentagonComplementInt = (2 : ℤ) • onesInt := by
    ext i j
    exact (show ∀ i j : Pentagon, (onesInt * pentagonComplementInt) i j =
      ((2 : ℤ) • onesInt) i j by decide) i j
  have he := congrArg ((Int.castRingHom ℝ).mapMatrix : Matrix Pentagon Pentagon ℤ →+*
    Matrix Pentagon Pentagon ℝ) h
  rw [map_mul] at he
  change onesReal * pentagonComplementReal = _ at he
  rw [he]
  ext i j
  change ((((2 : ℤ) • onesInt i j) : ℤ) : ℝ) = _
  norm_num [onesInt, onesReal_apply]

private theorem ones_square : onesReal * onesReal = (5 : ℝ) • onesReal := by
  ext i j
  simp [Matrix.mul_apply, onesReal_apply, ZMod.card]

private theorem onesReal_psd : onesReal.PosSemidef := by
  have hw : onesReal = vecMulVec (fun _ => (1 : ℝ)) (star fun _ => (1 : ℝ)) := by
    ext i j
    simp [onesReal_apply, vecMulVec]
  rw [hw]
  exact posSemidef_vecMulVec_self_star _

/-- The explicit trace-one base matrix appearing in Theorem 6(c). -/
def pentagonSchrijverMatrix : Matrix Pentagon Pentagon ℝ :=
  (1 / 5 : ℝ) • (1 + ((Real.sqrt 5 - 1) / 2) • pentagonComplementReal)

private theorem pentagonSchrijverMatrix_psd : pentagonSchrijverMatrix.PosSemidef := by
  let q := Real.sqrt 5
  have hq : 0 < q := Real.sqrt_pos_of_pos (by norm_num)
  have hq2 : q^2 = 5 := Real.sq_sqrt (by norm_num)
  let p := (q + 1) / 2
  let c := (q - 1) / 2
  let a := (2 + p) / 5
  have hc : 0 ≤ c := by dsimp [c]; nlinarith
  have ha : 0 ≤ a := by dsimp [a, p]; linarith
  let A := pentagonComplementReal
  let J := onesReal
  let D := A + p • (1 : Matrix Pentagon Pentagon ℝ) - a • J
  have hc' : c * p = 1 := by dsimp [c, p]; nlinarith
  have hdH : D.IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    ext i j
    have hA : A i j = A j i := by
      change pentagonComplementReal i j = pentagonComplementReal j i
      rw [pentagonComplementReal_apply, pentagonComplementReal_apply]
      by_cases h : pentagonᶜ.Adj i j
      · rw [ite_eq_left h, ite_eq_left h.symm]
      · rw [ite_eq_right h, ite_eq_right (fun hx => h hx.symm)]
    change A j i + p * (1 : Matrix Pentagon Pentagon ℝ) j i - a * J j i =
      A i j + p * (1 : Matrix Pentagon Pentagon ℝ) i j - a * J i j
    simp [J, Matrix.one_apply, eq_comm, onesReal_apply, hA]
  have hd : D * D = q • D := by
    dsimp [D, A, J]
    simp only [sub_mul, mul_sub, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul,
      one_mul, mul_one, pentagonComplement_square, pentagonComplement_mul_ones,
      ones_mul_pentagonComplement, ones_square]
    match_scalars <;> dsimp [a, p] <;> nlinarith
  have hdP : D.PosSemidef := by
    have h := (posSemidef_conjTranspose_mul_self D).smul (inv_nonneg.mpr hq.le)
    rw [hdH.eq, hd, smul_smul, inv_mul_cancel₀ hq.ne', one_smul] at h
    exact h
  have hb : (A + p • 1).PosSemidef := by
    have h := hdP.add (onesReal_psd.smul ha)
    simpa [D, J] using h
  have h := (hb.smul hc).smul (show (0 : ℝ) ≤ 1/5 by norm_num)
  simpa only [pentagonSchrijverMatrix, c, q, smul_add, smul_smul, hc', one_smul, add_comm] using h

private theorem pentagonSchrijverMatrix_apply (i j : Pentagon) :
    pentagonSchrijverMatrix i j =
      (1 / 5 : ℝ) * ((1 : Matrix Pentagon Pentagon ℝ) i j +
        ((Real.sqrt 5 - 1) / 2) * pentagonComplementReal i j) := rfl

private theorem pentagonSchrijverMatrix_nonneg (i j : Pentagon) :
    0 ≤ pentagonSchrijverMatrix i j := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hp := Real.sqrt_nonneg 5
  have hc : 0 ≤ (Real.sqrt 5 - 1) / 2 := by nlinarith
  rw [pentagonSchrijverMatrix_apply, pentagonComplementReal_apply, Matrix.one_apply]
  split_ifs <;> positivity

private theorem pentagonSchrijverMatrix_trace : pentagonSchrijverMatrix.trace = 1 := by
  simp [pentagonSchrijverMatrix, Matrix.trace, pentagonComplementReal_apply, ZMod.card]

private theorem pentagonSchrijverMatrix_edge {i j : Pentagon} (h : pentagon.Adj i j) :
    pentagonSchrijverMatrix i j = 0 := by
  have hj : ¬pentagonᶜ.Adj i j := by simp [SimpleGraph.compl_adj, h]
  simp [pentagonSchrijverMatrix, pentagonComplementReal_apply, hj, Matrix.one_apply_ne h.ne]

private theorem pentagonComplement_row_sum (i : Pentagon) :
    ∑ j, pentagonComplementReal i j = 2 := by
  have h : ∀ i : Pentagon, ∑ j, pentagonComplementInt i j = 2 := by decide
  change (∑ j, ((pentagonComplementInt i j : ℤ) : ℝ)) = 2
  exact_mod_cast h i

theorem pentagonSchrijverMatrix_feasible :
    ThetaFeasible pentagon pentagonSchrijverMatrix ∧
      (∀ i j, 0 ≤ pentagonSchrijverMatrix i j) ∧
      (∑ i, ∑ j, pentagonSchrijverMatrix i j) = Real.sqrt 5 := by
  refine ⟨⟨pentagonSchrijverMatrix_psd, pentagonSchrijverMatrix_trace,
    fun _ _ => pentagonSchrijverMatrix_edge⟩, pentagonSchrijverMatrix_nonneg, ?_⟩
  simp only [pentagonSchrijverMatrix_apply,
    ← Finset.mul_sum, Finset.sum_add_distrib, pentagonComplement_row_sum]
  have hi : ∀ i : Pentagon, ∑ j, (1 : Matrix Pentagon Pentagon ℝ) i j = 1 := by
    intro i
    simp [Matrix.one_apply]
  simp [hi, ZMod.card]
  ring

/-- The tensor power of the explicit pentagon matrix, indexed by words. -/
def pentagonSchrijverTensor (n : ℕ) : Matrix (Fin n → Pentagon) (Fin n → Pentagon) ℝ :=
  match n with
  | 0 => 1
  | n + 1 =>
    (pentagonSchrijverMatrix ⊗ₖ pentagonSchrijverTensor n).submatrix
      (orPowerSuccIso pentagon n) (orPowerSuccIso pentagon n)

private theorem kronecker_entrySum {A : Matrix V V ℝ} {B : Matrix W W ℝ} :
    (∑ i, ∑ j, (A ⊗ₖ B) i j) = (∑ i, ∑ j, A i j) * ∑ i, ∑ j, B i j := by
  simp only [Fintype.sum_prod_type, Matrix.kronecker_apply]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]

theorem pentagonSchrijverTensor_feasible (s : ℕ) :
    ThetaFeasible (orPentagons s) (pentagonSchrijverTensor s) ∧
      (∀ i j, 0 ≤ pentagonSchrijverTensor s i j) ∧
      (∑ i, ∑ j, pentagonSchrijverTensor s i j) = (Real.sqrt 5)^s := by
  classical
  induction s with
  | zero =>
    let : Unique (Fin 0 → Pentagon) :=
      ⟨⟨fun i => Fin.elim0 i⟩, fun _ => funext fun i => Fin.elim0 i⟩
    refine ⟨⟨PosSemidef.one, ?_, ?_⟩, ?_, ?_⟩
    · simp [pentagonSchrijverTensor, Matrix.trace]
    · intro x y h
      obtain ⟨i, _⟩ := h
      exact Fin.elim0 i
    · intro i j
      have hij : i = j := Subsingleton.elim _ _
      subst j
      change 0 ≤ (1 : Matrix (Fin 0 → Pentagon) (Fin 0 → Pentagon) ℝ) i i
      simp
    · simp [pentagonSchrijverTensor]
  | succ s ih =>
    obtain ⟨⟨hp, ht, hz⟩, hn, hv⟩ := ih
    obtain ⟨⟨hp₀, ht₀, hz₀⟩, hn₀, hv₀⟩ := pentagonSchrijverMatrix_feasible
    let e := orPowerSuccIso pentagon s
    let A := pentagonSchrijverMatrix ⊗ₖ pentagonSchrijverTensor s
    have he : ∀ i j, pentagonSchrijverTensor (s+1) i j = A (e i) (e j) := fun _ _ => rfl
    refine ⟨⟨(hp₀.kronecker hp).submatrix e, ?_, ?_⟩, ?_, ?_⟩
    · change (∑ i, A (e.toEquiv i) (e.toEquiv i)) = 1
      rw [e.toEquiv.sum_comp (fun x => A x x)]
      change A.trace = 1
      simp [A, Matrix.trace_kronecker, ht, ht₀]
    · intro i j h
      rw [he]
      have hadj := e.map_adj_iff.mpr h
      change pentagon.Adj (e i).1 (e j).1 ∨ (orPentagons s).Adj (e i).2 (e j).2 at hadj
      change pentagonSchrijverMatrix (e i).1 (e j).1 *
        pentagonSchrijverTensor s (e i).2 (e j).2 = 0
      rcases hadj with h₁ | h₂
      · rw [hz₀ _ _ h₁, zero_mul]
      · rw [hz _ _ h₂, mul_zero]
    · intro i j
      rw [he]
      exact mul_nonneg (hn₀ _ _) (hn _ _)
    · change (∑ i, ∑ j, A (e.toEquiv i) (e.toEquiv j)) = _
      have hr (x : Pentagon × (Fin s → Pentagon)) :
          (∑ j, A x (e.toEquiv j)) = ∑ j, A x j := e.toEquiv.sum_comp (A x)
      simp only [hr]
      rw [e.toEquiv.sum_comp (fun x => ∑ j, A x j)]
      rw [show (∑ i, ∑ j, A i j) =
        (∑ i, ∑ j, pentagonSchrijverMatrix i j) *
        ∑ i, ∑ j, pentagonSchrijverTensor s i j from kronecker_entrySum, hv₀, hv, pow_succ, mul_comm]

/-- The Schrijver and ordinary theta values in Theorem 6(c). -/
theorem pentagon_orPower_schrijverTheta
    (lovasz : ∀ n, LovaszSDP (Fin n → Pentagon))
    (knuth : ∀ n, KnuthOrProduct Pentagon (Fin n → Pentagon)) (s : ℕ) :
    schrijverTheta (orPentagons s) = (5 : ℝ) ^ ((s : ℝ) / 2) ∧
      lovaszTheta (orPentagons s) = (5 : ℝ) ^ ((s : ℝ) / 2) := by
  classical
  have hθ (n : ℕ) : lovaszTheta (orPentagons n) = (Real.sqrt 5)^n := by
    induction n with
    | zero =>
      let : Unique (Fin 0 → Pentagon) :=
        ⟨⟨fun i => Fin.elim0 i⟩, fun _ => funext fun i => Fin.elim0 i⟩
      rw [pow_zero]
      apply IsGreatest.unique (lovasz 0 _)
      refine ⟨?_, ?_⟩
      · obtain ⟨hf, _, hv⟩ := pentagonSchrijverTensor_feasible 0
        exact ⟨_, hf, by simpa using hv.symm⟩
      · rintro r ⟨X, hX, rfl⟩
        simpa [Matrix.trace] using hX.2.1.le
    | succ n ih =>
      change lovaszTheta (orPower pentagon n) = _ at ih
      change lovaszTheta (orPower pentagon (n+1)) = _
      rw [lovaszTheta_relabel (orPowerSuccIso pentagon n), knuth n, ih]
      change lovaszTheta (cycleGraph 5) * _ = _
      rw [lovaszTheta_cycle5, pow_succ, mul_comm]
  have hpow : (Real.sqrt 5) ^ s = (5 : ℝ) ^ ((s : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 5)]
    congr 1
    ring
  refine ⟨?_, (hθ s).trans hpow⟩
  rw [← hpow]
  have hX := pentagonSchrijverTensor_feasible s
  have hupper : ∀ r ∈ {r : ℝ | ∃ X : Matrix (Fin s → Pentagon) (Fin s → Pentagon) ℝ,
      ThetaFeasible (orPentagons s) X ∧ (∀ x y, 0 ≤ X x y) ∧ r = ∑ i, ∑ j, X i j},
      r ≤ (Real.sqrt 5)^s := by
    rintro r ⟨X, hX', _, hr⟩
    rw [← hθ s]
    exact (lovasz s _).2 ⟨X, hX', hr⟩
  have hw : (Real.sqrt 5)^s ∈ {r : ℝ | ∃ X : Matrix (Fin s → Pentagon) (Fin s → Pentagon) ℝ,
      ThetaFeasible (orPentagons s) X ∧ (∀ x y, 0 ≤ X x y) ∧ r = ∑ i, ∑ j, X i j} :=
    ⟨_, hX.1, hX.2.1, hX.2.2.symm⟩
  exact le_antisymm (csSup_le ⟨_, hw⟩ hupper) (le_csSup ⟨_, hupper⟩ hw)

/-- The 125-vertex finite check of the strong-cube independence number. -/
def PentagonCubeArithmetic : Prop := indepNumber (strongPower pentagon 3) = 10

/-- The three-factor strong-square ceiling in Theorem 6(c). -/
theorem pentagon_orCube_strongSquare_bound (hcert : PentagonCubeArithmetic) :
    indepNumber (strongPower (orPentagons 3) 2) ≤ 100 ∧
      (100 : ℝ) < 125 ∧ (125 : ℝ) = (5 * Real.sqrt 5)^2 := by
  have hPent : VertexTransitive pentagon := by
    intro x y
    let c := y - x
    let e : pentagon ≃g pentagon :=
      ⟨Equiv.addRight c, by
        intro a b
        change pentagon.Adj (a + c) (b + c) ↔ pentagon.Adj a b
        simp [cycleGraph]⟩
    exact ⟨e, by change x + (y-x) = y; ring⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hDouble : ∀ x y : Pentagon, pentagonᶜ.Adj (2*x) (2*y) ↔ pentagon.Adj x y := by decide
  let e : pentagon ≃g pentagonᶜ := ⟨Equiv.mulLeft₀ (2 : Pentagon) (by decide), by
    intro x y
    exact hDouble x y⟩
  have hfrac : fractionalChromatic (orPentagons 3)ᶜ = 125 / 10 := by
    change indepNumber (strongPower pentagon 3) = 10 at hcert
    change fractionalChromatic (orPower pentagon 3)ᶜ = _
    rw [fractionalChromatic_relabel (orPowerComplStrongPowerIso e 3),
      fractionalChromatic_eq_card_div_indepNumber (strongPower_vertexTransitive hPent 3), hcert,
      Fintype.card_fun, Fintype.card_fin]
    norm_num [ZMod.card]
  have hα : indepNumber (orPentagons 3) = 8 := by
    change indepNumber (orPower pentagon 3) = 8
    rw [indepNumber_orPower, indepNumber_cycle5]
    decide
  have h1 : indepNumber (strongPower (orPentagons 3) 1) ≤ 8 := by
    rw [← hα]
    apply indepNumber_le_of_injective (fun x : Fin 1 → (Fin 3 → Pentagon) => x 0)
    · intro x y h
      funext i
      rwa [Fin.fin_one_eq_zero i]
    · intro x y h
      exact ⟨fun he => h.ne (congrFun he 0), fun i => Or.inr (by rwa [Fin.fin_one_eq_zero i])⟩
  have hl := strongPower_cliqueSlice_one_step (orPentagons 3) 1
  rw [hfrac] at hl
  have hr : (indepNumber (strongPower (orPentagons 3) 1) : ℝ) ≤ 8 := by exact_mod_cast h1
  have hb : (indepNumber (strongPower (orPentagons 3) 2) : ℝ) ≤ 100 := by
    norm_num at hl
    linarith
  refine ⟨by exact_mod_cast hb, by norm_num, ?_⟩
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

private def strongPowerIso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (k : ℕ) : strongPower G k ≃g strongPower H k :=
  let E := Equiv.piCongrRight (fun _ : Fin k => e.toEquiv)
  ⟨E, by
    intro x y
    change E x ≠ E y ∧ (∀ i, e (x i) = e (y i) ∨ H.Adj (e (x i)) (e (y i))) ↔
      x ≠ y ∧ ∀ i, x i = y i ∨ G.Adj (x i) (y i)
    simp only [E.injective.ne_iff, e.injective.eq_iff, e.map_adj_iff]⟩

private theorem shannonCapacity_relabel {V W : Type*} [Fintype V] [Fintype W]
    [Nonempty V] [Nonempty W] {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    shannonCapacity G = shannonCapacity H := by
  apply le_antisymm
  · apply (shannonCapacity_le_iff _).mpr
    intro k hk
    rw [indepNumber_relabel (strongPowerIso e k)]
    exact indepNumber_strongPower_rpow_le_shannonCapacity H hk
  · apply (shannonCapacity_le_iff _).mpr
    intro k hk
    rw [indepNumber_relabel (strongPowerIso e.symm k)]
    exact indepNumber_strongPower_rpow_le_shannonCapacity G hk

theorem pentagon_orPower_capacity_of_union_subadd
    (lovasz : ∀ n, LovaszSDP (Fin n → Pentagon))
    (knuth : ∀ n, KnuthOrProduct Pentagon (Fin n → Pentagon))
    (subadd : ∀ n (F G : SimpleGraph (Pentagon × (Fin n → Pentagon))),
      witsenhausenRate (InfoTheory.Problems.GraphEntropySubadditivity.graphUnion F G) ≤
        witsenhausenRate F + witsenhausenRate G) (s : ℕ) :
    shannonCapacity (orPentagons s) = (5 : ℝ) ^ ((s : ℝ) / 2) := by
  have ht (n : ℕ) : lovaszTheta (orPentagons n) = Real.sqrt 5 ^ n := by
    rw [(pentagon_orPower_schrijverTheta lovasz knuth n).2,
      Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 5)]
    congr 1
    ring
  rw [← (pentagon_orPower_schrijverTheta lovasz knuth s).2, ht]
  have hP : VertexTransitive pentagon := by
    intro x y
    let c := y - x
    let e : pentagon ≃g pentagon :=
      ⟨Equiv.addRight c, by
        intro a b
        change pentagon.Adj (a + c) (b + c) ↔ pentagon.Adj a b
        simp [cycleGraph]⟩
    exact ⟨e, by change x + (y-x) = y; ring⟩
  apply le_antisymm ((shannonCapacity_le_lovaszTheta (orPentagons s)).trans_eq (ht s))
  induction s with
  | zero =>
    rw [pow_zero]
    have h := indepNumber_strongPower_rpow_le_shannonCapacity (orPentagons 0) (k := 1) one_pos
    have hp : (1 : ℝ) ≤ indepNumber (strongPower (orPentagons 0) 1) := by
      exact_mod_cast (one_le_indepNumber _)
    exact hp.trans (by simpa using h)
  | succ n ih =>
    change Real.sqrt 5 ^ (n+1) ≤ shannonCapacity (orPower pentagon (n+1))
    rw [shannonCapacity_relabel (orPowerSuccIso pentagon n), pow_succ, mul_comm]
    have hp := orProd_capacity_ge_of_union_subadd_proved pentagon (orPower pentagon n)
      hP (orPower_vertexTransitive hP n) (subadd n)
    have hc : shannonCapacity pentagon = Real.sqrt 5 := shannonCapacity_cycle5
    rw [hc] at hp
    exact (mul_le_mul_of_nonneg_left ih (Real.sqrt_nonneg _)).trans hp

end

end InfoTheory.PaperProofs.WitsenhausenForestSubadditivity
