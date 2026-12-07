import InfoTheory.PaperProofs.ShannonUnionProductAntiflagSupport.AntiflagIncidence

/-! Incidence and fiber matrices of the projective antiflag graph. -/

namespace InfoTheory.PaperProofs.ShannonUnionProductAntiflag

open Matrix
open scoped Matrix Classical

noncomputable section

variable {F : Type*} [Field F] [Finite F] {n : ℕ}

local notation "P" => ProjectivePoint F (n + 2)
local notation "A" => Antiflag F (n + 2)
local notation "q" => (Nat.card F : ℝ)
local notation "k" => (projectiveCount F (n + 1) : ℝ)
local notation "s" => (q ^ n)
local notation "l" => (projectiveCount F n : ℝ)

noncomputable instance projectiveFintype : Fintype P := Fintype.ofFinite _

open Classical in
/-- The real point–hyperplane incidence matrix. -/
def incidenceMatrix : Matrix P P ℝ := fun p h => if incident p h then 1 else 0

open Classical in
/-- Cross-incidence adjacency, the adjacency matrix of the complement of the antiflag graph. -/
def crossMatrix : Matrix A A ℝ := fun x y =>
  if incident x.val.1 y.val.2 ∧ incident y.val.1 x.val.2 then 1 else 0

open Classical in
def pointFiberMatrix : Matrix A P ℝ := fun x p => if x.val.1 = p then 1 else 0

open Classical in
def hyperplaneFiberMatrix : Matrix A P ℝ := fun x h => if x.val.2 = h then 1 else 0

open Classical in
def allOnes {X Y : Type*} : Matrix X Y ℝ := fun _ _ => 1

theorem incidenceMatrix_transpose : (incidenceMatrix (F := F) (n := n))ᵀ = incidenceMatrix := by
  ext i j
  change (if incident j i then (1 : ℝ) else 0) = _
  rw [incidenceMatrix, incident_comm j i]

omit [Finite F] in
theorem crossMatrix_transpose : (crossMatrix (F := F) (n := n))ᵀ = crossMatrix := by
  ext i j
  change (if incident j.val.1 i.val.2 ∧ incident i.val.1 j.val.2 then (1 : ℝ) else 0) = _
  unfold crossMatrix
  exact ite_congr (propext and_comm) (fun _ => rfl) (fun _ => rfl)

omit [Finite F] in
@[simp] theorem crossMatrix_diag (x : A) : crossMatrix x x = 0 := by
  simp [crossMatrix, x.property]

theorem crossMatrix_eq_edge (x y : A) :
    crossMatrix x y = if (antiflagGraph F (n + 2))ᶜ.Adj x y then 1 else 0 := by
  classical
  by_cases h : x = y
  · subst y
    simp
  · simp [crossMatrix, SimpleGraph.compl_adj, antiflagGraph, h]

private theorem sum_indicator_card {X : Type*} [Fintype X] (p : X → Prop) [DecidablePred p] :
    (∑ x, if p x then (1 : ℝ) else 0) = (Fintype.card {x // p x} : ℝ) := by
  rw [Fintype.card_subtype, ← Finset.sum_filter]
  simp

omit [Finite F] in
private theorem projectiveCount_succ (j : ℕ) :
    projectiveCount F (j + 1) = projectiveCount F j + Nat.card F ^ j := by
  simp only [projectiveCount, Finset.sum_range_succ]

theorem projective_parameters :
    k = l + s ∧ 1 ≤ s ∧ 0 < k := by
  have hq : 1 < Nat.card F := Finite.one_lt_card
  have hs : 1 ≤ s := one_le_pow₀ (by exact_mod_cast hq.le)
  refine ⟨by exact_mod_cast projectiveCount_succ (F := F) n, hs, ?_⟩
  rw [show k = l + s by exact_mod_cast projectiveCount_succ (F := F) n]
  positivity

theorem incidenceMatrix_rows (p : P) : (∑ h, incidenceMatrix p h) = k := by
  classical
  simp only [incidenceMatrix]
  rw [sum_indicator_card]
  exact_mod_cast (Fintype.card_eq_nat_card.trans (card_incident p))

theorem incidenceMatrix_sq :
    (incidenceMatrix (F := F) (n := n)) * incidenceMatrix =
      s • (1 : Matrix P P ℝ) + l • allOnes := by
  classical
  ext p p'
  have hprod : (incidenceMatrix * incidenceMatrix : Matrix P P ℝ) p p' =
      (Fintype.card {h : P // incident p h ∧ incident p' h} : ℝ) := by
    rw [Matrix.mul_apply, ← sum_indicator_card]
    apply Finset.sum_congr rfl
    intro h _
    rw [show incidenceMatrix h p' = incidenceMatrix p' h from
      congrFun (congrFun (incidenceMatrix_transpose (F := F) (n := n)) p') h]
    by_cases hp : incident p h <;> by_cases hp' : incident p' h <;>
      simp [incidenceMatrix, hp, hp']
  rw [hprod]
  by_cases h : p = p'
  · subst p'
    have hc : Fintype.card {h : P // incident p h ∧ incident p h} = projectiveCount F (n + 1) :=
      (Fintype.card_congr (Equiv.subtypeEquiv (Equiv.refl _) fun _ => Iff.intro And.left fun h => ⟨h, h⟩)).trans
        (Fintype.card_eq_nat_card.trans (card_incident p))
    rw [hc]
    simpa [allOnes, add_comm] using (projective_parameters (F := F) (n := n)).1
  · have hc : Fintype.card {z : P // incident p z ∧ incident p' z} = projectiveCount F n :=
      Fintype.card_eq_nat_card.trans (card_common_incident h)
    rw [hc]
    simp [Matrix.one_apply_ne h, allOnes]

private theorem card_incident_not_incident {u p : P} (h : u ≠ p) :
    (Fintype.card {z : P // incident u z ∧ ¬incident p z} : ℝ) = s := by
  classical
  let X := {z : P // incident u z}
  let f (z : X) : Prop := incident p z.val
  have e (b : Bool) : {z : X // if b then f z else ¬f z} ≃
      {z : P // incident u z ∧ (if b then incident p z else ¬incident p z)} := by
    refine ⟨fun z => ⟨z.val.val, z.val.property, z.property⟩,
      fun z => ⟨⟨z.val, z.property.1⟩, z.property.2⟩, fun _ => rfl, fun _ => rfl⟩
  have h₁ : Fintype.card {z : X // f z} = projectiveCount F n := by
    refine (Fintype.card_congr (e true)).trans ?_
    exact Fintype.card_eq_nat_card.trans (card_common_incident h)
  have hX : Fintype.card X = projectiveCount F (n + 1) :=
    Fintype.card_eq_nat_card.trans (card_incident u)
  have h₂ := Fintype.card_subtype_compl f
  rw [h₁, hX, projectiveCount_succ] at h₂
  have hc := Fintype.card_congr (e false)
  simp only [Bool.false_eq_true, ite_false] at hc
  rw [← hc, h₂, Nat.add_sub_cancel_left, Nat.cast_pow]

theorem crossMatrix_pointFiber :
    (crossMatrix (F := F) (n := n)) * pointFiberMatrix = s • (hyperplaneFiberMatrix * incidenceMatrix) := by
  classical
  ext x p
  have hright : (hyperplaneFiberMatrix * incidenceMatrix : Matrix A P ℝ) x p =
      incidenceMatrix x.val.2 p := by
    rw [Matrix.mul_apply]
    simp [hyperplaneFiberMatrix]
  rw [Matrix.smul_apply, hright, Matrix.mul_apply]
  by_cases hp : incident p x.val.2
  · have hne : x.val.1 ≠ p := fun h => x.property (h ▸ hp)
    have hsum : (∑ y : A, crossMatrix x y * pointFiberMatrix y p) =
        (∑ y : A, if y.val.1 = p ∧ incident x.val.1 y.val.2 then (1 : ℝ) else 0) := by
      apply Finset.sum_congr rfl
      intro y _
      by_cases hy : y.val.1 = p
      · simp [crossMatrix, pointFiberMatrix, hy, hp]
      · simp [crossMatrix, pointFiberMatrix, hy]
    let e : {y : A // y.val.1 = p ∧ incident x.val.1 y.val.2} ≃
        {z : P // incident x.val.1 z ∧ ¬incident p z} :=
      ⟨fun y => ⟨y.val.val.2, y.property.2, fun h => y.val.property (by simpa only [y.property.1] using h)⟩,
        fun z => ⟨⟨(p, z.val), z.property.2⟩, rfl, z.property.1⟩,
        fun y => Subtype.ext (Subtype.ext (Prod.ext y.property.1.symm rfl)), fun _ => rfl⟩
    rw [hsum, sum_indicator_card, Fintype.card_congr e, card_incident_not_incident hne]
    simp [incidenceMatrix, (incident_comm _ _).2 hp]
  · have hzero (y : A) : crossMatrix x y * pointFiberMatrix y p = 0 := by
      by_cases hy : y.val.1 = p <;> simp [crossMatrix, pointFiberMatrix, hy, hp]
    simp [hzero, incidenceMatrix, show ¬ incident x.val.2 p from fun h => hp ((incident_comm _ _).1 h)]

private def swapAntiflag : A ≃ A :=
  ⟨fun x => ⟨x.val.swap, fun h => x.property ((incident_comm _ _).1 h)⟩,
    fun x => ⟨x.val.swap, fun h => x.property ((incident_comm _ _).1 h)⟩,
    fun _ => rfl, fun _ => rfl⟩

theorem crossMatrix_hyperplaneFiber :
    (crossMatrix (F := F) (n := n)) * hyperplaneFiberMatrix = s • (pointFiberMatrix * incidenceMatrix) := by
  classical
  ext x p
  have h := congrFun (congrFun (crossMatrix_pointFiber (F := F) (n := n)) (swapAntiflag x)) p
  simp only [Matrix.mul_apply, Matrix.smul_apply] at h ⊢
  rw [← (swapAntiflag (F := F) (n := n)).sum_comp
    (fun y => crossMatrix (swapAntiflag x) y * pointFiberMatrix y p)] at h
  have hswap (y : A) : crossMatrix (swapAntiflag x) (swapAntiflag y) = crossMatrix x y := by
    change (if incident x.val.2 y.val.1 ∧ incident y.val.2 x.val.1 then (1 : ℝ) else 0) = _
    unfold crossMatrix
    exact ite_congr (propext ((and_congr (incident_comm _ _) (incident_comm _ _)).trans and_comm)) (fun _ => rfl) (fun _ => rfl)
  simp only [hswap] at h
  exact h

theorem crossMatrix_rows (x : A) : (∑ y, crossMatrix x y) = s * k := by
  classical
  have h (p : P) := congrFun (congrFun (crossMatrix_pointFiber (F := F) (n := n)) x) p
  have h' := congrArg (fun f : P → ℝ => ∑ p, f p) (funext h)
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at h'
  rw [Finset.sum_comm, ← Finset.mul_sum, Finset.sum_comm (γ := P)] at h'
  simp [pointFiberMatrix, hyperplaneFiberMatrix,
    incidenceMatrix_rows] at h'
  exact h'

end

end InfoTheory.PaperProofs.ShannonUnionProductAntiflag
