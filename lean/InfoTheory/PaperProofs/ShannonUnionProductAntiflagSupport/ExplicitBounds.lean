import InfoTheory.PaperProofs.ShannonUnionProductAntiflagSupport.Capacity
import InfoTheory.PaperProofs.ShannonUnionProductAntiflagSupport.RegularGram
import InfoTheory.PaperProofs.ShannonUnionProductAntiflagSupport.FiniteArithmetic
import InfoTheory.Known.Certificates.ShannonCapacityComplementProduct

/-! The 36-vertex orthogonal and 63-vertex symplectic constructions. -/

namespace InfoTheory.PaperProofs.ShannonUnionProductAntiflag

open InfoTheory.Known
open InfoTheory.Known.Certificates.ShannonCapacityComplementProduct
open WitsenhausenForestSubadditivity (MatrixFits)

private def graphFromAdjacency {V : Type*} (a : V → V → Bool)
    (hs : ∀ x y, a x y = a y x) (hd : ∀ x, a x x = false) : SimpleGraph V where
  Adj x y := a x y = true
  symm := ⟨fun x y h => (hs y x).trans h⟩
  loopless := ⟨fun x h => by rw [hd x] at h; contradiction⟩

private theorem orthogonal_adj_diag (x : Fin 36) : adj36 x x = false := by
  rw [orthogonal_adjacency, orthogonal_diagonal]
  decide

private theorem symplectic_adj_diag (x : Fin 63) : adj63 x x = false := by
  rw [symplectic_adjacency, symplectic_diagonal]
  decide

/-- The orthogonality graph on the 36 norm-two projective points. -/
def orthogonalComplement : SimpleGraph (Fin 36) :=
  graphFromAdjacency adj36 orthogonal_symmetric orthogonal_adj_diag

/-- The graph on nonzero binary six-vectors with edges of symplectic pairing one. -/
def symplecticComplement : SimpleGraph (Fin 63) :=
  graphFromAdjacency adj63 symplectic_symmetric symplectic_adj_diag

private theorem original_forces_zero {V : Type*} {F : SimpleGraph V}
    {x y : V} (hne : x ≠ y) (hn : ¬ Fᶜ.Adj x y) : F.Adj x y := by
  classical
  exact not_not.mp (fun ha => hn ⟨hne, ha⟩)

private def orthogonalLeft : Matrix (Fin 36) (Fin 5) (ZMod 3) :=
  Matrix.of point36

private def orthogonalRight : Matrix (Fin 5) (Fin 36) (ZMod 3) :=
  Matrix.of (fun i v => point36 v i)

private theorem orthogonal_fit :
    MatrixFits orthogonalComplementᶜ (orthogonalLeft * orthogonalRight) := by
  constructor
  · intro v
    change dot36 v v ≠ 0
    rw [orthogonal_diagonal]
    decide
  · intro u v hne hn
    have h : adj36 u v = true := original_forces_zero hne hn
    rw [orthogonal_adjacency, decide_eq_true_eq] at h
    exact h

theorem orthogonal_capacity_le : shannonCapacity orthogonalComplementᶜ ≤ 5 := by
  simpa only [Fintype.card_fin, Nat.cast_ofNat] using capacity_le_of_fitting_factor orthogonal_fit

private def paddedLeft : Matrix (Fin 36 ⊕ Unit) (Fin 5 ⊕ Unit) (ZMod 3) :=
  fun x i => match x, i with
    | .inl x, .inl i => point36 x i
    | .inr _, .inr _ => 1
    | _, _ => 0

private def paddedRight : Matrix (Fin 5 ⊕ Unit) (Fin 36 ⊕ Unit) (ZMod 3) :=
  fun i x => paddedLeft x i

/-- A singleton raises the upper bound on the 36-vertex factor to six. -/
def orthogonalPadded : SimpleGraph (Fin 36 ⊕ Unit) :=
  disjointUnionGraph orthogonalComplementᶜ ⊤

theorem orthogonal_padded_capacity_le : shannonCapacity orthogonalPadded ≤ 6 := by
  have h : MatrixFits orthogonalPadded (paddedLeft * paddedRight) := by
    constructor
    · intro x
      cases x with
      | inl x =>
        simpa [Matrix.mul_apply, Fintype.sum_sum_type, paddedLeft, paddedRight, orthogonalLeft, orthogonalRight]
          using orthogonal_fit.1 x
      | inr x =>
        simp [Matrix.mul_apply, Fintype.sum_sum_type, paddedLeft, paddedRight]
    · intro x y hn ha
      cases x <;> cases y
      · simpa [Matrix.mul_apply, Fintype.sum_sum_type, paddedLeft, paddedRight, orthogonalLeft, orthogonalRight] using
          orthogonal_fit.2 _ _ (fun h => hn (congrArg Sum.inl h)) ha
      · simp [Matrix.mul_apply, Fintype.sum_sum_type, paddedLeft, paddedRight]
      · simp [Matrix.mul_apply, Fintype.sum_sum_type, paddedLeft, paddedRight]
      · rename_i x y
        exact (hn (congrArg Sum.inr (Subsingleton.elim x y))).elim
  simpa using capacity_le_of_fitting_factor h

private def symplecticLeft : Matrix (Fin 63) (Unit ⊕ Fin 6) (ZMod 2) :=
  fun u => Sum.elim (fun _ => 1) (point63 u)

private def symplecticRight : Matrix (Unit ⊕ Fin 6) (Fin 63) (ZMod 2) :=
  fun i v => Sum.elim (fun _ => 1) (fun j => point63 v (pairedIndex j)) i

private theorem symplectic_product (u v : Fin 63) :
    (symplecticLeft * symplecticRight) u v = 1 + symplectic63 u v := by
  simp [Matrix.mul_apply, Fintype.sum_sum_type, symplecticLeft, symplecticRight, symplectic63]

theorem symplectic_capacity_le : shannonCapacity symplecticComplementᶜ ≤ 7 := by
  have h : MatrixFits symplecticComplementᶜ (symplecticLeft * symplecticRight) := by
    constructor
    · intro v
      rw [symplectic_product, symplectic_diagonal, add_zero]
      exact one_ne_zero
    · intro u v hne hn
      have h : adj63 u v = true := original_forces_zero hne hn
      rw [symplectic_adjacency, decide_eq_true_eq] at h
      rw [symplectic_product, h]
      decide
  simpa using capacity_le_of_fitting_factor h

private theorem theta_le_from_counts {n d g s : ℕ} [NeZero n]
    (adj : Fin n → Fin n → Bool)
    (hSymm : ∀ x y, adj x y = adj y x)
    (hDiag : ∀ x, adj x x = false)
    (hRow : ∀ x, ∑ y, adjacencyValue (adj x y) = d)
    (hSq : ∀ x y, ∑ z, adjacencyValue (adj x z) * adjacencyValue (adj y z) =
      (if x = y then s ^ 2 else 0) + g)
    (hs : 0 < s) (hg : (g : ℝ) = ((d : ℝ) ^ 2 - (s : ℝ) ^ 2) / (n : ℝ)) :
    lovaszTheta (graphFromAdjacency adj hSymm hDiag) ≤ (n : ℝ) / (1 + (d : ℝ) / (s : ℝ)) := by
  simpa only [Fintype.card_fin] using
    theta_le_of_two_walks (graphFromAdjacency adj hSymm hDiag)
      (fun x y => (adjacencyValue (adj x y) : ℝ)) (Nat.cast_pos.mpr hs) (Nat.cast_nonneg d)
      (fun x y => by rw [hSymm x y]) (fun x => by simp [adjacencyValue, hDiag])
      (fun x y h => by
        change adj x y ≠ true at h
        have hz : adj x y = false := by cases he : adj x y <;> simp_all
        simp [adjacencyValue, hz])
      (fun x => by exact_mod_cast hRow x)
      (fun x y => by
        rw [Fintype.card_fin, ← hg]
        have h := congrArg (fun z : ℕ => (z : ℝ)) (hSq x y)
        by_cases he : x = y
        · simp only [he, ite_true] at h ⊢
          push_cast at h
          exact h
        · simp only [he, ite_false, zero_add] at h ⊢
          push_cast at h
          exact h)

theorem orthogonal_complement_theta_le : lovaszTheta orthogonalComplement ≤ 6 := by
  have h := theta_le_from_counts (n := 36) (d := 15) (g := 6) (s := 3)
    adj36 orthogonal_symmetric orthogonal_adj_diag orthogonal_rows orthogonal_two_walks
    (by decide) (by norm_num)
  norm_num [orthogonalComplement] at h ⊢
  exact h

theorem symplectic_complement_theta_le : lovaszTheta symplecticComplement ≤ 7 := by
  have h := theta_le_from_counts (n := 63) (d := 32) (g := 16) (s := 4)
    adj63 symplectic_symmetric symplectic_adj_diag symplectic_rows symplectic_two_walks
    (by decide) (by norm_num)
  norm_num [symplecticComplement] at h ⊢
  exact h

set_option maxHeartbeats 600000 in
theorem orthogonal_padded_product_indep_ge :
    41 ≤ indepNumber (strongProd orthogonalPadded orthogonalComplement) := by
  classical
  let f (x : Fin 36) : (Fin 36 ⊕ Unit) × Fin 36 := (Sum.inl x, x)
  let g (x : Fin 36) : (Fin 36 ⊕ Unit) × Fin 36 := (Sum.inr (), x)
  let S := Finset.univ.image f
  let T := independentOrthogonalPoints.image g
  have hST : Disjoint S T := by
    refine Finset.disjoint_left.mpr fun z hz ht => ?_
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨v, _, he⟩ := Finset.mem_image.mp ht
    exact Sum.inr_ne_inl (congrArg (fun x : (Fin 36 ⊕ Unit) × Fin 36 => x.1) he)
  refine le_indepNumber_iff.2 ⟨S ∪ T, ?_, ?_⟩
  · intro x hx y hy h
    rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy <;>
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx <;> obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    · have hne : u ≠ v := fun he => h.1 (by rw [he])
      exact (h.2.1.resolve_left (fun he => hne (Sum.inl.inj he))).2 (h.2.2.resolve_left hne)
    · exact h.2.1.elim Sum.inl_ne_inr id
    · exact h.2.1.elim Sum.inr_ne_inl id
    · have hne : u ≠ v := fun he => h.1 (by rw [he])
      have h' : adj36 u v = true := h.2.2.resolve_left hne
      exact Bool.false_ne_true ((independentOrthogonalPoints_nonadj u hu v hv).symm.trans h')
  · rw [Finset.card_union_of_disjoint hST]
    have hf : Function.Injective f := fun _ _ h => congrArg Prod.snd h
    have hg : Function.Injective g := fun _ _ h => congrArg Prod.snd h
    have hS : S.card = 36 := by simp [S, Finset.card_image_of_injective _ hf]
    have hT : T.card = 5 := by
      rw [show T = independentOrthogonalPoints.image g by rfl, Finset.card_image_of_injective _ hg,
        independentOrthogonalPoints_card]
    rw [hS, hT]

theorem diagonal_product_indep_ge {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Fintype.card V ≤ indepNumber (strongProd Gᶜ G) := by
  have h : Problems.ShannonCapacityComplementProduct.graphCompl Gᶜ = (Gᶜ)ᶜ := by
    ext x y
    rfl
  simpa only [h, compl_compl] using card_le_indepNumber_strongProd_compl Gᶜ

theorem symplectic_product_indep_ge :
    63 ≤ indepNumber (strongProd symplecticComplementᶜ symplecticComplement) := by
  simpa only [Fintype.card_fin] using diagonal_product_indep_ge symplecticComplement

/-- The two factors have capacity at most six and their strong product has capacity at least 41. -/
theorem threshold_six_product :
    shannonCapacity orthogonalPadded ≤ 6 ∧
      shannonCapacity orthogonalComplement ≤ 6 ∧
      41 ≤ shannonCapacity (strongProd orthogonalPadded orthogonalComplement) :=
  ⟨orthogonal_padded_capacity_le,
    (shannonCapacity_le_lovaszTheta _).trans orthogonal_complement_theta_le,
    (Nat.cast_le.mpr orthogonal_padded_product_indep_ge).trans (le_shannonCapacity _)⟩

/-- The unpadded factors have capacity at most seven and their product has capacity at least 63. -/
theorem threshold_seven_product :
    shannonCapacity symplecticComplementᶜ ≤ 7 ∧
      shannonCapacity symplecticComplement ≤ 7 ∧
      63 ≤ shannonCapacity (strongProd symplecticComplementᶜ symplecticComplement) :=
  ⟨symplectic_capacity_le,
    (shannonCapacity_le_lovaszTheta _).trans symplectic_complement_theta_le,
    (Nat.cast_le.mpr symplectic_product_indep_ge).trans (le_shannonCapacity _)⟩

end InfoTheory.PaperProofs.ShannonUnionProductAntiflag
