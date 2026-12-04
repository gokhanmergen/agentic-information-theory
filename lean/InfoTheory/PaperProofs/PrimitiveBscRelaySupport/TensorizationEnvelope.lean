import InfoTheory.PaperProofs.PrimitiveBscRelaySupport.SuperLetterCf

/-! The unrestricted single-letter CF functional and its finite time-sharing envelope. -/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Known.Operational
open InfoTheory.Solutions.PrimitiveRelayChannelBscSupport (map_fst_eq map_snd_eq)

namespace InfoTheory.PaperProofs.PrimitiveBscRelay

variable {X Y Z U : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype U]

private theorem joint_base_map (W : DMC X (Y × Z)) (P : ProbDist X) (Q : DMC Z U)
    {A : Type} [Fintype A] (f : X × (Y × Z) → A) :
    (primitiveTestJoint W P Q).map (fun a => f a.1) = (W.joint P).map f := by
  rw [← show ((primitiveTestJoint W P Q).map Prod.fst).map f =
      (primitiveTestJoint W P Q).map (fun a => f a.1) by rw [map_comp_eq]; rfl,
    map_fst_eq_fst]
  unfold primitiveTestJoint
  rw [dmc_joint_fst]

/-- The quantity inside the supremum in the paper's single-letter CF formula.
See Young-Han Kim, Proc. Allerton Conf. Commun. Control Comput., 2007,
p. 133, Proposition 4, Eq. (9). The following results concern the finite
information functional and require no coding-theorem premise. -/
noncomputable def primitiveCfTest (W : DMC X (Y × Z)) (P : ProbDist X)
    (Q : DMC Z U) (R₀ : ℝ) : ℝ :=
  let J := primitiveTestJoint W P Q
  min (primitiveTestRate W P Q)
    (mutualInfo (J.map (fun t => (t.1.1,t.1.2.1))) + R₀ -
      condMutualInfo (J.map (fun t => (t.2,t.1.2.2,(t.1.1,t.1.2.1)))))

/-- Equation (9)'s second branch equals the first branch minus the
amount of pipe cost that exceeds the available budget. -/
theorem primitiveCfTest_eq_rate_min (W : DMC X (Y × Z)) (P : ProbDist X)
    (Q : DMC Z U) (R₀ : ℝ) :
    primitiveCfTest W P Q R₀ = min (primitiveTestRate W P Q)
      (primitiveTestRate W P Q + R₀ - primitiveTestCost W P Q) := by
  let L := W.joint P
  let J := primitiveTestJoint W P Q
  let H {A : Type} [Fintype A] (f : ((X × Y × Z) × U) → A) :=
    shannonEntropy (J.map f)
  have hY : H (fun t => (t.2,t.1.2.2,t.1.2.1)) - H (fun t => (t.1.2.2,t.1.2.1)) =
      ∑ a, L.pmf a * shannonEntropy (dmcRow Q a.2.2) := by
    dsimp only [H,J]
    rw [joint_base_map W P Q (fun a => (a.2.2,a.2.1))]
    exact test_entropy L Q (fun a => a.2.2) (fun a => a.2.1)
  have hXY : H (fun t => (t.2,t.1.2.2,(t.1.1,t.1.2.1))) -
      H (fun t => (t.1.2.2,(t.1.1,t.1.2.1))) =
      ∑ a, L.pmf a * shannonEntropy (dmcRow Q a.2.2) := by
    dsimp only [H,J]
    rw [joint_base_map W P Q (fun a => (a.2.2,(a.1,a.2.1)))]
    exact test_entropy L Q (fun a => a.2.2) (fun a => (a.1,a.2.1))
  have hzyu : H (fun t => (t.1.2.2,t.2,t.1.2.1)) = H (fun t => (t.2,t.1.2.2,t.1.2.1)) := by
    symm
    exact H_map_relabel J (fun t => (t.1.2.2,t.2,t.1.2.1))
      ((Equiv.prodAssoc _ _ _).symm.trans
        ((Equiv.prodComm _ _).prodCongr (Equiv.refl _)) |>.trans (Equiv.prodAssoc _ _ _))
  have hyu : H (fun t => (t.1.2.1,t.2)) = H (fun t => (t.2,t.1.2.1)) := by
    symm
    exact H_map_relabel J (fun t => (t.1.2.1,t.2)) (Equiv.prodComm _ _)
  have hxyu : H (fun t => (t.1.1,t.1.2.1,t.2)) = H (fun t => (t.2,(t.1.1,t.1.2.1))) := by
    symm
    exact H_map_relabel J (fun t => (t.1.1,t.1.2.1,t.2))
      ((Equiv.prodAssoc _ _ _).symm.trans (Equiv.prodComm _ _))
  unfold primitiveCfTest primitiveTestRate primitiveTestCost mutualInfo condMutualInfo
  simp only [map_fst_eq, map_snd_eq, map_comp_eq, Function.comp_def]
  congr 1
  dsimp only [H,J] at hY hXY hzyu hyu hxyu
  linarith only [hY,hXY,hzyu,hyu,hxyu]

private theorem primitiveTestRate_le_logCard (W : DMC X (Y × Z)) (P : ProbDist X)
    (Q : DMC Z U) : primitiveTestRate W P Q ≤ log2 (Fintype.card X) := by
  let R := (primitiveTestJoint W P Q).map (fun t => (t.1.1,t.1.2.1,t.2))
  have h := condEntropy_nonneg R
  have : Nonempty X := by
    by_contra h
    have : IsEmpty X := not_nonempty_iff.mp h
    simpa using P.sum_one
  have hcard := shannonEntropy_le_log2_card R.fst
  change mutualInfo R ≤ _
  unfold condEntropy at h
  unfold mutualInfo
  linarith

/-- All finite auxiliary alphabets enter the single-letter supremum. -/
noncomputable def primitiveCfRate (W : DMC X (Y × Z)) (R₀ : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ (A : Type) (_ : Fintype A) (P : ProbDist X) (Q : DMC Z A),
    r = primitiveCfTest W P Q R₀}

private theorem primitiveCfRate_bdd (W : DMC X (Y × Z)) (R₀ : ℝ) :
    BddAbove {r : ℝ | ∃ (A : Type) (_ : Fintype A) (P : ProbDist X) (Q : DMC Z A),
      r = primitiveCfTest W P Q R₀} := by
  refine ⟨log2 (Fintype.card X), ?_⟩
  rintro r ⟨A,hA,P,Q,rfl⟩
  exact (min_le_left _ _).trans (primitiveTestRate_le_logCard W P Q)

private theorem primitiveCfRate_le_logCard (W : DMC X (Y × Z)) (R₀ : ℝ) :
    primitiveCfRate W R₀ ≤ log2 (Fintype.card X) := by
  unfold primitiveCfRate
  apply Real.sSup_le
  · rintro _ ⟨A,hA,P,Q,rfl⟩
    exact (min_le_left _ _).trans (primitiveTestRate_le_logCard W P Q)
  · by_cases h : Nonempty X
    · exact div_nonneg (Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := X))) (Real.log_nonneg (by norm_num))
    · have : IsEmpty X := not_nonempty_iff.mp h
      simp [log2]

/-- At its own pipe cost a finite CF test attains its information rate
inside the single-letter supremum. -/
theorem primitiveTestRate_le_singleLetterCf (W : DMC X (Y × Z)) (P : ProbDist X)
    (Q : DMC Z U) :
    primitiveTestRate W P Q ≤ primitiveCfRate W (primitiveTestCost W P Q) := by
  unfold primitiveCfRate
  apply le_csSup (primitiveCfRate_bdd W _)
  refine ⟨U,inferInstance,P,Q,?_⟩
  rw [primitiveCfTest_eq_rate_min, add_sub_cancel_right, min_self]

/-- Time sharing over a finite number of modes and nonnegative pipe budgets
with the average budget constraint from the manuscript. -/
noncomputable def primitiveTimeSharedCf (W : DMC X (Y × Z)) (R₀ : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ (m : ℕ) (α : ProbDist (Fin m)) (b : Fin m → ℝ),
    (∀ j, 0 ≤ b j) ∧ (∑ j, α.pmf j * b j) ≤ R₀ ∧
      r = ∑ j, α.pmf j * primitiveCfRate W (b j)}

private theorem primitiveTimeSharedCf_bdd (W : DMC X (Y × Z)) (R₀ : ℝ) :
    BddAbove {r : ℝ | ∃ (m : ℕ) (α : ProbDist (Fin m)) (b : Fin m → ℝ),
      (∀ j, 0 ≤ b j) ∧ (∑ j, α.pmf j * b j) ≤ R₀ ∧
        r = ∑ j, α.pmf j * primitiveCfRate W (b j)} := by
  refine ⟨log2 (Fintype.card X), ?_⟩
  rintro _ ⟨m,α,b,_,_,rfl⟩
  calc
    _ ≤ ∑ j, α.pmf j * log2 (Fintype.card X) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
        (primitiveCfRate_le_logCard W (b j)) (α.nonneg j)
    _ = _ := by rw [← Finset.sum_mul, α.sum_one, one_mul]

/-- Any finite mixture of valid tests attains the weighted information rate
when their weighted pipe costs fit in the physical budget. -/
theorem primitiveTimeSharedCf_ge_tests {m : ℕ} {V : Fin m → Type} [∀ j, Fintype (V j)]
    (W : DMC X (Y × Z)) (P : Fin m → ProbDist X) (Q : ∀ j, DMC Z (V j))
    (α : ProbDist (Fin m)) {R₀ : ℝ}
    (hcost : (∑ j, α.pmf j * primitiveTestCost W (P j) (Q j)) ≤ R₀) :
    (∑ j, α.pmf j * primitiveTestRate W (P j) (Q j)) ≤ primitiveTimeSharedCf W R₀ := by
  refine (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    (primitiveTestRate_le_singleLetterCf W (P j) (Q j)) (α.nonneg j)).trans ?_
  unfold primitiveTimeSharedCf
  apply le_csSup (primitiveTimeSharedCf_bdd W R₀)
  exact ⟨m,α,fun j => primitiveTestCost W (P j) (Q j),
    fun j => condMutualInfo_nonneg _, hcost,rfl⟩

end InfoTheory.PaperProofs.PrimitiveBscRelay
