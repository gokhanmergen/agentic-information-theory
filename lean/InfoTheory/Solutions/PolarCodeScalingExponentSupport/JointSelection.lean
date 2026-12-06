import InfoTheory.Solutions.PolarCodeScalingExponentSupport.CenterWindow
import InfoTheory.Solutions.PolarCodeScalingExponentSupport.DistanceBudget
import InfoTheory.Solutions.PolarCodeScalingExponentSupport.KernelSelection
import InfoTheory.Solutions.PolarCodeScalingExponentSupport.QuantileBrackets

/-! One multiplier passes all active center-window tests and both distance tests. -/

open scoped BigOperators

namespace InfoTheory.Solutions.PolarCodeScalingExponent

variable {F : Type} [Field F] [Algebra (ZMod 2) F] [Fintype F] [DecidableEq F]
local notation "Scalars" => {a : F // a ≠ 0}
local instance instJointSelectionNonzeroScalar : Nonempty Scalars := ⟨⟨1, one_ne_zero⟩⟩

private abbrev Mesh (n : ℕ) := {f : Fin n → Fin (n + 1) // Monotone f}

private abbrev MeshPrefix (n ℓ : ℕ) := Mesh n × Fin (ℓ + 1)

open Classical in
private theorem meshPrefix_card_le (n ℓ : ℕ) :
    Fintype.card (MeshPrefix n ℓ) ≤ 4 ^ n * (ℓ + 1) := by
  rw [Fintype.card_prod, Fintype.card_fin]
  apply Nat.mul_le_mul_right
  have hb : Fintype.card (Mesh n) ≤ Nat.choose (2 * n) n := by
    rw [← Nat.card_eq_fintype_card]
    exact monotone_bracket_card_le n
  refine hb.trans ?_
  rw [show (4 : ℕ) ^ n = 2 ^ (2 * n) by rw [pow_mul]; norm_num]
  exact Nat.choose_le_two_pow _ _

private theorem uniform_pmf_inverse (f : Scalars → ℝ) :
    (∑ a : Scalars, (ProbDist.uniform : ProbDist Scalars).pmf a * f (scalarInverse a)) =
      ∑ a : Scalars, (ProbDist.uniform : ProbDist Scalars).pmf a * f a := by
  simp only [ProbDist.uniform]
  rw [← Finset.mul_sum, ← Finset.mul_sum, scalarInverse.sum_comp]

open Classical in
/-- The finite sample space contains an invertible kernel passing all the tests
when the sum of the upper bounds on their failure probabilities is below one. -/
theorem exists_field_passing_center_and_distances {ℓ n b D : ℕ} (hℓ : 0 < ℓ) (hn : 0 < n)
    (hb : b ≤ ℓ) (E : (Fin ℓ → ZMod 2) ≃ₗ[ZMod 2] F) {w : ℝ} (hw : 0 ≤ w)
    (budget : (D : ℝ) * (ℓ : ℝ) ^ D * (4 / (2 : ℝ) ^ b) +
      2 * (4 : ℝ) ^ n * ((ℓ : ℝ) + 1) * Real.exp (-w / 4) < 1) :
    ∃ a : Scalars, PassesDistances E b D a ∧
      (∀ f : Mesh n, ∀ {k : ℕ} (hk : k ≤ ℓ),
        (k : ℝ) * Real.log 2 ≤ (ℓ : ℝ) * (meshChannel hn f.val).surprisalMean - 2 * w →
        leftHashTest ((meshChannel hn f.val).labelWordLaw ℓ) (meshChannel hn f.val).physicalNoise
          (fieldPrefixHash E hk (scalarInverse a)) ((meshChannel hn f.val).centerCap ℓ w) ≤ Real.exp (-w / 4)) ∧
      (∀ f : Mesh n, ∀ {k : ℕ} (hk : k ≤ ℓ),
        (ℓ : ℝ) * (meshChannel hn f.val).surprisalMean + 2 * w ≤ (k : ℝ) * Real.log 2 →
        rightHashTest ((meshChannel hn f.val).labelWordLaw ℓ) (meshChannel hn f.val).physicalNoise
          (fieldPrefixHash E hk (scalarInverse a)) ((meshChannel hn f.val).centerListBudget ℓ w) ≤ Real.exp (-w / 4)) := by
  let P : ProbDist Scalars := ProbDist.uniform
  let M := MeshPrefix n ℓ
  let T := Unit ⊕ (M ⊕ M)
  let t := Real.exp (-w / 4)
  let R (x : M) := meshChannel hn x.1.val
  let hk (x : M) : x.2.val ≤ ℓ := Nat.le_of_lt_succ x.2.isLt
  let Left (x : M) : Prop :=
    (x.2.val : ℝ) * Real.log 2 ≤ (ℓ : ℝ) * (R x).surprisalMean - 2 * w
  let Right (x : M) : Prop :=
    (ℓ : ℝ) * (R x).surprisalMean + 2 * w ≤ (x.2.val : ℝ) * Real.log 2
  let left (x : M) (a : Scalars) :=
    leftHashTest ((R x).labelWordLaw ℓ) (R x).physicalNoise
      (fieldPrefixHash E (hk x) a) ((R x).centerCap ℓ w)
  let right (x : M) (a : Scalars) :=
    rightHashTest ((R x).labelWordLaw ℓ) (R x).physicalNoise
      (fieldPrefixHash E (hk x) a) ((R x).centerListBudget ℓ w)
  let cost (k : T) (a : Scalars) : ℝ := match k with
    | .inl _ => distanceCost E b D a
    | .inr (.inl x) => if Left x then left x (scalarInverse a) else 0
    | .inr (.inr x) => if Right x then right x (scalarInverse a) else 0
  let threshold (k : T) : ℝ := match k with
    | .inl _ => 1 / 2
    | .inr _ => t
  have hcost (k : T) (a : Scalars) : 0 ≤ cost k a := by
    rcases k with _ | (x | x)
    · exact distanceCost_nonneg E b D a
    · dsimp only [cost]; split_ifs
      · exact leftHashTest_nonneg _ _ _ _
      · rfl
    · dsimp only [cost]; split_ifs
      · exact rightHashTest_nonneg _ _ _ _
      · rfl
  have hthreshold (k : T) : 0 < threshold k := by
    cases k
    · norm_num [threshold]
    · exact Real.exp_pos _
  let ratio (k : T) := (∑ a, P.pmf a * cost k a) / threshold k
  have hleft (x : M) : ratio (.inr (.inl x)) ≤ t := by
    by_cases hx : Left x
    · change (∑ a, P.pmf a * (if Left x then left x (scalarInverse a) else 0)) / t ≤ t
      simp only [hx, ite_true]
      rw [uniform_pmf_inverse]
      apply (div_le_iff₀ (Real.exp_pos _)).mpr
      have h := (R x).field_leftHash_expected hℓ E (hk x) w hx
      exact h.trans_eq (by dsimp [t]; rw [← Real.exp_add]; congr 1; ring)
    · simpa [ratio, cost, threshold, hx] using (Real.exp_nonneg (-w / 4))
  have hright (x : M) : ratio (.inr (.inr x)) ≤ t := by
    by_cases hx : Right x
    · change (∑ a, P.pmf a * (if Right x then right x (scalarInverse a) else 0)) / t ≤ t
      simp only [hx, ite_true]
      rw [uniform_pmf_inverse]
      apply (div_le_iff₀ (Real.exp_pos _)).mpr
      have h := (R x).field_rightHash_expected hℓ E (hk x) w hx
      refine h.trans ((Real.exp_le_exp.mpr (by linarith only [hw] : -w ≤ -w / 2)).trans_eq ?_)
      dsimp [t]
      rw [← Real.exp_add]
      congr 1
      ring
    · simpa [ratio, cost, threshold, hx] using (Real.exp_nonneg (-w / 4))
  have hdist : ratio (.inl ()) ≤ (D : ℝ) * (ℓ : ℝ) ^ D * (4 / (2 : ℝ) ^ b) := by
    change (∑ a, P.pmf a * distanceCost E b D a) / (1 / 2) ≤ _
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 1 / 2)).mpr
    refine (distanceCost_expected hℓ E hb).trans_eq ?_
    push_cast
    ring
  have hsum : (∑ k, ratio k) < 1 := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [Fintype.sum_unique]
    have hc : (Fintype.card M : ℝ) ≤ (4 : ℝ) ^ n * ((ℓ : ℝ) + 1) := by
      exact_mod_cast meshPrefix_card_le n ℓ
    have hl : (∑ x, ratio (.inr (.inl x))) ≤ (4 : ℝ) ^ n * ((ℓ : ℝ) + 1) * t := by
      refine (Finset.sum_le_sum fun x _ => hleft x).trans ?_
      simpa [nsmul_eq_mul] using mul_le_mul_of_nonneg_right hc (Real.exp_nonneg _)
    have hr : (∑ x, ratio (.inr (.inr x))) ≤ (4 : ℝ) ^ n * ((ℓ : ℝ) + 1) * t := by
      refine (Finset.sum_le_sum fun x _ => hright x).trans ?_
      simpa [nsmul_eq_mul] using mul_le_mul_of_nonneg_right hc (Real.exp_nonneg _)
    refine (add_le_add hdist (add_le_add hl hr)).trans_lt ?_
    change _ < 1 at budget
    dsimp only [t] at *
    linarith only [budget]
  obtain ⟨a, _, ha⟩ := exists_kernel_passing_finite_tests P cost threshold hcost hthreshold hsum
  refine ⟨a, passesDistances_of_cost_le E b D a (ha (.inl ())), ?_, ?_⟩
  · intro f k hk' h
    simpa only [cost, threshold, Left, R, t, ite_eq_left h] using ha (.inr (.inl (f, ⟨k, Nat.lt_succ_of_le hk'⟩)))
  · intro f k hk' h
    simpa only [cost, threshold, Right, R, t, ite_eq_left h] using ha (.inr (.inr (f, ⟨k, Nat.lt_succ_of_le hk'⟩)))

run_cmd do
  let decl := ``exists_field_passing_center_and_distances
  let extra := (← Lean.collectAxioms decl).filter
    fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.PolarCodeScalingExponent
