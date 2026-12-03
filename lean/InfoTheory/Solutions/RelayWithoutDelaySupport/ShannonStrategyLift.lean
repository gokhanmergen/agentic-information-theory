import InfoTheory.Problems.RelayWithoutDelay
import InfoTheory.Bridge.RelayCoding

/-!
# Operational Shannon-strategy lift of a relay without delay

A relay can choose a function from the current observation to its current
action using only the strictly past observations. The lift preserves all
finite code errors and the frozen operational capacity.
-/

open scoped BigOperators

namespace InfoTheory.Solutions.RelayWithoutDelay

open InfoTheory.Problems.RelayWithoutDelay

variable {X X₁ Y₁ Y : Type*} [Fintype X] [Fintype X₁] [Fintype Y₁] [Fintype Y] [DecidableEq Y₁]

/-- Regard a current-observation response function as a strictly causal relay input. -/
noncomputable def strategyLift (W₁ : DMC X Y₁) (W₂ : DMC (X × X₁ × Y₁) Y) :
    RelayChannel X (Y₁ → X₁) Y Y₁ where
  trans x y := W₁.trans x.1 y.2 * W₂.trans (x.1, x.2 y.2, y.2) y.1
  nonneg _ _ := mul_nonneg (W₁.nonneg _ _) (W₂.nonneg _ _)
  sum_one x := by
    rw [Fintype.sum_prod_type_right]
    simp_rw [← Finset.mul_sum, W₂.sum_one, mul_one]
    exact W₁.sum_one x.1

/-- The observation law of the lifted relay is independent of its input. -/
theorem strategyLift_relayMarginal (W₁ : DMC X Y₁) (W₂ : DMC (X × X₁ × Y₁) Y)
    (x : X) (t : Y₁ → X₁) (y₁ : Y₁) :
    (∑ y : Y, (strategyLift W₁ W₂).trans (x, t) (y, y₁)) = W₁.trans x y₁ := by
  simp [strategyLift, ← Finset.mul_sum, W₂.sum_one]

private def toStrict {n : ℕ} (relay : RwdRelay n Y₁ X₁) :
    ∀ i : Fin n, (Fin i.val → Y₁) → Y₁ → X₁ :=
  fun i past current => relay i (Fin.lastCases current past)

private def toInstantaneous {n : ℕ} (relay : ∀ i : Fin n, (Fin i.val → Y₁) → Y₁ → X₁) :
    RwdRelay n Y₁ X₁ :=
  fun i history => relay i (fun j => history j.castSucc) (history (Fin.last i.val))

omit [Fintype X₁] [Fintype Y₁] [DecidableEq Y₁] in
private lemma toInstantaneous_toStrict {n : ℕ} (relay : RwdRelay n Y₁ X₁) :
    toInstantaneous (toStrict relay) = relay := by
  funext i history
  apply congrArg (relay i)
  funext j
  refine Fin.lastCases ?_ (fun k => ?_) j <;> simp

private lemma lift_jointProb (W₁ : DMC X Y₁) (W₂ : DMC (X × X₁ × Y₁) Y) {n : ℕ}
    (x : Fin n → X) (relay : ∀ i : Fin n, (Fin i.val → Y₁) → Y₁ → X₁)
    (y₁ : Fin n → Y₁) (y : Fin n → Y) :
    rwdJointProb W₁ W₂ x (toInstantaneous relay) y₁ y =
      ∏ i : Fin n, (strategyLift W₁ W₂).trans
        (x i, relay i (fun j => y₁ ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩)) (y i, y₁ i) :=
  rfl

/-- The lift preserves achievable rates with the same error, lengths, and message counts. -/
theorem isRwdAchievable_iff_strategyLift (W₁ : DMC X Y₁) (W₂ : DMC (X × X₁ × Y₁) Y)
    (R : ℝ) :
    IsRwdAchievable W₁ W₂ R ↔ IsRelayAchievable (strategyLift W₁ W₂) R := by
  constructor
  · rintro ⟨hR, h⟩
    refine ⟨hR, fun ε hε => ?_⟩
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, fun n hn => ?_⟩
    let M := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)))
    have hM : 0 < M := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
    obtain ⟨enc, relay, dec, herr⟩ := hN n hn
    refine ⟨enc, toStrict relay, dec, ?_⟩
    change rwdAvgError W₁ W₂ (M := M) enc relay dec ≤ ε at herr
    rw [← toInstantaneous_toStrict relay, rwdAvgError, ite_eq_right hM.ne'] at herr
    simpa only [lift_jointProb] using herr
  · rintro ⟨hR, h⟩
    refine ⟨hR, fun ε hε => ?_⟩
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, fun n hn => ?_⟩
    let M := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)))
    have hM : 0 < M := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
    obtain ⟨enc, relay, dec, herr⟩ := hN n hn
    refine ⟨enc, toInstantaneous relay, dec, ?_⟩
    change rwdAvgError W₁ W₂ (M := M) enc (toInstantaneous relay) dec ≤ ε
    rw [rwdAvgError, ite_eq_right hM.ne']
    simpa only [lift_jointProb] using herr

theorem rwdCapacity_eq_strategyLift (W₁ : DMC X Y₁) (W₂ : DMC (X × X₁ × Y₁) Y) :
    rwdCapacity W₁ W₂ = relayCapacity (strategyLift W₁ W₂) := by
  unfold rwdCapacity relayCapacity
  simp_rw [isRwdAchievable_iff_strategyLift]

theorem rwdCapacity_le_strategyLift_cutset (W₁ : DMC X Y₁) (W₂ : DMC (X × X₁ × Y₁) Y) :
    rwdCapacity W₁ W₂ ≤ relayCutsetBound (strategyLift W₁ W₂) := by
  rw [rwdCapacity_eq_strategyLift]
  exact Bridge.relayCapacity_le_cutsetBound _

run_cmd do
  for decl in [``strategyLift, ``strategyLift_relayMarginal, ``isRwdAchievable_iff_strategyLift,
      ``rwdCapacity_eq_strategyLift, ``rwdCapacity_le_strategyLift_cutset] do
    let axioms ← Lean.collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.RelayWithoutDelay
