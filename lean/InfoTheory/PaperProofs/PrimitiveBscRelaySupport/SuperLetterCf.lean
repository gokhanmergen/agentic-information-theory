import InfoTheory.PaperProofs.PrimitiveBscRelaySupport.SuperLetter
import InfoTheory.PaperProofs.PrimitiveBscRelaySupport.TestEntropy

/-! Application of the published single-letter CF coding input after grouping symbols. -/

open InfoTheory InfoTheory.Bridge
open InfoTheory.Problems.PrimitiveRelayChannelBsc
open InfoTheory.Known.Certificates.PrimitiveRelayChannelBsc

namespace InfoTheory.PaperProofs.PrimitiveBscRelay

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

/-- The channel law with relay observation followed by a test channel. -/
noncomputable def primitiveTestJoint {U : Type} [Fintype U] (W : DMC X (Y × Z))
    (P : ProbDist X) (Q : DMC Z U) : ProbDist ((X × (Y × Z)) × U) :=
  (testAt Q (fun t : X × (Y × Z) => t.2.2)).joint (W.joint P)

/-- The CF information rate for a chosen input distribution and relay test channel. -/
noncomputable def primitiveTestRate {U : Type} [Fintype U] (W : DMC X (Y × Z))
    (P : ProbDist X) (Q : DMC Z U) : ℝ :=
  mutualInfo ((primitiveTestJoint W P Q).map (fun t => (t.1.1, t.1.2.1, t.2)))

/-- The CF pipe cost for a chosen input distribution and relay test channel. -/
noncomputable def primitiveTestCost {U : Type} [Fintype U] (W : DMC X (Y × Z))
    (P : ProbDist X) (Q : DMC Z U) : ℝ :=
  condMutualInfo ((primitiveTestJoint W P Q).map (fun t => (t.1.2.2, t.2, t.1.2.1)))

/-- Young-Han Kim, “Coding Techniques for Primitive Relay Channels,”
Proc. 45th Allerton Conf. Commun. Control Comput., 2007, p. 132, Proposition 3,
Eq. (6), with the code definition on p. 130. Each test feasible for the hard
pipe constraint and the bound on the test alphabet supplies a lower bound on
the uniform-message average-error capacity. -/
def KimPrimitiveCfBound (W : DMC X (Y × Z)) : Prop :=
  ∀ (P : ProbDist X) {k : ℕ} (Q : DMC Z (Fin k)), k ≤ Fintype.card Z + 1 →
    ∀ {R₀ : ℝ}, 0 ≤ R₀ → primitiveTestCost W P Q ≤ R₀ →
      primitiveTestRate W P Q ≤ primitiveCapacity W R₀

/-- The super-letter CF coding reduction for the test alphabets covered by
Kim's published bound. The physical pipe rate may equal the normalized
test cost. Padding requires slack in the message rate only. -/
theorem primitiveAchievable_of_superLetterCf [Nonempty X] (W : DMC X (Y × Z))
    {L : ℕ} (hL : 0 < L) (kim : KimPrimitiveCfBound (primitiveBlockChannel W L))
    (P : ProbDist (Fin L → X)) {k : ℕ} (Q : DMC (Fin L → Z) (Fin k))
    (hcard : k ≤ Fintype.card (Fin L → Z) + 1) {R₀ R : ℝ} (hR₀ : 0 ≤ R₀) (hR : 0 ≤ R)
    (hR' : R * L < primitiveTestRate (primitiveBlockChannel W L) P Q)
    (hR₀' : primitiveTestCost (primitiveBlockChannel W L) P Q ≤ R₀ * L) :
    IsPrimitiveAchievable W R₀ R := by
  let T := R₀ * (L:ℝ)
  let A := { S | IsPrimitiveAchievable (primitiveBlockChannel W L) T S }
  have hcap : R * (L:ℝ) < sSup A :=
    hR'.trans_le (kim P Q hcard (mul_nonneg hR₀ (Nat.cast_nonneg L)) hR₀')
  have hRL0 : 0 ≤ R * (L:ℝ) := mul_nonneg hR (Nat.cast_nonneg L)
  have hne : A.Nonempty := by
    by_contra he
    rw [Set.not_nonempty_iff_eq_empty.mp he, Real.sSup_empty] at hcap
    exact (not_lt_of_ge hRL0) hcap
  obtain ⟨S, hS, hslack⟩ := exists_lt_of_lt_csSup hne hcap
  exact primitiveAchievable_of_superLetter W hL hR₀ hR hslack le_rfl hS

/-- In a BSC primitive relay channel, any cardinality-bounded super-letter test
within the physical pipe budget attains its normalized CF information rate
as a lower bound on the frozen operational capacity. -/
theorem primitiveBscRelayCapacity_ge_superLetterCf {p₁ p₂ R₀ : ℝ}
    (h10 : 0 ≤ p₁) (h11 : p₁ ≤ 1) (h20 : 0 ≤ p₂) (h21 : p₂ ≤ 1) (hR₀ : 0 ≤ R₀)
    {L : ℕ} (hL : 0 < L)
    (kim : KimPrimitiveCfBound (primitiveBlockChannel (bscRelayBroadcast p₁ p₂ h10 h11 h20 h21) L))
    (P : ProbDist (Fin L → Bool)) {k : ℕ} (Q : DMC (Fin L → Bool) (Fin k))
    (hcard : k ≤ Fintype.card (Fin L → Bool) + 1)
    (hpipe : primitiveTestCost (primitiveBlockChannel
      (bscRelayBroadcast p₁ p₂ h10 h11 h20 h21) L) P Q ≤ R₀ * L) :
    primitiveTestRate (primitiveBlockChannel (bscRelayBroadcast p₁ p₂ h10 h11 h20 h21) L) P Q / L ≤
      primitiveBscRelayCapacity p₁ p₂ h10 h11 h20 h21 R₀ := by
  have hLr : (0:ℝ) < L := Nat.cast_pos.mpr hL
  apply le_csSup_of_forall_Ico (isPrimitive_bddAbove h10 h11 h20 h21 R₀)
    (isPrimitive_zero h10 h11 h20 h21 R₀)
  intro r hr hrate
  exact (primitiveAchievable_bsc_iff h10 h11 h20 h21).mp
    (primitiveAchievable_of_superLetterCf _ hL kim P Q hcard hR₀ hr
      ((lt_div_iff₀ hLr).mp hrate) hpipe)

end InfoTheory.PaperProofs.PrimitiveBscRelay
