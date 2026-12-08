import InfoTheory.Problems.CognitiveInterferenceChannel
import InfoTheory.Problems.BroadcastChannel
import InfoTheory.Known.Certificates.CognitiveInterferenceChannel

/-!
# The cognitive-IC statement implies the broadcast-channel statement

Formalizes Claims 1–3 (the `⊆` half of Claim 2 suffices) of
`attempts/cognitive-interference-channel/2026-11-26-claude-opus-5-5-audit-and-bc-reduction.md`.

* `rtdInnerBound_subset_martonInnerBound` — if the primary alphabet `X₁` is a singleton
  `{x₁}`, the frozen RTD-type region is contained in Marton's private-message region (with the
  common auxiliary) of the broadcast section `x₂ ↦ W(· | x₁, x₂)`. Marton's auxiliaries are
  `W := (Q, U₀, U₂c)`, `U := U₁ₚ`, `V := U₂ₚ`, `X := X₂`; the four Marton inequalities follow
  from RTD constraints (8)+(3), (11), (8)+(9)+(5) and (6)+(11)+(5) and the chain-rule identity
  `I(U₁ₚ; U₂c U₂ₚ | U₀ X₁ Q) = I(X₁ U₁ₚ; U₂c | U₀ Q) + I(U₁ₚ; U₂ₚ | U₀ U₂c Q)` at constant `X₁`.
* `statement_imp_broadcastChannel_statement` — `CognitiveInterferenceChannel.Statement →
  BroadcastChannel.Statement`: embed a broadcast channel `V` as the cognitive IC with
  `X₁ = Fin 1`; the operational regions coincide (certificate
  `cognitiveICCapacityRegion_eq_bcCapacityRegion_of_subsingleton`), the RTD region lies in
  `martonInnerBound V` (above), and `martonInnerBound V ⊆ bcCapacityRegion V` is Marton's coding
  theorem (`Bridge.martonInnerBound_subset_bcCapacityRegion`).
* `not_statement_of_not_broadcastChannel_statement` — the contrapositive: any counterexample to
  `BroadcastChannel.Statement` (e.g. Huang–Liu–Liu, arXiv:2608.19869, if its global one-letter
  bound is certified) disproves the cognitive-IC statement.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.CognitiveBcReduction

open InfoTheory InfoTheory.Bridge InfoTheory.Known InfoTheory.Known.Operational
open InfoTheory.Problems.CognitiveInterferenceChannel
open InfoTheory.Known.Certificates.CognitiveInterferenceChannel (bcSection
  cognitiveICCapacityRegion_eq_bcCapacityRegion_of_subsingleton)
open InfoTheory.Known.Certificates.BroadcastChannel (joint_eq_map_of_comp)

/-! ### Entropy bookkeeping for pushforwards of one joint law -/

section Entropy

variable {Ω α β γ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]

/-- Two pushforwards that are functions of each other have the same entropy. -/
theorem H_congr (J : ProbDist Ω) (f : Ω → α) (g : Ω → β) (φ : β → α) (ψ : α → β)
    (h1 : ∀ z, f z = φ (g z)) (h2 : ∀ z, g z = ψ (f z)) :
    shannonEntropy (J.map f) = shannonEntropy (J.map g) := by
  have e1 : J.map f = (J.map g).map φ := by
    rw [map_comp_eq, show φ ∘ g = f from funext fun z => (h1 z).symm]
  have e2 : J.map g = (J.map f).map ψ := by
    rw [map_comp_eq, show ψ ∘ f = g from funext fun z => (h2 z).symm]
  apply le_antisymm
  · rw [e1]; exact shannonEntropy_map_le _ _
  · rw [e2]; exact shannonEntropy_map_le _ _

/-- `I(A; B) = H(A) + H(B) - H(A, B)` for pushforwards of one joint law. -/
theorem mi_eq (J : ProbDist Ω) (A : Ω → α) (B : Ω → β) :
    mutualInfo (J.map fun z => (A z, B z)) =
      shannonEntropy (J.map A) + shannonEntropy (J.map B) -
        shannonEntropy (J.map fun z => (A z, B z)) := by
  unfold mutualInfo
  rw [← map_fst_eq_fst, ← map_snd_eq_snd, map_comp_eq, map_comp_eq]
  rfl

/-- `I(A; B | C) = H(A, C) + H(B, C) - H(A, B, C) - H(C)` for pushforwards of one joint law. -/
theorem cmi_eq (J : ProbDist Ω) (A : Ω → α) (B : Ω → β) (C : Ω → γ) :
    condMutualInfo (J.map fun z => (A z, B z, C z)) =
      shannonEntropy (J.map fun z => (A z, C z)) + shannonEntropy (J.map fun z => (B z, C z)) -
        shannonEntropy (J.map fun z => (A z, B z, C z)) - shannonEntropy (J.map C) := by
  unfold condMutualInfo
  simp only [map_comp_eq]
  rfl

/-- Subadditivity `H(A, B) ≤ H(A) + H(B)`. -/
theorem H_pair_le (J : ProbDist Ω) (A : Ω → α) (B : Ω → β) :
    shannonEntropy (J.map fun z => (A z, B z)) ≤
      shannonEntropy (J.map A) + shannonEntropy (J.map B) := by
  have := mi_eq J A B
  have := mutualInfo_nonneg (J.map fun z => (A z, B z))
  linarith

end Entropy

/-! ### The RTD region at a singleton primary alphabet lies inside Marton's region -/

section Inclusion

variable {X₁ X₂ Y₁ Y₂ : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂]

private theorem pmf_map_inj' {α β : Type*} [Fintype α] [Fintype β] (P : ProbDist α)
    (f : α → β) (hf : Function.Injective f) (a : α) : (P.map f).pmf (f a) = P.pmf a := by
  classical
  simp only [ProbDist.map]
  rw [Finset.sum_eq_single a]
  · simp
  · intro a' _ hne
    simp [hf.ne hne]
  · simp

/-- Pointwise relabelling for the tuples of the RTD joint law at a singleton `X₁`. -/
local macro "relab " x1:ident : tactic =>
  `(tactic| (rintro ⟨q, ⟨a, b, c, d, x, x2⟩, y, v⟩; obtain rfl := Subsingleton.elim x $x1;
              first | rfl | (simp <;> exact Subsingleton.elim _ _)))

set_option maxHeartbeats 4000000 in
/-- **One RTD point is a Marton point.** Given a feasible RTD configuration (joint law `J`,
    rates) on a cognitive IC with singleton primary alphabet, the rate pair lies in Marton's
    region of the broadcast section. Only the constraints (3), (5), (6), (8), (9), (11) are
    used. -/
theorem marton_of_rtd_point [Subsingleton X₁] (W : InterferenceChannel X₁ X₂ Y₁ Y₂) (x₁ : X₁)
    {kQ k₀ k₁p k₂c k₂p : ℕ} (Pq : ProbDist (Fin kQ))
    (P : Fin kQ → ProbDist (Fin k₀ × Fin k₁p × Fin k₂c × Fin k₂p × X₁ × X₂))
    (J : ProbDist (Fin kQ × (Fin k₀ × Fin k₁p × Fin k₂c × Fin k₂p × X₁ × X₂) × (Y₁ × Y₂)))
    {R₁ R₂ r₁c r₁p r₂c r₂p rp₁p rp₂c rp₂p : ℝ}
    (h1 : 0 ≤ R₁) (h2 : 0 ≤ R₂) (n1 : 0 ≤ r₁c) (_n2 : 0 ≤ r₁p) (n3 : 0 ≤ r₂c) (_n4 : 0 ≤ r₂p)
    (_n5 : 0 ≤ rp₁p) (n6 : 0 ≤ rp₂c) (n7 : 0 ≤ rp₂p)
    (e1 : R₁ = r₁c + r₁p) (e2 : R₂ = r₂c + r₂p)
    (c3 : rp₁p + rp₂c ≥ condMutualInfo (J.map (fun z =>
        ((z.2.1.2.2.2.2.1, z.2.1.2.1), z.2.1.2.2.1, (z.2.1.1, z.1)))))
    (c5 : rp₁p + rp₂c + rp₂p ≥ condMutualInfo (J.map (fun z =>
        ((z.2.1.2.2.1, z.2.1.2.2.2.1), z.2.1.2.2.2.2.1, (z.2.1.1, z.1)))) +
      condMutualInfo (J.map (fun z =>
        (z.2.1.2.1, (z.2.1.2.2.1, z.2.1.2.2.2.1), (z.2.1.1, z.2.1.2.2.2.2.1, z.1)))))
    (c6 : r₁p + rp₁p ≤ condMutualInfo (J.map (fun z =>
        ((z.2.1.2.2.2.2.1, z.2.1.2.1), z.2.2.1, (z.2.1.1, z.2.1.2.2.1, z.1)))) +
      condMutualInfo (J.map (fun z =>
        ((z.2.1.2.2.2.2.1, z.2.1.2.1), z.2.1.2.2.1, (z.2.1.1, z.1)))))
    (c8 : r₁c + r₁p + r₂c + rp₁p + rp₂c ≤ condMutualInfo (J.map (fun z =>
        ((z.2.1.1, z.2.1.2.2.2.2.1, z.2.1.2.1, z.2.1.2.2.1), z.2.2.1, z.1))) +
      condMutualInfo (J.map (fun z =>
        ((z.2.1.2.2.2.2.1, z.2.1.2.1), z.2.1.2.2.1, (z.2.1.1, z.1)))))
    (c9 : r₂p + rp₂p ≤ condMutualInfo (J.map (fun z =>
        (z.2.1.2.2.2.1, z.2.2.2, (z.2.1.1, z.2.1.2.2.1, z.1)))))
    (c11 : r₁c + r₂c + r₂p + rp₂c + rp₂p ≤ condMutualInfo (J.map (fun z =>
        ((z.2.1.1, z.2.1.2.2.1, z.2.1.2.2.2.1), z.2.2.2, z.1))))
    (hJ : ∀ z, J.pmf z = Pq.pmf z.1 * (P z.1).pmf z.2.1 *
      W.trans (z.2.1.2.2.2.2.1, z.2.1.2.2.2.2.2) z.2.2) :
    (R₁, R₂) ∈ martonInnerBound (bcSection W x₁) := by
  classical
  -- Marton's common auxiliary `W := (Q, U₀, U₂c)`, encoded in `Fin kW`.
  let e := Fintype.equivFin (Fin kQ × Fin k₀ × Fin k₂c)
  -- The input law `p(q) p(u₀, u₁ₚ, u₂c, u₂ₚ, x₁, x₂ | q)`.
  let Pin : ProbDist (Fin kQ × (Fin k₀ × Fin k₁p × Fin k₂c × Fin k₂p × X₁ × X₂)) :=
    { pmf := fun t => Pq.pmf t.1 * (P t.1).pmf t.2
      nonneg := fun t => mul_nonneg (Pq.nonneg _) ((P _).nonneg _)
      sum_one := by
        rw [Fintype.sum_prod_type]
        simp_rw [← Finset.mul_sum, (P _).sum_one, mul_one, Pq.sum_one] }
  let σ : Fin kQ × (Fin k₀ × Fin k₁p × Fin k₂c × Fin k₂p × X₁ × X₂) →
      Fin (Fintype.card (Fin kQ × Fin k₀ × Fin k₂c)) × Fin k₁p × Fin k₂p × X₂ :=
    fun t => (e (t.1, t.2.1, t.2.2.2.1), t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.2)
  -- The input marginal of `J` is `Pin`.
  have hPin : J.map (fun z => (z.1, z.2.1)) = Pin := by
    refine probDist_eq_of_pmf fun ⟨q, a⟩ => ?_
    simp only [ProbDist.map]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single q]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
      · simp only [hJ, ite_true, ← Finset.mul_sum, W.sum_one, mul_one]
        rfl
      · intro a' _ ha
        refine Finset.sum_eq_zero fun y _ => ?_
        simp [ha]
      · simp
    · intro q' _ hq
      refine Finset.sum_eq_zero fun t _ => ?_
      simp [hq]
    · simp
  -- The joint law reassociated as `(input, output)`.
  let r : Fin kQ × (Fin k₀ × Fin k₁p × Fin k₂c × Fin k₂p × X₁ × X₂) × (Y₁ × Y₂) →
      (Fin kQ × (Fin k₀ × Fin k₁p × Fin k₂c × Fin k₂p × X₁ × X₂)) × (Y₁ × Y₂) :=
    fun z => ((z.1, z.2.1), z.2.2)
  have hr : Function.Injective r := by
    rintro ⟨q, a, y⟩ ⟨q', a', y'⟩ h
    simp only [r, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    rfl
  have hK : ∀ z, (J.map r).pmf z = Pin.pmf z.1 * (bcSection W x₁).trans z.1.2.2.2.2.2.2 z.2 := by
    rintro ⟨⟨q, ⟨a0, a1, a2, a3, x, x2⟩⟩, y⟩
    obtain rfl := Subsingleton.elim x x₁
    rw [show (((q, (a0, a1, a2, a3, x, x2)), y) :
        (Fin kQ × (Fin k₀ × Fin k₁p × Fin k₂c × Fin k₂p × X₁ × X₂)) × (Y₁ × Y₂)) =
        r (q, (a0, a1, a2, a3, x, x2), y) from rfl, pmf_map_inj' J r hr, hJ]
    rfl
  refine subset_closure ⟨h1, h2, Fintype.card (Fin kQ × Fin k₀ × Fin k₂c), k₁p, k₂p,
    Pin.map σ, ?_⟩
  intro joint IWU_Y1 IWV_Y2 IU_Y1_W IV_Y2_W IUV_W
  have hjoint : joint = J.map (fun z => (σ (z.1, z.2.1), z.2.2)) := by
    have h := joint_eq_map_of_comp (bcSection W x₁) Pin (fun t => t.2.2.2.2.2.2) σ
      (fun s => s.2.2.2) (fun _ => rfl) joint (fun _ => rfl) (J.map r) hK
    rw [h, map_comp_eq]
    rfl
  -- Marton quantities as pushforwards of `J`.
  have m1 : IWU_Y1 = mutualInfo (J.map (fun z =>
      ((e (z.1, z.2.1.1, z.2.1.2.2.1), z.2.1.2.1), z.2.2.1))) := by
    change mutualInfo (joint.map _) = _
    rw [hjoint, map_comp_eq]; rfl
  have m2 : IWV_Y2 = mutualInfo (J.map (fun z =>
      ((e (z.1, z.2.1.1, z.2.1.2.2.1), z.2.1.2.2.2.1), z.2.2.2))) := by
    change mutualInfo (joint.map _) = _
    rw [hjoint, map_comp_eq]; rfl
  have m3 : IU_Y1_W = condMutualInfo (J.map (fun z =>
      (z.2.1.2.1, z.2.2.1, e (z.1, z.2.1.1, z.2.1.2.2.1)))) := by
    change condMutualInfo (joint.map _) = _
    rw [hjoint, map_comp_eq]; rfl
  have m4 : IV_Y2_W = condMutualInfo (J.map (fun z =>
      (z.2.1.2.2.2.1, z.2.2.2, e (z.1, z.2.1.1, z.2.1.2.2.1)))) := by
    change condMutualInfo (joint.map _) = _
    rw [hjoint, map_comp_eq]; rfl
  have m5 : IUV_W = condMutualInfo (J.map (fun z =>
      (z.2.1.2.1, z.2.1.2.2.2.1, e (z.1, z.2.1.1, z.2.1.2.2.1)))) := by
    change condMutualInfo ((Pin.map σ).map _) = _
    rw [← hPin, map_comp_eq, map_comp_eq]; rfl
  -- Entropy expansions.
  have k8 := cmi_eq J (fun z => (z.2.1.1, z.2.1.2.2.2.2.1, z.2.1.2.1, z.2.1.2.2.1))
    (fun z => z.2.2.1) (fun z => z.1)
  have k11 := cmi_eq J (fun z => (z.2.1.1, z.2.1.2.2.1, z.2.1.2.2.2.1))
    (fun z => z.2.2.2) (fun z => z.1)
  have k12 := cmi_eq J (fun z => z.2.1.2.1) (fun z => (z.2.1.2.2.1, z.2.1.2.2.2.1))
    (fun z => (z.2.1.1, z.2.1.2.2.2.2.1, z.1))
  have kp := cmi_eq J (fun z => (z.2.1.2.2.2.2.1, z.2.1.2.1)) (fun z => z.2.1.2.2.1)
    (fun z => (z.2.1.1, z.1))
  have k9 := cmi_eq J (fun z => z.2.1.2.2.2.1) (fun z => z.2.2.2)
    (fun z => (z.2.1.1, z.2.1.2.2.1, z.1))
  have k6 := cmi_eq J (fun z => (z.2.1.2.2.2.2.1, z.2.1.2.1)) (fun z => z.2.2.1)
    (fun z => (z.2.1.1, z.2.1.2.2.1, z.1))
  have j1 := mi_eq J (fun z => (e (z.1, z.2.1.1, z.2.1.2.2.1), z.2.1.2.1)) (fun z => z.2.2.1)
  have j2 := mi_eq J (fun z => (e (z.1, z.2.1.1, z.2.1.2.2.1), z.2.1.2.2.2.1)) (fun z => z.2.2.2)
  have j3 := cmi_eq J (fun z => z.2.1.2.1) (fun z => z.2.2.1)
    (fun z => e (z.1, z.2.1.1, z.2.1.2.2.1))
  have j4 := cmi_eq J (fun z => z.2.1.2.2.2.1) (fun z => z.2.2.2)
    (fun z => e (z.1, z.2.1.1, z.2.1.2.2.1))
  have j5 := cmi_eq J (fun z => z.2.1.2.1) (fun z => z.2.1.2.2.2.1)
    (fun z => e (z.1, z.2.1.1, z.2.1.2.2.1))
  have s1 := H_pair_le J (fun z => z.2.2.1) (fun z => z.1)
  have s2 := H_pair_le J (fun z => z.2.2.2) (fun z => z.1)
  have p0 := condMutualInfo_nonneg (J.map (fun z =>
        ((z.2.1.2.2.1, z.2.1.2.2.2.1), z.2.1.2.2.2.2.1, (z.2.1.1, z.1))))
  beta_reduce at k8 k11 k12 kp k9 k6 j1 j2 j3 j4 j5 s1 s2
  -- Relabellings (each side is a function of the other; `X₁` is a singleton).
  have g1 := H_congr J
    (fun z => ((z.2.1.1, z.2.1.2.2.2.2.1, z.2.1.2.1, z.2.1.2.2.1), z.1))
    (fun z => (e (z.1, z.2.1.1, z.2.1.2.2.1), z.2.1.2.1))
    (fun t => (((e.symm t.1).2.1, x₁, t.2, (e.symm t.1).2.2), (e.symm t.1).1))
    (fun t => (e (t.2, t.1.1, t.1.2.2.2), t.1.2.2.1)) (by relab x₁) (by relab x₁)
  have g2 := H_congr J
    (fun z => ((z.2.1.1, z.2.1.2.2.2.2.1, z.2.1.2.1, z.2.1.2.2.1), z.2.2.1, z.1))
    (fun z => ((e (z.1, z.2.1.1, z.2.1.2.2.1), z.2.1.2.1), z.2.2.1))
    (fun t => (((e.symm t.1.1).2.1, x₁, t.1.2, (e.symm t.1.1).2.2), t.2, (e.symm t.1.1).1))
    (fun t => ((e (t.2.2, t.1.1, t.1.2.2.2), t.1.2.2.1), t.2.1)) (by relab x₁) (by relab x₁)
  have g3 := H_congr J
    (fun z => ((z.2.1.1, z.2.1.2.2.1, z.2.1.2.2.2.1), z.1))
    (fun z => (e (z.1, z.2.1.1, z.2.1.2.2.1), z.2.1.2.2.2.1))
    (fun t => (((e.symm t.1).2.1, (e.symm t.1).2.2, t.2), (e.symm t.1).1))
    (fun t => (e (t.2, t.1.1, t.1.2.1), t.1.2.2)) (by relab x₁) (by relab x₁)
  have g4 := H_congr J
    (fun z => ((z.2.1.1, z.2.1.2.2.1, z.2.1.2.2.2.1), z.2.2.2, z.1))
    (fun z => ((e (z.1, z.2.1.1, z.2.1.2.2.1), z.2.1.2.2.2.1), z.2.2.2))
    (fun t => (((e.symm t.1.1).2.1, (e.symm t.1.1).2.2, t.1.2), t.2, (e.symm t.1.1).1))
    (fun t => ((e (t.2.2, t.1.1, t.1.2.1), t.1.2.2), t.2.1)) (by relab x₁) (by relab x₁)
  have g5 := H_congr J
    (fun z => (z.2.1.2.1, (z.2.1.1, z.2.1.2.2.2.2.1, z.1)))
    (fun z => ((z.2.1.2.2.2.2.1, z.2.1.2.1), (z.2.1.1, z.1)))
    (fun t => (t.1.2, (t.2.1, t.1.1, t.2.2)))
    (fun t => ((t.2.2.1, t.1), (t.2.1, t.2.2.2))) (by relab x₁) (by relab x₁)
  have g6 := H_congr J
    (fun z => ((z.2.1.2.2.1, z.2.1.2.2.2.1), (z.2.1.1, z.2.1.2.2.2.2.1, z.1)))
    (fun z => (z.2.1.2.2.2.1, e (z.1, z.2.1.1, z.2.1.2.2.1)))
    (fun t => (((e.symm t.2).2.2, t.1), ((e.symm t.2).2.1, x₁, (e.symm t.2).1)))
    (fun t => (t.1.2, e (t.2.2.2, t.2.1, t.1.1))) (by relab x₁) (by relab x₁)
  have g7 := H_congr J
    (fun z => (z.2.1.2.1, (z.2.1.2.2.1, z.2.1.2.2.2.1), (z.2.1.1, z.2.1.2.2.2.2.1, z.1)))
    (fun z => (z.2.1.2.1, z.2.1.2.2.2.1, e (z.1, z.2.1.1, z.2.1.2.2.1)))
    (fun t => (t.1, ((e.symm t.2.2).2.2, t.2.1), ((e.symm t.2.2).2.1, x₁, (e.symm t.2.2).1)))
    (fun t => (t.1, t.2.1.2, e (t.2.2.2.2, t.2.2.1, t.2.1.1))) (by relab x₁) (by relab x₁)
  have g8 := H_congr J
    (fun z => (z.2.1.1, z.2.1.2.2.2.2.1, z.1))
    (fun z => (z.2.1.1, z.1))
    (fun t => (t.1, x₁, t.2))
    (fun t => (t.1, t.2.2)) (by relab x₁) (by relab x₁)
  have g9 := H_congr J
    (fun z => (z.2.1.2.2.1, (z.2.1.1, z.1)))
    (fun z => e (z.1, z.2.1.1, z.2.1.2.2.1))
    (fun t => ((e.symm t).2.2, ((e.symm t).2.1, (e.symm t).1)))
    (fun t => e (t.2.2, t.2.1, t.1)) (by relab x₁) (by relab x₁)
  have g10 := H_congr J
    (fun z => ((z.2.1.2.2.2.2.1, z.2.1.2.1), z.2.1.2.2.1, (z.2.1.1, z.1)))
    (fun z => (z.2.1.2.1, e (z.1, z.2.1.1, z.2.1.2.2.1)))
    (fun t => ((x₁, t.1), (e.symm t.2).2.2, ((e.symm t.2).2.1, (e.symm t.2).1)))
    (fun t => (t.1.2, e (t.2.2.2, t.2.2.1, t.2.1))) (by relab x₁) (by relab x₁)
  have g11 := H_congr J
    (fun z => (z.2.1.2.2.2.1, (z.2.1.1, z.2.1.2.2.1, z.1)))
    (fun z => (z.2.1.2.2.2.1, e (z.1, z.2.1.1, z.2.1.2.2.1)))
    (fun t => (t.1, ((e.symm t.2).2.1, (e.symm t.2).2.2, (e.symm t.2).1)))
    (fun t => (t.1, e (t.2.2.2, t.2.1, t.2.2.1))) (by relab x₁) (by relab x₁)
  have g12 := H_congr J
    (fun z => (z.2.2.2, (z.2.1.1, z.2.1.2.2.1, z.1)))
    (fun z => (z.2.2.2, e (z.1, z.2.1.1, z.2.1.2.2.1)))
    (fun t => (t.1, ((e.symm t.2).2.1, (e.symm t.2).2.2, (e.symm t.2).1)))
    (fun t => (t.1, e (t.2.2.2, t.2.1, t.2.2.1))) (by relab x₁) (by relab x₁)
  have g13 := H_congr J
    (fun z => (z.2.1.2.2.2.1, z.2.2.2, (z.2.1.1, z.2.1.2.2.1, z.1)))
    (fun z => (z.2.1.2.2.2.1, z.2.2.2, e (z.1, z.2.1.1, z.2.1.2.2.1)))
    (fun t => (t.1, t.2.1, ((e.symm t.2.2).2.1, (e.symm t.2.2).2.2, (e.symm t.2.2).1)))
    (fun t => (t.1, t.2.1, e (t.2.2.2.2, t.2.2.1, t.2.2.2.1))) (by relab x₁) (by relab x₁)
  have g14 := H_congr J
    (fun z => (z.2.1.1, z.2.1.2.2.1, z.1))
    (fun z => e (z.1, z.2.1.1, z.2.1.2.2.1))
    (fun t => ((e.symm t).2.1, (e.symm t).2.2, (e.symm t).1))
    (fun t => e (t.2.2, t.1, t.2.1)) (by relab x₁) (by relab x₁)
  have g15 := H_congr J
    (fun z => ((z.2.1.2.2.2.2.1, z.2.1.2.1), (z.2.1.1, z.2.1.2.2.1, z.1)))
    (fun z => (z.2.1.2.1, e (z.1, z.2.1.1, z.2.1.2.2.1)))
    (fun t => ((x₁, t.1), ((e.symm t.2).2.1, (e.symm t.2).2.2, (e.symm t.2).1)))
    (fun t => (t.1.2, e (t.2.2.2, t.2.1, t.2.2.1))) (by relab x₁) (by relab x₁)
  have g16 := H_congr J
    (fun z => (z.2.2.1, (z.2.1.1, z.2.1.2.2.1, z.1)))
    (fun z => (z.2.2.1, e (z.1, z.2.1.1, z.2.1.2.2.1)))
    (fun t => (t.1, ((e.symm t.2).2.1, (e.symm t.2).2.2, (e.symm t.2).1)))
    (fun t => (t.1, e (t.2.2.2, t.2.1, t.2.2.1))) (by relab x₁) (by relab x₁)
  have g17 := H_congr J
    (fun z => ((z.2.1.2.2.2.2.1, z.2.1.2.1), z.2.2.1, (z.2.1.1, z.2.1.2.2.1, z.1)))
    (fun z => (z.2.1.2.1, z.2.2.1, e (z.1, z.2.1.1, z.2.1.2.2.1)))
    (fun t => ((x₁, t.1), t.2.1, ((e.symm t.2.2).2.1, (e.symm t.2.2).2.2, (e.symm t.2.2).1)))
    (fun t => (t.1.2, t.2.1, e (t.2.2.2.2, t.2.2.1, t.2.2.2.1))) (by relab x₁) (by relab x₁)
  -- Single-letter consequences.
  have hI8 : condMutualInfo (J.map (fun z =>
      ((z.2.1.1, z.2.1.2.2.2.2.1, z.2.1.2.1, z.2.1.2.2.1), z.2.2.1, z.1))) ≤ IWU_Y1 := by
    rw [m1, k8, j1]; linarith
  have hI11 : condMutualInfo (J.map (fun z =>
      ((z.2.1.1, z.2.1.2.2.1, z.2.1.2.2.2.1), z.2.2.2, z.1))) ≤ IWV_Y2 := by
    rw [m2, k11, j2]; linarith
  have hchain : condMutualInfo (J.map (fun z =>
        (z.2.1.2.1, (z.2.1.2.2.1, z.2.1.2.2.2.1), (z.2.1.1, z.2.1.2.2.2.2.1, z.1)))) =
      condMutualInfo (J.map (fun z =>
        ((z.2.1.2.2.2.2.1, z.2.1.2.1), z.2.1.2.2.1, (z.2.1.1, z.1)))) + IUV_W := by
    rw [m5, k12, kp, j5]; linarith
  have hI9 : condMutualInfo (J.map (fun z =>
      (z.2.1.2.2.2.1, z.2.2.2, (z.2.1.1, z.2.1.2.2.1, z.1)))) = IV_Y2_W := by
    rw [m4, k9, j4]; linarith
  have hI6 : condMutualInfo (J.map (fun z =>
      ((z.2.1.2.2.2.2.1, z.2.1.2.1), z.2.2.1, (z.2.1.1, z.2.1.2.2.1, z.1)))) = IU_Y1_W := by
    rw [m3, k6, j3]; linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · show R₁ ≤ IWU_Y1
    linarith
  · show R₂ ≤ IWV_Y2
    linarith
  · show R₁ + R₂ ≤ IWU_Y1 + IV_Y2_W - IUV_W
    linarith
  · show R₁ + R₂ ≤ IU_Y1_W + IWV_Y2 - IUV_W
    linarith

/-- **The frozen RTD region at a singleton primary alphabet lies in Marton's region** of the
    broadcast section (audit Claim 2, `⊆`). -/
theorem rtdInnerBound_subset_martonInnerBound [Subsingleton X₁]
    (W : InterferenceChannel X₁ X₂ Y₁ Y₂) (x₁ : X₁) :
    rtdInnerBound W ⊆ martonInnerBound (bcSection W x₁) := by
  refine closure_minimal ?_ isClosed_closure
  rintro ⟨R₁, R₂⟩ ⟨h1, h2, kQ, k₀, k₁p, k₂c, k₂p, Pq, P, r₁c, r₁p, r₂c, r₂p, rp₁p, rp₂c, rp₂p,
    n1, n2, n3, n4, n5, n6, n7, e1, e2, hc⟩
  obtain ⟨-, -, c3, -, c5, c6, -, c8, c9, -, c11⟩ := hc
  exact marton_of_rtd_point W x₁ Pq P _ h1 h2 n1 n2 n3 n4 n5 n6 n7 e1 e2 c3 c5 c6 c8 c9 c11
    (fun _ => rfl)

end Inclusion

/-! ### The reduction between the two frozen statements -/

/-- A broadcast channel `V`, viewed as a cognitive IC with a one-letter primary alphabet. -/
def bcAsCognitive {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]
    (V : BroadcastChannel X Y₁ Y₂) : InterferenceChannel (Fin 1) X Y₁ Y₂ :=
  dmcPrecomp V (fun x => x.2)

theorem bcSection_bcAsCognitive {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]
    (V : BroadcastChannel X Y₁ Y₂) : bcSection (bcAsCognitive V) 0 = V := rfl

/-- **`CognitiveInterferenceChannel.Statement → BroadcastChannel.Statement`.** -/
theorem statement_imp_broadcastChannel_statement :
    Statement → InfoTheory.Problems.BroadcastChannel.Statement := by
  intro h kX kY₁ kY₂ V
  have hc := h 1 kX kY₁ kY₂ (bcAsCognitive V)
  have hop : cognitiveICCapacityRegion (bcAsCognitive V) = bcCapacityRegion V := by
    rw [cognitiveICCapacityRegion_eq_bcCapacityRegion_of_subsingleton _ 0,
      bcSection_bcAsCognitive]
  have hin : rtdInnerBound (bcAsCognitive V) ⊆ martonInnerBound V := by
    rw [← bcSection_bcAsCognitive V]
    exact rtdInnerBound_subset_martonInnerBound _ 0
  refine Set.Subset.antisymm ?_ (martonInnerBound_subset_bcCapacityRegion V)
  rw [← hop, hc]
  exact hin

/-- **Contrapositive**: a counterexample to `BroadcastChannel.Statement` disproves the
    cognitive-IC statement. -/
theorem not_statement_of_not_broadcastChannel_statement
    (h : ¬ InfoTheory.Problems.BroadcastChannel.Statement) : ¬ Statement :=
  fun hs => h (statement_imp_broadcastChannel_statement hs)

end InfoTheory.PaperProofs.CognitiveBcReduction

run_cmd do
  for result in [
      ``InfoTheory.PaperProofs.CognitiveBcReduction.H_congr,
      ``InfoTheory.PaperProofs.CognitiveBcReduction.mi_eq,
      ``InfoTheory.PaperProofs.CognitiveBcReduction.cmi_eq,
      ``InfoTheory.PaperProofs.CognitiveBcReduction.H_pair_le,
      ``InfoTheory.PaperProofs.CognitiveBcReduction.marton_of_rtd_point,
      ``InfoTheory.PaperProofs.CognitiveBcReduction.rtdInnerBound_subset_martonInnerBound,
      ``InfoTheory.PaperProofs.CognitiveBcReduction.bcSection_bcAsCognitive,
      ``InfoTheory.PaperProofs.CognitiveBcReduction.statement_imp_broadcastChannel_statement,
      ``InfoTheory.PaperProofs.CognitiveBcReduction.not_statement_of_not_broadcastChannel_statement] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
