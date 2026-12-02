import InfoTheory.PaperProofs.MutualInformationSharpContinuitySupport.SatAttain

/-!
# Lean proofs for "Sharp Continuity Phenomena for Classical and Quantum Mutual Information"

Kernel-checked proofs of the classical continuity *upper bounds* of the manuscript
`paper/mutual-information-sharp-continuity/main.tex`, stated for the repository's Core
definitions (`ProbDist`, `tvDistance`, `binaryEntropy`, `log2`, `mutualInfo`,
`condMutualInfo`, `condEntropy`). Here `d = min(|X|, |Y|)` and
`φ_d(ε) = h(ε) + ε log₂(d-1)` for `ε ≤ 1 - 1/d`, `φ_d(ε) = log₂ d` otherwise (`phi d ε`).

| paper | Lean |
|---|---|
| [AS20] (used in Thm 1 Case 1 and Thm 2) | `alhejjiSmith` |
| Thm 1, eq. (equal-marginal), CMI | `theorem1_cmi` |
| Thm 1, MI version (`P_X = Q_X` or `P_Y = Q_Y`) | `theorem1_mi` |
| Thm 1, eq. (equal-marginal-exact) | `theorem1_exact` |
| Thm 2(1), eq. (general-upper), CMI and MI | `theorem2_cmi`, `theorem2_mi` |
| Thm 2(1), eq. (general-upper-combined), CMI and MI | `theorem2_cmi_combined`, `theorem2_mi_combined` |
| Thm 2(1), closed form for `ε ≤ 1 - 1/d` | `theorem2_combined_closed_form` |
| Thm 3, eq. (binary-mi-upper) | `theorem3_upper` |
| Thm 1, sharpness of (equal-marginal-exact) and (equal-marginal) | `theorem1_sharp_exact`, `theorem1_sharp` |
| Thm 2(2), eq. (classical-block) | `theorem2_block` |
| Thm 2(3), eq. (binary-cmi-lower), first line, and the value `1` at `ε = 1/3` | `theorem2_binary_cmi`, `theorem2_binary_cmi_third` |
| Thm 3, eq. (binary-family-val) | `theorem3_family` |
| Thm 4 Parts 1–2, lower bounds for exact extremizers (MI, CMI) | `theorem4_mi_converse`, `theorem4_cmi_converse` |
| Thm 4, eq. (cmi-mi-gap) and strictness iff `d` non-square | `theorem4_gap`, `theorem4_gap_pos_iff` |
| Thm 4 Parts 1–2, attaining pairs and exact-extremizer minima | `theorem4_mi_exact`, `theorem4_cmi_exact` |

The asymptotic expansions (eqs. (binary-expansion), second line of (binary-cmi-lower),
`O(ε/√d)`), Corollary 1, Lemma 1 (so Theorem 4 only for exact extremizers), Theorem 4 Part 3, Proposition 1, Lemma 1 and
Theorem 5 are not formalized here; see the coverage report in
`attempts/conditional-entropy-sharp-continuity/`.

Where the Lean statement is more general than the paper it is noted in the docstring.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.MutualInformationSharpContinuity

/-- **Alhejji–Smith** (the external theorem [AS20] used by the paper): for finite `X` with
`|X| ≥ 2` and any finite `Y`, `|H(X|Y)_P - H(X|Y)_Q| ≤ φ_{|X|}(TV(P, Q))`.
Proved from scratch (fibrewise vertex/Fano bound plus Jensen for the concave `φ_d`). -/
theorem alhejjiSmith {α β : Type*} [Fintype α] [Fintype β] (hα : 2 ≤ Fintype.card α)
    (P Q : ProbDist (α × β)) :
    |condEntropy P - condEntropy Q| ≤ phi (Fintype.card α) (tvDistance P Q) :=
  condEntropy_abs_sub_le_phi hα P Q

/-- **Theorem 1, eq. (equal-marginal)** (CMI): `d = min(|X|,|Y|) ≥ 2`, `TV(P, Q) ≤ ε`, and either
`P_{XZ} = Q_{XZ}` or `P_{YZ} = Q_{YZ}` imply `|I(X;Y|Z)_P - I(X;Y|Z)_Q| ≤ φ_d(ε)`.
(The paper also assumes `ε ≤ 1`; it is not needed here.) -/
theorem theorem1_cmi {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P Q : ProbDist (α × β × γ)) (hd : 2 ≤ min (Fintype.card α) (Fintype.card β)) {ε : ℝ}
    (hε : tvDistance P Q ≤ ε)
    (hmarg : P.map (fun t => (t.1, t.2.2)) = Q.map (fun t => (t.1, t.2.2)) ∨
      P.map (fun t => (t.2.1, t.2.2)) = Q.map (fun t => (t.2.1, t.2.2))) :
    |condMutualInfo P - condMutualInfo Q| ≤ phi (min (Fintype.card α) (Fintype.card β)) ε :=
  cmi_equal_marginal P Q hd hε hmarg

/-- **Theorem 1** (MI version): if `P_X = Q_X` or `P_Y = Q_Y` then
`|I(X;Y)_P - I(X;Y)_Q| ≤ φ_d(ε)`. -/
theorem theorem1_mi {α β : Type*} [Fintype α] [Fintype β] (P Q : ProbDist (α × β))
    (hd : 2 ≤ min (Fintype.card α) (Fintype.card β)) {ε : ℝ} (hε : tvDistance P Q ≤ ε)
    (hmarg : P.fst = Q.fst ∨ P.snd = Q.snd) :
    |mutualInfo P - mutualInfo Q| ≤ phi (min (Fintype.card α) (Fintype.card β)) ε :=
  mi_equal_marginal P Q hd hε hmarg

/-- **Theorem 1, eq. (equal-marginal-exact)**: if `P_{YZ} = Q_{YZ}` and `|X| ≥ 2`, then at the
exact distance `δ = TV(P, Q)`, `|I(X;Y|Z)_P - I(X;Y|Z)_Q| ≤ h(δ) + δ log₂(|X| - 1)` for every
`δ ∈ [0, 1]`. (The paper states this for `|X| = d ≤ |Y|`; the Lean statement drops `|X| ≤ |Y|`.) -/
theorem theorem1_exact {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P Q : ProbDist (α × β × γ)) (hα : 2 ≤ Fintype.card α)
    (hYZ : P.map (fun t => (t.2.1, t.2.2)) = Q.map (fun t => (t.2.1, t.2.2))) :
    |condMutualInfo P - condMutualInfo Q| ≤
      binaryEntropy (tvDistance P Q) + tvDistance P Q * log2 ((Fintype.card α : ℝ) - 1) :=
  cmi_equal_YZ_exact P Q hα hYZ

/-- **Theorem 2(1), eq. (general-upper)** (CMI): for `TV(P, Q) ≤ ε ≤ 1`,
`|I(X;Y|Z)_P - I(X;Y|Z)_Q| ≤ min(log₂ d, 2h(ε) + ε log₂ d)`.
(Holds for all `d ≥ 1`; the paper assumes `d ≥ 2`.) -/
theorem theorem2_cmi {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Nonempty α]
    [Nonempty β] (P Q : ProbDist (α × β × γ)) {ε : ℝ} (hε : tvDistance P Q ≤ ε) (hε1 : ε ≤ 1) :
    |condMutualInfo P - condMutualInfo Q| ≤
      min (log2 (min (Fintype.card α) (Fintype.card β) : ℕ))
        (2 * binaryEntropy ε + ε * log2 (min (Fintype.card α) (Fintype.card β) : ℕ)) :=
  cmi_general P Q hε hε1

/-- **Theorem 2(1), eq. (general-upper)** (MI). -/
theorem theorem2_mi {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (P Q : ProbDist (α × β)) {ε : ℝ} (hε : tvDistance P Q ≤ ε) (hε1 : ε ≤ 1) :
    |mutualInfo P - mutualInfo Q| ≤
      min (log2 (min (Fintype.card α) (Fintype.card β) : ℕ))
        (2 * binaryEntropy ε + ε * log2 (min (Fintype.card α) (Fintype.card β) : ℕ)) :=
  mi_general P Q hε hε1

/-- **Theorem 2(1), eq. (general-upper-combined)** (CMI):
`|ΔI| ≤ min(log₂ d, 2φ_d(ε), 2h(ε) + ε log₂ d)`. -/
theorem theorem2_cmi_combined {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P Q : ProbDist (α × β × γ)) (hd : 2 ≤ min (Fintype.card α) (Fintype.card β)) {ε : ℝ}
    (hε : tvDistance P Q ≤ ε) (hε1 : ε ≤ 1) :
    |condMutualInfo P - condMutualInfo Q| ≤
      min (log2 (min (Fintype.card α) (Fintype.card β) : ℕ))
        (min (2 * phi (min (Fintype.card α) (Fintype.card β)) ε)
          (2 * binaryEntropy ε + ε * log2 (min (Fintype.card α) (Fintype.card β) : ℕ))) :=
  cmi_general_combined P Q hd hε hε1

/-- **Theorem 2(1), eq. (general-upper-combined)** (MI). -/
theorem theorem2_mi_combined {α β : Type*} [Fintype α] [Fintype β] (P Q : ProbDist (α × β))
    (hd : 2 ≤ min (Fintype.card α) (Fintype.card β)) {ε : ℝ} (hε : tvDistance P Q ≤ ε)
    (hε1 : ε ≤ 1) :
    |mutualInfo P - mutualInfo Q| ≤
      min (log2 (min (Fintype.card α) (Fintype.card β) : ℕ))
        (min (2 * phi (min (Fintype.card α) (Fintype.card β)) ε)
          (2 * binaryEntropy ε + ε * log2 (min (Fintype.card α) (Fintype.card β) : ℕ))) :=
  mi_general_combined P Q hd hε hε1

/-- Closed form of the combined bound on `0 ≤ ε ≤ 1 - 1/d` stated after
eq. (general-upper-combined). -/
theorem theorem2_combined_closed_form {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ε ≤ 1 - 1 / (d : ℝ)) :
    min (log2 (d : ℝ)) (min (2 * phi d ε) (2 * binaryEntropy ε + ε * log2 (d : ℝ))) =
      min (log2 (d : ℝ))
        (2 * binaryEntropy ε + ε * min (log2 (d : ℝ)) (2 * log2 ((d : ℝ) - 1))) :=
  combined_closed_form hd hε0 hε

/-- **Theorem 3, eq. (binary-mi-upper)**: if `min(|X|,|Y|) = 2` and `TV(P, Q) ≤ ε ≤ 1`, then
`|I(X;Y)_P - I(X;Y)_Q| ≤ min(1, h(ε) + ε)` (for arbitrary `|Y|`). -/
theorem theorem3_upper {α β : Type*} [Fintype α] [Fintype β] (P Q : ProbDist (α × β))
    (hd : min (Fintype.card α) (Fintype.card β) = 2) {ε : ℝ} (hε : tvDistance P Q ≤ ε)
    (hε1 : ε ≤ 1) :
    |mutualInfo P - mutualInfo Q| ≤ min 1 (binaryEntropy ε + ε) :=
  binary_mi P Q hd hε hε1

/-- **Theorem 1, sharpness of eq. (equal-marginal-exact)**: for `d ≥ 2`, `δ ∈ [0,1]`, there are
`P, Q` on `[d] × [d]` with `P_X = Q_X`, `P_Y = Q_Y`, `TV(P,Q) = δ` and
`I_P - I_Q = h(δ) + δ log₂(d - 1)` (trivial `Z`). -/
theorem theorem1_sharp_exact {d : ℕ} (hd : 2 ≤ d) {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    ∃ P Q : ProbDist (Fin d × Fin d), P.fst = Q.fst ∧ P.snd = Q.snd ∧ tvDistance P Q = δ ∧
      mutualInfo P - mutualInfo Q = binaryEntropy δ + δ * log2 ((d : ℝ) - 1) :=
  theorem1_sharp_exact_mi hd h0 h1

/-- **Theorem 1, sharpness of eq. (equal-marginal)** for every `ε ∈ [0,1]`. -/
theorem theorem1_sharp {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    ∃ P Q : ProbDist (Fin d × Fin d), P.fst = Q.fst ∧ P.snd = Q.snd ∧ tvDistance P Q ≤ ε ∧
      mutualInfo P - mutualInfo Q = phi d ε :=
  theorem1_sharp_mi hd h0 h1

/-- **Theorem 2(2), eq. (classical-block)**: for `2 ≤ k ≤ d - 1` (`m = d - k ≥ 1`) and
`ε ∈ [0,1]`, there are `P, Q` on a `d × d` alphabet (`d = k + m`) with `TV(P,Q) = ε` and
`I_P - I_Q = 2h(ε) + ε log₂((k-1)(d-k)/k)`. -/
theorem theorem2_block {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    ∃ P Q : ProbDist ((Fin k ⊕ Fin m) × (Fin k ⊕ Fin m)),
      Fintype.card (Fin k ⊕ Fin m) = k + m ∧ tvDistance P Q = ε ∧
      mutualInfo P - mutualInfo Q = 2 * binaryEntropy ε + ε * log2 (((k : ℝ) - 1) * m / k) :=
  ⟨_, _, by simp, (block_lower hk hm h0 h1).1, (block_lower hk hm h0 h1).2⟩

/-- **Theorem 2(3), eq. (binary-cmi-lower)** (exact identity; asymptotic expansion not
formalized): for `ε ∈ [0,1]` (paper: `[0, 1/3]`) there are `P, Q` on `{0,1}³` with
`TV(P,Q) = ε` and `I(X;Y|Z)_P - I(X;Y|Z)_Q = (1+ε) h(2ε/(1+ε)) - ε`. -/
theorem theorem2_binary_cmi {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    ∃ P Q : ProbDist (Fin 2 × Fin 2 × Fin 2), tvDistance P Q = ε ∧
      condMutualInfo P - condMutualInfo Q = (1 + ε) * binaryEntropy (2 * ε / (1 + ε)) - ε :=
  ⟨_, _, binary_cmi_example h0 h1⟩

/-- The binary CMI lower bound equals one bit at `ε = 1/3`. -/
theorem theorem2_binary_cmi_third :
    (1 + 1 / 3 : ℝ) * binaryEntropy (2 * (1 / 3) / (1 + 1 / 3)) - 1 / 3 = 1 :=
  binary_cmi_example_third

/-- **Theorem 3, eq. (binary-family-val)**: for `0 < ε ≤ p ≤ 1` (paper: `ε ≤ √2 - 1`), the
`2 × 2` pair `P = diag(1-p, p)`, `Q = [[1-p, ε/2], [ε/2, p-ε]]` has `TV = ε` and
`I_P - I_Q = 2(h(p) - h(p - ε/2)) + p h(ε/p) + ε`. -/
theorem theorem3_family {ε p : ℝ} (hε : 0 < ε) (hεp : ε ≤ p) (hp : p ≤ 1) :
    ∃ P Q : ProbDist (Fin 2 × Fin 2),
      (∀ q, P.pmf q = tab2 (1 - p) 0 0 p q) ∧ (∀ q, Q.pmf q = tab2 (1 - p) (ε / 2) (ε / 2) (p - ε) q) ∧
      tvDistance P Q = ε ∧
      mutualInfo P - mutualInfo Q =
        2 * (binaryEntropy p - binaryEntropy (p - ε / 2)) + p * binaryEntropy (ε / p) + ε :=
  ⟨_, _, fun _ => rfl, fun _ => rfl, (binary_family hε hεp hp).1, (binary_family hε hεp hp).2⟩

/-- **Theorem 4, Part 2 (CMI), exact-extremizer form**: if `|X| = d ≥ 2`,
`I(X;Y|Z)_P = log₂ d` and `I(X;Y|Z)_Q = 0`, then `TV(P, Q) ≥ 1 - (d + m² + m)/(d(2m+1))`,
`m = ⌊√d⌋`. (The reduction of the threshold `ε*_CMI` to exact extremizers, Lemma 1, is not
formalized.) -/
theorem theorem4_cmi_converse {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (hd : 2 ≤ Fintype.card α) (P Q : ProbDist (α × β × γ))
    (hP : condMutualInfo P = log2 (Fintype.card α : ℝ)) (hQ : condMutualInfo Q = 0) :
    epsCMI (Fintype.card α) ≤ tvDistance P Q :=
  cmi_saturation_converse hd P Q hP hQ

/-- **Theorem 4, Part 1 (MI), exact-extremizer form**: if `|X| = d ≥ 2`, `I(X;Y)_P = log₂ d`
and `I(X;Y)_Q = 0`, then `TV(P, Q) ≥ 1 - m/d - (1 - m/√d)²`, `m = ⌊√d⌋`. -/
theorem theorem4_mi_converse {α β : Type*} [Fintype α] [Fintype β] (hd : 2 ≤ Fintype.card α)
    (P Q : ProbDist (α × β)) (hP : mutualInfo P = log2 (Fintype.card α : ℝ))
    (hQ : mutualInfo Q = 0) :
    epsMI (Fintype.card α) ≤ tvDistance P Q :=
  mi_saturation_converse hd P Q hP hQ

/-- **Theorem 4, eq. (cmi-mi-gap)**. -/
theorem theorem4_gap {d : ℕ} (hd : 1 ≤ d) :
    epsMI d - epsCMI d =
      2 * (⌊Real.sqrt d⌋₊ : ℝ) * (Real.sqrt d - ⌊Real.sqrt d⌋₊) * (⌊Real.sqrt d⌋₊ + 1 - Real.sqrt d) /
        ((d : ℝ) * (2 * ⌊Real.sqrt d⌋₊ + 1)) :=
  cmi_mi_gap hd

/-- **Theorem 4**: `ε*_CMI(d) < ε*_MI(d)` iff `d` is not a perfect square (`d ≥ 2`), with equality
otherwise (`theorem4_gap`). -/
theorem theorem4_gap_pos_iff {d : ℕ} (hd : 2 ≤ d) :
    epsCMI d < epsMI d ↔ ¬ ∃ n : ℕ, n * n = d :=
  cmi_mi_gap_pos_iff hd

/-- **Theorem 4, Part 1, for exact extremizers on `[d] × [d]`**: the minimum of `TV(P, Q)` over
pairs with `I(X;Y)_P = log₂ d` and `I(X;Y)_Q = 0` is `ε*_MI(d) = 1 - m/d - (1 - m/√d)²`,
attained by `P = I_d/d`, `Q = s sᵀ`. (The lower bound holds for any `|Y|`:
`theorem4_mi_converse`.) -/
theorem theorem4_mi_exact {d : ℕ} (hd : 2 ≤ d) :
    IsLeast {t : ℝ | ∃ P Q : ProbDist (Fin d × Fin d), mutualInfo P = log2 d ∧
      mutualInfo Q = 0 ∧ tvDistance P Q = t} (epsMI d) := by
  refine ⟨⟨_, _, mi_saturation_attained hd⟩, ?_⟩
  rintro t ⟨P, Q, hP, hQ, rfl⟩
  have hcard : Fintype.card (Fin d) = d := Fintype.card_fin d
  have := theorem4_mi_converse (α := Fin d) (by rw [hcard]; exact hd) P Q
    (by rw [hcard]; exact hP) hQ
  rwa [hcard] at this

/-- **Theorem 4, Part 2, for exact extremizers with `|Z| = 2`**: the minimum of `TV(P, Q)` over
pairs on `[d] × [d] × {0,1}` with `I(X;Y|Z)_P = log₂ d` and `I(X;Y|Z)_Q = 0` is
`ε*_CMI(d) = 1 - (d + m² + m)/(d(2m+1))`. (The lower bound holds for any `|Y|`, `|Z|`:
`theorem4_cmi_converse`.) -/
theorem theorem4_cmi_exact {d : ℕ} (hd : 2 ≤ d) :
    IsLeast {t : ℝ | ∃ P Q : ProbDist (Fin d × Fin d × Bool), condMutualInfo P = log2 d ∧
      condMutualInfo Q = 0 ∧ tvDistance P Q = t} (epsCMI d) := by
  refine ⟨⟨_, _, cmi_saturation_attained hd⟩, ?_⟩
  rintro t ⟨P, Q, hP, hQ, rfl⟩
  have hcard : Fintype.card (Fin d) = d := Fintype.card_fin d
  have := theorem4_cmi_converse (α := Fin d) (by rw [hcard]; exact hd) P Q
    (by rw [hcard]; exact hP) hQ
  rwa [hcard] at this

end InfoTheory.PaperProofs.MutualInformationSharpContinuity

-- Fail the build if any headline result depends on a non-standard axiom.
run_cmd do
  for result in [
      ``InfoTheory.PaperProofs.MutualInformationSharpContinuity.alhejjiSmith,
      ``InfoTheory.PaperProofs.MutualInformationSharpContinuity.theorem1_cmi,
      ``InfoTheory.PaperProofs.MutualInformationSharpContinuity.theorem1_mi,
      ``InfoTheory.PaperProofs.MutualInformationSharpContinuity.theorem1_exact,
      ``InfoTheory.PaperProofs.MutualInformationSharpContinuity.theorem2_cmi,
      ``InfoTheory.PaperProofs.MutualInformationSharpContinuity.theorem2_mi,
      ``InfoTheory.PaperProofs.MutualInformationSharpContinuity.theorem2_cmi_combined,
      ``InfoTheory.PaperProofs.MutualInformationSharpContinuity.theorem2_mi_combined,
      ``InfoTheory.PaperProofs.MutualInformationSharpContinuity.theorem2_combined_closed_form,
      ``InfoTheory.PaperProofs.MutualInformationSharpContinuity.theorem3_upper,
      ``InfoTheory.PaperProofs.MutualInformationSharpContinuity.theorem1_sharp_exact,
      ``InfoTheory.PaperProofs.MutualInformationSharpContinuity.theorem1_sharp,
      ``InfoTheory.PaperProofs.MutualInformationSharpContinuity.theorem2_block,
      ``InfoTheory.PaperProofs.MutualInformationSharpContinuity.theorem2_binary_cmi,
      ``InfoTheory.PaperProofs.MutualInformationSharpContinuity.theorem2_binary_cmi_third,
      ``InfoTheory.PaperProofs.MutualInformationSharpContinuity.theorem3_family,
      ``InfoTheory.PaperProofs.MutualInformationSharpContinuity.theorem4_cmi_converse,
      ``InfoTheory.PaperProofs.MutualInformationSharpContinuity.theorem4_mi_converse,
      ``InfoTheory.PaperProofs.MutualInformationSharpContinuity.theorem4_gap,
      ``InfoTheory.PaperProofs.MutualInformationSharpContinuity.theorem4_gap_pos_iff,
      ``InfoTheory.PaperProofs.MutualInformationSharpContinuity.theorem4_mi_exact,
      ``InfoTheory.PaperProofs.MutualInformationSharpContinuity.theorem4_cmi_exact] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
