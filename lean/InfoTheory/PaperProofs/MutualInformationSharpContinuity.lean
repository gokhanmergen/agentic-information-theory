import InfoTheory.PaperProofs.MutualInformationSharpContinuitySupport.Binary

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

The sharpness / lower-bound constructions, Theorem 4, Proposition 1, Lemma 1 and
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
      ``InfoTheory.PaperProofs.MutualInformationSharpContinuity.theorem3_upper] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
