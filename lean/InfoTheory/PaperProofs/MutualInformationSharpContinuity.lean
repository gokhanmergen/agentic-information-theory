import InfoTheory.PaperProofs.MutualInformationSharpContinuitySupport.QuantumStability

/-!
# Lean proofs for "Sharp Continuity Phenomena for Classical and Quantum Mutual Information"

Kernel-checked proofs of the classical results of the manuscript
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
| Lemma 1, Part 1 (classical stability reduction), eq. (stab-classical) | `lemma1_classical` |
| Thm 4 Parts 1–2, eqs. (eps-mi), (eps-cmi): `ε*` defined by sup/inf over all finite alphabets | `theorem4_mi_threshold`, `theorem4_cmi_threshold` |
| Cor 1 (small-`ε` dichotomy for `M_d` and `M_d^c`) | `cor1_mi_two`, `cor1_mi_ge3`, `cor1_cmi` |
| Thm 2(2), `k = max(2, ⌊√d⌋)`: `≥ 2h(ε) + ε log₂ d - 24ε/√d` | `theorem2_block_sqrt` |
| Thm 2(3), second line of eq. (binary-cmi-lower) (`O(ε²)` expansion) | `theorem2_binary_cmi_expansion` |
| Thm 3, eq. (binary-expansion) (`O(ε²)` expansion at `p = √ε/2`) | `theorem3_expansion` |
| Thm 5(1) (pure-state refutation for all `d ≥ 2`) and the attaining pair of Thm 4(3) | `theorem5_pure_refutation` |
| Thm 5(1), classical `d = 2` comparison | `theorem5_binary_classical` |
| Thm 4(3), lower bound `T ≥ √(1 - 1/d)` for exact extremizers (`I_ρ = 2 log₂ d`, `I_σ = 0`, `d = d_A`) | `theorem4_qmi_converse` |
| Thm 4(3), minimum of `T` over exact extremizers on `ℂ^d ⊗ ℂ^d` is `√(1 - 1/d)` (attained by `(Φ_d, |00⟩)`) | `theorem4_qmi_exact` |
| Thm 5(2), eqs. (quantum-block-states), (quantum-block-val): `T = ε` and the MI gap | `theorem5_block` |
| Thm 5(2), eq. (quantum-block-asymp), `k = max(2, ⌊d^{1/3}⌋)`, `d ≥ 8`, remainder in `[-27ε/d, 0]` | `theorem5_block_asymp` |
| Lemma 1(2) ingredient: quantum Pinsker `2T(ρ,τ)² ≤ D(ρ‖τ)` (nats); `2T(ρ, ρ_A⊗ρ_B)² ≤ (ln 2) I(A;B)_ρ`; against `(I/d)⊗diag μ` | `pinsker_basis`, `pinsker_qMI`, `pinsker_omega` |
| Lemma 1(2) ingredients: Powers–Størmer `Re tr √ρ√σ ≥ 1 - T`; square polar decomposition; the `ρ`-side purification step | `powers_stormer`, `exists_polar`, `rho_side` |
| Lemma 1(2), eq. (stab-quantum) (no `d ≤ d_B`, any `η`; `B̃ = ℂ^{d_B} ⊗ ℂ^{d²}`, index `b·d² + c`) | `lemma1_quantum` |
| Thm 4(3), eq. (eps-qmi): `ε*_QMI(d) = √(1 - 1/d)` with `M_d^Q`, `ε*_QMI` the sup/inf over all finite dimensions (`qmiModulus`, `epsStarQMI`), saturated at the threshold | `theorem4_qmi_threshold` |

The moduli `M_d(ε)`, `M_d^c(ε)` are `miModulus`, `cmiModulus` (suprema over all finite alphabets
`α β γ : Type` with `min(|α|,|β|) = d`) and the thresholds are `epsStarMI`, `epsStarCMI`
(infima of `{ε ∈ [0,1] : M = log₂ d}`), exactly as in the paper's Section II. The quantum
modulus `M_d^Q(ε)` is `qmiModulus` (supremum over all `d_A, d_B : ℕ` with `min(d_A, d_B) = d`)
and `ε*_QMI` is `epsStarQMI` (infimum of `{ε ∈ [0,1] : M_d^Q(ε) = 2 log₂ d}`).

Quantum objects are the Core ones (`DensityMatrix`, `vonNeumannEntropy`, `matEntropy`,
`partialTraceA/B`, `traceDistance`); `qMutualInfo dA dB ρ = S(ρ_A) + S(ρ_B) - S(ρ_AB)`.
Not formalized here: Proposition 1 and Table II (certified separately by exact computation).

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

/-- **Lemma 1, Part 1 (classical stability reduction)**: if `|X| = d ≥ 2`, `η ≥ 0`,
`I(X;Y|Z)_P ≥ log₂ d - η` and `I(X;Y|Z)_Q ≤ η`, then on the augmented alphabet
`X × (Y ⊔ X) × Z` (fresh symbols `y*_x = inr x`; `|Z|` unchanged) there are `P̃, Q̃` with
`I(X;Y|Z)_{P̃} = log₂ d`, `I(X;Y|Z)_{Q̃} = 0` and
`TV(P̃, Q̃) ≤ TV(P, Q) + 2 (ln 2) η + √(2 (ln 2) η)`.
(The paper assumes `d ≤ |Y|` and `η ∈ (0,1)`; neither is needed.) -/
theorem lemma1_classical {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (hd : 2 ≤ Fintype.card α) {η : ℝ} (hη : 0 ≤ η) (P Q : ProbDist (α × β × γ))
    (hP : log2 (Fintype.card α : ℝ) - η ≤ condMutualInfo P) (hQ : condMutualInfo Q ≤ η) :
    ∃ P' Q' : ProbDist (α × (β ⊕ α) × γ),
      condMutualInfo P' = log2 (Fintype.card α : ℝ) ∧ condMutualInfo Q' = 0 ∧
      tvDistance P' Q' ≤
        tvDistance P Q + 2 * Real.log 2 * η + Real.sqrt (2 * Real.log 2 * η) :=
  stability_classical hd hη P Q hP hQ

/-- **Theorem 4, Part 1, eq. (eps-mi)**: with `M_d(ε)` the supremum over all finite alphabets
with `min(|X|,|Y|) = d` and `ε*_MI(d) = inf { ε ∈ [0,1] : M_d(ε) = log₂ d }`,
`ε*_MI(d) = 1 - m/d - (1 - m/√d)²`, `m = ⌊√d⌋`, for every `d ≥ 2`. -/
theorem theorem4_mi_threshold {d : ℕ} (hd : 2 ≤ d) :
    epsStarMI d =
      1 - (⌊Real.sqrt d⌋₊ : ℝ) / d - (1 - (⌊Real.sqrt d⌋₊ : ℝ) / Real.sqrt d) ^ 2 :=
  epsStarMI_eq hd

/-- **Theorem 4, Part 2, eq. (eps-cmi)**: with `M_d^c(ε)` the supremum over all finite alphabets
(arbitrary finite `Z`) and `ε*_CMI(d) = inf { ε ∈ [0,1] : M_d^c(ε) = log₂ d }`,
`ε*_CMI(d) = 1 - (d + m² + m)/(d(2m+1))`, `m = ⌊√d⌋`, for every `d ≥ 2`
(attained with `|Z| = 2`: `theorem4_cmi_exact`). -/
theorem theorem4_cmi_threshold {d : ℕ} (hd : 2 ≤ d) :
    epsStarCMI d =
      1 - ((d : ℝ) + (⌊Real.sqrt d⌋₊ : ℝ) ^ 2 + ⌊Real.sqrt d⌋₊) /
        ((d : ℝ) * (2 * ⌊Real.sqrt d⌋₊ + 1)) :=
  epsStarCMI_eq hd

/-- **Corollary 1** (`d = 2`): `M_2(ε) / (ε log₂(1/ε)) → 1` as `ε → 0⁺`. -/
theorem cor1_mi_two :
    Filter.Tendsto (fun ε => miModulus 2 ε / (ε * log2 (1 / ε)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) :=
  dichotomy_mi_two

/-- **Corollary 1** (`d ≥ 3`): `M_d(ε) / (ε log₂(1/ε)) → 2` as `ε → 0⁺`. -/
theorem cor1_mi_ge3 {d : ℕ} (hd : 3 ≤ d) :
    Filter.Tendsto (fun ε => miModulus d ε / (ε * log2 (1 / ε)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 2) :=
  dichotomy_mi_ge3 hd

/-- **Corollary 1** (CMI): `M_d^c(ε) / (ε log₂(1/ε)) → 2` as `ε → 0⁺`, for every `d ≥ 2`. -/
theorem cor1_cmi {d : ℕ} (hd : 2 ≤ d) :
    Filter.Tendsto (fun ε => cmiModulus d ε / (ε * log2 (1 / ε)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 2) :=
  dichotomy_cmi hd

/-- **Theorem 2(2), `k = max(2, ⌊√d⌋)`**: for every `d ≥ 3` and `ε ∈ [0,1]` there are `P, Q` on a
`d × d` alphabet with `TV(P, Q) = ε` and `I_P - I_Q ≥ 2h(ε) + ε log₂ d - 24 ε / √d`. -/
theorem theorem2_block_sqrt {d : ℕ} (hd : 3 ≤ d) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    ∃ P Q : ProbDist ((Fin (max 2 ⌊Real.sqrt d⌋₊) ⊕ Fin (d - max 2 ⌊Real.sqrt d⌋₊)) ×
        (Fin (max 2 ⌊Real.sqrt d⌋₊) ⊕ Fin (d - max 2 ⌊Real.sqrt d⌋₊))),
      Fintype.card (Fin (max 2 ⌊Real.sqrt d⌋₊) ⊕ Fin (d - max 2 ⌊Real.sqrt d⌋₊)) = d ∧
      tvDistance P Q = ε ∧
      2 * binaryEntropy ε + ε * log2 d - 24 * ε / Real.sqrt d ≤ mutualInfo P - mutualInfo Q :=
  block_sqrt_lower hd h0 h1

/-- **Theorem 2(3), second line of eq. (binary-cmi-lower)**:
`(1+ε) h(2ε/(1+ε)) - ε = 2ε log₂(1/ε) + (2/ln 2 - 3) ε + O(ε²)` as `ε → 0⁺`. -/
theorem theorem2_binary_cmi_expansion :
    Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
      (fun ε : ℝ => ((1 + ε) * binaryEntropy (2 * ε / (1 + ε)) - ε) -
        (2 * ε * log2 (1 / ε) + (2 / Real.log 2 - 3) * ε)) (fun ε => ε ^ 2) :=
  binaryCmi_expansion

/-- **Theorem 3, eq. (binary-expansion)**: for `0 < ε ≤ 1/4` the family (binary-family) with
`p = √ε/2` is valid (`TV = ε`, value (binary-family-val)), and its value is
`h(ε) + ε - ε^{3/2}/ln 2 + O(ε²)` as `ε → 0⁺` (`ε^{3/2}` written `ε √ε`). -/
theorem theorem3_expansion :
    (∀ ε : ℝ, 0 < ε → ε ≤ 1 / 4 →
      ∃ P Q : ProbDist (Fin 2 × Fin 2), tvDistance P Q = ε ∧
        mutualInfo P - mutualInfo Q =
          2 * (binaryEntropy (Real.sqrt ε / 2) - binaryEntropy (Real.sqrt ε / 2 - ε / 2)) +
            (Real.sqrt ε / 2) * binaryEntropy (ε / (Real.sqrt ε / 2)) + ε) ∧
    Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
      (fun ε : ℝ => (2 * (binaryEntropy (Real.sqrt ε / 2) -
          binaryEntropy (Real.sqrt ε / 2 - ε / 2)) +
          (Real.sqrt ε / 2) * binaryEntropy (ε / (Real.sqrt ε / 2)) + ε) -
        (binaryEntropy ε + ε - ε * Real.sqrt ε / Real.log 2)) (fun ε => ε ^ 2) := by
  refine ⟨fun ε h0 h1 => ?_, binaryFamily_expansion⟩
  have hs : Real.sqrt ε ≤ 1 / 2 := by
    rw [show (1 : ℝ) / 2 = Real.sqrt (1 / 4) by
      rw [show (1 : ℝ) / 4 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt h1
  have hεp : ε ≤ Real.sqrt ε / 2 := by
    have h := Real.sq_sqrt h0.le
    nlinarith [Real.sqrt_nonneg ε]
  obtain ⟨P, Q, _, _, htv, hval⟩ := theorem3_family h0 hεp (by linarith)
  exact ⟨P, Q, htv, hval⟩

/-- **Theorem 5(1)** (and the attaining pair of Theorem 4(3)): for every `d ≥ 2`, the pure states
`ρ = |Φ_d⟩⟨Φ_d|` and `σ = |00⟩⟨00|` on `ℂ^d ⊗ ℂ^d` satisfy `T(ρ, σ) = ε := √(1 - 1/d)`,
`ε < 1 - d⁻²`, `I(A;B)_ρ = 2 log₂ d`, `I(A;B)_σ = 0`, and
`|I(A;B)_ρ - I(A;B)_σ| > h(ε) + ε log₂(d² - 1)`. -/
theorem theorem5_pure_refutation {d : ℕ} (hd : 2 ≤ d) :
    traceDistance (pureState (phiVec d) (phiVec_norm (by omega)))
        (pureState (e00 d) (e00_norm (by omega))) = Real.sqrt (1 - 1 / d) ∧
      Real.sqrt (1 - 1 / (d : ℝ)) < 1 - 1 / (d : ℝ) ^ 2 ∧
      qMutualInfo d d (pureState (phiVec d) (phiVec_norm (by omega))) = 2 * log2 d ∧
      qMutualInfo d d (pureState (e00 d) (e00_norm (by omega))) = 0 ∧
      binaryEntropy (Real.sqrt (1 - 1 / d)) + Real.sqrt (1 - 1 / d) * log2 ((d : ℝ) ^ 2 - 1) <
        |qMutualInfo d d (pureState (phiVec d) (phiVec_norm (by omega))) -
          qMutualInfo d d (pureState (e00 d) (e00_norm (by omega)))| := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hlt := sqrt_lt_one_sub_inv_sq hd
  refine ⟨traceDistance_phi_e00 hd, hlt, qMI_phi (by omega), qMI_e00 (by omega), ?_⟩
  rw [qMI_phi (by omega), qMI_e00 (by omega), sub_zero]
  have hlog : 0 ≤ log2 (d : ℝ) :=
    div_nonneg (Real.log_nonneg (by linarith)) (Real.log_nonneg (by norm_num))
  rw [abs_of_nonneg (by linarith)]
  set t := Real.sqrt (1 - 1 / (d : ℝ))
  have ht0 : 0 < t := Real.sqrt_pos.mpr (by
    have : 1 / (d : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hd0 (by norm_num)]; linarith
    linarith)
  have hD : (2 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
  have ht1 : t < 1 := by
    have : 1 - 1 / (d : ℝ) ^ 2 < 1 := by have : 0 < 1 / (d : ℝ) ^ 2 := by positivity
                                         linarith
    linarith
  have hne : t * (d : ℝ) ^ 2 ≠ (d : ℝ) ^ 2 - 1 := by
    intro h
    have : t = 1 - 1 / (d : ℝ) ^ 2 := by field_simp; linarith
    linarith
  have := fano_strict hD ht0 ht1 hne
  have e : log2 ((d : ℝ) ^ 2) = 2 * log2 d := by
    unfold log2; rw [Real.log_pow]; push_cast; ring
  linarith

/-- **Theorem 5(1), classical comparison at `d = 2`**: by Theorem 3, no classical pair with
`min(|X|,|Y|) = 2` and `TV(P, Q) ≤ ε ≤ 3/4` violates `h(ε) + ε log₂ 3`. -/
theorem theorem5_binary_classical {α β : Type*} [Fintype α] [Fintype β] (P Q : ProbDist (α × β))
    (hd : min (Fintype.card α) (Fintype.card β) = 2) {ε : ℝ} (h0 : 0 ≤ ε) (hε : tvDistance P Q ≤ ε)
    (h1 : ε ≤ 3 / 4) :
    |mutualInfo P - mutualInfo Q| ≤ binaryEntropy ε + ε * log2 3 := by
  have h := (theorem3_upper P Q hd hε (by linarith)).trans (min_le_right _ _)
  have hl3 : 1 ≤ log2 3 := by
    unfold log2
    rw [le_div_iff₀ (Real.log_pos (by norm_num)), one_mul]
    exact Real.log_le_log (by norm_num) (by norm_num)
  nlinarith

/-- **Theorem 5(2), eqs. (quantum-block-states) and (quantum-block-val).** For `2 ≤ k ≤ d - 1`
(so `d ≥ 3`) and `ε ∈ [0, 1]`, the block-isotropic states on `ℂ^d ⊗ ℂ^d`
`ρ = (1-ε)|Φ_k⟩⟨Φ_k| + ε|Φ_{d-k}⟩⟨Φ_{d-k}|` (`blockRho`) and
`σ = (1-ε)|Φ_k⟩⟨Φ_k| + ε (Π_{k×k} - |Φ_k⟩⟨Φ_k|)/(k²-1)` (`blockSigma`) satisfy `T(ρ, σ) = ε` and
`I(A;B)_ρ - I(A;B)_σ = 2 h(ε) + ε log₂((k²-1)(d-k)²/k²)`. -/
theorem theorem5_block {d k : ℕ} (hk : 2 ≤ k) (hkd : k < d) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    traceDistance (blockRho d k hk hkd ε h0 h1) (blockSigma d k hk hkd ε h0 h1) = ε ∧
      qMutualInfo d d (blockRho d k hk hkd ε h0 h1) -
          qMutualInfo d d (blockSigma d k hk hkd ε h0 h1) =
        2 * binaryEntropy ε +
          ε * log2 (((k : ℝ) ^ 2 - 1) * ((d : ℝ) - k) ^ 2 / (k : ℝ) ^ 2) :=
  ⟨traceDistance_block hk hkd h0 h1, block_val hk hkd h0 h1⟩

/-- **Theorem 5(2), eq. (quantum-block-asymp)**, with an explicit remainder: for `d ≥ 8` and
`k = max(2, ⌊d^{1/3}⌋)` (`kCube d`), for every `ε ∈ [0, 1]`, `T(ρ, σ) = ε` and
`I(A;B)_ρ - I(A;B)_σ = 2h(ε) + 2ε log₂ d - (3/ln 2) ε d^{-2/3} + R` with `-27ε/d ≤ R ≤ 0`
(so `R = O(ε d⁻¹)` uniformly in `ε`). -/
theorem theorem5_block_asymp {d : ℕ} (hd : 8 ≤ d) :
    ∃ (hk : 2 ≤ kCube d) (hkd : kCube d < d), ∀ (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1),
      traceDistance (blockRho d (kCube d) hk hkd ε h0 h1)
          (blockSigma d (kCube d) hk hkd ε h0 h1) = ε ∧
        2 * binaryEntropy ε + 2 * ε * log2 d -
            3 / Real.log 2 * ε * (d : ℝ) ^ (-(2 : ℝ) / 3) - 27 * ε / d ≤
          qMutualInfo d d (blockRho d (kCube d) hk hkd ε h0 h1) -
            qMutualInfo d d (blockSigma d (kCube d) hk hkd ε h0 h1) ∧
        qMutualInfo d d (blockRho d (kCube d) hk hkd ε h0 h1) -
            qMutualInfo d d (blockSigma d (kCube d) hk hkd ε h0 h1) ≤
          2 * binaryEntropy ε + 2 * ε * log2 d -
            3 / Real.log 2 * ε * (d : ℝ) ^ (-(2 : ℝ) / 3) := by
  obtain ⟨hk, hkd, hl, hu⟩ := block_cube_gap hd
  refine ⟨hk, hkd, fun ε h0 h1 => ⟨traceDistance_block hk hkd h0 h1, ?_, ?_⟩⟩
  · rw [block_val hk hkd h0 h1]
    have := mul_le_mul_of_nonneg_left hl h0
    have e : ε * -(27 / (d : ℝ)) = -(27 * ε / d) := by ring
    rw [e] at this
    nlinarith
  · rw [block_val hk hkd h0 h1]
    have := mul_le_mul_of_nonneg_left hu h0
    nlinarith

/-- **Theorem 4(3), exact extremizers (lower bound).** For states `ρ, σ` on `ℂ^d ⊗ ℂ^{d_B}`
with `d ≥ 2`, `I(A;B)_ρ = 2 log₂ d` and `I(A;B)_σ = 0`, `T(ρ, σ) ≥ √(1 - 1/d)`.
(The paper's `d = d_A ≤ d_B`; the Lean statement needs no relation between `d` and `d_B`.)
Route: `σ = σ_A ⊗ σ_B` (equality in subadditivity); Araki–Lieb with equality for the Gram
state of the canonical purification gives `ρ_A = I/d` and the eigenvector relations
`ψₗ ψₖ† = δₖₗ I/d`; an explicit test projection then evaluates to the secular quantity. -/
theorem theorem4_qmi_converse {d dB : ℕ} (hd : 2 ≤ d) (ρ σ : DensityMatrix (d * dB))
    (hρ : qMutualInfo d dB ρ = 2 * log2 d) (hσ : qMutualInfo d dB σ = 0) :
    Real.sqrt (1 - 1 / d) ≤ traceDistance ρ σ :=
  extremizer_lower hd ρ σ hρ hσ

/-- **Theorem 4(3), exact extremizers (minimum).** Over pairs of states on `ℂ^d ⊗ ℂ^d` with
`I(A;B)_ρ = 2 log₂ d` and `I(A;B)_σ = 0`, the least trace distance is `√(1 - 1/d)`, attained by
`(|Φ_d⟩⟨Φ_d|, |00⟩⟨00|)`. -/
theorem theorem4_qmi_exact {d : ℕ} (hd : 2 ≤ d) :
    IsLeast {t : ℝ | ∃ ρ σ : DensityMatrix (d * d), qMutualInfo d d ρ = 2 * log2 d ∧
      qMutualInfo d d σ = 0 ∧ t = traceDistance ρ σ} (Real.sqrt (1 - 1 / d)) := by
  refine ⟨⟨pureState (phiVec d) (phiVec_norm (by omega)), pureState (e00 d) (e00_norm (by omega)),
    qMI_phi (by omega), qMI_e00 (by omega), (traceDistance_phi_e00 hd).symm⟩, ?_⟩
  rintro t ⟨ρ, σ, hρ, hσ, rfl⟩
  exact theorem4_qmi_converse hd ρ σ hρ hσ

/-- **Theorem 4(3), eq. (eps-qmi).** Over all finite-dimensional systems `ℂ^{d_A} ⊗ ℂ^{d_B}` with
`min(d_A, d_B) = d ≥ 2` (`qmiModulus`, a supremum over all `d_A, d_B : ℕ`),
`ε*_QMI(d) = inf {ε ∈ [0,1] : M_d^Q(ε) = 2 log₂ d} = √(1 - 1/d)`, and the modulus is saturated at
the threshold itself (by `(|Φ_d⟩⟨Φ_d|, |00⟩⟨00|)`, see `theorem4_qmi_exact`). The lower bound
goes through Lemma 1(2) (`lemma1_quantum`) and the exact-extremizer bound
(`theorem4_qmi_converse`), with `η → 0`. -/
theorem theorem4_qmi_threshold {d : ℕ} (hd : 2 ≤ d) :
    epsStarQMI d = Real.sqrt (1 - 1 / d) ∧
      qmiModulus d (Real.sqrt (1 - 1 / d)) = 2 * log2 d :=
  ⟨epsStarQMI_eq hd, qmiModulus_eq_of_ge hd le_rfl⟩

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
      ``InfoTheory.PaperProofs.MutualInformationSharpContinuity.theorem4_cmi_exact,
      ``InfoTheory.PaperProofs.MutualInformationSharpContinuity.lemma1_classical,
      ``InfoTheory.PaperProofs.MutualInformationSharpContinuity.theorem4_mi_threshold,
      ``InfoTheory.PaperProofs.MutualInformationSharpContinuity.theorem4_cmi_threshold,
      ``InfoTheory.PaperProofs.MutualInformationSharpContinuity.cor1_mi_two,
      ``InfoTheory.PaperProofs.MutualInformationSharpContinuity.cor1_mi_ge3,
      ``InfoTheory.PaperProofs.MutualInformationSharpContinuity.cor1_cmi,
      ``InfoTheory.PaperProofs.MutualInformationSharpContinuity.theorem2_block_sqrt,
      ``InfoTheory.PaperProofs.MutualInformationSharpContinuity.theorem2_binary_cmi_expansion,
      ``InfoTheory.PaperProofs.MutualInformationSharpContinuity.theorem3_expansion,
      ``InfoTheory.PaperProofs.MutualInformationSharpContinuity.theorem5_pure_refutation,
      ``InfoTheory.PaperProofs.MutualInformationSharpContinuity.theorem5_binary_classical,
      ``InfoTheory.PaperProofs.MutualInformationSharpContinuity.theorem5_block,
      ``InfoTheory.PaperProofs.MutualInformationSharpContinuity.theorem5_block_asymp,
      ``InfoTheory.PaperProofs.MutualInformationSharpContinuity.theorem4_qmi_converse,
      ``InfoTheory.PaperProofs.MutualInformationSharpContinuity.theorem4_qmi_exact,
      ``InfoTheory.PaperProofs.MutualInformationSharpContinuity.pinsker_basis,
      ``InfoTheory.PaperProofs.MutualInformationSharpContinuity.pinsker_qMI,
      ``InfoTheory.PaperProofs.MutualInformationSharpContinuity.pinsker_omega,
      ``InfoTheory.PaperProofs.MutualInformationSharpContinuity.powers_stormer,
      ``InfoTheory.PaperProofs.MutualInformationSharpContinuity.exists_polar,
      ``InfoTheory.PaperProofs.MutualInformationSharpContinuity.rho_side,
      ``InfoTheory.PaperProofs.MutualInformationSharpContinuity.lemma1_quantum,
      ``InfoTheory.PaperProofs.MutualInformationSharpContinuity.epsStarQMI_eq,
      ``InfoTheory.PaperProofs.MutualInformationSharpContinuity.theorem4_qmi_threshold] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
