import InfoTheory.Problems.DistributedHypothesisTestingExponent
import InfoTheory.Bridge.CoverThomas
import InfoTheory.Known.Operational

/-!
# Independent null hypothesis: binning is free and SHA collapses to Han

Single-letter backbone of
`attempts/distributed-hypothesis-testing-exponent/2026-12-08-claude-opus-5-5-tad-saturation.md`
(Claim 1).

* `condMI_eq_MI_of_indep_null` — if `U - X - Y` (`I(U;Y|X) = 0`) and `I(X;Y) = 0`, then
  `I(U;Y) = 0` and hence `I(U;X|Y) = I(U;X)`: the Wyner–Ziv rate equals the quantization rate.
* `shaInnerBoundRaw_eq_hanInnerBoundRaw` — for a null law `P` with `I_P(X;Y) = 0`
  (`P = P_X × P_Y`, "testing against dependence"), the frozen single-point
  Shimokawa–Han–Amari exponent `shaInnerBoundRaw P Q R` equals Han's quantization-only
  exponent (no binning branch), defined here as `hanInnerBoundRaw`.

Together with the conditional-rate Han converse `E* ≤ sup_{I(U;X|Y) ≤ R} E₀(U)` this is why
Han's bound is exact for an independent null; the converse itself is not formalized here.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.DhtIndependentNullBinning

open InfoTheory InfoTheory.Bridge InfoTheory.Known InfoTheory.Known.Operational
open InfoTheory.Problems.DistributedHypothesisTestingExponent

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

end Entropy

section Rates

variable {U X Y : Type*} [Fintype U] [Fintype X] [Fintype Y]

/-- **Independent null kills the binning gain.** If `U - X - Y` and `X ⊥ Y`, then
    `I(U; X | Y) = I(U; X)` (equivalently `I(U; Y) = 0`). -/
theorem condMI_eq_MI_of_indep_null (J : ProbDist (U × X × Y))
    (hMarkov : condMutualInfo (J.map (fun t => (t.1, t.2.2, t.2.1))) = 0)
    (hIndep : mutualInfo (J.map (fun t => (t.2.1, t.2.2))) = 0) :
    condMutualInfo (J.map (fun t => (t.1, t.2.1, t.2.2))) =
      mutualInfo (J.map (fun t => (t.1, t.2.1))) := by
  -- the four identities / inequalities, all in terms of pushforward entropies
  have hM := cmi_eq J (fun t => t.1) (fun t => t.2.2) (fun t => t.2.1)
  have hI := mi_eq J (fun t => t.2.1) (fun t => t.2.2)
  have hN1 := cmi_eq J (fun t => t.2.1) (fun t => t.2.2) (fun t => t.1)
  have hN1' := condMutualInfo_nonneg (J.map (fun t => (t.2.1, t.2.2, t.1)))
  have hN2 := mi_eq J (fun t => t.1) (fun t => t.2.2)
  have hN2' := mutualInfo_nonneg (J.map (fun t => (t.1, t.2.2)))
  have hG := cmi_eq J (fun t => t.1) (fun t => t.2.1) (fun t => t.2.2)
  have hG' := mi_eq J (fun t => t.1) (fun t => t.2.1)
  -- relabellings of the same joint variables
  have e1 : shannonEntropy (J.map fun t => (t.2.2, t.2.1)) =
      shannonEntropy (J.map fun t => (t.2.1, t.2.2)) :=
    H_congr J _ _ (fun p => (p.2, p.1)) (fun p => (p.2, p.1)) (fun _ => rfl) (fun _ => rfl)
  have e2 : shannonEntropy (J.map fun t => (t.1, t.2.2, t.2.1)) =
      shannonEntropy (J.map fun t => (t.1, t.2.1, t.2.2)) :=
    H_congr J _ _ (fun p => (p.1, p.2.2, p.2.1)) (fun p => (p.1, p.2.2, p.2.1))
      (fun _ => rfl) (fun _ => rfl)
  have e3 : shannonEntropy (J.map fun t => (t.2.1, t.1)) =
      shannonEntropy (J.map fun t => (t.1, t.2.1)) :=
    H_congr J _ _ (fun p => (p.2, p.1)) (fun p => (p.2, p.1)) (fun _ => rfl) (fun _ => rfl)
  have e4 : shannonEntropy (J.map fun t => (t.2.2, t.1)) =
      shannonEntropy (J.map fun t => (t.1, t.2.2)) :=
    H_congr J _ _ (fun p => (p.2, p.1)) (fun p => (p.2, p.1)) (fun _ => rfl) (fun _ => rfl)
  have e5 : shannonEntropy (J.map fun t => (t.2.1, t.2.2, t.1)) =
      shannonEntropy (J.map fun t => (t.1, t.2.1, t.2.2)) :=
    H_congr J _ _ (fun p => (p.2.1, p.2.2, p.1)) (fun p => (p.2.2, p.1, p.2.1))
      (fun _ => rfl) (fun _ => rfl)
  rw [hG, hG']
  rw [hM] at hMarkov
  rw [hI] at hIndep
  rw [hN1] at hN1'
  rw [hN2] at hN2'
  linarith

end Rates

section Sha

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Han's (1987) quantization-only single-point exponent, written in the exact syntax of the
    frozen `shaInnerBoundRaw`: same auxiliaries, constraint `I(U;X) ≤ R`, value `term1`. -/
noncomputable def hanInnerBoundRaw (P Q : ProbDist (X × Y)) (R : ℝ) : ℝ :=
  sSup { r : ℝ | ∃ (kU : ℕ) (Puxy Quxy : ProbDist (Fin kU × X × Y)),
    Puxy.map (fun t => (t.2.1, t.2.2)) = P ∧
    condMutualInfo (Puxy.map (fun t => (t.1, t.2.2, t.2.1))) = 0 ∧
    (∀ (u : Fin kU) (x : X) (y : Y),
      Quxy.pmf (u, x, y) * P.fst.pmf x =
        Q.pmf (x, y) * (Puxy.map (fun t => (t.1, t.2.1))).pmf (u, x)) ∧
    mutualInfo (Puxy.map (fun t => (t.1, t.2.1))) ≤ R ∧
    r = sInf { d : ℝ | ∃ (Pt : ProbDist (Fin kU × X × Y)),
      Pt.map (fun t => (t.1, t.2.1)) = Puxy.map (fun t => (t.1, t.2.1)) ∧
      Pt.map (fun t => (t.1, t.2.2)) = Puxy.map (fun t => (t.1, t.2.2)) ∧
      AbsCont Pt Quxy ∧ d = klDivergence Pt Quxy } }

/-- **SHA = Han under an independent null.** If `I_P(X;Y) = 0` (i.e. `P = P_X × P_Y`), the
    frozen single-point SHA exponent never uses its binning branch: for every feasible
    auxiliary the Wyner–Ziv rate equals the quantization rate, so the `min` with the binning
    term is never taken. -/
theorem shaInnerBoundRaw_eq_hanInnerBoundRaw (P Q : ProbDist (X × Y)) (R : ℝ)
    (hP : mutualInfo P = 0) :
    shaInnerBoundRaw P Q R = hanInnerBoundRaw P Q R := by
  unfold shaInnerBoundRaw hanInnerBoundRaw
  congr 1
  ext r
  constructor
  · rintro ⟨kU, Puxy, Quxy, hmar, hmk, hq, hrate, hr⟩
    have heq := condMI_eq_MI_of_indep_null Puxy hmk (by rw [hmar]; exact hP)
    have hfull : mutualInfo (Puxy.map (fun t => (t.1, t.2.1))) ≤ R := heq ▸ hrate
    refine ⟨kU, Puxy, Quxy, hmar, hmk, hq, hfull, ?_⟩
    rw [hr]; simp only [hfull, ↓reduceIte]
  · rintro ⟨kU, Puxy, Quxy, hmar, hmk, hq, hfull, hr⟩
    have heq := condMI_eq_MI_of_indep_null Puxy hmk (by rw [hmar]; exact hP)
    refine ⟨kU, Puxy, Quxy, hmar, hmk, hq, heq ▸ hfull, ?_⟩
    show r = if _ then _ else _
    simp only [hfull, ↓reduceIte]; exact hr

end Sha

end InfoTheory.PaperProofs.DhtIndependentNullBinning

run_cmd do
  for result in [
      ``InfoTheory.PaperProofs.DhtIndependentNullBinning.H_congr,
      ``InfoTheory.PaperProofs.DhtIndependentNullBinning.mi_eq,
      ``InfoTheory.PaperProofs.DhtIndependentNullBinning.cmi_eq,
      ``InfoTheory.PaperProofs.DhtIndependentNullBinning.condMI_eq_MI_of_indep_null,
      ``InfoTheory.PaperProofs.DhtIndependentNullBinning.shaInnerBoundRaw_eq_hanInnerBoundRaw] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
