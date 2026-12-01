import InfoTheory.Core
import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Variable-Length Lossy Source Coding at Infinite Zero-Rate Distortion

Canonical example of Polyanskiy & Wu (2024), *Information Theory: From Coding to Learning*,
Ch. 25, Section 25.1, Remark 25.1, p. 491.

Consider an i.i.d. standard Cauchy source `S₁, …, Sₙ ~ Cauchy(0, 1)` with density
`cauchyPDF s = 1 / (π (1 + s²))` under quadratic distortion `d(s, ŝ) = (s - ŝ)²`.
Every constant reconstruction `c ∈ ℝ` has infinite expected squared error (`D_max = ∞`), so
classical fixed-length lossy coding theorems do not apply (and no fixed-length code achieves
finite distortion). Nevertheless, variable-length codes `enc : ℝⁿ → ℕ`, `dec : ℕ → ℝⁿ` can
achieve arbitrarily small average distortion `D > 0` with finite discrete Shannon entropy
`H(enc(Sⁿ)) < ∞` (e.g., via uniform scalar quantization), so the single-letter information
rate-distortion function `R^{(I)}(D)` is finite for every `D > 0`.

**Open question (Polyanskiy & Wu 2024, Remark 25.1).** Is `H(W) = n R^{(I)}(D) + o(n)`
attainable by variable-length lossy codes for every distortion level `D > 0`?

Junk-value guards:
* `vlCodeDistortion` is evaluated via `lintegral` in `ℝ≥0∞`, so infinite distortion yields `⊤`
  rather than Bochner junk `0`.
* `vlCodeEntropy` is a `tsum` in `ℝ≥0∞`, so a divergent entropy series yields `⊤` rather than
  real `tsum` junk `0`.
* `cauchyInfoRD` is an `sInf` in `ℝ≥0∞` of Mathlib's `InformationTheory.klDiv` (in nats), so
  non-absolutely-continuous or non-integrable couplings evaluate to `⊤` and an empty feasible
  set evaluates to `⊤`.
* Encoders are required to be `Measurable`; decoders `ℕ → Fin n → ℝ` are automatically
  measurable because `ℕ` carries the discrete σ-algebra.
-/

open MeasureTheory
open scoped BigOperators ENNReal

namespace InfoTheory.Problems.VariableLengthRdInfiniteDmax

/-- Standard Cauchy(0, 1) probability density `p_S(s) = 1 / (π (1 + s²))` on `ℝ`. -/
noncomputable def cauchyPDF (s : ℝ) : ℝ :=
  1 / (Real.pi * (1 + s ^ 2))

/-- Standard Cauchy(0, 1) probability measure on `ℝ`. -/
noncomputable def cauchyMeasure : Measure ℝ :=
  volume.withDensity (fun s => ENNReal.ofReal (cauchyPDF s))

/-- Product law `Cauchy(0, 1)^{⊗n}` of `n` i.i.d. standard Cauchy source symbols on `ℝⁿ`. -/
noncomputable def cauchyMeasureN (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n => cauchyMeasure)

/-- Discrete Shannon entropy `H(W)` (in nats, valued in `ℝ≥0∞`) of the codeword index
    `W = enc(Sⁿ)` under `Sⁿ ~ Cauchy(0, 1)^{⊗n}`. -/
noncomputable def vlCodeEntropy (n : ℕ) (enc : (Fin n → ℝ) → ℕ) : ℝ≥0∞ :=
  ∑' k : ℕ,
    let p := (cauchyMeasureN n (enc ⁻¹' {k})).toReal
    ENNReal.ofReal (if p ≤ 0 then 0 else -p * Real.log p)

/-- Average per-letter quadratic distortion `(1/n) E[∑ᵢ (Sᵢ - dec(enc(Sⁿ))ᵢ)²]` (in `ℝ≥0∞`)
    of a variable-length blocklength-`n` lossy code `(enc, dec)`. -/
noncomputable def vlCodeDistortion (n : ℕ) (enc : (Fin n → ℝ) → ℕ)
    (dec : ℕ → Fin n → ℝ) : ℝ≥0∞ :=
  (n : ℝ≥0∞)⁻¹ *
    ∫⁻ s : Fin n → ℝ,
      ENNReal.ofReal (∑ i : Fin n, (s i - dec (enc s) i) ^ 2) ∂(cauchyMeasureN n)

/-- Single-letter information rate-distortion function `R^{(I)}(D)` (in nats, valued in `ℝ≥0∞`)
    of the standard Cauchy source under squared-error distortion:
    `inf { I(S; Ŝ) : (S, Ŝ) ~ μ, S ~ Cauchy(0, 1), E[(S - Ŝ)²] ≤ D }`,
    with `I(S; Ŝ) = D_KL(μ ‖ P_S ⊗ P_Ŝ)` defined via Mathlib's `InformationTheory.klDiv`. -/
noncomputable def cauchyInfoRD (D : ℝ) : ℝ≥0∞ :=
  sInf { r : ℝ≥0∞ |
    ∃ μ : Measure (ℝ × ℝ),
      IsProbabilityMeasure μ ∧
      μ.map Prod.fst = cauchyMeasure ∧
      (∫⁻ p : ℝ × ℝ, ENNReal.ofReal ((p.1 - p.2) ^ 2) ∂μ) ≤ ENNReal.ofReal D ∧
      r = InformationTheory.klDiv μ (cauchyMeasure.prod (μ.map Prod.snd)) }

/-- **Variable-Length Lossy Source Coding at `D_max = ∞` (Polyanskiy & Wu 2024, Remark 25.1).**
    For the i.i.d. standard Cauchy source under quadratic distortion, is
    `H(W) = n R^{(I)}(D) + o(n)` attainable for every distortion level `D > 0`? -/
def Statement : Prop :=
  ∀ D : ℝ, 0 < D → ∀ ε : ℝ, 0 < ε →
    ∃ N : ℕ, ∀ n ≥ N, 1 ≤ n →
      ∃ (enc : (Fin n → ℝ) → ℕ) (dec : ℕ → Fin n → ℝ),
        Measurable enc ∧
        vlCodeDistortion n enc dec ≤ ENNReal.ofReal D ∧
        vlCodeEntropy n enc ≤ (n : ℝ≥0∞) * (cauchyInfoRD D + ENNReal.ofReal ε)

def problem : OpenProblem where
  id := "variable-length-rd-infinite-dmax"
  title := "Variable-Length Lossy Source Coding at Infinite Zero-Rate Distortion"
  category := .sourceCoding
  status := .open
  posedBy := "Yury Polyanskiy and Yihong Wu"
  posedYear := 2024
  statement := Statement

end InfoTheory.Problems.VariableLengthRdInfiniteDmax
