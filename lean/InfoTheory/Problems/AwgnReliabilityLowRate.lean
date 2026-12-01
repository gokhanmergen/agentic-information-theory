import InfoTheory.Core
import InfoTheory.Core.GaussianOperational

/-!
# Reliability Function of the AWGN Channel at Low Rates

The discrete-time additive white Gaussian noise channel `Yᵢ = Xᵢ + Zᵢ`, `Zᵢ ~ N(0, 1)` i.i.d.,
with the per-codeword power constraint `∑ᵢ x(m)ᵢ² ≤ nP` (SNR `P > 0`; Gallager's `A = 𝓔/σ²`).

Its reliability function `E(R, P)` (optimal exponential decay rate of the minimum average error
probability, in nats) is known exactly for `R_crit(P) ≤ R < ½ ln(1 + P)`, where Gallager's
random-coding exponent meets Shannon's (1959) sphere-packing exponent, and in the zero-rate limit
`E(0⁺, P) = P/4` (Shannon 1959).  For `0 < R < R_crit(P)` only bounds are known.  The best known
lower bound at low rates is Gallager's expurgated exponent (Gallager 1968, eq. (7.4.52))

  `E_ex(R, P) = (P/4) · (1 - √(1 - e^{-2R}))`,  valid for `R ≤ ½ ln(½ + ½ √(1 + P²/4))`
  (eq. (7.4.53)),

while the best known upper bounds (Shannon's straight-line bound; Kabatiansky–Levenshtein 1978;
Ashikhmin–Barg–Litsyn 2000) are not known to meet it at any `R > 0`.  The question is whether the
expurgated exponent is exact on its whole range: the Gaussian counterpart of
`InfoTheory.Problems.BscReliabilityFunction`.

Junk-value guards (as in `AwgnFeedbackErrorExponent`): error probabilities are values of a
measure (`awgnAvgErrorProb`, decoders measurable by construction of `AwgnCode`), the minimum error
and the reliability function are `ℝ≥0∞`-valued, so an empty or unbounded defining set gives `⊤`,
never a junk `0`.
-/

open scoped ENNReal

namespace InfoTheory.Problems.AwgnReliabilityLowRate

/-- Minimum average error probability `P_e*(n, M, P)` over all `(n, M)` AWGN codes (unit noise
    variance) with measurable decoder whose every codeword satisfies `∑ᵢ x(m)ᵢ² ≤ nP`. -/
noncomputable def awgnMinError (n M : ℕ) (P : ℝ) : ℝ≥0∞ :=
  sInf { e : ℝ≥0∞ | ∃ C : AwgnCode n M, C.SatisfiesPower P ∧ e = awgnAvgErrorProb C 1 }

/-- Reliability function `E(R, P)` of the power-constrained AWGN channel without feedback (nats;
    `M = ⌈e^{nR}⌉` messages), valued in `ℝ≥0∞`. -/
noncomputable def awgnReliability (R P : ℝ) : ℝ≥0∞ :=
  sSup { e : ℝ≥0∞ | ∃ E : ℝ, 0 ≤ E ∧ e = ENNReal.ofReal E ∧
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
      awgnMinError n (Nat.ceil (Real.exp ((n : ℝ) * R))) P ≤
        ENNReal.ofReal (Real.exp (-(n : ℝ) * (E - ε))) }

/-- Gallager's expurgated exponent for the AWGN channel (Gallager 1968, eq. (7.4.52); nats,
    unit noise variance, SNR `P`): `E_ex(R, P) = (P/4)(1 - √(1 - e^{-2R}))`. -/
noncomputable def awgnExpurgatedExponent (R P : ℝ) : ℝ :=
  P / 4 * (1 - Real.sqrt (1 - Real.exp (-2 * R)))

/-- Upper end of the range of validity of `awgnExpurgatedExponent` (Gallager 1968,
    eq. (7.4.53)): `R_x(P) = ½ ln(½ + ½ √(1 + P²/4))`. -/
noncomputable def awgnExpurgatedRateLimit (P : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (1 / 2 + (1 / 2 : ℝ) * Real.sqrt (1 + P ^ 2 / 4))

/-- **Low-rate tightness of the expurgated exponent for the AWGN channel.**  For every SNR
    `P > 0` and every rate `0 < R ≤ R_x(P)`, the reliability function of the power-constrained
    AWGN channel equals Gallager's expurgated exponent `(P/4)(1 - √(1 - e^{-2R}))`. -/
def Statement : Prop :=
  ∀ (P R : ℝ), 0 < P → 0 < R → R ≤ awgnExpurgatedRateLimit P →
    awgnReliability R P = ENNReal.ofReal (awgnExpurgatedExponent R P)

def problem : OpenProblem where
  id := "awgn-reliability-low-rate"
  title := "Reliability Function of the AWGN Channel at Low Rates: Is the Expurgated Exponent Exact?"
  category := .channelCapacity
  status := .open
  posedBy := "Claude E. Shannon; Robert G. Gallager"
  posedYear := 1959
  statement := Statement

end InfoTheory.Problems.AwgnReliabilityLowRate
