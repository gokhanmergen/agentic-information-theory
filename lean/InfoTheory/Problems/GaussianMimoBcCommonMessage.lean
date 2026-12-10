import InfoTheory.Core
import InfoTheory.Core.GaussianOperational
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Convex.Hull

open scoped BigOperators ENNReal Matrix
open MeasureTheory

/-!
# Three-receiver Gaussian MIMO broadcast channel with common and private messages

Channel: `t` transmit antennas, three receivers with `r` antennas each,
`Y_k = H_k X + Z_k` (`k = 0, 1, 2`), `Z_k ~ N(0, I_r)` i.i.d. over time, total power
`∑ᵢ ‖xᵢ‖² ≤ nP` per codeword. A common message `M₀` must be decoded by all three receivers and
a private message `M_k` by receiver `k`. Using one antenna count `r` for every receiver loses no
generality: padding `H_k` with zero rows adds pure-noise outputs and changes no rate.

Known cases: private messages only (`R₀ = 0`), any number of receivers: dirty-paper coding is
optimal (Weingarten–Steinberg–Shamai, IEEE Trans. Inf. Theory 52(9), 2006). Two receivers with
common and private messages: Marton's inner bound with Gaussian signalling is optimal (Geng–Nair,
IEEE Trans. Inf. Theory 60(4), 2014); its boundary is reached by a Gaussian cloud decoded by both
receivers plus dirty-paper-coded private layers, with part of a private message allowed to ride
in the cloud. For more than two receivers with common and private messages the region "has
resisted solution" (Asadi–Ong–Johnson, arXiv:1608.03377, Sec. I).

`Statement` asks whether the natural three-receiver extension of that Gaussian scheme is optimal:
the capacity region equals the closed convex hull of the superposition + dirty-paper-coding
region with rate transfer (`InGaussianRegion`). A disproof would show that some
non-Gaussian, structured or indirect-decoding scheme beats every Gaussian superposition–DPC
scheme once a third receiver is added. Rates are in bits per channel use.
-/

namespace InfoTheory.Problems.GaussianMimoBcCommonMessage

/-- Rate vectors: coordinate `0` is the common rate `R₀`, coordinate `k.succ` is the private
    rate `R_k` of receiver `k : Fin 3`. -/
abbrev Rates := Fin 4 → ℝ

/-- Channel matrices `H_k ∈ ℝ^{r × t}` of the three receivers. -/
abbrev Gains (r t : ℕ) := Fin 3 → Matrix (Fin r) (Fin t) ℝ

/-- Received-noise law of one receiver over a block: `n` i.i.d. `N(0, I_r)` vectors. -/
noncomputable def mimoNoise (n r : ℕ) : Measure (Fin n → Fin r → ℝ) :=
  Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin r => ProbabilityTheory.gaussianReal 0 1

/-- An `(n, M₀, M)` code: the encoder maps the common message and the three private messages to a
    block of `n` input vectors in `ℝ^t`; receiver `k` outputs measurable estimates of
    `(M₀, M_k)` from its own received block. -/
structure Code (n t r M₀ : ℕ) (M : Fin 3 → ℕ) where
  /-- Encoder: common message, private messages, time index, antenna. -/
  enc : Fin M₀ → (∀ k : Fin 3, Fin (M k)) → Fin n → Fin t → ℝ
  /-- Decoder of receiver `k`: an estimate of the common message and of its private message. -/
  dec : (k : Fin 3) → (Fin n → Fin r → ℝ) → Fin M₀ × Fin (M k)
  measurable_dec : ∀ k, Measurable (dec k)

namespace Code

variable {n t r M₀ : ℕ} {M : Fin 3 → ℕ} (C : Code n t r M₀ M)

/-- Per-codeword total power constraint `∑ᵢ ‖xᵢ‖² ≤ nP`. -/
def SatisfiesPower (P : ℝ) : Prop :=
  ∀ m₀ m, ∑ i : Fin n, ∑ j : Fin t, (C.enc m₀ m i j) ^ 2 ≤ (n : ℝ) * P

/-- Error probability of receiver `k` for the message tuple `(m₀, m)`: the noise measure of
    `{z | dec_k (H_k x(m₀, m) + z) ≠ (m₀, m_k)}`. -/
noncomputable def errorProb (H : Gains r t) (k : Fin 3) (m₀ : Fin M₀)
    (m : ∀ k : Fin 3, Fin (M k)) : ℝ≥0∞ :=
  mimoNoise n r {z | C.dec k (fun i => H k *ᵥ C.enc m₀ m i + z i) ≠ (m₀, m k)}

/-- Average error probability of receiver `k` over uniformly distributed messages. -/
noncomputable def avgErrorProb (H : Gains r t) (k : Fin 3) : ℝ≥0∞ :=
  ((M₀ * ∏ j, M j : ℕ) : ℝ≥0∞)⁻¹ * ∑ m₀ : Fin M₀, ∑ m : (∀ j : Fin 3, Fin (M j)),
    C.errorProb H k m₀ m

end Code

/-- Message-set size `max 1 ⌊2^{nR}⌋` at rate `R` and blocklength `n`. -/
noncomputable def msgCount (n : ℕ) (R : ℝ) : ℕ :=
  max 1 ⌊(2 : ℝ) ^ ((n : ℝ) * R)⌋₊

/-- Operational achievability of the rate vector `R = (R₀, R₁, R₂, R₃)`: for every `δ > 0` and all
    large `n` there is a code meeting the power constraint whose average error probability at
    each receiver is at most `δ`. (Bounding each receiver's error, rather than the union, gives
    the same capacity region.) -/
def IsAchievable {r t : ℕ} (H : Gains r t) (P : ℝ) (R : Rates) : Prop :=
  (∀ j, 0 ≤ R j) ∧
  ∀ δ > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∃ C : Code n t r (msgCount n (R 0)) (fun k => msgCount n (R k.succ)),
      C.SatisfiesPower P ∧ ∀ k, C.avgErrorProb H k ≤ ENNReal.ofReal δ

/-- The capacity region: closure of the achievable rate vectors. -/
def capacityRegion {r t : ℕ} (H : Gains r t) (P : ℝ) : Set Rates :=
  closure {R | IsAchievable H P R}

/-- `½ log₂ det(I + G A Gᵀ)`: the Gaussian mutual information `I(X; GX + Z)` for
    `X ~ N(0, A)`, `Z ~ N(0, I)`. -/
noncomputable def halfLogDet {r t : ℕ} (G : Matrix (Fin r) (Fin t) ℝ)
    (A : Matrix (Fin t) (Fin t) ℝ) : ℝ :=
  (1 / 2 : ℝ) * log2 (Matrix.det (1 + G * A * Gᵀ))

/-- Rate at which receiver `k` decodes a Gaussian cloud of covariance `K₀` while treating the
    private layers (total covariance `∑ Q`) as noise:
    `½ log₂ det(I + H_k(K₀ + ∑Q)H_kᵀ) − ½ log₂ det(I + H_k(∑Q)H_kᵀ)`. -/
noncomputable def cloudRate {r t : ℕ} (H : Gains r t) (K₀ : Matrix (Fin t) (Fin t) ℝ)
    (Q : Fin 3 → Matrix (Fin t) (Fin t) ℝ) (k : Fin 3) : ℝ :=
  halfLogDet (H k) (K₀ + ∑ j, Q j) - halfLogDet (H k) (∑ j, Q j)

/-- Covariance of the private layers encoded after receiver `k` in the dirty-paper order `π`
    (`π i` is the receiver encoded `i`-th). Receiver `k` sees these as noise. Layers encoded before
    `k` are pre-cancelled. -/
noncomputable def laterCov {t : ℕ} (π : Equiv.Perm (Fin 3))
    (Q : Fin 3 → Matrix (Fin t) (Fin t) ℝ) (k : Fin 3) : Matrix (Fin t) (Fin t) ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j => π.symm k < π.symm j), Q j

/-- Dirty-paper rate of receiver `k` after the cloud has been decoded and removed:
    `½ log₂ det(I + H_k(Q_k + L_k)H_kᵀ) − ½ log₂ det(I + H_k L_k H_kᵀ)` with `L_k = laterCov`. -/
noncomputable def privateRate {r t : ℕ} (H : Gains r t) (π : Equiv.Perm (Fin 3))
    (Q : Fin 3 → Matrix (Fin t) (Fin t) ℝ) (k : Fin 3) : ℝ :=
  halfLogDet (H k) (Q k + laterCov π Q k) - halfLogDet (H k) (laterCov π Q k)

/-- Rate vectors reached by one Gaussian superposition + dirty-paper scheme with rate transfer:
    a cloud of covariance `K₀` carries `M₀` and a part `a_k` of each private message and is
    decoded by all receivers; the rest `R_k − a_k` of `M_k` is carried by a dirty-paper layer of
    covariance `Q_k` encoded in order `π`; total power `tr(K₀ + ∑ Q_k) ≤ P`. For two receivers the
    closed convex hull of the analogous set is the capacity region (Geng–Nair 2014). -/
def InGaussianRegion {r t : ℕ} (H : Gains r t) (P : ℝ) (R : Rates) : Prop :=
  ∃ (π : Equiv.Perm (Fin 3)) (K₀ : Matrix (Fin t) (Fin t) ℝ)
    (Q : Fin 3 → Matrix (Fin t) (Fin t) ℝ) (a : Fin 3 → ℝ),
    K₀.PosSemidef ∧ (∀ k, (Q k).PosSemidef) ∧ Matrix.trace (K₀ + ∑ k, Q k) ≤ P ∧
    0 ≤ R 0 ∧
    (∀ k, 0 ≤ a k ∧ a k ≤ R k.succ ∧ R k.succ - a k ≤ privateRate H π Q k) ∧
    ∀ k, R 0 + ∑ j, a j ≤ cloudRate H K₀ Q k

/-- The Gaussian superposition–DPC region: the closed convex hull (time sharing) of
    `InGaussianRegion`. -/
def gaussianRegion {r t : ℕ} (H : Gains r t) (P : ℝ) : Set Rates :=
  closure (convexHull ℝ {R | InGaussianRegion H P R})

/-- **Three-receiver Gaussian MIMO BC with common and private messages.** Is the capacity region
    equal to the Gaussian superposition + dirty-paper-coding region with rate transfer, for every
    antenna configuration, every channel and every power `P > 0`? (True for private messages
    only, by Weingarten–Steinberg–Shamai 2006, and for two receivers with a common message, by
    Geng–Nair 2014. Open for three receivers.) -/
def Statement : Prop :=
  ∀ (r t : ℕ) (H : Gains r t) (P : ℝ), 0 < P → capacityRegion H P = gaussianRegion H P

def problem : OpenProblem where
  id := "gaussian-mimo-bc-common-message-three-receivers"
  title := "Capacity Region of the Three-Receiver Gaussian MIMO Broadcast Channel with Common and Private Messages"
  category := .networkInfoTheory
  status := .open
  posedBy := "Hanan Weingarten, Yossef Steinberg and Shlomo Shamai; Yanlin Geng and Chandra Nair"
  posedYear := 2006
  statement := Statement

end InfoTheory.Problems.GaussianMimoBcCommonMessage
