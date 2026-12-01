import InfoTheory.Core

/-!
# Are All Binary Linear Codes Normal?

Let `C ⊆ 𝔽₂ⁿ` be a binary linear code with covering radius `R = max_x min_{c ∈ C} d(x, c)`
(`d` = Hamming distance).  For a coordinate `i` let `C₀⁽ⁱ⁾`, `C₁⁽ⁱ⁾` be the codewords whose
`i`-th entry is `0`, resp. `1`, and put `d(x, ∅) = ∞`.  The *norm of `C` at `i`* is

  `N⁽ⁱ⁾ = max_x [d(x, C₀⁽ⁱ⁾) + d(x, C₁⁽ⁱ⁾)]`,

and `C` is *normal* if `N⁽ⁱ⁾ ≤ 2R + 1` for some coordinate `i` (such an `i` is *acceptable*).
Every code has `N⁽ⁱ⁾ ≥ 2R` at every `i` (Graham–Sloane 1985, Theorem 1), so normality asks
that some coordinate come within one of this lower bound.  Normality is the hypothesis of the
*amalgamated direct sum* construction: if `[n₁, k₁] R₁` and `[n₂, k₂] R₂` codes are normal, their
amalgamated direct sum is an `[n₁ + n₂ - 1, k₁ + k₂ - 1]` code of covering radius at most
`R₁ + R₂`, one coordinate shorter than the direct sum (Graham–Sloane 1985, Theorem 19).

Graham and Sloane (IEEE Trans. Inform. Theory 31, 1985) introduced normality, wrote that they
believed many codes are not normal but had no example, and listed "find an example of a code
that is not normal" (all their codes are binary and linear) among their open problems.  Sloane
restated it in Cover and Gopinath (eds.), *Open Problems in Communication and Computation*
(1987), §3.9, Problem 4: find an abnormal linear code, or prove that all linear codes are
normal.  Abnormal *nonlinear* codes
exist (Frankl, published in Kilby–Sloane 1987), as do abnormal linear codes over `𝔽_q`,
`q ≥ 3` (Lobstein–van Wee 1989).  Many classes of binary linear codes are known to be normal
(for example covering radius `R ≤ 3`, dimension `k ≤ 5`, length `n ≤ 18`, codimension `≤ 10`;
see the catalog page), but the general question is open.

The degenerate code `{0}` is abnormal under the convention `d(x, ∅) = ∞` (every `C₁⁽ⁱ⁾` is
empty), so the statement assumes that no coordinate of `C` is identically zero.  This loses
nothing for nonzero codes: appending an identically-zero coordinate preserves normality
(Graham–Sloane 1985, Theorem 5), so the statement is equivalent to asking that every nonzero
binary linear code be normal.
-/

namespace InfoTheory.Problems.NormalityBinaryLinearCodes

/-- Hamming distance `d(x, S) = min_{c ∈ S} d(x, c)` from a binary word to a set of words, in
    `ℕ∞`.  An empty infimum is `⊤`, so `d(x, ∅) = ∞` as in Graham–Sloane. -/
noncomputable def distToSet {n : ℕ} (x : Fin n → ZMod 2) (S : Set (Fin n → ZMod 2)) : ℕ∞ :=
  ⨅ c ∈ S, (hammingDistVec x c : ℕ∞)

/-- Covering radius of a binary linear code: the least `r` such that the Hamming balls of
    radius `r` around the codewords cover `𝔽₂ⁿ`, i.e. `R = max_x min_{c ∈ C} d(x, c)`.
    The set is nonempty (`r = n` works, with `c = 0`), so this `sInf` is attained. -/
noncomputable def coveringRadius {n : ℕ} (C : Submodule (ZMod 2) (Fin n → ZMod 2)) : ℕ :=
  sInf {r : ℕ | ∀ x : Fin n → ZMod 2, ∃ c ∈ C, hammingDistVec x c ≤ r}

/-- `Cₐ⁽ⁱ⁾`: the codewords of `C` whose `i`-th coordinate equals `a`. -/
def codewordsWith {n : ℕ} (C : Submodule (ZMod 2) (Fin n → ZMod 2)) (i : Fin n) (a : ZMod 2) :
    Set (Fin n → ZMod 2) :=
  {c | c ∈ C ∧ c i = a}

/-- Norm of `C` at coordinate `i` (Graham–Sloane 1985):
    `N⁽ⁱ⁾ = max_x [d(x, C₀⁽ⁱ⁾) + d(x, C₁⁽ⁱ⁾)]`, equal to `⊤` when `C₁⁽ⁱ⁾ = ∅`. -/
noncomputable def normAt {n : ℕ} (C : Submodule (ZMod 2) (Fin n → ZMod 2)) (i : Fin n) : ℕ∞ :=
  ⨆ x : Fin n → ZMod 2, distToSet x (codewordsWith C i 0) + distToSet x (codewordsWith C i 1)

/-- `C` is normal if some coordinate `i` is acceptable: `N⁽ⁱ⁾ ≤ 2R + 1`, i.e.
    `d(x, C₀⁽ⁱ⁾) + d(x, C₁⁽ⁱ⁾) ≤ 2R + 1` for every `x ∈ 𝔽₂ⁿ`. -/
def IsNormal {n : ℕ} (C : Submodule (ZMod 2) (Fin n → ZMod 2)) : Prop :=
  ∃ i : Fin n, normAt C i ≤ 2 * (coveringRadius C : ℕ∞) + 1

/-- **Normality question (Graham–Sloane 1985; Sloane 1987).**  Every binary linear code of
    positive length with no identically-zero coordinate is normal. -/
def Statement : Prop :=
  ∀ (n : ℕ) (C : Submodule (ZMod 2) (Fin n → ZMod 2)),
    0 < n → (∀ i : Fin n, ∃ c ∈ C, c i ≠ 0) → IsNormal C

def problem : OpenProblem where
  id := "normality-binary-linear-codes"
  title := "Are All Binary Linear Codes Normal?"
  category := .codingTheory
  status := .open
  posedBy := "Ronald L. Graham and N. J. A. Sloane"
  posedYear := 1985
  statement := Statement

end InfoTheory.Problems.NormalityBinaryLinearCodes
