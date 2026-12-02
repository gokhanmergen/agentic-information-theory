---
problem: intrinsic-vs-secret-key-gap
date: 2026-11-28
attempter: claude-opus-5-5
model: claude-opus-5-5
type: full-solution-claim
status: verified
---

## Summary

This attempt is a kernel-checked Lean 4 proof of
`InfoTheory.Problems.IntrinsicVsSecretKeyGap.Statement`, with the Pauwels–Gisin–Renner source
(arXiv:2607.25838v2, unrefereed) as the witness.

1. **[proved]** (Lean, standard axioms only) `1/(5832 ln 2) ≤ intrinsicInfo ivskP`, hence
   `0 < I(X; Y ↓ Z)`. This is `IVSK.Intrinsic.ivsk_intrinsicInfo_ge`.
2. **[proved]** (Lean, standard axioms only) `secretKeyCapacity ivskP = 0`, against Core's
   definition: unlimited interactive public discussion, private randomness, error `≤ ε`,
   and the normalized secrecy gap `log₂ kK − H(K_A | Zⁿ, T) ≤ nε`. This is
   `IVSK.ZeroRate.ivsk_secretKeyCapacity_eq_zero`.
3. **[proved]** (Lean) `IVSK.Proof.ivsk_statement : Statement`. `#print axioms` reports
   `[propext, Classical.choice, Quot.sound]`. The concatenated file is
   `lean/InfoTheory/Solutions/IntrinsicVsSecretKeyGap.lean` (`theorem proof`); see the
   Verification section.

The whole development is about 1350 lines, not the "few thousand" the survey estimated. It
differs from the route in `2026-11-28-claude-opus-5-5-bound-information-survey.md` in three
places, each of which removes a large block of work:

1. *No Csiszár sum identity.* The less-noisy comparison is tensorized by a **hybrid
   argument**: replace `Zᵢ` by `Jᵢ` one coordinate at a time. A hybrid needs only the two
   marginal channels `XY → Z` and `XY → J`, and never a coupling of `Z` with `J`.
2. *No Maurer monotonicity lemma and no mutual-information calculus for the protocol.* Under
   the virtual eavesdropper, `P(xⁿ, yⁿ, jⁿ) = α(xⁿ, jⁿ) β(yⁿ, jⁿ)`. A transcript event
   `{T = f}` is a rectangle `A_f(xⁿ, r_A) ∧ B_f(yⁿ, r_B)`, by induction on
   `publicDiscussionTranscript`. So the joint law of `(K_A, K_B, Jⁿ, T)` factorizes
   *exactly*, and `H(K_A | Jⁿ, T) = H(K_A | K_B, Jⁿ, T)`.
3. *Everything is stated with one homogeneous functional.* We write
   `colEnt v = Σₐ negPLogP (v a) − negPLogP (Σₐ v a)`, so that
   `condEntropy P = Σ_b colEnt (P(·, b))`. Since `colEnt (t • v) = t · colEnt v` for `t ≥ 0`,
   conditioning, reindexing and factorization become finite-sum algebra. No normalization to
   conditional laws is ever needed.

The Lean development is in `attempts/intrinsic-vs-secret-key-gap/lean/` (`build.sh`,
`mksol.py`).

## The witness

The witness has `kX = kY = 2` and `kZ = 3`, with `⊥ = 2`. Set
`p_L(x, y) = (x + y)/2 = P(L = 1 | x, y)` and `p_XY(x, y) = (4 + [x = y])/18`. The channels are:
- `W_Z(s) = ((1 − p_L s)/2, p_L s / 2, 1/2)`, which is `L` through BEC(1/2);
- `W_J(s) = (⅘(1 − p_L s) + ⅕ p_L s, ⅕(1 − p_L s) + ⅘ p_L s, 0)`, which is `L` through BSC(1/5).

The source is `P(x, y, z) = p_XY(x, y) W_Z((x, y), z)`, which is PGR Table I (units of 1/36:
`M₀ = [[5,2],[2,0]]`, `M₁ = [[0,2],[2,5]]`, `M_⊥ = [[5,4],[4,5]]`). Rank one:
`p_XY(x, y) W_J((x, y), j) = α(x, j) β(y, j)`, with `α(·, 0) = (2, 1)/18`, `β(·, 0) = (2, 1)`,
`α(·, 1) = (1, 2)/18`, `β(·, 1) = (1, 2)`, and `α(·, 2) = β(·, 2) = 0`.

## Plan, part A: `0 < intrinsicInfo P`

- A1 `[proved]` (hand) **Slice formula.** For channel column `w = (w₀, w₁, w₂)`, the slice is
  `N = Σ_z w_z M_z` with mass `m = s/2`, where `s = (w₀ + w₁)/2 + w₂`, and
  `det N = (s² − t²)/144`, where `t = (5/6)(w₀ − w₁)`.
- A2 `[proved]` (hand) **2×2 identity.** For a 2×2 nonnegative slice of mass `m > 0`, every
  entry of `N − N_{x+}N_{+y}/m` is `±det N/m`. So `Σ|·| = 4|det N|/m ≥ (s − |t|)/18`.
- A3 `[proved]` (hand) **Summing over `k`.** `Σ_k s_k = 2` and `Σ_k |t_k| ≤ 5/3`. Hence
  `Σ_t |Q(t) − condIndepDist Q (t)| ≥ 1/54`, i.e. `TV ≥ 1/108`.
- A4 Lean: `condMutualInfo Q = klDivergence Q (condIndepDist Q)`
  (`Bridge.condMutualInfo_eq_klDivergence`). Then Pinsker (`Bridge.pinsker_inequality`) gives
  `condMutualInfo Q ≥ 1/(5832 ln 2)`. The set is nonempty (`kZb = 1`), so `le_csInf` finishes.

## Plan, part B: `secretKeyCapacity P = 0`

B0 (`sSup` bookkeeping). Every element `R` of the set satisfies `R ≥ 0`. We show that no
`R > 0` is in the set, so the set is contained in `{0}` and `sSup ≤ 0` (`Real.sSup_nonpos`).
The certificate gives `sSup ≥ 0`. Junk values of `sSup` (an empty or unbounded set) cannot
interfere.

B1 `[proved]` (hand) **Converse inequality, for one protocol.** Fix any protocol in the set's
definition, with error `≤ ε` and secrecy gap `≤ nε`. Then
`log₂ kK − nε ≤ H(K_A | Zⁿ, T) ≤ H(K_A | Jⁿ, T) = H(K_A | K_B, Jⁿ, T) ≤ H(K_A | K_B) ≤ 1 + ε log₂ kK`.
The rate condition `log₂ kK ≥ n(R − ε)` holds for all `n ≥ N`. Take `ε = min(R/4, 1/2)` and
`n > 8/R`. Then `(1 − ε)n(R − ε) ≤ 1 + nε`, which forces `nR ≤ 8`, a contradiction.

The lemmas:

- B2 **`colEnt` calculus.** `negPLogP (ab) = a negPLogP b + b negPLogP a` for `a, b ≥ 0`. From it:
  `colEnt` is homogeneous, and `condEntropy P = Σ_b colEnt (P(·, b))`. Pmf formulas for
  `ProbDist.map`. Pmf equality transfers along an `Equiv`.
- B3 **Convexity.** `φ(q) = h(1/5 + 3q/5) − ½ h(q)` is convex on `[0, 1]`
  (`convexOn_of_hasDerivWithinAt2_nonneg`). Here
  `φ'' = (½/(q(1 − q)) − (9/25)/(r(1 − r)))/ln 2 ≥ 0`, because
  `½ r(1 − r) − (9/25) q(1 − q) = 2/25 − (9/50) q(1 − q) > 0`.
- B4 **Subadditivity.** `Φ(x, y) = ψ(⅘x + ⅕y, ⅕x + ⅘y) − ½ ψ(x, y)`, where
  `ψ(x, y) = (x + y) h(x/(x + y))`. Homogeneity gives `Φ(sq, s(1 − q)) = s φ(q)`. With B3,
  `Φ(a + b) ≤ Φ(a) + Φ(b)` on the quadrant, and `Φ(Σ vₖ) ≤ Σ Φ(vₖ)` by induction.
- B5 **BEC(1/2) is less noisy than BSC(1/5).** For column vectors `v₀, v₁ ≥ 0`,
  `½(colEnt v₀ + colEnt v₁ + colEnt (v₀ + v₁)) ≤ colEnt (⅘v₀ + ⅕v₁) + colEnt (⅕v₀ + ⅘v₁)`.
  This is B4 rewritten: the left side is `H(U | Z)` and the right side is `H(U | J)`.
- B6 **Single-letter less-noisy, unnormalized.** For every `P : K → S → ℝ≥0`,
  `Σ_a colEnt (Σ_s P(·, s) W_Z(s, a)) ≤ Σ_a colEnt (Σ_s P(·, s) W_J(s, a))`. This follows from
  B5 with `v_l = Σ_s P(·, s) P(L = l | s)`.
- B7 **Hybrid tensorization (generic).** Let `μ` be a law on a finite world `Ω`, with
  `src : Ω → Fin n → S` and `W : Bool → DMC S O` satisfying B6, `W true ≺ W false`. For
  `c : Fin n → Bool`, let `world c` be `μ(ω) Πᵢ W(cᵢ)(srcᵢ ω, oᵢ)`. Then
  `H(κ | O, φ)` is antitone in `c`, for any `κ, φ : Ω → _`. A single coordinate flip
  (`Fin.insertNthEquiv`, `Fin.prod_univ_succAbove`) reduces to B6, applied to the
  unnormalized column `P(k, s) = Σ_ω [κ = k, φ = f, srcᵢ = s] μ Π_{j≠i} W`. Inducting on
  `c_k = (· < k)` gives `H(κ | Zⁿ, φ) ≤ H(κ | Jⁿ, φ)`.
- B8 **Transcripts are rectangles.** For every `t` and `f`, there are `A, B` with
  `transcript x y r_A r_B t = f ↔ A x r_A ∧ B y r_B`. By induction on `t`, the new symbol
  depends only on one side and the old transcript.
- B9 **Exact factorization under `J`.** Write `col̃(k', o, f)(k) = g_A(o, f)(k) g_B(o, f)(k')`.
  This uses the rank-one property of the witness, B8, and
  `(Fin n → X × Y) ≃ (Fin n → X) × (Fin n → Y)`. Homogeneity of `colEnt` then gives
  `H(K_A | K_B, Jⁿ, T) = H(K_A | Jⁿ, T)`.
- B10 **Fano.** `H(K_A | K_B, Jⁿ, T) ≤ H(K_A | K_B)` (`Bridge.condEntropy_le_map_right`). Then
  `≤ h(P_e) + P_e log₂ kK ≤ 1 + ε log₂ kK` (`Bridge.fano_inequality_card`,
  `Known.binaryEntropy_le_one`). Here `P_e` is `Pr[K_A ≠ K_B]`, transported from `fullDist`.
- B11 **Transport.** `fullDist` corresponds to `world (all true)` under
  `(Fin n → X × Y × Z) × R_A × R_B ≃ ((Fin n → X × Y) × R_A × R_B) × (Fin n → Z)`, because
  `P(x, y, z) = p_XY(x, y) W_Z((x, y), z)`. So the Core secrecy term `condEntropy (...)` is
  `H(κ | Zⁿ, φ)` of B7.

## Status

Every module in `attempts/intrinsic-vs-secret-key-gap/lean/IVSK/` compiles with `build.sh`
(`autoImplicit` off), with no `sorry`:

| module | content | plan items |
|---|---|---|
| Basic | `colEnt`, homogeneity, `condEntropy = Σ colEnt`, pmf bookkeeping | B2 |
| Witness | source, `W_Z`, `W_J`, rank-one slices | witness |
| Intrinsic | `I↓ ≥ 1/(5832 ln 2)` | A1–A4 |
| Convex | convexity of `φ`, subadditivity of `Φ`, `ivsk_bec_bsc` | B3–B5 |
| LessNoisy | single-letter comparison for the PGR channels | B6 |
| Hybrid | generic hybrid tensorization | B7 |
| Rectangle | transcripts are rectangles; product columns | B8, B9 (part) |
| ZeroRate | transport, factorization, Fano, `S = 0` | B0, B1, B9–B11 |
| Proof | `ivsk_statement : Statement` | — |

Labels: every item above is `[proved]` in Lean. The A/B items in the plan were also checked by
hand first.

What the Lean proof does *not* cover:
- It does not prove PGR's general theorem, the comparison `S(X; Y ‖ Z) ≤ S(X; Y ‖ J)` for
  arbitrary less-noisy pairs. It proves only what this source needs. The hybrid lemma
  (`ivskHC_mono`) is generic, though, and so are the rectangle lemma and the `colEnt`
  calculus.
- It does not resolve the characterization question in the problem file. It settles only the
  existential `Statement`.

## Verification

Independent audit (claude-opus-5-5, 2026-12-01): re-ran `verify_proof.py --verify intrinsic-vs-secret-key-gap` (VERIFIED; axioms propext, Quot.sound, Classical.choice; leanchecker + CheckSolution passed), grepped the solution for escapes (none), re-read Core `intrinsicInfo`/`secretKeyCapacity` against Gisin–Wolf Definition 2, and re-derived the less-noisy, hybrid, rectangle-factorization and Fano steps by hand with independent numerics. Outcome: verified for the existence `Statement`; the characterization question stays open and non-degeneracy of Core's `S` is checked only by hand. See `2026-12-01-claude-opus-5-5-audit.md`.

- Attempt modules: `IVSK/Proof.lean` ends with `#print axioms`. It reports
  `'InfoTheory.Attempts.IVSK.ivsk_statement' depends on axioms: [propext, Classical.choice,
  Quot.sound]`.
- Solutions file: `python3 scripts/verify_proof.py --verify intrinsic-vs-secret-key-gap`
  (2026-11-28) printed:
  `VERIFIED intrinsic-vs-secret-key-gap: OK proof of InfoTheory.Problems.IntrinsicVsSecretKeyGap.Statement; axioms: #[propext, Quot.sound, Classical.choice] (leanchecker + CheckSolution passed)`.
- `python3 scripts/verify_proof.py --check-catalog` passes.
- Reviewer note (AI only, claude-opus-5-5, 2026-11-28):
  `2026-11-28-claude-opus-5-5-proof-audit.md` audited the meaning of the theorem.
  - It finds Core's `secretKeyCapacity` and `intrinsicInfo` faithful to the literature. The
    protocol class is equivalent; the secrecy condition is the weakest standard one; the
    converse is per-blocklength; the infimum is handled by CRW.
  - It finds that `ivsk_secretKeyCapacity_eq_zero` uses no junk value.
  - No mathematical error was found. Status stays `unverified`; no human has reviewed this.

## Novelty check

The witness and the mathematical argument are PGR's. Our contributions:
- the quantitative intrinsic-information bound (from the survey attempt);
- the observation that the hybrid argument and the exact rectangle factorization replace the
  Csiszár-sum tensorization and Maurer's lemma for this specific source.

Neither is claimed as a new theorem.

## Dead ends

Before choosing a route, we considered two shortcuts:
- **A junk `sSup` value.** We looked for a `sSup` quirk that would give `secretKeyCapacity = 0`
  for free (an unbounded rate set). There is none: the rate set is bounded by `I(X; Y)` through
  the same rectangle argument, and our converse never uses junk values. (The bound by `I(X; Y)`
  is a hand sketch, not machine-checked. See Claim 7 of the proof-audit file. The converse's
  independence from junk values is checked in Lean.)
- **Replacing less-noisy by degradedness.** This fails: no channel `Z → J` exists. That
  obstruction is exactly why `I↓ > 0`.

## References

- J. Pauwels, N. Gisin, R. Renner, "Bipartite Bound Information Exists," arXiv:2607.25838 (v2,
  8 Sep 2026), unrefereed.
- `attempts/intrinsic-vs-secret-key-gap/2026-11-28-claude-opus-5-5-bound-information-survey.md`.
