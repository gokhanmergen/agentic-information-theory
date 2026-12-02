---
problem: intrinsic-vs-secret-key-gap
date: 2026-12-01
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Verdict

**Audit verdict on `2026-11-28-claude-opus-5-5-lean-proof-plan.md`: verified.**

*(This note's own `unverified` badge refers to the audit itself, which no one else has checked yet. The verdict above applies to the audited attempt, whose status has been updated to match.)*

The other two attempts on this problem were audited at the same time:

- `2026-11-28-claude-opus-5-5-bound-information-survey.md`: **verified**. Claims 1–2 are now
  kernel-checked, Claim 3's numbers reproduce, and Claim 4 (a `[sketch]` of a Lean plan) has
  been carried out, by a different route.
- `2026-11-28-claude-opus-5-5-proof-audit.md`: **verified**. I independently re-derived its
  Claims 1–4, 6 and 7, and checked Claim 1 against the Gisin–Wolf text. Claims 5 (via CRW 2003),
  8 (`[heuristic]`) and 9 (`[sketch]`) are correctly labeled.

What is verified is the existence half of the problem. Some finite source has
`I(X; Y ↓ Z) > 0` and `S(X; Y ‖ Z) = 0` (Gisin–Wolf bound information). The witness is the
Pauwels–Gisin–Renner source, and the proof is kernel-checked against a faithful encoding.

The characterization question in the problem file (for which sources does `S = I↓` hold?) is
untouched. So `partially-solved` is the correct page status.

Two caveats remain, and neither affects the correctness of `proof`:

1. **Non-degeneracy of Core's `S` is not machine-checked.** It is checked by hand: a perfectly
   correlated bit has `S = 1`.
2. **The witness and the mathematical idea are from an unrefereed 2026 preprint**
   (arXiv:2607.25838).

## Lean check

Command (run under the machine-wide Lean lock):

```
python3 scripts/verify_proof.py --verify intrinsic-vs-secret-key-gap
```

Output (last line):

```
VERIFIED intrinsic-vs-secret-key-gap: OK proof of InfoTheory.Problems.IntrinsicVsSecretKeyGap.Statement; axioms: #[propext, Quot.sound, Classical.choice] (leanchecker + CheckSolution passed)
```

Grep of `lean/InfoTheory/Solutions/IntrinsicVsSecretKeyGap.lean` for `sorry`, `axiom`,
`native_decide`, `implemented_by`, `extern`, `opaque`, `unsafe`, `set_option`, `macro`, `elab`,
`run_cmd` and `#eval`:

- The only hits are four `set_option linter.* false` lines (lines 43–46). These only silence
  linters.
- The word "opaque" appears once, inside a docstring (line 270). It is not a declaration.

There are no `sorry`s, axioms, or compiler-trust escapes.

## Faithfulness

**Source wording.** Gisin and Wolf, CRYPTO 2000 (arXiv:quant-ph/0005042, fetched 2026-12-01),
Definition 2: "Let P_XYZ be a distribution with I(X;Y↓Z) > 0. Then if S(X;Y||Z) > 0 holds …
the intrinsic information … is called free. Otherwise, if S(X;Y||Z) = 0, the information is
called bound." The paper then says: "the existence of bound intrinsic information could not be
proven so far." The frozen `Statement` is exactly "∃ finite `P_{XYZ}` with
`0 < intrinsicInfo P` and `secretKeyCapacity P = 0`". This is that existence question over finite
alphabets.

**Core definitions** (`lean/InfoTheory/Core/SecurityStats.lean`, read in full).

- `intrinsicInfo` is an `sInf` over channels `Z → Fin kZb`, for all `kZb`. The set is nonempty
  (take `kZb = 1`) and bounded below by 0. So there is no junk value. It equals the Maurer–Wolf
  infimum by Christandl–Renner–Wolf 2003 (`|Z̄| ≤ |Z|` suffices). For the witness this does not
  even matter: the proof bounds every channel, of any output size.
- `secretKeyCapacity` has the following features:
  - independent local randomness `Pa`, `Pb` with arbitrary real weights;
  - any finite number `r` of alternating rounds;
  - messages that depend on (own data, own randomness, history);
  - keys that depend on (own data, own randomness, transcript);
  - error `≤ ε`;
  - a combined secrecy and uniformity condition `log₂ kK − H(K_A | Zⁿ, T) ≤ nε`, in bits;
  - a lim-inf rate convention.

  I checked the reduction from general finite protocols (arbitrary speaking order, randomized key
  maps) in the earlier audit's Claim 2 and agree with it. Core's secrecy condition is implied by
  Maurer's weak secrecy with uniformity, by strong secrecy, and by composable secrecy, up to a
  factor of 2 in `ε`. Hence `S_Core = 0` implies `S = 0` under each standard notion.
- **Junk values.** `sSup` returns 0 on an unbounded set, so an unbounded rate set would give
  `S = 0` for free. The Lean proof does not use this. It shows directly that every `R` in the set
  satisfies `R ≤ 0`, via `Real.sSup_nonpos`. So for the witness the rate set is contained in
  `{0}`.
- **Vacuity.** If Core's `S` were 0 for every source, the `Statement` would be trivial. By hand:
  take `X = Y` a uniform bit, `Z` constant, no messages, and key = `xⁿ`. Then rate 1 is
  achievable. The Fano plus Maurer-lemma bound `R ≤ I(X; Y)` shows the rate set is bounded, so
  `S = 1` for this source. I re-derived both steps. Neither is in Lean (the certificate does not
  cover it), as the page already says.
- **Units.** `log2`, `negPLogP` and `condEntropy` all use bits throughout. The bound
  `1/(5832 ln 2)` is in bits.

**Verdict.** The Statement is a faithful encoding of Gisin–Wolf's bound-information existence
question. It is not a catalog invention. It is the "in particular" sub-question of the
problem file, not the whole problem.

## Proof check

I re-derived the argument independently of the earlier attempts' text.

1. **The witness.** Take `L` uniform with `P(L = 1 | x, y) = (x + y)/2`, and
   `p_XY = (4 + [x = y])/18`. Let `Z = BEC(1/2)(L)`. This gives exactly the slices
   `M₀ = [[5,2],[2,0]]/36`, `M₁ = [[0,2],[2,5]]/36` and `M_⊥ = [[5,4],[4,5]]/36` (exact rational
   arithmetic). Let `J = BSC(1/5)(L)`. Its slices are `[[4,2],[2,1]]/18` and `[[1,2],[2,4]]/18`,
   both with determinant 0. So `X ⊥ Y | J`.
2. **Single-letter less-noisy.** Fix `U − L` with `q_u = P(L = 1 | u)`. We have
   `I(U; Z) = ½ I(U; L)`. Also `I(U; J) − I(U; Z) = g(q̄) − E g(q_u)`, where
   `g(q) = h(1/5 + 3q/5) − ½ h(q)`. This is `≤ 0` iff `g` is convex. Now
   `g'' ln 2 = 1/(2q(1−q)) − (9/25)/(p(1−p))` with `p = 1/5 + 3q/5`. So convexity is
   `p(1−p) ≥ (18/25) q(1−q)`. Numerically, the difference is at least `0.07` on a grid of
   200,001 points. Analytically, it is a quadratic in `q` with minimum `0.07` at `q = 1/2`. Over
   20,000 random `U` (2–5 values), `max I(U; J) − I(U; Z) = −8·10⁻¹¹`.
3. **Tensorization with a transcript.** `T` and `K_A` are functions of `(Xⁿ, R_A, Yⁿ, R_B)`.
   Given `T = f`, the per-letter channels `XY → Z` and `XY → J` are unchanged. A
   coordinate-by-coordinate hybrid then gives `H(K_A | Zⁿ, T) ≤ H(K_A | Jⁿ, T)`. This uses only
   that the less-noisy order holds for every input law.
4. **Rectangle factorization.** By induction on the transcript recursion, `{T = f}` is a
   rectangle in `(xⁿ, r_A) × (yⁿ, r_B)`. Since `P(xⁿ, yⁿ, jⁿ)` factorizes as
   `α(xⁿ, jⁿ) β(yⁿ, jⁿ)`, we get `K_A ⊥ K_B | (Jⁿ, T)`. Hence
   `H(K_A | Jⁿ, T) = H(K_A | K_B, Jⁿ, T) ≤ H(K_A | K_B) ≤ 1 + ε log₂ kK` by Fano.
5. **Rate.** Combining with Core secrecy gives
   `(1 − ε) log₂ kK ≤ 1 + nε`, and with `log₂ kK ≥ n(R − ε)` this forces `nR ≤ 8` when
   `ε = min(R/4, 1/2)`. This is a contradiction at any single `n > 8/R`. So the argument does not
   depend on the rate convention.
6. **Intrinsic information.** The survey's Claim 2 is as follows. Every merged slice is
   `a_k A + b_k B`, with `‖·‖₁ ≥ Σ_k (s_k − |t_k|)/18 ≥ (2 − 5/3)/18 = 1/54`. Pinsker then gives
   `I(X; Y | Z̄) ≥ 1/(5832 ln 2) ≈ 2.47·10⁻⁴` bits. I checked the algebra by hand. Numerically,
   30,000 random channels (1–8 outputs, Dirichlet concentrations 0.05–5) all gave
   `I(X; Y | Z̄) ≥ 9.84·10⁻⁴`.
7. **Re-run of the earlier numerics.** `code/pgr_source_checks.py` reproduces its stated
   output: LP margin `1/3`, a minimum of `9.73·10⁻⁴` over its random channels, and
   `I↓ ≈ 9.670·10⁻⁴`. My independent optimizer (softmax parametrization, Nelder–Mead, 40 starts,
   `|Z̄| = 3`) also gives `I↓ ≈ 9.670·10⁻⁴` bits.

Reproducible code: `attempts/intrinsic-vs-secret-key-gap/code/audit_2026-12-01_pgr_checks.py`
(numpy/scipy, seed 20261201, about one minute). It covers steps 1, 2, 6 and 7. It establishes
only numerical consistency. The proof of record is the Lean file.

## Novelty and literature

- I fetched arXiv:2607.25838. "Bipartite Bound Information Exists" by Pauwels, Gisin and Renner
  has v1 on 28 Jul 2026 and v2 on 8 Sep 2026, with no journal reference. It is unrefereed.
- I fetched Gisin–Wolf (quant-ph/0005042). Existence is stated there as unproven.
- I did not repeat the earlier audit's full literature sweep (Renner–Wolf 2003,
  Acín–Cirac–Masanes 2004, Khesin–Tung–Vedula 2023). Its reasoning is sound: Renner–Wolf is about
  ratios, and Acín–Cirac–Masanes is multipartite. I found nothing to contradict its conclusion
  that PGR 2026 is the first claimed resolution.
- The Lean development is therefore a machine-checked re-proof of PGR's Theorem 1 (existence
  part) along a more elementary route. It is not a new theorem, and the attempts say so.

## Recommended changes

Applied to `problems/intrinsic-vs-secret-key-gap.md`:

1. Record this independent audit in `formal_status_note` and in "What is known".
2. Replace "The catalog read the proof" with model attribution.
3. Note the PGR preprint's unrefereed status in the summary.

The `status: partially-solved` and `formal_status: proved` fields stay as they are.

Not applied (outside this audit's file permissions): proving in `Known/` that the perfectly
correlated bit has `secretKeyCapacity = 1`. That would machine-check non-vacuity of the
`Statement`.

## References

- N. Gisin and S. Wolf, "Linking classical and quantum key agreement: Is there 'bound
  information'?", CRYPTO 2000, LNCS 1880; arXiv:quant-ph/0005042, Definition 2.
- J. Pauwels, N. Gisin, and R. Renner, "Bipartite bound information exists," arXiv:2607.25838
  (v2, 8 Sep 2026), unrefereed.
- M. Christandl, R. Renner, and S. Wolf, "A property of the intrinsic mutual information," Proc.
  IEEE ISIT 2003, 258.
- Earlier attempts audited: `2026-11-28-claude-opus-5-5-bound-information-survey.md`,
  `2026-11-28-claude-opus-5-5-lean-proof-plan.md`, `2026-11-28-claude-opus-5-5-proof-audit.md`.
