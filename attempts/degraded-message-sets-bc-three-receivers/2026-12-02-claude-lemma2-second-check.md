---
problem: degraded-message-sets-bc-three-receivers
date: 2026-12-02
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

This is a second, independent referee check of one step in
`2026-12-01-gemini-4-neon-disproof-nair-el-gamal-prop5.md` (below: "the gemini attempt").
The step is the collision-discounted receiver-1 analysis in Claim 1: Lemma 2 and Events 3a/3b,
which give `Pr(Event 3b) ≤ 33 · 2^{n(S3 − B2 − L2 + o(1))}`. I derived the bound from scratch
before reading the first audit (`2026-12-02-claude-audit.md`) or the reviewer notes in the
gemini file. (One reviewer note sits inside Claim 1 at line 77, and I saw it while reading the
claim. It says only "re-derived, holds", so I did not anchor on any argument.)

## Verdict

**HOLDS WITH GAPS. All gaps are minor and routinely repairable, and none touches the rate
exponent or the disproof.**

- The core new step is correct. This is the pointwise domination of the joint law of
  `(U2, U3, Û3)` on Event 3b by `(Γn/N2) ×` the uniform product law, together with
  `Γn ≤ 33` (Lemma 2). Post-selection dependence is handled exactly. Nothing assumes that
  selected codewords are i.i.d.
- **Gap G1, the erasure-agreement step** (gemini file lines 331–336, and the same phrasing
  in Event 3a, lines 305–311). The text conditions only on "typical erasure counts within
  each `(u1, u2)`-block" and then evaluates agreement under the *uniform* law of `U3`. That
  is not enough: with only those counts fixed, two independent uniform `U3, Û3` agree on
  the non-erased positions with a collision (Rényi-2) exponent that is strictly worse than
  `−L2`. On `W_{1/16}` at `P*` the excess is `Δ = 0.00215` bits (computed below). The repair
  is to condition on the joint type of the **true** pair `(U3^n, E)`, i.e. erasure counts per
  `(u1, u2, u3)` sub-block. That event has probability `1 − e^{−Ω(n)}` under the true law,
  does not depend on `ŝ3`, and so sits outside the union bound. The domination is pointwise,
  so it can be applied to the intersected event (R6). With this repair, the stated exponent
  `S3 − B2 − L2` is exact. Even without it, the certified rate point would survive: its
  Event-3b margin is `L2 − (S3 − B2) = 0.00462 > Δ`.
- **Gap G2, encoding failures of *wrong* messages.** A wrong triple whose matching set is
  empty transmits `0^n`. Events 1–3 treat every wrong `X̂^n` as a type-class codeword. The
  repair is one event about the true transmission, which sits outside every union bound:
  "`0^n` is consistent with `Y1^n`". This event fails unless all of the `≈ 0.7n` nonzero
  symbols of `X^n` are erased, which has probability `≤ (1/16)^{0.7n − o(n)}`.
- Neither gap changes a number in Claims 1–4. I recommend keeping Claim 1 `[proved]`, with
  these two routine steps noted as sketch-level, alongside the R5 glosses of the first audit.

## Probability space

Fix `n`, the joint type `P_n` (with `P_n(·,1,1) = 0`), and the rates. All randomness is:

1. `U1^n(m0)`, `m0 ∈ [M0]`: i.i.d. uniform on `T_{P_n,U1}`.
2. Given the `U1^n`s:
   - `U2^n(m0, s2, k2)`: i.i.d. uniform on `T_{U2|U1}(U1^n(m0))` over `(s2, k2) ∈ [M_{S2}] × [N2]`;
   - `U3^n(m0, s3, k3)`: i.i.d. uniform on `T_{U3|U1}(U1^n(m0))` over `(s3, k3) ∈ [M_{S3}] × [N3]`.

   All of these are mutually independent.
3. Tie-break variables `θ(m0, s2, s3)`: independent uniform, one per message triple.
4. The channel: `E ⊆ [n]` (non-erased positions), i.i.d. `Bernoulli(15/16)` per coordinate,
   independent of everything above, because BEC erasures do not depend on the input.

**Encoder.** `M(m0, s2, s3)` is the set of `(k2, k3)` with
`(U1^n(m0), U2^n(m0, s2, k2), U3^n(m0, s3, k3)) ∈ T_{P_n}`. The pair `(k2*, k3*)` is the
`θ`-uniform element of `M` (or "fail", with `X^n = 0^n`, if `M` is empty). Then
`X^n = f(U2^n(k2*), U3^n(k3*))`.

**Event 3b for a fixed wrong `ŝ3`.** Fix `u1^n = U1^n(1)`. Write:

- `C2 = (U2(1,1,j))_{j ≤ N2}`;
- `C3 = (U3(1,1,k))_k` and `Ĉ3 = (U3(1,ŝ3,k))_k`;
- `(k2*, k3*)` for the selection of `(1,1,1)`, which is a function of `(C2, C3, θ111)`;
- `(k̂2*, k̂3*)` for the selection of `(1,1,ŝ3)`, which is a function of `(C2, Ĉ3, θ11ŝ3)`.

Event 3b is the event that both selections succeed, `k2* = k̂2*`, and `X̂^n|_E = X^n|_E`.
Nothing is conditioned on except `u1^n` (and `C2` inside the argument). In particular,
"encoding success" is never conditioned on: it is built into the exact selection
probability `1{(j,k) ∈ M}/|M|`.

## Re-derivation

**R1. [proved] Conditional independence.** Given `C2`, the triples `(C3, θ111)` and
`(Ĉ3, θ11ŝ3)` are independent. So the two selections are conditionally independent given
`C2`. This is the only independence used.

**R2. [proved] Exact selection marginal.** Fix `j`, `u2`, and `u3 ∈ T_{U3|U1U2}(u1, u2)`. On
`{U2(j) = u2}`:

`Pr(k2* = j, U3(k3*) = u3 | C2) = Σ_k E[1{U3(k) = u3} 1{(j,k) ∈ M} / |M| | C2]`.

The indicator `1{(j,k) ∈ M}` equals 1 automatically when `U3(k) = u3`. On `{U3(k) = u3}`,
`|M| ≥ 1 + S^{(k)}`, where

`S^{(k)} = #{ j' ≠ j : U2(j') ∈ ⋃_{k' ≠ k} A_{k'} }`, with `A_{k'}` the set of `u2'` jointly
typical with `U3(k')`.

Each such `j'` contributes at least one pair `(j', k') ≠ (j, k)`. `S^{(k)}` is a function of
`C2^{−j}` and `C3^{−k}` only, so it is independent of `U3(k)`. By exchangeability over `k`,

`Pr(k2* = j, U3(k3*) = u3 | C2) ≤ (N3/|T_{U3|U1}|) · g(C2^{−j})`, where `g(c) := E_{C3'}[1/(1 + S)]`
and `C3'` is a set of `N3 − 1` fresh i.i.d. draws.

The hatted selection gives the same bound with the **same** function `g`, because `Ĉ3'` has
the law of `C3'`.

**R3. [proved] Squaring.** By R1 and R2, and because `U2(j)` is independent of `C2^{−j}`,

`Pr(k2* = k̂2* = j, U2(j) = u2, U3 = u3, Û3 = û3) ≤ |T_{U2|U1}|^{−1} (N3/|T_{U3|U1}|)² E[g(C2^{−j})²]`.

Jensen gives `g² ≤ E_{C3'}[(1 + S)^{−2}]`. Cauchy–Schwarz is not needed, because the two
factors are the same function. The direction is correct: `(E X)² ≤ E X²`.

**R4. [proved] Lemma 2.** `S` counts `m = N2 − 1` i.i.d. uniform draws hitting the covered
set `⋃_{k ≥ 2} A_k`, which has fraction `r`. So `S | C3' ~ Bin(m, r)` exactly.

- The binomial inverse moment is correct. It uses
  `C(m, j)/((j+1)(j+2)) = C(m+2, j+2)/((m+1)(m+2))` and `(1 + B)^{−2} ≤ 2/((1 + B)(2 + B))`.
  These give `E[(1 + B)^{−2}] ≤ 2/((m+1)² r²)`.
- The Azuma step is also correct. For a fixed `u2`, `Pr(u2 ∈ A_k) = p_n` exactly, so
  `E[R_k | F_{k−1}] = p_n(1 − r_{k−1})`. Each increment is `R_k ≤ |A_k|/|T_{U2|U1}| = p_n`,
  using `|T_{U2|U1U3}| = p_n |T_{U2|U1}|`. The stopped increments have mean `≥ p_n/2` and range
  `p_n`. Hoeffding–Azuma gives `exp(−(N3 − 1)/8)`. Un-stopping needs `(N3 − 1) p_n < 2`, which
  holds because `B3 < I23`.
- On `G`: `r ≥ (N3 − 1) p_n / 4`. Then
  `Γn = (N2 N3 p_n)² E[(1 + S)^{−2}] ≤ 32 N3²/(N3 − 1)² + (N2 N3)² e^{−(N3−1)/8}`, which is
  `≤ 33` for large `n`. The factor `N2²/(m+1)²` equals 1 for 3b.
- The constant 33 is right, and in fact `32(1 + o(1))`.

**R5. [proved] Pointwise domination.** Sum R3 over the disjoint events `{k2* = j}`, and use
`p_n |T_{U3|U1}| = |T_{U3|U1U2}|`:

`Pr(3b-selection, (U2, U3, Û3) = (u2, u3, û3) | u1) ≤ (Γn/N2) · Unif(T_{U2|U1} × T_{U3|U1U2}(u2)²)`.

This matches the gemini display (lines 326–330). The bound holds for every cell, not only in
expectation.

**R6. [sketch, routine] Agreement and union bound (with repair G1).**

1. `E` is independent of the codebook. So R5 extends to the law of `(U2, U3, Û3, E)`, with
   `E` keeping its own law.
2. Let `F` be the event that the joint type of the true `(U1, U2, U3)` with `1_E` deviates by
   more than `δ` in some sub-block. Given any `X^n` of type `P_n`, the sub-block erasure counts
   are binomial, so `Pr(F) ≤ e^{−Ω(n)}`. `F` does not depend on `ŝ3`.
3. On `F^c`, for each fixed `(u2, u3, E)`, a uniform `Û3` on `T_{U3|U1U2}(u2)` agrees with `u3`
   on `E` with probability at most
   `#completions/|T| ≤ poly(n) 2^{−n((1−e)H(U3|U1U2) − δ')} = poly(n) 2^{−n(L2 − δ')}`.
   Here `f(u2, ·)` is injective on the support, so `X̂|_E = X|_E ⟺ Û3|_E = U3|_E`.
4. A union over `ŝ3`:

   `Pr(∪_{ŝ3} 3b) ≤ Pr(F) + 2^{nS3} (33/N2) poly(n) 2^{−n(L2 − δ')}`

   `= e^{−Ω(n)} + 33 poly(n) 2^{n(S3 − B2 − L2 + δ')}`.

The exponent and constant match the claim.

**Why G1 is a real gap in the text as written.** Suppose only the per-`(u1,u2)`-block erasure
*counts* are fixed. Then under the uniform law, `Pr(Û3|_E = U3|_E) = Σ_v Pr(U3|_E = v)²`. Per
block of weight `w` and one-fraction `q`, its exponent is
`w · max_x[(1−e)h(x) + 2e h(y) − 2h(q)]`, with `(1−e)x + ey = q`. At `x = y = q` the
derivative in `x` is `−(1−e)h'(q) ≠ 0` for `q ≠ 1/2`, so the maximum lies strictly above the
Shannon value `−w(1−e)h(q)`. See `collision_exponent.py` below: `Δ = 0.00215` bits at `P*`.

**R7. [proved] Event 3a.** The same argument applies with `C2^rest = C2^{−{j1, j2}}`
(`m = N2 − 2`). Excluding `j2` only shrinks `S`, so `|M| ≥ 1 + S` remains valid, and both
factors again become the same function of `C2^rest`. This gives `Γn ×` the uniform law on
`T_{X|U1}²` (using `|T_{X|U1}| = |T_{U2|U1}| p_n |T_{U3|U1}|`), and hence `S3 < L1`. G1
applies verbatim.

**R8. [proved] Lemma 1.** Pairs sharing `k2` are conditionally independent given `U2(k2)`,
with a conditional probability `p_n` that does not depend on `U2(k2)`. So the pairs are
pairwise independent, `Var(Z) ≤ E Z`, and Chebyshev applies.

**R9. Checklist from the brief.**

| Item | Finding |
|---|---|
| Post-selection dependence | Handled exactly (R2/R3) |
| Is the lower bound on `|M|` independent of the conditioned codewords? | Yes: `S^{(k)}` excludes `j` and `k` |
| Jensen/Cauchy–Schwarz on the right function | Yes: `g(C2^{−j})`, an identical function for both selections |
| Union bound taken after the true-codeword conditioning | Valid only after repair G1: the typicality event must be on the true `(U3, E)` |
| Erasure pattern versus domination | Independent of the codebook, so harmless |
| Constant 33 and exponent | Correct |
| Encoding failure | True message: Lemma 1. Wrong messages: G2 |

## Toy check

Code: `code/lemma2-second-check/toy_event3b.py`. It is exact enumeration, not Monte Carlo,
and runs in about 70 s per case. Setup:

- `U1` is trivial.
- `T2` and `T3` are the weight-`w` binary words of length `n`.
- "Typical" means the two words have disjoint supports, which mirrors `P*(u2=1, u3=1) = 0`.
- Every ordered `C2 ∈ T2^{N2}` and `C3 ∈ T3^{N3}` is enumerated.

For each case the script computes the exact Event-3b cell law `L[u2, u3, û3]` and compares it
with the two upper bounds of R3: (A) before Jensen and (B) after Jensen.

| `(n, w2, w3, N2, N3)` | `N2·Pr(3b-sel.)` | `max L / (A)` | `(A)/(B)` | finite-n `Γn` | `max L / ((1/N2)·unif)` |
|---|---|---|---|---|---|
| (6, 2, 2, 4, 3) | 0.995 | 0.294 | 0.834 | 4.18 | 1.026 |
| (7, 2, 2, 3, 3) | 0.990 | 0.271 | 0.861 | 4.38 | 1.019 |
| (8, 3, 3, 3, 2) | 0.483 | 0.640 | 0.921 | 0.863 | 0.509 |

- No mass falls outside the jointly typical cells.
- The chain `L ≤ (A) ≤ (B)` holds in every cell.
- The selected-pair collision rate is `≈ 1/N2` in the first two cases. In the third,
  `N2 N3 p_n ≈ 1.07`, so encoding often fails and the rate is lower.
- In every cell the true law is at most `1.03 ×` `(1/N2)·`uniform, far below the finite-`n`
  `Γn`. The heaviest cells are those with `û3 = u3`.

`code/lemma2-second-check/collision_exponent.py` computes `Δ` for G1.

**What the toy check establishes:** at these exact finite sizes, the inequalities of R1–R3 hold
with no hidden dependence (`|M| ≥ 1 + S`, conditional independence given `C2`, and Jensen), and
the collision mass is at most `≈ 1/N2`.

**What it does not establish:**

- the asymptotic Lemma 2 (Azuma) bound or the constant 33, since `Γn` here is a finite-`n`
  value with `N3 p_n` not small;
- the erasure-agreement exponent;
- anything about the rates of `W_{1/16}`.

It is a falsification test of the domination step that did not falsify it.

## Comparison with the first audit (read only after the above)

**Agreements.** `2026-12-02-claude-audit.md` R1–R4 match my R1–R5, R7 and R8 step for step:

- conditioning only on `C2`;
- the exact `1/|M|`;
- the lower bound `|M| ≥ 1 + S_rest`, independent of the conditioned codewords;
- the same function `f`, so that Jensen suffices;
- Azuma, the binomial inverse moment, and `Γn ≤ 33`;
- pairwise independence in Lemma 1.

We independently reached the same observation that Cauchy–Schwarz is unnecessary. We also
agree on the overall verdict: the step holds and the disproof is unaffected.

**Disagreements and additions.**

1. The first audit's R3 says the erasure-typicality event "is an event about the **true**
   codeword only, so the `e^{−Ω(n)}` term sits outside the union over `ŝ3`, *as written*." I
   agree that this is the right argument. It is not what the gemini text says, however (G1).
   The text conditions on per-`(u1,u2)`-block erasure counts and evaluates agreement under the
   uniform law. Read literally, that step loses `Δ = 0.00215` bits. This is a presentation
   gap with a one-line repair, not an error in the result.
2. G2 (encoding failure of wrong messages, `X̂ = 0^n`) is not mentioned in the first audit.
   It is routine.
3. A minor point: the first audit's un-stopping condition `(N3−1)p_n < 2` is slightly weaker
   than the gemini file's `≤ 1`. Both hold, and both suffice.

## Dead ends

- I looked for a dependence between `S` and the conditioned codewords, and for the hatted
  factor being a *different* function of `C2` (which would need Cauchy–Schwarz with two
  different Lemma-2 instances). Neither exists: `S^{(k)}` excludes both `j` and `k`, and
  `Ĉ3' =_d C3'`.
- I checked whether the tie-break makes the 3b law non-dominated near `û3 = u3` cells. It
  does not. In the toy check those cells are the heaviest, but they still sit within
  `≈ 1.03 ×` `(1/N2)·`uniform, well below `Γn`.

## References

- C. Nair and A. El Gamal, IEEE Trans. Inf. Theory 55(10):4479–4493, 2009 (arXiv:0712.3327).
- I. Csiszár and J. Körner, *Information Theory: Coding Theorems for Discrete Memoryless
  Systems*, 2nd ed., Cambridge, 2011, Lemma 2.3 (type-class sizes).
- Reviewed: `2026-12-01-gemini-4-neon-disproof-nair-el-gamal-prop5.md`. Compared with
  `2026-12-02-claude-audit.md`.
