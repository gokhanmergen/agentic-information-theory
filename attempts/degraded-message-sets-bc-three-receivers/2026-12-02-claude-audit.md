---
problem: degraded-message-sets-bc-three-receivers
date: 2026-12-02
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

This is an adversarial referee audit of
`2026-12-01-gemini-4-neon-disproof-nair-el-gamal-prop5.md` (below: "the gemini attempt"). It
claims that `InfoTheory.Problems.DegradedMessageSetsBcThreeReceivers.Statement` is false.

**Verdict: SURVIVES WITH CORRECTIONS.** I tried to break the disproof and could not. I
re-derived each load-bearing step myself:

- the collision-discounted achievability (Claim 1), including Lemma 2 and Events 3a/3b;
- the analytic upper bound on the Nair–El Gamal (NE) region (Claim 3);
- the numerical bound (Claim 4), recomputed independently in floating point.

I found no error that affects the conclusion. The corrections are about labelling and
presentation: one mislabelled sanity check, some glossed routine steps, and an overstated
novelty search. None of them moves a number. This is still only one referee's pass. A result
of this size (the first refutation of NE Prop. 5 in this configuration) needs at least one
more fully independent check before `verified`, especially of Lemma 2 and Event 3b. A Lean
formalisation would be very expensive (see Go/No-Go).

## Verdict

**SURVIVES WITH CORRECTIONS.**

- The weak point of the claim is the only new step, Lemma 2 and Event 3b. I wrote down the
  probability space and redid the bound (§Re-derivation, items R1–R4). It holds. The
  argument never uses independence of post-selection codewords. It computes the exact
  selection probability `1/|M|`, lower-bounds `|M|` by a quantity that does not depend on
  the conditioned codewords, and uses Cauchy–Schwarz and Jensen on a function of the
  remaining codebook.
- NE's own proof (arXiv:0712.3327v2, p. 12, decoding event (c)) confirms the diagnosis.
  NE bound the event `m̂0 = 1, ŝ2 = 1, ŝ3 ≠ 1` by `S1 + S3 < I(X;Y1|U2)`, i.e. as if the wrong
  product bin `(1, ŝ3)` always reused the transmitted `U2` codeword. In their own encoder,
  the pair selected for `(1, ŝ3)` reuses it only with probability ≈ `2^{-n(T2−S2)}`. The
  refinement is real, and it is exactly what the gemini attempt exploits.
- The upper bound on the NE region (Claim 3) uses only NE inequalities 9 and 10, an exact
  co-information identity, BEC structure, a 3-case pointwise inequality, `4q(1−q) ≤ h(q)`,
  and data processing. I checked every line. It holds for all auxiliary cardinalities and
  survives the closure, because the bound is linear in `(R0, R1)`. No cardinality bound is
  needed.
- I recomputed the numbers independently: the achievable point's rates, and
  `T1(−0.591) + T2(−0.591) ≈ 1.550557 < 1.550733` (the certified value). These agree with the
  attempt.
- I ran consistency tests that a wrong achievability claim would typically fail: the
  degradedness check against `C(W_0)`, the NE Prop. 6 outer bound at `P*`, and the
  8-inequality region at `e = 0` versus the `C(W_0)` upper bound. All passed (§Numerical
  re-check).

## Statement match

- The Lean `Statement` asserts `dms3CapacityRegion W = nairElGamalInnerBound W` for every
  finite 3-DMBC. A single channel with an achievable point outside `nairElGamalInnerBound W`
  refutes it.
- `nairElGamalInnerBound` is NE Prop. 5 (14) verbatim. This was verified in the prior attempt
  `2026-11-26-claude-opus-5-5-audit-and-crossed-products.md`. I re-read NE pp. 11–12 for this
  audit. The region is a closure of a union over **all** `(k1, k2, k3) ∈ ℕ³` and all laws `P`,
  with no cardinality restriction.
- Units match. Core `mutualInfo` and `condMutualInfo` are in bits (`Core/Entropy.lean`,
  `log2`), and `IsDMS3Achievable` uses `⌊2^{nR}⌋` messages.
- `IsDMS3Achievable` uses the joint average error over uniform `(M0, M1)`, with an error if
  any receiver errs. A union bound over the three receivers matches it.
- The message count is `M1 = ⌊2^{nR1}⌋`, while the scheme produces `M_{S2}·M_{S3}` messages.
  This needs the usual adjustment, which the gemini file only gestures at (lines 131–135):
  pick `S2, S3` slightly larger with strict margins, so that `M_{S2}M_{S3} ∈ [M1, 2M1]`, and
  restrict to a subset of size `M1`. The average error then grows by at most a factor of 2.
  This is routine.
- The disproof needs only Claim 1 (`(0.2545, 1.2144)` achievable on `W_{1/16}`) and Claims 3–4
  (`sup (4/3)R0 + R1 ≤ 1.550733` over the closed NE region). Claims 2 and 5 (the general
  8-inequality region) are **not** needed.

## Re-derivation

R1. **[proved]** (Probability space for Event 3b.) Fix `u1 = U1^n(1)`. Within message `m0 = 1`,
the codebook is

- `C2 = {U2(1,1,j)}_{j ≤ N2}`, i.i.d. uniform on `T_{U2|U1}(u1)`;
- `C3 = {U3(1,1,k)}_{k ≤ N3}` and `Ĉ3 = {U3(1,ŝ3,k)}_{k ≤ N3}`, i.i.d. uniform on
  `T_{U3|U1}(u1)`, independent of each other and of `C2`;
- independent uniform tie-breaks.

Given `C2`, the selection for `(1,1,1)` is a function of `(C2, C3, tiebreak1)`, and the
selection for `(1,1,ŝ3)` is a function of `(C2, Ĉ3, tiebreak2)`. So they are conditionally
independent given `C2`. This conditional independence is the only independence used. The
selection probability is exact:
`Pr(k2* = j, k3* = k | codebook) = 1{(j,k) ∈ M}/|M|`.

By exchangeability of the indices `k`,

`Pr(k2* = j, U3(k3*) = u3 | C2) = N3 · E[1{U3(1) = u3} 1{(j,1) ∈ M}/|M| | C2]`.

On `{U3(1) = u3}`, with `u3` matching `u2 = U2(j)`, we have `|M| ≥ 1 + S_rest`. Here
`S_rest` is the number of `j' ≠ j` with `U2(j')` matched by some `U3(k)`, `k ≥ 2`. It is a
function of `(C2^rest, C3')` only, and does not depend on `(u2, u3, û3)`. Hence

`Pr(...) ≤ (N3/|T_{U3|U1}|) · f(C2^rest)`, with `f = E_{C3'}[1/(1+S_rest)]`.

The hatted factor is the **same** function `f(C2^rest)`, because `Ĉ3'` has the same law as
`C3'`. So

`E[f²] ≤ E[1/(1+S_rest)²]`,

by Jensen alone (Cauchy–Schwarz is not even needed). Multiplying by
`Pr(U2(j) = u2) = 1/|T_{U2|U1}|` and summing over `j` gives the pointwise domination of
line 324. Its form is `(Γn/N2) ×` the uniform law on
`T_{U2|U1} × T_{U3|U1U2} × T_{U3|U1U2}`, using `|T_{U3|U1U2}| = p_n |T_{U3|U1}|`. I find no
hidden dependence. The conditioning on "encoding success" is not a separate step: it is
absorbed into the exact `1/|M|` formula. The bound is pointwise in `(u2, u3, û3)`, not only
in expectation.

R2. **[proved]** (Lemma 2: `Γn ≤ 33`.) I re-checked each step.

- Every uncovered `u2` lies in `A_k` with probability exactly `p_n`, by permutation symmetry
  fixing `u1`. So `E[R_k | F_{k−1}] = p_n(1 − r_{k−1})`.
- The stopped increments have conditional mean `≥ p_n/2`. The martingale differences lie in
  an `F_{k−1}`-measurable interval of length `p_n`. Azuma–Hoeffding then gives
  `exp(−(N3−1)/8)`. The un-stopping step needs `(N3−1)p_n < 2`, which holds because
  `B3 < I23`.
- Given `C3'`, `S_rest ~ Bin(m, r_{N3})` exactly, because `C2^rest` is independent of `C3'`.
- The identity `E[1/((1+B)(2+B))] ≤ 1/((m+1)(m+2)r²)` is standard. So is
  `1/(1+B)² ≤ 2/((1+B)(2+B))`.
- The complement of `G` contributes `(N2N3)² e^{−(N3−1)/8} → 0` doubly exponentially.

Hence `Γn ≤ 32(1 + o(1)) ≤ 33`.

R3. **[proved]** (Event 3b and Event 3a exponents.) The erasure set `E` is independent of the
codebook given `X^n`. Its typicality is an event about the **true** codeword only, so the
`e^{−Ω(n)}` term sits outside the union over `ŝ3`, as written.

- Event 3b: under the dominating uniform law, `f(u2,·)` is injective on the support, so
  agreement on `E` forces `û3|_E = u3|_E`. The probability is
  `≤ poly(n) 2^{−n((1−e)H(U3|U1U2) − δ)} = 2^{−n(L2 − δ)}`. A union over `2^{nS3}` values
  of `ŝ3` with the factor `33/N2` gives `S3 − B2 < L2`.
- Event 3a: dominated by `Γn ×` the uniform law on `T_{X|U1}²`. This gives `S3 < L1`.
- Events 1, 2 and 4 are standard or symmetric.

R4. **[proved]** (Lemma 1.) The matching indicators of distinct index pairs are pairwise
independent. Pairs sharing `k2` are conditionally independent given `U2(k2)`, with a
conditional probability `p_n` that does not depend on `U2(k2)`. Chebyshev then gives
`Pr(M = ∅) ≤ 1/E|M| → 0` when `B2 + B3 > I23` (margin `1.16e−4`).

R5. **[sketch]** (Routine glosses in the gemini proof.) These are standard but written
loosely:

- the completion-count bounds with `δ'` in Events 1 and 2;
- the `⌊2^{nR1}⌋` versus `M_{S2}M_{S3}` adjustment;
- derandomisation of the tie-break into a deterministic encoder table known to receiver 1;
- the existence of types `P_n` with `P_n(·,1,1) = 0` converging to `P*`.

I see no difficulty in any of them.

R6. **[proved]** (Claim 3: upper bound on the closed NE region.)

- The combination `(λ−1)·(ineq 9) + (1−λ/2)·(ineq 10)` gives `λR0 + R1` on the left.
- I re-derived the co-information identity `L23 − I23 = L2 + L3 − L1 − I(V2;V3|U1,Y1)` by hand.
  It also holds numerically at `P*` to 1e−12.
- BEC step: `I(V2;V3|U1,Y1) = e·I23 + (1−e)·I(V2;V3|U1,X) ≥ e·I23`.
- Deterministic-`Y2` step:
  `I2 + L2 = H(Y2) − e·H(Y2|V2) + (1−e)·H(X|Y2,V2) ≤ H(Y2) − e·H(Y2|V2) + (1−e)(H(X|U1) − H(Y2|U1))`.
- The coefficients are `c_H = λe/2` and `c_I = 1 − λ/2 + (λ−1)e`.
- 3-case pointwise inequality: `(Y2, Y3) = (1, 1)` has probability zero. Together with
  `E[Ŷ(1−Y)] = E[Ŷ(1−Ŷ)]` and `4q(1−q) ≤ h(q)`, this gives `μ ≤ ¼(H(Y2|V2) + H(Y3|V3))`.
- Test channel `(Z2, Z3)`: the law is determined by `(p1, p2, μ)`. The case `μ > p1p2` is
  handled correctly.
- Concavity reduction to `T2(s)`.

All correct. The dropped term `−(λ−1)(1−e)I(V2;V3|U1,X) ≤ 0` only loosens the bound.

R7. **[proved]** (Claim 4 code logic, `certify_disproof.py`.)

- Box upper bounds 1a/1b/1c drop `Ψ ≥ 0`, which is valid.
- Bound 2 evaluates `g(p, μ)` on an enclosure of `μ*(p)`. This is valid because
  `F(p) = g(p, μ*(p))` and every `q`-clamp keeps the true value.
- The MVF is applied only on boxes strictly inside the open simplex with `p_i − μ* > 0`. I
  re-derived the envelope gradient by hand.
- Discarded boxes satisfy `a1 + a2 > 1` only, i.e. they lie entirely outside `Δ3`.
- The final value is the exact maximum of the upper endpoints over all remaining boxes. So
  even an early exit of the `while` loop (an interval comparison that is not decidable) could
  only loosen, never invalidate, the result.

The rounding direction is outward throughout (mpmath `iv`, 30 digits). One soft spot: the
code relies on mpmath's `iv.log`, `iv.sqrt` and `iv.exp` being correctly outward-rounded.
This is standard, but it is not independently verified.

## Numerical re-check

Code: `code/audit-2026-12-02/audit_recheck.py`. I wrote it from scratch. It does not import
the gemini code or `ne_region_check.py`. Every quantity is computed from the full 7-variable
joint pmf. Re-runs of the gemini code are below.

- `certify_disproof.py`, re-run (`.venv/bin/python`, 10.5 s): reproduces
  `ACH_lo = 1.553733333333`, `T2 ≤ 0.831728634184`, `T1 ≤ 0.719004669679`, a gap
  `≥ 0.003000029470` from 5,098 splits, and the same top box.
- `independent_verify.py`, re-run: `.venv` lacks scipy, so I ran it under system python3
  with the `.venv` site-packages added. All 5 checks pass with the stated numbers.
- **A. Rates at `P*`** (from the full joint pmf):
  - `I2 = I3 = 0.934068055375`, `I23 = 0.144484343806`;
  - `K = 1.482460218029`, `L1 = 1.214495478973`, `L2 = L3 = 0.539520703328`, `L23 = 0`.
  - All 10 strict constraints hold. The smallest margins are `R0 + T2 < I2` at `6.8e−5`,
    `R1 < L1` at `9.5e−5`, and `B2 + B3 > I23` at `1.16e−4`.
  - At `P*`, the literal NE-10 maximum of `(4/3)R0 + R1` is `1.5087816`, and the 8-inequality
    maximum is `1.5539330`.
- **B. Claim-3 bound in floating point** (dense grid plus Nelder–Mead):
  - `T2(−0.591) = 0.831728634184`;
  - `T1(−0.591) = 0.718828520594`, below the certified `0.719004669679`, as it must be. The
    maximiser is `(p1, p2) ≈ (0.0972, 0.6051)`.
  - So the true bound is `≈ 1.550557`. The coarse best slope is `s ≈ −0.590`, giving
    `1.5505576`. The certified gap is therefore real, with about `3.2e−3` of slack.
- **C. Multi-start optimisation of the literal NE-10 region** on `W_{1/16}`, `λ = 4/3`, over
  several cardinalities (lower estimates): the best value found is `1.540921` (≤ certified `1.550733`). The same optimiser on the 8-inequality region finds `1.551754`, so it falls slightly short of `P*` (`1.553933`). These are lower estimates only.
- **D. Consistency tests** (any violation would have broken Claim 1):
  - D1, degradedness: `W_{1/16}` is a degraded version of `W_0` (`Y1 = X`). `W_0` is multilevel,
    so `C(W_0) = NE(W_0)` (NE Thm. 1), and the Claim-3 bound at `e = 0` upper-bounds it:
    `C(W_0) ≤ 1.584970` (float, `λ = 4/3`), against the claimed `1.553733`. The point is consistent, with a margin of about `0.031`.
  - D2, the 8-inequality region at `e = 0` against that `C(W_0)` bound for several `λ`:
    the best 8-inequality values found are `1.584962501 / 1.584962335 / 1.640266292 / 1.798300838`, against `C(W_0)` upper bounds of `1.584962501 / 1.584970182 / 1.640481517 / 1.798307168` (`λ = 1.2, 4/3, 1.5, 1.75`). There is no violation. The 8-inequality region reaches, but never exceeds, the `e = 0` capacity. This is consistent with Claim 5 and with the attempt's dead end 2 (`1.6404793` at `λ = 1.5`).
  - D3, the NE Prop. 6 outer bound at `P*`: `R0 ≤ min{I(U1;Y1), I2 − I(V2;Y1|U1), …} = 0.259093`
    `≥ 0.2545`, and `R1 ≤ L1 = 1.214495 ≥ 1.2144`. The Remark-1 form
    `2R0 + R1 ≤ 2I2 + L23 − I23 + I(V2;V3|U1,Y1) = 1.7327 ≥ 1.7234` also holds. So the
    claimed point lies inside NE's outer bound, as it must.
  - Single-user bound: `R0 + R1 = 1.4689 < C1 = (15/16)log2 3 = 1.4859`.
- **E. Claim 2 (FM projection)**: my own random LP test, 4,000 samples, gives 0 mismatches
  between the collision-discounted code system and the 8 inequalities.

What these computations do **not** establish: C and D2 are optimisations, and they give
only lower estimates of suprema. They are falsification attempts that failed, not proofs.

## Literature check

- **NE 2009** (arXiv:0712.3327v2). I read pp. 11–14 for this audit. Receiver 1 decodes with
  the selected pair. Event (c) gives `S1 + S3 < I(X;Y1|U2)`, with no binning-rate credit.
  Prop. 6 Remark 1 notes that the outer bound carries an extra `+I(U2;U3|Y1,U1)` in the
  `2R0 + R1` constraint. The paper has no remark on a looser receiver-1 analysis.
- **Bidokhti–Prabhakaran–Diggavi, "Is non-unique decoding necessary?"** (arXiv:1312.4378;
  IEEE Trans. IT 2014). I read §II and App. A. They restate the NE constraints with the same
  `S1 + S3 ≤ I(X;Y1|U,V2)` (their (8)). They show that joint unique decoding suffices, and
  they handle a different Marton dependence (decoding a wrong `t̂2` in the same bin). They
  do not refine event (c).
- **Romero–Varanasi** (arXiv:2011.04745v1, 8 pp., read in full). They cite NE as using "the
  classical mutual covering lemma". Their receiver error analysis treats any codeword whose
  message index is correct as shared, which is the same pessimistic accounting. They make no
  claim about NE Prop. 5 in the `M1 → Y1` configuration.
- **Salman–Varanasi** (arXiv:1812.10520). Rate-splitting with superposition and indirect
  decoding, **without** Marton binning, so the collision effect cannot arise there.
- **Mansour–Schaefer–Boche** (arXiv:1501.04490, abstract): a different message configuration.
- Not checked: the El Gamal–Kim textbook treatment of NE (§8.? / Prop. 8.x); Nair–Wang
  (ISIT 2009); later Nair-group work. **I cannot rule out** that the "selected-pair collision"
  refinement appears in a textbook exercise or a later paper. Web searches (Dec 2026) for an
  improvement over NE Prop. 5 in this configuration found nothing. The idea is simple once
  seen, so a specialist should be asked before any novelty claim goes into a manuscript.

## Corrections made in the gemini file (in place)

1. `status: unverified` → `community-reviewed`, with a Verification section appended.
2. Verification check 5 called `log2 3 = 1.584963` "the `e = 0` multilevel capacity" without
   argument. `(4/3)R0 + R1 ≤ log2 3` is not a trivial bound. My float evaluation of the Claim-3
   bound at `e = 0` gives `C(W_0) ≤ 1.584970`, which is numerically almost `log2 3`, but it
   was not established in the attempt. I relabelled the check and pointed to D1 here.
3. Claim 1 keeps `[proved]`, with a note that steps R5 above (message-count adjustment, `δ'`
   completion counts, derandomisation) are written at sketch level.
4. Novelty check: Romero–Varanasi has now been read in full (it does not contain the
   refinement). I added the limits of the search.

## Go/No-Go

**(a) Lean `Solutions/DegradedMessageSetsBcThreeReceivers.lean`: NO-GO for now.**

- The mathematics appears correct. A formal disproof, however, needs a full
  method-of-types random-coding achievability proof in Lean: Azuma–Hoeffding, binomial
  inverse moments, and constant-composition symmetry. None of this exists in
  `InfoTheory.Bridge` or `Known`.
- It also needs a certified evaluation of an entropy optimisation over `Δ3` with about 5,000
  boxes. That needs verified interval arithmetic for `log`. This is a multi-month
  formalisation.
- Revisit it only after a second independent human-level review confirms Claim 1.

**(b) IEEE Trans. IT manuscript: CONDITIONAL GO.**

- The result, an explicit channel on which the Nair–El Gamal Prop. 5 inner bound is strictly
  suboptimal, would be a genuine contribution if the novelty survives a specialist check (see
  the literature section).
- Before drafting, do these:
  1. a second fresh-context adversarial referee pass focused on Lemma 2 and Event 3b;
  2. a check of the El Gamal–Kim and Nair-group follow-ups for the refinement;
  3. a fully written Claim 5 (the general region) with `S1 > 0` and the `B_j ≥ I23` regime,
     or an explicit restriction of the manuscript to the special case;
  4. replacing the "33" bookkeeping with clean `(1 + o(1))` statements.

## Dead ends

- **Hunting for non-i.i.d. post-selection dependence in Event 3b.** This is the classical
  Marton pitfall. It does not bite here: the bound conditions only on `C2`, uses the exact
  `1/|M|`, and the lower bound on `|M|` is independent of the conditioned codewords.
- **Hunting for an outer-bound violation.** The NE Prop. 6 outer bound, the single-user bound,
  and degradedness to `W_0` are all satisfied by the claimed point.
- **Hunting for gaps in B&B coverage or rounding.** The discard rule is sound, the final
  maximum is taken over all boxes, and the float re-evaluation sits strictly below the
  certified value.

## References

- C. Nair, A. El Gamal, IEEE Trans. IT 55(10):4479–4493, 2009; arXiv:0712.3327v2.
- S. Saeedi Bidokhti, V. M. Prabhakaran, S. N. Diggavi, "Is non-unique decoding necessary?",
  IEEE Trans. IT 60(5), 2014; arXiv:1312.4378.
- H. Romero, M. K. Varanasi, arXiv:2011.04745, 2020.
- M. Salman, M. K. Varanasi, arXiv:1812.10520, 2018.
- A. S. Mansour, R. F. Schaefer, H. Boche, arXiv:1501.04490.
- Audited: `2026-12-01-gemini-4-neon-disproof-nair-el-gamal-prop5.md`; prior:
  `2026-11-26-claude-opus-5-5-audit-and-crossed-products.md`.
