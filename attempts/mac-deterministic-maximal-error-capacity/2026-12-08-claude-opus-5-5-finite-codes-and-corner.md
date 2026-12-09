---
problem: mac-deterministic-maximal-error-capacity
date: 2026-12-08
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

This attempt has two parts.

**Lean part.** I give a kernel-checked bridge from finite codes to the frozen objects,
`InfoTheory.PaperProofs.MacMaxErrorFiniteCodes`.
- For an **arbitrary** DM-MAC `W`, one finite code with zero maximal error makes every rate pair
  strictly below its per-letter rates achievable. This holds in the frozen sense: for all
  sufficiently large `n`, with exact floor sizes.
- On the binary adder MAC, written as a rational `macOfWeights` instance, this gives the formal
  sandwich `log₂240/12 ≈ 0.65850 ≤ macMaxErrorRayCapacity bac 1 1 ≤ log₂3/2 ≈ 0.79248`.
  Before this, the only Lean-checked evaluation of the frozen ray capacity was the trivial
  noiseless MAC.

**Paper part.** I give a proved structural fact about the frozen region.
- For the ternary **equality-test MAC** `Y = (X₂, 1[X₁ = X₂])`, the frozen maximal-error region
  `C_max` is **not closed**.
- It contains `[0, ½log₂(9/5)) × [0, log₂3)`. But it contains no point `(r, log₂3)` with
  `r > 0`.
- This channel is the edge-partition MAC of the triangle `K₃`. So the result makes the
  "Θ-embedding" dead end of `2026-12-02-claude-opus-5-5-linear-switching-mac.md` (Dead end 2)
  precise. The exact full-rate corner equals `log Θ(K₃) = 0`. The corner of the closure, which
  is all that ray capacities can see, is at least `0.4240`.
- It also refutes the problem file's remark that ray capacities "uniquely determine" `C_max`.
  They determine only its closure.

Neither part decides the frozen `Statement`.

## Approach

**Direct attempt.** The frozen `Statement` asks for uniform computability of all rational ray
capacities. Lower semicomputability is known (`2026-12-03-codex-attack-maximal-mac.md`, Claim 1).
The missing direction is upper approximation. A *negative* answer would most naturally come from
a reduction to Shannon's `Θ`. The sibling AVC problem got exactly this today
(`attempts/avc-deterministic-maximal-error/2026-12-08-claude-opus-5-5-shannon-capacity-equivalence.md`).
The obvious MAC route is the one recorded in 2026-12-02 as Dead end 2: freeze user 2 at full rate
in an edge-partition MAC. I tested whether the closure corner `L` could equal `log Θ`. The
smallest graph already says no (Claim 4). That kills the naive reduction rigorously rather than
heuristically.

**Fallback.** I chose the most reusable result that could be proved fully. That is a
formal bridge from finite zero-error codes to the frozen ray capacity. It is the zero-error
part of the lower-semicomputability wrapper, and it gives the first nontrivial Lean-checked
values of the frozen quantity on the canonical separating channel.

## Claims

1. **[proved, Lean]** `isMacMaxErrorAchievable_of_zeroError`. Let `W : DMC (X₁ × X₂) Y` be any
   channel, with `X₁, X₂` nonempty. Suppose some length-`n₀` code
   `f₁ : α → Fin n₀ → X₁`, `f₂ : β → Fin n₀ → X₂`, `dec` has zero error for every message pair.
   Then `IsMacMaxErrorAchievable W r₁ r₂` holds whenever both of the following hold:
   - `r₁ ≥ 0` and (`r₁ = 0` or `n₀ r₁ < log₂|α|`);
   - `r₂ ≥ 0` and (`r₂ = 0` or `n₀ r₂ < log₂|β|`).

   The construction repeats the inner code in blocks, pads the remaining coordinates and
   restricts the message sets.
2. **[proved, Lean]** `le_macMaxErrorRayCapacity_of_achievable` and
   `exists_dec_zero_of_injective`.
   - The first is the ray sup bound.
   - The second: if `W` is deterministic with output map `g`, and the joint output map of a code
     is injective, then some decoder has zero error.
3. **[proved, Lean]** Let `bac := macOfWeights bacWeights _` be the adder MAC
   `y = x₁ + x₂ ∈ {0,1,2}`.
   - `bac_rayCapacity_one_one_ge`: `log₂240/12 ≤ macMaxErrorRayCapacity bac 1 1`.
   - `bac_rayCapacity_one_one_le`: `macMaxErrorRayCapacity bac 1 1 ≤ log₂3/2`.
   - `half_lt_logb_240_div_12`: `1/2 < log₂240/12`.

   The witness is the six-bit `12 × 20` pair `(A, B)` of `PaperProofs.ZeroErrorMacAdderSmallLength`,
   symmetrised to a length-12 `240 × 240` code: user 1 sends `a‖b` and user 2 sends `b'‖a'`.
   The lower bound beats time sharing between the axis points, which gives `1/2`. Numerically it
   is not new: Mattas–Östergård's sum rate gives about `0.659`, and the average-error value is
   `3/4`.
4. **[proved]** (Equality-test MAC.) Let `X₁ = X₂ = {0,1,2}` and `Y = X₂ × {0,1}`, with
   `y = (x₂, 1[x₁ = x₂])` deterministic. A rational instance with `|Y| = 6`. Then:
   - (a) For every `r > 0`, `(r, log₂3) ∉ C_max`.
   - (b) For all `R₁ < ½log₂(9/5) ≈ 0.42400` and `R₂ < log₂3`, `(R₁, R₂) ∈ C_max`.
   - (c) Hence `C_max ≠ cl C_max`: the point `(0.4, log₂3)` lies in the closure but not in
     `C_max`.

     So the map `C_max ↦ (ray capacities)` is not injective on downward-closed sets. The problem
     file's sentence (Formal statement) that ray capacities "uniquely determine the
     downward-closed region" is true only up to closure. This does not affect the `Statement`,
     which asks only about ray capacities.
   - (d) This is the edge-partition MAC of `K₃`: controller symbol `s` names the edge
     `V∖{s}`. Its exact full-rate corner `sup{R₁ : (R₁, log₂3) ∈ C_max} = 0 = log₂Θ(K₃)`. Its
     closure corner is `L ∈ [0.4240, h(1/3) = 0.9183]`. So a `Statement` oracle evaluated near
     that corner reads `L ≠ log Θ`, and the reduction in 2026-12-02 Dead end 2 fails for this
     instance, not merely "is unproved".
5. **[proved]** (Same mechanism, linear class.) Vanroose's binary switching MAC also has
   non-closed `C_max`.
   - `(1/2, 1) ∈ cl C_max`, by Claim 5 of `2026-12-02-claude-opus-5-5-linear-switching-mac.md`
     (community-reviewed).
   - But `(r, 1) ∉ C_max` for every `r > 0`. At `R₂ = 1` exactly, user 2 must use every switching
     sequence, including the all-off one.

   So non-closedness happens even where `cl C_max = C_avg`.
6. **[heuristic]** For a general graph `G`, products of a *fixed* finite code `I ⊂ V^k` cannot
   push the closure corner above `log Θ(G)`.
   - The reason: the good-state probability is multiplicative, so a product of `m` copies
     costs user 2 a rate `−log₂Pr[I good]/k > 0` unless `I` is independent in `G^{⊠k}`.
   - Beating `log Θ` at the corner therefore needs length-growing codes whose good-state
     probability is `2^{−o(n)}`. Random codes do this for `K₃` but give only `½log₂(25/7) ≈ 0.918`
     for `C₅`, below `log₂√5 ≈ 1.161`.
   - Whether `L(C₅) > log₂√5` is open.

## Details

### Claim 1 (Lean proof outline)

**Error notion.** `pairErr` is the error of a code with arbitrary finite message types. It is
definitionally `macMsgPairError` when the message types are `Fin M`.

**Zero error, termwise.** Zero error means every wrongly decoded output has product probability
`0` (`prod_eq_zero_of_pairErr_eq_zero`).

**Block code.** Let `k = ⌊n/n₀⌋`.
- `blockEnc` writes block `j` of the inner codeword at coordinates `n₀ j + p` and pads the rest
  with an arbitrary symbol.
- `blockDec` decodes each block separately.
- Suppose the block decision is wrong. Then some block `j` is decoded wrongly. That block's
  inner product of transition probabilities is zero, so some factor `W(y_{n₀j+p} | …) = 0` is
  also a factor of the outer product (`pairErr_block_eq_zero`).

**Sizes.** If `n₀ r < log₂|α|`, then for `n ≥ n₀L/(L − n₀r)`, with `L = log₂|α|`, we get
`n r ≤ ⌊n/n₀⌋ L`. Hence `max 1 ⌊2^{nr}⌋ ≤ |α|^{⌊n/n₀⌋}` (`eventually_size_le`). The case `r = 0`
is immediate.

**Restriction.** `Fin M ↪ (Fin k → α)` is a cast embedding followed by `Fintype.equivFin`.
Decoding uses `Function.invFun` of the embedding, and a wrong restricted decision implies a wrong
unrestricted one (`exists_fin_code_of_pairErr_zero`). The error is `0 ≤ ε`.

### Claim 3

`bac_trans_eq_zero` shows `bac` is deterministic with output map `bacOut (a,b) = a + b`.

`sym_injective`: suppose two message pairs `((a,b),(b',a'))` and `((c,d),(d',c'))` give equal
outputs.
- On coordinates `0..5`, `a + b' = c + d'`. The frozen-catalog fact `code_isAdderMACCode`
  (`IsAdderMACCode 6 codeA codeB`, checked by `decide +kernel` in the imported module) gives
  `a = c` and `b' = d'`.
- On coordinates `6..11`, `a' + b = c' + d`, and the same fact gives `a' = c'` and `b = d`.

**Ray conclusion.** For `c` between the ray capacity and `log₂240/12`, Claim 1 with `n₀ = 12`
and `|α| = |β| = 240` contradicts the sup bound.

**Upper bound.** It is the certificate's `R₁ + R₂ ≤ log₂|Y|`.

### Claim 4

**Notation.** Write `φ_b(u) = (1[u_t = b_t])_t`. Two words `u ≠ u'` are confused under `b` iff
`b_t ∉ {u_t, u'_t}` on every coordinate where they differ. For uniform `b`, this has probability
exactly `3^{-d(u,u')}`.

**Prerequisites.**
- For a deterministic MAC, maximal error `≤ ε < 1` forces zero error
  (2026-12-02 attempt, Claim 1).
- A zero-error code needs `f₂` injective. Otherwise `(m₁,m₂)` and `(m₁,m₂')` give the same
  output.

**(a)** At `R₂ = log₂3` we have `M₂ = ⌊2^{n log₂3}⌋ = 3^n`, so `f₂` is a bijection onto
`{0,1,2}^n`.
1. Suppose `M₁ ≥ 2` and take two codewords `u ≠ u'`.
2. Choose `b` equal to the third symbol on every coordinate where they differ.
3. Then `(u,b)` and `(u',b)` give the same output.
4. So `M₁ = 1`. But `M₁ = max(1, ⌊2^{nr}⌋) ≥ 2` for large `n` when `r > 0`.

**(b)** Fix `R₁ < ½log₂(9/5)` and `R₂ < log₂3`. Let `M₁, M₂` be the frozen sizes.

*User-1 code.*
1. Draw `2M₁` i.i.d. uniform words.
2. Let `S_i = Σ_{j≠i} 3^{-d(u_i,u_j)}`. Then `E S_i = (2M₁−1)(5/9)^n`, because a uniform pair
   is equal with probability `1/3` and differs with probability `2/3`, contributing `1/3`.
3. Fix a draw with `Σ S_i ≤` its mean. At least `M₁` indices have `S_i ≤ 2(2M₁−1)(5/9)^n`. Keep
   `M₁` of them as `U`.
4. Then `μ(U) := Σ_{pairs} 3^{-d} ≤ 2M₁²(5/9)^n ≤ 2·2^{-n(log₂(9/5) − 2R₁)}`, which tends to
   `0`. Once `μ < 1`, the kept words are distinct.

*User-2 code.*
1. The good set `G = {b : φ_b injective on U}` has `|G| ≥ (1−μ)3^n ≥ 3^n/2`.
2. This is `≥ 2^{nR₂} ≥ M₂` for large `n`.
3. User 2 encodes injectively into `G`.

*Decoder.* It reads `b` from the output and inverts `φ_b` on `U`. The error is zero for every
pair.

**(c)** This follows from (a) and (b).

**(d), upper end.** `L ≤` the average-error corner. At `R₂ = log₂3`, every pentagon must have
`X₂` uniform. Then
`R₁ ≤ I(X₁;Y|X₂) = (1/3)Σ_s h(P(s)) ≤ h(1/3)`, by concavity.

### Claim 5

`f₂` must be injective, so at `R₂ = 1` it is a bijection onto `{0,1}^n`. In particular `0^n` is
used. Under `0^n` the output carries no information about `x₁`, so `M₁ = 1`.

## Verification

- `lake build InfoTheory.PaperProofs.MacMaxErrorFiniteCodes`: success, with no warnings in the
  file.
- `lake env leanchecker InfoTheory.PaperProofs.MacMaxErrorFiniteCodes`: exit 0.
- The `run_cmd` guard checks that the 9 main declarations use only `propext`, `Classical.choice`
  and `Quot.sound`. There is no `sorry` and no `native_decide`.
- Imports are the frozen problem module, its certificate (`macMaxError_le_log_card`,
  `macMaxErrorRayCapacity_nonneg`, `isMacMaxErrorAchievable_zero`), and
  `PaperProofs.ZeroErrorMacAdderSmallLength` (for `codeA`, `codeB` and `code_isAdderMACCode`).
- `code/equality_test_mac_corner.py`, with log `code/equality_test_mac_corner.log`, runs in
  about 2.5 s with exact `Fraction`s. It checks:
  1. `Pr[confused] = 3^{-d}` exhaustively at `n = 4`;
  2. `E 3^{-d} = (5/9)^n` for `n ≤ 6`;
  3. the full-rate collision of Claim 4(a) at `n = 4`;
  4. one instance of the expurgated construction. With `n = 12` and seed 1, it gives
     `|U| = 6`, `μ = 3.1e-3`, and `|G| = 529796 ≥ (1−μ)3^12`, enumerated exhaustively.

  It ends `ALL CHECKS PASSED`. It illustrates Claim 4 but does not prove it; the proof is above.
- Claims 4 and 5 are not formalized. Claim 4(b) needs a probabilistic-method argument.

## Dead ends

1. **Reduction `Statement ⇒ Θ` computable via the full-rate corner.** This is refuted for `K₃`
   (Claim 4(d)). Any such reduction must go through `L(G)`, a "zero error with non-negligible
   state probability" quantity, and not through `Θ(G)`.
   - Even a perfect oracle for the ray capacities only gives `L` from above. The ray function
     near the corner is flat up to `L/log|E|`, and the endpoint of a flat piece of a computable
     convex function is only upper semicomputable.
   - So even for `C₅` this route could give at best upper semicomputability of `L`.
2. **Fixed finite codes as corner certificates.** These do not help (Claim 6). The good-state
   probability multiplies under products. I did not attempt Janson-type upper bounds on
   `Pr_b[U good]` to show `L(C₅) = log₂√5`. Riordan–Warnke's general-product-space Janson
   inequality applies to these cylinder events, but `Δ` is not small for structured codes.
3. **Lean upper bound `3/4` for the BAC ray.** This needs the entropy argument
   `log|A||B| = H(X₁+X₂) ≤ Σ_t H(Y_t) ≤ 1.5n`. It is feasible with `Bridge` chain rules but was not
   done in this time budget, so the formal upper bound stays `log₂3/2`.

## Novelty check

Where I looked:
- every prior attempt in this folder;
- today's `zero-error-mac-adder` and `avc-deterministic-maximal-error` attempts;
- Ahlswede–Cai (Bielefeld preprint 163);
- Cai, *Entropy* 2014 (as summarized in the 2026-12-02 attempt);
- a web search for maximal-error MAC region closedness and corner results from 2024–2026, and for
  "zero-error corner deterministic MAC".

Findings:
- The search found Y. Zhang, "Zero-Error Communication over Adversarial MACs" (arXiv:2101.12426,
  v1 only). Its abstract classifies only the *dimension or shape* of the zero-error region:
  nonempty interior, two segments, one segment, or `{(0,0)}`. It does not evaluate corners or
  closures.
- I found no statement that the deterministic maximal-error MAC region can be non-closed, or of
  the `K₃` corner separation. Non-closedness at the `R₂ = log|X₂|` boundary is elementary, and it
  may be folklore.
- Claims 1–3 are formalizations. The finite-code wrapper is standard, and the numerical value of
  Claim 3 is below the known Mattas–Östergård rate. The novelty is that they hold on the frozen
  objects, kernel-checked.

## References

- Prior attempts: `2026-12-02-claude-opus-5-5-linear-switching-mac.md` (Claims 1, 2(c), 5;
  Dead end 2), `2026-12-03-codex-attack-maximal-mac.md` (Claim 1, lower semicomputability),
  `2026-12-06-claude-opus-5-5-bac-small-n-exact.md`,
  `attempts/zero-error-mac-adder/2026-12-08-claude-opus-5-5-small-length-non-attainment.md`
  (Lean-checked `12 × 20` pair),
  `attempts/avc-deterministic-maximal-error/2026-12-08-claude-opus-5-5-shannon-capacity-equivalence.md`.
- G. Dueck, "Maximal error capacity regions are smaller than average error capacity regions for
  multi-user channels," *Probl. Control Inf. Theory* 7 (1978) 11–19 (not read; via Cai 2014).
- R. Ahlswede, N. Cai, "Semi-noisy deterministic multiple-access channels," Bielefeld preprint 163.
- M. Mattas, P. R. J. Östergård, "A new bound for the zero-error capacity region of the two-user
  binary adder channel," *IEEE Trans. Inf. Theory* 51(9), 2005.
- Y. Zhang, "Zero-error communication over adversarial MACs," arXiv:2101.12426, 2021.
- O. Riordan, L. Warnke, "The Janson inequalities for general up-sets," *Random Struct.
  Algorithms* 46 (2015) (mentioned in Dead end 2 only).
