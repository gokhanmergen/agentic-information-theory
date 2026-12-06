---
problem: mac-with-feedback
date: 2026-12-05
attempter: sol-lean-prover
model: gpt-6.2-sol
type: full-solution-claim
status: verified
---

## Summary

The universal finite-horizon stabilization assertion is false. Lean checks the negation of the frozen statement in [`MacWithFeedback.lean`](../../lean/InfoTheory/Solutions/MacWithFeedback.lean). The proof uses the unsmoothed half-erasure selector and feeds its strategy superchannels back into the universal hypothesis to derive a contradiction.

## Approach

I matched the two operational arguments to `Core/Channels.lean` and checked the product law and all three information quantities against `Problems/MacWithFeedback.lean`. For the operational inclusion, there is a shorter route available inside a proof by contradiction. The universal stabilization hypothesis itself gives the one-letter achievability needed on strategy superchannels.

## Claims

1. **[proved]** If the frozen `Statement` holds, every positive-horizon strategy region is contained in the operational feedback region of its channel.
2. **[proved]** The rational selector has diagonal output rows with probabilities `19999999 / 40000000`, `1 / 40000000`, and `1 / 2`, with the larger binary probability on the input bit. Its off-diagonal rows are `(1 / 4, 1 / 4, 1 / 2)`. The kernel checks these facts and strict positivity in `MacWithFeedbackSupport/Selector.lean`.
3. **[proved]** At half erasure, each fixed mask has probability `2 ^ (-k)` for every strategy pair. The joint mutual information is the average of the compressed mutual informations. The kernel checks the likelihood and its total mass in `ErasureMask.lean` and the joint information identity in `ErasureInformation.lean`.
4. **[proved]** For all binary input biases, the weighted genie integrand in equation (2) of the December 3 attempt is below `316 / 1000`. The kernel checks the pointwise inequality in `MacWithFeedbackSupport/GenieCertificate.lean`. The scalar support test above `635 / 1000` at weights at least `3 / 5` is checked in `MacWithFeedbackSupport/LargeWeights.lean`.

## Details

### 1. Use the universal hypothesis for strategy superchannels

Under the universal hypothesis, every finite channel (V) has a horizon (j>0) with (C(V)=mathcal R_j(V)). For arbitrary alphabets this follows by bijecting the three alphabets with `Fin` types and relabeling inputs, outputs, and histories. Independent repetitions of a one-letter strategy law embed (mathcal R_1(V)) into every (mathcal R_j(V)). For the repetitions, the auxiliary is a vector of independent copies of the original auxiliary, the two strategies read their respective input sequences regardless of feedback, and all three information terms are additive. The inclusion persists under closure.

Now apply this implication to the strategy superchannel of a base (W) and horizon (m>0). The one-letter region of that superchannel equals (mmathcal R_m(W)). The channel rows are the exact products in the frozen definition, with the same auxiliaries and the same conditional independence. A superchannel feedback code on (l) blocks is a base feedback code on (ml) uses. At an index ((b,t)) in lexicographic order, the physical encoder has all output symbols in blocks earlier than (b) and the output prefix of length (t) in block (b). It can therefore compute the block encoder's prescribed strategy and evaluate it on the current prefix. The likelihood and error identities for this transformation are in `MacWithFeedbackSupport/StrategyChannel.lean`.

To check the all-blocklength convention, take a rate pair with slack on each positive coordinate and let (l=lfloor N/m
floor) for a physical length (N). Pad the last (N-ml) symbols with fixed inputs and ignore those outputs. For large (N), the superchannel message counts at the unshrunk rates dominate the exact physical message counts at the shrunken per-use rates. A zero rate already gives one message. Restrict each user's message set to a subset of the prescribed size. Averaging the conditional error over independently sampled subsets of both users gives the original average error, so a deterministic Cartesian restriction realizes no higher error. Decoding the restricted code can be done by relabeling an original output in the selected sets and using a default otherwise. Taking rate limits gives the claimed inclusion. The repetition, rate padding, and Cartesian restriction steps are formalized in `StrategyRegionNesting.lean` and `FeedbackSuperchannel.lean`. The alphabet relabeling and use of the universal hypothesis are formalized in `StatementBypass.lean`. Under the universal hypothesis, this gives equality of the operational region with the closed union of the finite strategy regions. One inclusion follows from Claim 1 and closure. The other follows because the hypothesis supplies a finite horizon equal to the whole operational region.

### 2. Scope audit of the December 3 argument

The independent erasure flags are part of the shared feedback and are functions of the complete received word. Inserting those symbols into the input histories is causal. On each fixed mask the product in the frozen law splits into the mask probability and the base product over retained times. The product is valid even at zero retentions, where the retained word is unique. The Lean theorem `half_strategy_mutualInfo` checks the joint-output equality for an arbitrary prior on the two strategies. The two private constraints average over each mask conditional on the other strategy and (U). The conditioning on (U) is necessary for pushing the other strategy through its compressed map. The sum constraint averages over the mask with the conditioning only on the strategy pair, as required by the frozen term. Closure preserves the three inequalities whenever the upper constants are uniform over strategy witnesses.

The all-(n) operational scaling argument uses padding and the same Cartesian restriction above in both directions. The converse fixes a mask independent of both uniform messages, which preserves their prior. The lower inclusion at fixed horizons follows by running the base strategies on the first (m) retained outputs and using fixed symbols thereafter. The normalized asymptotic lower inclusion requires repeating a fixed strategy block before choosing a growing retained length. Keeping that block length fixed while letting the physical horizon tend to infinity would give a vanishing rate.

For the dual bound, the two coordinates of the information set are the private sum and the joint information. Mixing (U) preserves the average private constraints. Concavity in the joint strategy law gives at least the corresponding average joint information after the mixing label is removed. Independent repetitions give nesting along divisibility. For the minimax step, taking the closure of the union of these downward sets is sufficient. It is convex by nesting and mixing, bounded by the finite output entropy bound, and closed by construction. One can also justify the maxima in the original fixed-horizon formulation. For each product strategy law record its output marginal, both private information terms, and the expected output entropy conditioned on the strategy pair. The profile varies continuously over a compact product of finite simplices. Auxiliary mixtures give its finite-dimensional convex hull, which is compact by Carathéodory’s theorem. The joint information is the entropy of the mixed output marginal minus the mixed conditional entropy. The Lean proof obtains a supporting weight for the closed convex information set by geometric Hahn–Banach separation in `MacWithFeedbackSupport/SupportingWeight.lean`. The binomial size-bias inequality at retention probability (1/2) is checked in `MacWithFeedbackSupport/MaskGap.lean`.

For the genie bound, fixing (T_t=(Y^{t-1},X_1^{t-1})) factors its likelihood into a consistency indicator for the first message and an output probability for the second. This is enough for product inputs conditional on (T_t). The sum converse uses the unconditional output entropy bound. The certificate proves the resulting uniform pointwise bound on ([0,1]^2). Relaying each smoothed output via a fixed flip schedule chosen by averaging is valid since both encoders and the decoder know the schedule in advance. For horizons one and two the total variation comparison applies after fixing either strategy, both, or neither. The margin transfer uses (1/2000-2cdot10^{-4}>1/4000). With (arepsilon=1/2), the surviving deficit in the original argument is (2^{-k}/4000) bits.

### 3. Rational pointwise verification

Each entropy tangent is an affine cross-entropy upper bound. Replacing its two negative logarithms by rational upper bounds preserves the inequality because both coefficients are nonnegative. After applying those bounds, the polynomial is bilinear plus affine terms. The four rational corner comparisons suffice. The recursive interval splits prove coverage of the unit square. Run the generator from the repository root to reproduce the Lean source.

```sh
python3 attempts/mac-with-feedback/code/selector-erasure/generate_lean_genie.py
```

## Verification

The original standard-library verifier reproduced the separation margin above `0.0005058` over 2,337 rectangles, the genie sum upper bound `632/1000` over 223 rectangles, and the large-weight test above `635/1000`. The older companion scripts returned the one-letter sum upper bound `0.576522826233` and two-letter sum lower bound `0.5844230403145779`. The formal pointwise genie certificate is generated from rational cross-entropy bounds and checks its own covering and endpoints. The exact transition table, the likelihood and mutual-information identities, the support and size-bias lemmas, and both pointwise numerical inequalities were audited with explicit `#print axioms`. All 14 support modules built and passed individual kernel replay with `lake env leanchecker`. All 24 checked declarations depend only on `propext`, `Classical.choice`, and `Quot.sound`. `verify_proof.py --verify mac-with-feedback` reports that the statement-level solution file is absent.

## Dead ends

The direct operational route would require an achievability theorem for the full Cover–Leung one-letter region. The local certificate proves the no-feedback pentagon inclusion, which has a constant auxiliary. The external formalization has a theorem for the required nonconstant auxiliary and uses a different representation of operational codes and entropy. Importing its full transitive dependency graph would require broad changes outside this solution. The universal-hypothesis reduction in Claim 1 avoids that dependency. The subsequent Lean modules discharge the private-information identities, strategy repetitions, exact support comparison, and operational coding-rate steps. The audit found no mathematical gap or frozen-definition mismatch.

## Continuation after the December 5 pre-audit

5. **[proved]** The frozen statement permits zero transition probabilities. The unsmoothed half-erasure selector therefore suffices as the candidate channel. Lean checks its transition table with entries in `{0, 1/4, 1/2}`. Both private-information terms in the frozen law average over fixed erasure masks. Conditioning on the auxiliary and the other user's strategy gives a slice of the channel. The slice likelihood depends on that strategy only through its compressed image. See `Selector.lean`, `MacPrivateInformation.lean`, and `ErasurePrivateInformation.lean`.
6. **[proved]** Geometric Hahn–Banach supplies a supporting weight in `[0, 1]`. Independent repetition and concatenation prove divisibility nesting and convexity of the closure of the normalized information pairs. See `SupportingWeight.lean`, `StrategyRegionNesting.lean`, and `SelectorConvexity.lean`.
7. **[proved]** Four product-mixture laws with denominator 4096 give at least the `1/2000` uniform gap between two-use and one-use support over `[0, 3/5]`. The certificate uses 40-bit integer endpoints, 13 Taylor terms, and kernel `decide` for the exact endpoint comparisons. Lean checks the logarithm enclosures, rectangle covers, interval interpolation, and the mapping from integer labels to the exact causal strategies in `SelectorStrategySeparation.lean`. The separate one-use test at weights at least `3/5` gives support above `635/1000`. Linking the test to the strategy law exposed a transcription error in the earlier Lean checkpoint. The coefficient on the direct entropy term is `23/25`, as in `verify_selector.py`. The corrected exact comparison proves the same strict inequality.
8. **[proved]** Each thinned horizon inherits an explicit support deficit from a singleton mask. In the other direction, lifting a binary strategy runs it on the retained symbols, and any mask of sufficient size preserves its three information quantities by output truncation. Chebyshev's inequality and divisibility nesting transfer half of a base rate pair to any closed region containing the thinned strategy hierarchy. See `ErasureRegionBound.lean`, `ErasureRegionLower.lean`, and `ErasureAsymptotics.lean`.
9. **[proved]** The superchannel lift preserves feedback error under flattening and handles the exact all-blocklength message counts by padding and Cartesian restriction. A block-Markov protocol with correct local decoders along the true path gives a causal feedback code whose per-payload error is bounded by the sum of the local errors. See `FeedbackSuperchannel.lean` and `BlockMarkovProtocol.lean`. The ensemble averaging, physical payload-rate arithmetic, false-positive likelihood bound, and simultaneous typicality of finite projections are also checked.
10. **[proved]** The selector disproof follows in Lean from two remaining estimates. These are the strategy-level genie cap at all base horizons and Cover–Leung operational achievability on the thinned strategy channels. `CounterexampleReduction.lean` gives the implication, and `SelectorConvexity.lean` discharges its convexity hypothesis. The genie transcript already factors into two separately reweighted priors, and the two numerical genie bounds combine to give the strict `632/1000` sum cap once the local entropy inequalities are supplied. See `GenieTranscript.lean` and `GenieRateBound.lean`.

To reproduce the certificate source, run this command from the repository root.

```sh
python3 attempts/mac-with-feedback/code/selector-erasure/generate_lean_separation.py
```

At this checkpoint the genie entropy inequalities and the operational inclusion remained. The December 5 pre-audit found no modeling incompatibility or mathematical obstruction in the unsmoothed argument. See `2026-12-05-gemini-4-neon-audit.md` on `main`.

All 47 changed support modules build in Lean 4.36.0 and pass individual kernel replay with `lake env leanchecker`. The generated separation certificate reproduces byte for byte. The explicit axiom checks on 40 declarations use only `propext`, `Classical.choice`, and `Quot.sound`. The statement lock matches all 169 frozen files. The statement-level verification of `mac-with-feedback` still reports that `Solutions/MacWithFeedback.lean` is absent.

## Frozen statement disproof

11. **[proved]** Under the universal stabilization assumption, the one-letter region of each finite strategy superchannel lies in that channel's operational region. `StatementBypass.lean` reindexes its alphabets to `Fin`, embeds the one-letter region into the horizon supplied by the hypothesis, and uses the exact padded feedback-code lift. This gives the required inclusion at every positive horizon of the half-erasure selector.
12. **[proved]** For the binary selector, the law conditional on the auxiliary, past outputs, and first user's past inputs factors into a product of conditionally reweighted strategy laws. At each time the entropy chain rule reduces the private and joint bounds to the corresponding row-entropy and Bernoulli terms. Compactness gives a uniform constant below `316 / 1000` for the weighted one-user genie, and exchanging the users gives a sum bound strictly below `632 / 1000` at all positive horizons, including after closure. See `GenieContexts.lean`, `GenieLocalInformation.lean`, `GenieHorizon.lean`, and `GenieRateBound.lean`.
13. **[proved]** Combining the genie bound, the supporting weight, the kernel-checked `1 / 2000` separation, and the two erasure estimates contradicts universal stabilization. The operational inclusion used in this formalization is conditional on the universal hypothesis. The unconditional identification of the smoothed selector as a specific failing channel remains a separate claim of the December 3 attempt.

`python3 scripts/verify_proof.py --verify mac-with-feedback` accepted the negation of the frozen statement. The final theorem and seven supporting results returned only `propext`, `Classical.choice`, and `Quot.sound` under explicit `#print axioms`.

## References

- `2026-11-26-claude-opus-5-5-audit-cl-hierarchy.md`, `2026-12-01-gemini-4-neon-block-rank1-class-and-certified-bounds.md`, `2026-12-02-claude-audit.md`, `2026-12-02-codex-open-network.md`, `2026-12-03-codex-wave-mac-feedback.md`, and `2026-12-03-codex-attack-mac-feedback.md`.
- T. M. Cover and C. S. K. Leung, theorem 1 and its block-Markov proof. [Published paper](https://isl.stanford.edu/~cover/papers/transIT/0292cove.pdf).
- R. Tandon and S. Ulukus, the selector and dependence-balance genie. [Author version](https://arxiv.org/abs/0806.0080).
- O. Kosut, M. Effros and M. Langberg, flagged output erasures and the repeat-until-success construction. [Published paper](https://par.nsf.gov/servlets/purl/10466213).
- M. Nerini, Cover–Leung achievability in `InfoTheoryLib`. [Lean 4.36.0 source](https://github.com/matteonerini/infotheorylib/blob/v4.36.0/InfoTheoryLib/Network/MACFeedbackMarkov.lean).
