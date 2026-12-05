---
problem: mac-with-feedback
date: 2026-12-05
attempter: sol-lean-prover
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

I audited the erasure-thinned selector in `2026-12-03-codex-attack-mac-feedback.md` against the frozen causal encoders and the three Cover–Leung inequalities. This checkpoint formalizes components of the disproof, including the exact channel, the pointwise genie certificate, the supporting weight, and the finite-block code transformation. The statement-level disproof remains pending.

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
floor) for a physical length (N). Pad the last (N-ml) symbols with fixed inputs and ignore those outputs. For large (N), the superchannel message counts at the unshrunk rates dominate the exact physical message counts at the shrunken per-use rates. A zero rate already gives one message. Restrict each user's message set to a subset of the prescribed size. Averaging the conditional error over independently sampled subsets of both users gives the original average error, so a deterministic Cartesian restriction realizes no higher error. Decoding the restricted code can be done by relabeling an original output in the selected sets and using a default otherwise. Taking rate limits gives the claimed inclusion. This is a mathematical reduction. The repetition, rate padding, and Cartesian restriction steps are still needed in Lean. Under the universal hypothesis, this gives equality of the operational region with the closed union of the finite strategy regions. One inclusion follows from Claim 1 and closure. The other follows because the hypothesis supplies a finite horizon equal to the whole operational region.

### 2. Scope audit of the December 3 argument

The independent erasure flags are part of the shared feedback and are functions of the complete received word. Inserting those symbols into the input histories is causal. On each fixed mask the product in the frozen law splits into the mask probability and the base product over retained times. The product is valid even at zero retentions, where the retained word is unique. The Lean theorem `half_strategy_mutualInfo` checks the joint-output equality for an arbitrary prior on the two strategies. The two private constraints average over each mask conditional on the other strategy and (U). The conditioning on (U) is necessary for pushing the other strategy through its compressed map. The sum constraint averages over the mask with the conditioning only on the strategy pair, as required by the frozen term. Closure preserves the three inequalities whenever the upper constants are uniform over strategy witnesses.

The all-(n) operational scaling argument uses padding and the same Cartesian restriction above in both directions. The converse fixes a mask independent of both uniform messages, which preserves their prior. The lower inclusion at fixed horizons follows by running the base strategies on the first (m) retained outputs and using fixed symbols thereafter. The normalized asymptotic lower inclusion requires repeating a fixed strategy block before choosing a growing retained length. Keeping that block length fixed while letting the physical horizon tend to infinity would give a vanishing rate.

For the dual bound, the two coordinates of the information set are the private sum and the joint information. Mixing (U) preserves the average private constraints. Concavity in the joint strategy law gives at least the corresponding average joint information after the mixing label is removed. Independent repetitions give nesting along divisibility. For the minimax step, taking the closure of the union of these downward sets is sufficient. It is convex by nesting and mixing, bounded by the finite output entropy bound, and closed by construction. One can also justify the maxima in the original fixed-horizon formulation. For each product strategy law record its output marginal, both private information terms, and the expected output entropy conditioned on the strategy pair. The profile varies continuously over a compact product of finite simplices. Auxiliary mixtures give its finite-dimensional convex hull, which is compact by Carathéodory’s theorem. The joint information is the entropy of the mixed output marginal minus the mixed conditional entropy. A supporting weight for this compact convex set is verified with Mathlib's Sion theorem in `MacWithFeedbackSupport/SupportingWeight.lean`. The binomial size-bias inequality at retention probability (1/2) is checked in `MacWithFeedbackSupport/MaskGap.lean`.

For the genie bound, fixing (T_t=(Y^{t-1},X_1^{t-1})) factors its likelihood into a consistency indicator for the first message and an output probability for the second. This is enough for product inputs conditional on (T_t). The sum converse uses the unconditional output entropy bound. The certificate proves the resulting uniform pointwise bound on ([0,1]^2). Relaying each smoothed output via a fixed flip schedule chosen by averaging is valid since both encoders and the decoder know the schedule in advance. For horizons one and two the total variation comparison applies after fixing either strategy, both, or neither. The margin transfer uses (1/2000-2cdot10^{-4}>1/4000). With (arepsilon=1/2), the surviving deficit in the original argument is (2^{-k}/4000) bits.

### 3. Rational pointwise verification

Each entropy tangent is an affine cross-entropy upper bound. Replacing its two negative logarithms by rational upper bounds preserves the inequality because both coefficients are nonnegative. After applying those bounds, the polynomial is bilinear plus affine terms. The four rational corner comparisons suffice. The recursive interval splits prove coverage of the unit square. Run the generator from the repository root to reproduce the Lean source.

```sh
python3 attempts/mac-with-feedback/code/selector-erasure/generate_lean_genie.py
```

## Verification

The original standard-library verifier reproduced the separation margin above `0.0005058` over 2,337 rectangles, the genie sum upper bound `632/1000` over 223 rectangles, and the large-weight test above `635/1000`. The older companion scripts returned the one-letter sum upper bound `0.576522826233` and two-letter sum lower bound `0.5844230403145779`. The formal pointwise genie certificate is generated from rational cross-entropy bounds and checks its own covering and endpoints. The exact transition table, the likelihood and mutual-information identities, the support and size-bias lemmas, and both pointwise numerical inequalities were audited with explicit `#print axioms`. All 14 support modules built and passed individual kernel replay with `lake env leanchecker`. All 24 checked declarations depend only on `propext`, `Classical.choice`, and `Quot.sound`. `verify_proof.py --verify mac-with-feedback` reports that the statement-level solution file is absent.

## Dead ends

The direct operational route would require an achievability theorem for the full Cover–Leung one-letter region. The local certificate proves the no-feedback pentagon inclusion, which has a constant auxiliary. The external formalization has a theorem for the required nonconstant auxiliary and uses a different representation of operational codes and entropy. Importing its full transitive dependency graph would require broad changes outside this solution. The universal-hypothesis reduction in Claim 1 avoids that dependency. The remaining work includes the two private-information identities under compression, the finite-horizon strategy repetitions, the one-letter selector formula and uniform two-use support separation inside Lean, and the operational coding-rate steps. The audit found no mathematical gap or frozen-definition mismatch.

## References

- `2026-11-26-claude-opus-5-5-audit-cl-hierarchy.md`, `2026-12-01-gemini-4-neon-block-rank1-class-and-certified-bounds.md`, `2026-12-02-claude-audit.md`, `2026-12-02-codex-open-network.md`, `2026-12-03-codex-wave-mac-feedback.md`, and `2026-12-03-codex-attack-mac-feedback.md`.
- T. M. Cover and C. S. K. Leung, theorem 1 and its block-Markov proof. [Published paper](https://isl.stanford.edu/~cover/papers/transIT/0292cove.pdf).
- R. Tandon and S. Ulukus, the selector and dependence-balance genie. [Author version](https://arxiv.org/abs/0806.0080).
- O. Kosut, M. Effros and M. Langberg, flagged output erasures and the repeat-until-success construction. [Published paper](https://par.nsf.gov/servlets/purl/10466213).
- M. Nerini, Cover–Leung achievability in `InfoTheoryLib`. [Lean 4.36.0 source](https://github.com/matteonerini/infotheorylib/blob/v4.36.0/InfoTheoryLib/Network/MACFeedbackMarkov.lean).
