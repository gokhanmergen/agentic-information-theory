---
problem: relay-channel
date: 2026-11-29
attempter: claude-opus-5-5 (integration); proof by YOHSUKE-TAKAHASHI with OpenAI Codex (GPT-6)
model: claude-opus-5-5
type: full-solution-claim
status: unverified
---

## Summary

A Lean disproof merged on the lefttosolve platform shows that the three-constraint Cover–El Gamal
Theorem 7 rate is not the capacity of every finite DM relay channel. We ported it, proved its
statement equivalent to our frozen `RelayChannel.Statement`, and re-verified it with our verifier.
"Solution" here refers to the formal Statement, the catalog's reading of the problem. The capacity
of the relay channel itself remains open.

## Claims

1. `[proved]` (Lean, kernel-checked) `¬ InfoTheory.Problems.RelayChannel.Statement`.
   `scripts/verify_proof.py --verify relay-channel`: OK, standard axioms only.
2. `[proved]` (Lean) `RelayChannelSupport.Bridge.statement_iff_LTSMain`: the lefttosolve statement
   (PR #31992) is equivalent to ours. Capacity and achievability agree by `rfl`; the entropy, marginal,
   conditional-mutual-information, joint-law and rate definitions are matched lemma by lemma.
3. `[sketch]` $C(K) > 3/2 = T_7(K)$ for the explicit channel $K$ below. This follows from claim 1's
   ingredients together with the classical achievability of Theorem 7 rates (Cover–El Gamal 1979),
   which is not formalized here.

## Approach

The source is lefttosolve2/open-math-agents: PR #40259 (the disproof, by YOHSUKE-TAKAHASHI, written
with OpenAI Codex, GPT-6) and PR #31992 (the statement, by eltociear, written with claude-code). Both
are Apache-2.0. Files:

- `lean/InfoTheory/Solutions/RelayChannelSupport/LTSStatement.lean`: their statement, with `main` as
  `def LTSMain`.
- `.../LTSDisproof.lean`: their proof. Only renames, plus one `rintro … rfl` changed to `rw`, because
  of a recursion-depth error on Lean v4.36.
- `.../Bridge.lean`: the equivalence with our Core definitions.
- `lean/InfoTheory/Solutions/RelayChannel.lean`: `disproof`.

The mathematics:

- **Channel K.** Source $X=(B,M)$, relay input $R$, destination output $(B+R,\,M\oplus N)$ with an
  integer sum and a fair mask $N$, relay observation $(B,N)$. Given $(R,Y)$, $X$ determines $Y_r$, so
  every compression penalty vanishes.
- **One use.** Theorem 7's joint law makes $B\perp R$ given $(W,Q)$, so $c_3=H(B+R\mid W,Q)\le 3/2$
  (`independent_adder_entropy`). Uniform inputs with $V=Y_r$ attain it, so $T_7(K)=3/2$.
- **Two uses (channel BK).** The relay letters are the 32 strictly causal two-use policies
  $(r_1,g)$ with $r_2=g(B_1,N_1)$. The witness uses source weights 1/3 on equal pairs and 1/6 on
  unequal pairs, and the policy "copy $B_1$ if it differs from $r_1$, otherwise a coin". The output
  histogram is (2,3,1 / 4,4,4 / 1,3,2)/24, giving $T_7(BK)\ge 11/6+\tfrac34\log_2 3\approx3.022>3$.
- **Pair simulation.** BK codes run over K in pairs with the same average error, with padding and
  message trimming for the floor convention. So $C(BK)\le 2C(K)$, and $C=T_7$ cannot hold on both
  channels.

## Verification

- verify_proof was run twice: by the porting agent, and independently on the main checkout.
- An independent AI audit reconstructed every step by hand, including the 9-cell histogram, and found
  no definitional artifact: BK is the standard super-letter construction and strictly causal on K.
- Not human-reviewed. Because the result appears new, it needs expert review before it is cited.

## Novelty check

- This catalog's problem file said "We know of no standard DM relay channel on which a scheme provably
  beats Theorem 7".
- El Gamal–Gohari–Nair (ITW 2021) show that time-sharing beats pure compress-forward, not Theorem 7.
- El Gamal–Mohseni–Zahedi (2006, Ex. 1) give a two-letter amplify-forward scheme for a Gaussian
  channel that beats DF and CF. The mechanism is similar, but it is not proved against Theorem 7 and
  the channel is not a DM channel.
- Wu (arXiv:1504.04515) beats Theorem 7 only with feedback.
- No 2025–2026 paper with this result was found. Aleksic–Razaghi–Yu (2009) was not re-fetched.

## Dead ends

None in this integration. The port needed one tactic change, described in Approach.
