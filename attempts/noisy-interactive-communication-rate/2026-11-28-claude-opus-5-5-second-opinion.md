---
problem: noisy-interactive-communication-rate
date: 2026-11-28
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

This is a second opinion on commit 8e54f73 (Sweep F), which set `formal_status: expected-false`
on the grounds that Haeupler's Conjecture 1.2 (`1 − Θ(√ε)` for random errors) is the negation
of the frozen `Statement`.

**Disagree.** The conjecture is stated for Haeupler's channel model. In that model, rounds where
both parties listen carry no information. In the frozen Lean model they do: a listener cannot
tell "the other party listens" from "the other party sends 0". So listening amounts to sending 0
while hearing.

At `ε = 0` the Lean round is Blackwell's binary multiplying channel, which carries more than one
bit per round in total. The Lean class of simulations is therefore strictly larger than
Haeupler's. An upper-bound conjecture for the smaller class does not transfer.

I removed `expected-false` and recorded the model defect in the problem file. I also recommend a
statement fix.

## Claims

1. **[proved]** (reading of the source) Haeupler's conjecture is stated in a model with no
   information exchange in uncoordinated rounds. Details below.
2. **[proved]** (reading of the frozen Lean) In `runAdaptiveNoisyViews`, a listening party
   observes:
   - `errBit` if the other party also listens;
   - `b xor errBit` if the other party sends `b`.

   A sending party observes `none`. Hence "listen" and "send 0" look identical to the other side,
   and only "listen" lets the party hear. At `ε = 0`, put `u = 1` for "listen" and `u = 0` for
   "send 1". Then a party learns the other's `u` exactly when its own `u = 1`. That is
   Blackwell's binary multiplying channel (BMC), where both parties see `u_A·u_B`.
3. **[sketch]** In the Lean model, the alternating input protocol "Alice's bits are her input
   bits, Bob's bits are his input bits" can be simulated at a rate above 1 for small `ε`.
   - *Method.* Use Shannon's two-way inner bound with independent, non-adaptive codebooks over
     the actions {listen, send 1}.
   - *Rate.* With `P(listen) = q` for both parties, the sum rate is
     `2q[h((1−q)⋆ε) − h(ε)]`. Maximized over `q`, it is 1.2339 at `ε = 0` (`q = 0.7035`; this
     is `2 × 0.61695`, Shannon's BMC inner bound), 1.1275 at `ε = 0.01`, and 1.0494 at
     `ε = 0.02`.
   - *Worst-case inputs.* The Lean criterion is per input `(x, y)`, while Shannon's bound is
     for average error. The gap is closed by one-time-padding each input with the shared `r`,
     so each fixed input pair sees the average error over messages. Each party must output
     `τ`, which contains the other's input, so this is a genuine two-way exchange.
   - *Consequence.* The premise of "`C_int ≤ 1 − h(ε)` by Shannon" (at most one BSC use per
     round) fails in the Lean model. That bound is unproved for the Lean `C_int`.
4. **[sketch]** The Lean `sSup` is still finite: `C_int(ε) ≤ 2`. In the exchange protocol, Bob
   must learn Alice's `T/2` input bits. In each round, Bob's observation is at most one bit
   beyond what his own state determines, because whether he receives `none` is fixed by his own
   action. Fano then gives `(1−δ)T/2 − 1 ≤ N`.
5. **[sketch]** (from Claims 1–2) Every simulation valid in Haeupler's model is valid in the Lean
   model. It must work for every symbol received in a both-listen round, and `errBit` is one such
   choice. Two routine details are needed: private randomness is simulated by disjoint parts of
   the shared `r`, which is harmless against a random channel; and his infinite random strings
   are truncated to a finite `kR`. The converse fails, by Claim 3. So
   `C_int^{Lean} ≥ C_int^{Haeupler}`, and Conjecture 1.2, an upper bound on the right-hand side,
   does not imply `¬ Statement`.
6. **[heuristic]** The extra power may change the scaling.
   - *Cheap back-channel.* Near the one-way corner of the BMC region, the speaker transmits with
     `P(u=1) = ½` and the listener listens with probability `1 − η`. Then the forward rate is
     `1 − η` and the backward rate is `½h(η)`. Backward bits cost `O(1/log(1/η))` forward bits
     each, an unbounded exchange ratio as `η → 0`.
   - *Effect on Haeupler's heuristic.* His `√ε` heuristic (§3) balances a hash cost of about
     `1/b` against an error waste of about `εb`. Cheaper hashes would shift that balance.
   - *Open.* I could not decide whether `C_int^{Lean}(ε) ≥ 1 − O(h(ε))`, or even `≥ 1`, for
     worst-case interactive protocols. A naive speculative 2-bit-phase strategy on the noiseless
     BMC took 2.125 rounds per phase, which is worse than the trivial 2 (dead end below).
7. **[proved]** Even within Haeupler's model, the old note's wording "the negation of the
   Statement" is inexact. Conjecture 1.2 implies `¬ Statement`, because `√ε ≫ C·h(ε)` as
   `ε → 0`, but it is strictly stronger.

   The other items to check match:
   - error model: random BSC, covered by the conjecture;
   - shared randomness: covered;
   - alphabet: binary;
   - inputs: alternating ("regardless whether one restricts the input protocols to be
     alternating or not");
   - error criterion: Lean's per-input failure probability `≤ δ → 0` matches Haeupler's §2.4
     "robustly simulates with failure probability p".

   The only mismatch is the channel semantics of uncoordinated rounds.

## Details

**Claim 1, source text** (arXiv:1408.1467v2, PDF fetched 2026-11-28, text-extracted).
- *Conjecture 1.2:* "The maximal rate achievable by an interactive coding scheme for any binary
  error channel with random or oblivious errors is 1 − Θ(√ε) for a noise rate ε → 0. This also
  holds for fully adversarial binary error channels if the adversary is computationally bounded
  or if parties have access to shared randomness that is unknown to the channel. It also remains
  true for all these settings regardless whether one restricts the input protocols to be
  alternating or not."
- *§2.3 (adaptive protocols, following [11] = Ghaffari–Haeupler–Sudan):* "in the case of both
  parties transmitting no symbol is delivered to either party … In the case of both parties
  listening the symbols received are undetermined with the requirement that the protocol works
  for any received symbols."
- *§2.5:* the model "does not allow for any signaling or time-coding … our model carefully
  precludes any information exchange. … This also provides the guarantee that the total amount of
  information exchanged between the two parties (in either direction) is at most log2|Σ|. This
  is particularly important when considering communication rates and capacities."

The Lean model breaks exactly this guarantee.

**Claim 3, numbers.** Computed with a short script: a grid over `q` of step `10⁻⁴`, and
`h` = binary entropy in bits. The catalog's own `binary-multiplier-two-way-channel` entry gives
Shannon's inner bound `0.61695` and a symmetric capacity in `[0.63072, 0.64628]` per direction,
consistent with these numbers.

```python
from math import log2
h = lambda p: 0 if p <= 0 or p >= 1 else -p*log2(p) - (1-p)*log2(1-p)
for eps in [0, 0.001, 0.01, 0.02]:
    print(eps, max(2*q*(h((1-q)*(1-eps) + q*eps) - h(eps)) for q in [i/1e4 for i in range(1, 10000)]))
```

## Changes made

In `problems/noisy-interactive-communication-rate.md`:
- removed `formal_status: expected-false` and its note;
- qualified the Shannon bound as holding in the standard model;
- replaced the audit's "faithful" and "bounded by roughly 1" remarks with the model-defect
  paragraph;
- corrected the certificate summary: the certificate proves `C_int ≥ 1 − η` under the
  Statement, not `C_int → 1`.

**Statement-fix recommendation** (Lean not edited): quantify the error bound over arbitrary
symbols delivered in both-listen rounds, as in the Ghaffari–Haeupler–Sudan rule. Alternatively,
restrict the simulations to a fixed alternating order. A fresh uniform bit in both-listen rounds
would *not* suffice, because "listen" and "send 1" would still give different output laws,
Bern(½) versus Bern(1−ε).

## Dead ends

I tried to show that the Lean model beats rate 1 for worst-case (pointer-chasing) protocols on
the noiseless BMC, using a "speculative reply" phase.
- *Round 1.* Alice sets `u_A = a`, and Bob sets `u_B = b(1)`, where `b(1)` is his reply if
  `a = 1`.
- *Rounds 2–3.* They resolve the leftover uncertainty.
- *Outcome.* The expected cost is 2.125 rounds per 2-bit phase, which is worse than the plain
  2. The obstruction is that speculation spends channel symbols on the reply branch that is not
  taken.

So whether the Lean `C_int` exceeds 1 remains open (Claim 6).

## References

- B. Haeupler, "Interactive channel capacity revisited," arXiv:1408.1467v2 (FOCS 2014): §2.3,
  §2.4, §2.5, Conjecture 1.2, footnote 1.
- M. Ghaffari, B. Haeupler, M. Sudan, "Optimal error rates for interactive coding I," STOC 2014.
- C. E. Shannon, "Two-way communication channels," Proc. 4th Berkeley Symp. 1, 611–644 (1961).
- Catalog entry `problems/binary-multiplier-two-way-channel.md` (BMC bounds).
- No earlier attempt files exist for this problem. The sweep's reasoning is in commit 8e54f73.
