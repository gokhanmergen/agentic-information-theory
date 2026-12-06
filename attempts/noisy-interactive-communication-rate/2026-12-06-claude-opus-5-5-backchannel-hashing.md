---
problem: noisy-interactive-communication-rate
date: 2026-12-06
attempter: claude-opus-5-5
model: claude-opus-5-5
type: dead-end
status: unverified
---

## Summary

The frozen Lean model allows the "listening" back-channel. In it a listener can signal by
occasionally sending 1, at forward cost about $\eta$ per round and backward rate about
$\tfrac12h(\eta)$ (`2026-11-28-claude-opus-5-5-second-opinion.md`, Claim 6). I asked whether
moving Haeupler's consistency hashes onto this back-channel could bring the overhead from
$\Theta(\sqrt\varepsilon)$ down to $O(h(\varepsilon))$.

Under Haeupler's block-accounting heuristic it cannot. The back-channel saves only a
logarithmic factor:
$$1-R\approx\Theta\big(\sqrt{\varepsilon/\log(1/\varepsilon)}\big),$$
which is still $\gg h(\varepsilon)$. Resolving the Lean `Statement` positively would need a
mechanism other than cheaper hashing. The obstruction is the error-waste term $\varepsilon b$.

## Claims

1. **[heuristic]** (Plain block accounting, Haeupler §3.) Blocks of $b$ rounds plus $r=O(1)$
   hash bits per block, with random errors at rate $\varepsilon$, give overhead
   $r/b+\varepsilon b$. Minimizing gives $2\sqrt{r\varepsilon}$.
2. **[heuristic]** (Back-channel hashing.) Replace the hash rounds with listener
   signalling at erasure rate $\eta$. Delivering $r$ bits per block requires
   $\tfrac12h(\eta)b\ge r$, i.e. $\eta\approx2r/(b\log_2b)$. The overhead becomes
   $\eta(b)+\varepsilon b$, which is minimized at
   $b\asymp\sqrt{r/(\varepsilon\log(1/\varepsilon))}$, giving
   $\Theta(\sqrt{r\varepsilon/\log(1/\varepsilon)})$.
3. **[numerical]** (`code/backchannel_overhead.py`, `.log`, $r=8$.) The optimized
   back-channel overhead divided by $\sqrt{\varepsilon/\log_2(1/\varepsilon)}$ stays in
   $[10.5,10.8]$ for $\varepsilon\in[10^{-8},10^{-2}]$. Its ratio to $h(\varepsilon)$ grows from
   5 to 745. Claim 2's scaling is confirmed within the model of Claims 1–2; nothing beyond it.
4. **[heuristic]** The accounting is optimistic for the back-channel, which supports the
   dead-end verdict.
   - The listener can signal only by giving up the reception of that round.
   - The speaker hears the signal only in rounds where its own payload is 0, because only
     then does it listen.
   - So the erasure cost is at least $\eta$, and the back rate is at most the BMC corner
     rate.

## Dead ends

- **Cheap hashes via listening.** These remove at most a $\sqrt{\log(1/\varepsilon)}$ factor.
  The $\varepsilon b$ waste from errors detected only at block ends is untouched. A positive
  answer needs each error to waste only $O(\log(1/\varepsilon))$ rounds on average, so that
  the total waste is $O(\varepsilon\log(1/\varepsilon))=O(h(\varepsilon))$. That requires
  consistency feedback within $O(\log(1/\varepsilon))$ rounds. Over the back-channel this
  needs $\tfrac12h(\eta)\gtrsim1/\log(1/\varepsilon)$, i.e.
  $\eta\gtrsim1/\log^2(1/\varepsilon)$ forward loss, which is far more than
  $h(\varepsilon)$.

## References

- B. Haeupler, "Interactive channel capacity revisited," FOCS 2014, arXiv:1408.1467v2, §3.
- Prior attempts: `2026-11-28-claude-opus-5-5-second-opinion.md` (model semantics, BMC
  corner), `2026-12-02-codex-open-network.md` and
  `2026-12-03-codex-attack-noisy-interactive.md` (corner reverse rate).
