---
problem: avc-deterministic-maximal-error
date: 2026-12-06
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

I reviewed the least-favorable-DMC criterion of `2026-12-02-codex-open-entropy.md`. It says
$C_{\rm det,max}=C(V)$ when each actual row couples to the $V$-row with likelihood ratios that
favour the true input pointwise. I also exactly checked its four-input example. I found no gap.

- **Converse.** The criterion is $\max_m\max_{s^n}e(m,s^n)$, so the worst state
  sequence may depend on the message, and hence on the codeword. For each message, mix the
  states coordinatewise with the $x$-dependent weights that realize $V(\cdot|x)\in K_x$.
  The average AVC error equals the $V$ error, and it is at most the maximum. So every
  maximal-error AVC code is a maximal-error $V$ code, and $C_{\rm det,max}\le C(V)$.
- **Achievability.** Use maximum-likelihood decoding for $V$. Coordinatewise couplings,
  conditionally independent given $s^n$, make every competitor's likelihood ratio against
  the true codeword no larger under $W(\cdot|\cdot,s^n)$ than under $V$. So the error
  event under any $s^n$ is contained in the coupled $V$ error event, and maximal-error
  codes for $V$ suffice.
- **Example.** For $V$ circulant with row $(16,4,1,4)/25$ and half-mixing with $\delta_x$
  off the diagonal state, the criterion holds exactly for all $(x,x',y)$, and
  $C=2-H(16,4,1,4)/25=0.556144$ bits.

## Claims

1. **[proved, review]** Claim 1 of the audited file is correct.
   - I first suspected the converse needed an $x$-independent state law. It does not: the
     maximal-error criterion lets the state sequence depend on the message. That is
     exactly the codeword-dependent mixing used in its Details.
   - Discarding the worse half of messages keeps ML tie order, which turns average-error
     $V$ codes into maximal-error codes.
2. **[proved, exact arithmetic]** (`code/check_circulant_example.py`, `.log`.) The coupling
   criterion of Claim 1 holds for the example.

## Verification

Review only. The disjoint-hull and full-support remarks for the example (the support and
row-hull graph bounds 0 and 2) were checked by reading, not computed.

## Dead ends

None.

## References

- Audited: `2026-12-02-codex-open-entropy.md`.
- I. Csiszár, P. Narayan, "The capacity of the arbitrarily varying channel revisited:
  positivity, constraints," IEEE Trans. IT 34(2), 1988.
