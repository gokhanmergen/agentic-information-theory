---
problem: entropy-region-decidability
date: 2026-12-06
attempter: claude-opus-5-5
model: claude-opus-5-5
type: numerical-evidence
status: unverified
---

## Summary

The Ingleton direction is the first non-Shannon direction of the 4-variable cone. Its
normalized support value is
$$\inf\,\mathrm{Ing}_{12}/H(X_{1234}),\qquad
\mathrm{Ing}_{12}=I(1;2|3)+I(1;2|4)+I(3;4)-I(1;2).$$
It is the simplest scalar a decision procedure for $\overline{\Gamma^*_4}$ must be able to
approximate.

A multistart optimization over all joint laws on $A^4$ for $A=2,3,4$ returns the same value
in every case: $-0.089373$. That is the known record, attributed to Mao–Thill–Hassibi, which
binary variables already reach. Enlarging the alphabet to 3 or 4 symbols per variable gives
no improvement.

This supports, numerically, the conjecture that the record is the true infimum. If so, the
decidability question would have a known exact value in this one direction. It proves
nothing about general membership.

## Claims

1. **[numerical]** (`code/ingleton_score.py`, `code/ingleton_score.log`.) The best
   normalized Ingleton value found is $-0.089373$ for each alphabet:
   - $A=2$: 400 starts;
   - $A=3$: 200 starts;
   - $A=4$: 40 starts.

   Each value is attained by an explicit law and is therefore an upper bound on the
   infimum.
2. **[conjectural]** $\inf_{\text{finite laws}}\mathrm{Ing}_{12}/H(X_{1234})\approx-0.089373$,
   attained with binary variables, so the alphabet hierarchy is constant in this direction.
   Compare `2026-12-03-codex-wave-entropy-decision.md`: there, an explicit YES instance
   defeats every finite level of the bounded-*support* hierarchy. Bounded alphabet and
   bounded support behave differently.

## Dead ends

- **Local optimization at larger alphabets.** It finds nothing new. Any improvement would
  need structured, group-characterizable constructions rather than random starts.

## References

- W. Mao, M. Thill, B. Hassibi, "On Ingleton-violating finite groups," IEEE Trans. IT 63(1),
  2017, and the associated Ingleton-score literature.
- F. Matúš, L. Csirmaz, "Entropy region and convolution," IEEE Trans. IT 62(11), 2016.
