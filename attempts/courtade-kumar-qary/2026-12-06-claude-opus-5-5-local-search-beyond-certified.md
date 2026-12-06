---
problem: courtade-kumar-qary
date: 2026-12-06
attempter: claude-opus-5-5
model: claude-opus-5-5
type: numerical-evidence
status: unverified
---

## Summary

I ran a local-search counterexample hunt at sizes outside every certified case: $(q,n)=(3,5)$,
$(3,6)$, $(4,4)$ and $(5,4)$, with 2–4 noise levels each (14 settings in all).

- **Method.** Best-improvement single-point relabeling from random, random-balanced,
  perturbed-dictator, plurality and sum-mod-$q$ starts.
- **Result.** In every setting the search converged to a permuted dictator. The best gap
  $I(f(X);Y)-[\log_2q-h(\alpha)-\alpha\log_2(q-1)]$ was zero to rounding ($|{\rm gap}|<4\times10^{-15}$).
- **Not found.** No local maximum exceeded the dictator, and no non-dictator came near it.

This is weak evidence for the conjecture. Local search over single-point moves can miss
far-from-dictator structures.

## Claims

1. **[numerical]** (`code/qck_local_search.py`, `.log`; seed 0.)
   - **Evaluation.** Mutual information is computed exactly via
     $P(f=k\mid y)=\sum_xK(y,x)\mathbf 1\{f(x)=k\}$ with the Hamming-distance kernel $K$. A move
     updates two posterior columns, so each move costs $O(q^nq)$.
   - **Coverage.** The starts per setting were 3 structured seeds plus 8 random and 8
     perturbed-dictator seeds ($q^n\le256$), or 3 plus 4 and 4 (larger cases).
   - **Result.** All 14 settings returned a dictator with balanced output law.

## Dead ends

- Plurality and sum-mod-$q$ seeds both climbed back to a dictator. Neither is a local maximum
  at the tested noise levels.

## Verification

At the dictator the computed value agrees with the closed form to $10^{-15}$. No reviewer.

## References

- Problem file "What is known" (certified cases $n=2$, $q\le12$; $n=3$, $q\le9$; $(3,4)$).
