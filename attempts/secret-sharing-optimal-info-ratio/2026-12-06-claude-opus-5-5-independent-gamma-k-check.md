---
problem: secret-sharing-optimal-info-ratio
date: 2026-12-06
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

This is an independent computational check of `2026-12-05-gemini-4-neon-single-helper-total-share-bound.md`
on Williamson's matching-selector structures $\Gamma_k$. I used my own code, not the
attempt's verifier. Results:

- **$\sigma(\Gamma_2)=3/2$ exactly.** The attempt's GF(17) linear scheme realizes $\Gamma_2$
  with share ratio $3/2$. The full Shannon LP, not orbit-reduced, gives the matching lower
  bound $3/2$, and gives total share sum exactly 9.
- **$k=3$.** The full 10-variable Shannon LP gives
  $\min[\sum_iH(X_i)+\sum_sH(h_s)]=12=k(k+1)$, matching the attempt's Claim 1 at $k=3$.
  It also gives the Shannon bound $\sigma(\Gamma_3)\ge2=(k+1)/2$. Both are tight for Shannon
  inequalities.

So for $k=3$, any improvement of the lower bound beyond $(k+1)/2$ must use non-Shannon
inequalities. Whether $\sigma(\Gamma_3)$ equals 2, the Shannon value, or 3, the direct
scheme, is open. The superlinear question is untouched.

## Claims

1. **[proved, exact finite computation]** (`code/independent_gamma2_check.py`.) The six
   $3\times10$ matrices over $\mathbb F_{17}$ satisfy, for all 64 coalitions $A$:
   - $\mathrm{rk}(P_A+S)-\mathrm{rk}(P_A)=0$ if $A\in\Gamma_2$;
   - the same difference is $2$ otherwise.

   Each share has rank 3. Here $\Gamma_2$ is re-coded from the definition: $A$ qualifies iff
   some $h_s\in A$ and $A$ meets every $\{Y_i,X_{i+s}\}$. This gives
   $\sigma(\Gamma_2)\le3/2$.
2. **[numerical, LP; exact up to solver tolerance]** The Shannon LP for $\Gamma_2$ over all
   127 nonempty subsets, all elemental inequalities, and correctness and secrecy for all 64
   coalitions gives:
   - $\min\max_iH(S_i)/H(S)=1.5$;
   - $\min\sum_iH(S_i)/H(S)=9.0$.

   Combined with Claim 1, $\sigma(\Gamma_2)=3/2$. Converting this to a rational dual
   certificate would make it a proof; it is reported with solver tolerance only.
3. **[numerical, LP]** (`code/independent_gamma3_lp.py`.) For $\Gamma_3$, the full Shannon LP
   on 10 variables gives:
   - $\min[\sum_iH(X_i)+\sum_sH(h_s)]=12.0$;
   - $\min\max H(\text{share})=2.0$.

## Verification

- My own rank routine and access-structure code were used, and only the matrices were
  imported from the audited script.
- Claim 1 of the audited file, its all-$k$ telescoping proof, was checked at $k=2,3$ via the
  LP values, not symbolically.
- The audited file keeps status `unverified`, with a review note.

## Dead ends

None tried. A natural next step is a linear scheme of ratio 2 for $\Gamma_3$, for example
shares of dimension 4 with a secret of dimension 2. It would show $\sigma(\Gamma_3)=2$ and
suggest $\sigma(\Gamma_k)=(k+1)/2$, i.e. linear growth $n/6$.

## References

- Audited: `2026-12-05-gemini-4-neon-single-helper-total-share-bound.md`.
- Williamson (2026) matching-selector preprint, as cited in
  `2026-12-02-codex-open-quantum.md`.
