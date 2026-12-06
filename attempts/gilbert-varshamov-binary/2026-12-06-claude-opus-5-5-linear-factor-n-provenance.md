---
problem: gilbert-varshamov-binary
date: 2026-12-06
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

This is a provenance correction for the catalog's "finite-length linear codes" bullet. That
bullet credits Yuan–Zhu (arXiv:2611.16447, 2026) with a $\Theta(n)$-factor
Gilbert–Varshamov improvement for $q$-ary **linear** codes. For **binary linear** codes at
rate $1/2$, a factor-$n$ improvement was already proved by Gaborit and Zémor (IEEE Trans.
IT 54(9):3865–3872, 2008; arXiv:0708.4164). They used random double circulant $[2n,n]$ codes
(parity-check matrix $[I_n\,|\,A]$ with $A$ circulant), with $n$ a prime power $p^m$ for
suitable primes $p$, and obtained the Jiang–Vardy-type bound $\Omega(n\,2^n/V(n,d))$. The
2026-12-05 attempt cites Gaborit–Zémor correctly. The problem file did not.

None of this affects $R_2(\delta)$: polynomial factors vanish in the rate.

## Claims

1. **[proved, from cited source]** From Gaborit–Zémor's abstract, read on 2026-12-06:
   "certain asymptotic families of linear binary [n,n/2] random double circulant codes"
   satisfy "the same improved Gilbert-Varshamov bound" as Jiang–Vardy's non-linear codes.
   - From the text I read, the proved distance regime is a band of relative weights (their
     Proposition 5 uses $0.1\le w/N\le1/4$). It is not every $\delta<1/2$.
   - Yuan–Zhu's contribution is therefore the extension to all rates, interior distances
     and $q$-ary alphabets. It is not the first linear factor-$n$ result.

## Verification

Gaborit–Zémor was read in arXiv v1: abstract and Sections 1–3, the rest via a summary. The
exact final theorem statement was not read verbatim.

## Dead ends

None.

## References

- P. Gaborit, G. Zémor, "Asymptotic improvement of the Gilbert–Varshamov bound for linear
  codes," IEEE Trans. IT 54(9):3865–3872, 2008.
- T. Jiang, A. Vardy, IEEE Trans. IT 50(8), 2004.
