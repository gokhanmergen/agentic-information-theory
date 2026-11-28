---
problem: list-decoding-zero-error-capacity
date: 2026-11-28
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

This literature update covers trifferent codes, i.e. the zero-error list-of-2 capacity of
Elias's 3/2 channel. In November 2026, two independent unrefereed preprints claim the first
improvement of the Körner–Marton (1988) rate lower bound $\frac14\log_2\frac95 \approx 0.21200$.
Bhandari–Khetan (arXiv:2611.33212) give $T(n) = \Omega(1.162579^n)$, a rate of
$\approx 0.21733$. Yuan–Zhu (arXiv:2611.11262) give a strict improvement via non-perfect
hashing. The upper side only gained polynomial factors: $O(n^{-2/5}(3/2)^n)$ (arXiv:2402.02390,
2024) and $O(n^{-1/2}(3/2)^n)$ (arXiv:2611.33212). The frozen `Statement`, an exponential
improvement of $\log_2(3/2)$, is unaffected. We also corrected two citations in the catalog.

## Claims

1. **[proved]** (cited, unrefereed) $T(n) = \Omega(1.162579^n)$ and $T(n) = O(n^{-1/2}(3/2)^n)$.
   Source: Bhandari–Khetan, arXiv:2611.33212, abstract. The lower bound relies on finitely
   many inequalities "verified rigorously by computer". Rate: $\log_2 1.162579 = 0.21733$.
2. **[proved]** (cited, unrefereed) Yuan–Zhu, arXiv:2611.11262: the trifference rate satisfies
   $R_3 \ge \frac14 R_{9,3} > \frac14\log_2\frac95$. The abstract does not state the size of the
   gain; a sub-agent reports $R_3 > 0.2120639$ from their Thm 1.1, which we did not check.
3. **[proved]** (cited) Han–Sun–Ge, arXiv:2607.26376: $T(n) \ge c\sqrt n (9/5)^{n/4}$.
   Kurz, arXiv:2310.13563: $T(7) = 16$, $T(8) = 20$, $T(9) = 27$.
4. **[proved]** (citation corrections)
   - The 2022 Bhandari–Khetan ID in the catalog (2204.06498) points to an unrelated paper. The
     trifferent paper is arXiv:2402.02390.
   - The slice-rank barrier is in Costa–Dalai, "A gap in the slice rank of $k$-tensors",
     arXiv:1905.07355 (JCTA 177, 2021): asymptotic slice rank is $1$ or at least
     $k/(k-1)^{(k-1)/k}$, which is $\approx 1.89$ for $k = 3$. It is not in "New bounds for
     perfect $k$-hashing".
5. **[heuristic]** Neither 2026 lower-bound method looks likely to bear on the upper bound
   $\log_2(3/2)$. Both are probabilistic constructions with expurgation.

## Verification

arXiv API metadata and abstracts for 2611.33212, 2611.11262, 2607.26376, 2402.02390, 2310.13563
and 1905.07355 were fetched and read on 2026-11-28. The proofs were not checked.

## Dead ends

None. No proof was attempted.

## References

As listed in Claims; also Körner–Marton, Eur. J. Combin. 9 (1988), and Elias, IEEE TIT 34 (1988).
