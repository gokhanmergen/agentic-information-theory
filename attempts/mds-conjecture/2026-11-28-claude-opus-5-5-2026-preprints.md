---
problem: mds-conjecture
date: 2026-11-28
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

Two unrefereed autumn-2026 preprints change the picture for the MDS conjecture.
- Chen–Huang (arXiv:2610.28208) claim the full linear conjecture in even characteristic.
- Fan (arXiv:2610.03740) proves it in odd characteristic for all $k \le B(p,q)$ and, dually,
  $k \ge q+2-B(p,q)$, where $B(p,q) \approx \frac{p-2}{2p-3}q$.

Combined with Ball (2012) for prime $q$, the conjecture would remain open only for odd non-prime
$q > 10p-17$, in a middle band of dimensions. The smallest case is $q = 27$, $12 \le k \le 17$.
The frozen `Statement` quantifies over all finite fields, so it stays open. Neither preprint was
checked beyond its abstract. The audit also corrected the problem file's description of
Ball–De Beule.

## Claims

1. **[proved]** (cited, refereed) Ball, JEMS 2012: the conjecture holds for prime $q$.
   Ball–De Beule, arXiv:1201.5994: it holds for $k \le 2p-2$ for every non-prime $q = p^h$.
2. **[conjectural]** (cited, unrefereed claim) Chen–Huang, arXiv:2610.28208: for $q = 2^h$,
   every nontrivial linear MDS code has $n \le q+1$, except $k \in \{3, q-1\}$, where
   $n \le q+2$.
3. **[conjectural]** (cited, unrefereed) Fan, arXiv:2610.03740 v2: the conjecture holds over
   $\mathbb{F}_q$, $q = p^h$ odd, for $2 \le k \le B(p,q)$ and $q+2-B(p,q) \le k \le q$, where
   $B(p,q) = \lfloor((p-2)q+6p-10)/(2p-3)\rfloor$.
4. **[proved]** (elementary arithmetic) Fan's two ranges cover every $k \in [2,q]$ iff
   $q \le 10p-17$. For odd prime powers $q < 10^6$ this was checked by direct computation (code
   below). The uncovered middle bands begin:
   - $q = 27$: $k \in [12,17]$;
   - $q = 81$: $k \in [30,53]$;
   - $q = 121$: $k \in \{61,62\}$;
   - $q = 125$: $k \in [57,70]$;
   - $q = 169$: $k \in [84,87]$.
5. **[heuristic]** A Lean proof of the full `Statement` is not in reach: the odd non-prime band
   is open. Formalizing the even-characteristic preprint would prove only a special case. A
   Lean formalization by P. Kumar is mentioned in search results; we could not fetch it, so it
   is unverified.

## Details

Code for Claim 4:

```python
def B(p, q): return ((p - 2) * q + 6 * p - 10) // (2 * p - 3)
for p in [3, 5, 7, 11, 13, 17, 19, 23]:
    q = p * p
    while q < 10**6:
        b = B(p, q)
        covered = b + 1 > q + 1 - b          # no k with B < k < q+2-B
        assert covered == (q <= 10 * p - 17)
        q *= p
```

The first uncovered bands listed in Claim 4 are $[B+1, q+1-B]$.

**Recommendation.** Do not change the frozen statement. If Chen–Huang is confirmed, consider
recording it in `Known/Certificates` as a special-case fact once a Lean proof exists. Do not set
`formal_status: claimed-resolved`: neither preprint claims the whole statement.

## Verification

- All arXiv items were fetched through the arXiv API on 2026-11-28: abstracts, authors and
  versions for 2610.28208, 2610.03740 (v2), 2609.05292 and 1201.5994.
- The proofs were not read.
- Claim 4 was computed as above.

## Dead ends

None.

## References

- S. Ball, "On sets of vectors of a finite vector space in which every subset of basis size is a
  basis," JEMS 14 (2012).
- S. Ball and J. De Beule, arXiv:1201.5994 (Des. Codes Cryptogr. 65, 2012).
- B. Chen and J. Huang, arXiv:2610.28208 (2026).
- X. Fan, arXiv:2610.03740 (2026).
- H. Deng, T. Feng, A. V. Vasil'ev, arXiv:2609.05292 (2026).
- No earlier attempts exist for this problem.
