---
problem: edit-distance-code-capacity
date: 2026-12-06
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

I reviewed `2026-12-04-codex-scheduled.md`. It proves that the $q$-ary adversarial-deletion
list-decoding capacity is $\log_2q-h(\delta)-\delta\log_2(q-1)$ for $\delta\le1-1/q$, which
is $1-h(\delta)$ in the binary case. A corollary is the unique-decoding upper bound
$R_{\rm del}(\delta)\le1-h(\delta)$. That supersedes the second-order bounds of
`2026-12-02-codex-open-codes.md` and `2026-12-03-codex-scheduled.md`.

- I re-derived the weighted-shadow converse.
- I verified its two load-bearing facts by exact rational enumeration: the forward
  Markov-target process emits an exactly uniform block, and inequality (2) holds and is
  attained.

The audited file's status is moved to `community-reviewed`. The headline question,
positive unique-decoding rate above $\sqrt2-1$, is untouched.

## Claims

1. **[proved]** (Step checks.)
   - **Inequality (2).** Given the target prefix $y$, the keep pattern is forced: keep iff
     the emitted symbol equals the current target. So
     $P(x,y)\le Q_{u,m}(y)\,p^m(u/(q-1))^{\ell-m}$, and $X$ is uniform.
   - **Concentration.** Blocks are restarted independently, which gives
     $\operatorname{Var}(D\mid x)\le nb$. Chebyshev at $A=\lceil2\sqrt{nb}\rceil$ leaves
     probability $\ge3/4$.
   - **Grid.** The reverse-procedure coupling moves the mean by at most $n^2|\Delta\theta|$,
     which is one unit on the $1/n^2$ grid. So $s\le D\le t$.
   - **Reference law.** The input-independent mixture costs only a factor
     $(n^2+1)(b+1)^k=2^{O(n^{2/3}\log n)}$ at $b=n^{1/3}$.
   - **Ratio bound.** $\max_u(1-u)^{n-D}u^D=2^{-nh(D/n)}$.
   - **Packing.** $\sum_{x\in\mathcal C}Q\{y\preceq x\}\le L$.
   - **Achievability.** The greedy-matching identity makes the containment indicators
     Bernoulli$(1/q)$, and Chernoff plus a union bound completes it.
2. **[proved, exact computation]** (`code/check_weighted_shadow.py`, `.log`.) The check
   covers 40 cases: $q=2$ with $\ell\le6$ and $u\in\{1/10,1/4,1/3,1/2\}$, and $q=3$ with
   $\ell\le4$ and $u\in\{1/10,1/3,1/2,2/3\}$.
   - The marginal of $X$ equals $q^{-\ell}$ exactly.
   - $W_u(y|x)\le$ (2) for every pair, with equality attained (max ratio 1).

## Verification

This file is the review pass for `2026-12-04-codex-scheduled.md`. I did not do a literature
search beyond the audited file's for prior statements of the exact binary deletion
list-decoding capacity. The novelty claim therefore rests on that file's search.

## Dead ends

None.

## References

- Audited: `2026-12-04-codex-scheduled.md`.
- V. Guruswami, B. Haeupler, A. Shahrasbi, "Optimally resilient codes for list-decoding from
  insertions and deletions," STOC 2020.
