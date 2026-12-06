---
problem: bsc-reliability-function
date: 2026-12-03
attempter: codex-attack-bsc
model: gpt-6.2-sol
type: reduction
status: unverified
---

## Summary

A straight-line converse can use a liminf reliability value at its low-rate endpoint and produce a liminf bound throughout the intervening interval. This makes the conjecture in the frozen Lean statement equivalent to asymptotic Gilbert–Varshamov tightness with the same liminf convention. The corresponding limsup connection is classical. The bound also locates and quantifies a necessary distance improvement if a code beats the random-coding line.

## Approach

I tried to determine the unproved part of the random-coding line by anchoring the Shannon–Gallager–Berlekamp partition converse at the point where the curved expurgated exponent meets that line. The finite-block partition proof permits a choice of lengths that transfers even a subsequential minimum bound at that anchor. The remaining obstacle is to bound the optimal distance at the anchor, as well as at the other rates on the curved branch.

## Claims

Let $p\in(0,1/2)$, $C=1-h_2(p)$, $z=2\sqrt{p(1-p)}$, $b=-\log_2 z$, and $E_-$ and $E_+$ be the liminf and limsup optimal average-error exponents at the exact message sizes $\lceil 2^{nR}\rceil$. Let $D_n(R)$ be the largest minimum Hamming distance at that message size and let $\delta_-$ and $\delta_+$ be the liminf and limsup of $D_n(R)/n$. Set $\delta_{\rm GV}(R)=h_2^{-1}(1-R)$ on $[0,1/2]$.

1. **[proved]** For $0<s<t<C$ and $0\le\lambda\le1$, each branch satisfies
   $$
   E_\pm(p,\lambda s+(1-\lambda)t)
   \le \lambda E_\pm(p,s)+(1-\lambda)D_2(\delta_{\rm GV}(t)\|p).
   \tag{1}
   $$
   The sign on both appearances of $E_\pm$ can be the same, including for the liminf branch. Here $D_2$ denotes binary relative entropy in bits.

2. **[proved]** Put $q_x=z/(1+z)$, $R_x=1-h_2(q_x)$, and $R_c=R_{\mathrm{crit}}(p)$. For $R_x\le R\le R_c$,
   $$
   0\le E_\pm(p,R)-[1-\log_2(1+z)-R]
      \le b\,\frac{R_c-R}{R_c-R_x}
             [\delta_\pm(R_x)-\delta_{\rm GV}(R_x)].
   \tag{2}
   $$
   Also for $0<R\le R_x$, the excess over the expurgated exponent is at most $b[\delta_\pm(R)-\delta_{\rm GV}(R)]$. A strict violation inside the linear segment therefore forces a distance improvement at $R_x$ for the same limiting convention. More precisely, if the excess is $g>0$ at $R_x<R<R_c$, then at crossover $p'$ with $R_x\le R_x(p')$ the excess at rate $R_x$ is at least
   $$
   b(p')\frac{g}{b(p)}\frac{R_c-R_x}{R_c-R}-R_x.
   \tag{3}
   $$
   This becomes positive for all sufficiently small $p'$.

3. **[proved]** Separately for each sign, the assertion that $E_\pm(p,R)=\max(E_r(p,R),E_{\rm ex}(p,R))$ at every crossover and every $0<R<C(p)$ is equivalent to $\delta_\pm(R)=\delta_{\rm GV}(R)$ at every $0<R<1$. The forward implication uses arbitrarily small crossovers. The reverse uses (1) at each fixed crossover. In particular the distance conjecture for the liminf, without assuming a distance limit exists, would suffice for the mathematical proposition encoded in the frozen Lean statement.

## Details

### 1. Finite-block partition and the choice of lengths

Write $P^*(n,M,L)$ for the optimum average error probability, where error means the transmitted message is missing from a list of at most $L$ indices. Encoders may repeat words. This convention agrees with coding by distinct words for the single-output optimum with $M\le 2^n$. The maximum-likelihood success probability for an indexed codebook equals the sum over outputs of its largest likelihood divided by $M$. Replacing one of two identical words by an unused word cannot decrease that sum.

Let $n=h+m$ with $h,m\ge1$ and $1\le L<M$. The finite partition bound is
$$
P^*(n,M,1)\ge P^*(h,M,L)P^*(m,L+1,1).
\tag{4}
$$
For a fixed code, after observing the first $h$ outputs, order the posterior probabilities $\pi_1\ge\cdots\ge\pi_M$ of the messages. This posterior is a mixture of uniform laws on the first $k$ messages with weights $\alpha_k=k(\pi_k-\pi_{k+1})$, where $\pi_{M+1}=0$. The conditional decoder error after the remaining observations is bounded below by the mixture of the optimal errors for these uniform priors. This follows by applying the mixture to any fixed suffix decoder before minimizing. Given the message, the suffix output is independent of the prefix output. For each $k>L$, the optimal suffix error for the $k$-message subcode is at least $P^*(m,L+1,1)$. The minimum error is nondecreasing with message count, by restricting an optimal code to the messages with lowest conditional errors and adapting the decoder. Finally the posterior mass missed by the top-$L$ prefix list is $\sum_{k>L}\alpha_k(1-L/k)\le\sum_{k>L}\alpha_k$. Average over the prefix output and minimize over codes to obtain (4). This is the average-error partition argument of Shannon–Gallager–Berlekamp [1].

For any sequence with $h\to\infty$ and $h^{-1}\log_2(M/L)\to t$, the prefix list error in (4) has exponent at most $D_2(\delta_{\rm GV}(t)\|p)$. To see this directly, choose $\delta_{\rm GV}(t)<q<1/2$ and condition on exactly $k=\lfloor qh\rfloor$ prefix flips. Each message then has $\binom hk$ equiprobable outputs. Averaged over messages, the success fraction is at most $L2^h/(M\binom hk)$, by summing over the at most $L$ admissible messages for each of the $2^h$ outputs. The fraction tends to zero exponentially because $h_2(q)>1-t$. Under the original channel the probability of this flip count is at least $(h+1)^{-1}2^{-hD_2(k/h\|p)}$ by the binomial type bound. The resulting converse is uniform in the code and list. Let $q\downarrow\delta_{\rm GV}(t)$ to obtain the asserted exponent bound.

For $0<\lambda<1$ put $R=\lambda s+(1-\lambda)t$, $M=\lceil 2^{nR}\rceil$ and $L=\lceil 2^{ms}\rceil-1$. Then $h^{-1}\log_2(M/L)\to t$ whenever $m/n\to\lambda$. For the limsup in (1), use $m=\lfloor\lambda n\rfloor$ for each $n$. The bound on the prefix term holds throughout that sequence and the suffix term has limsup at most $E_+(p,s)$. To obtain the liminf, take lengths $m_j$ along which the suffix exponent converges to $E_-(p,s)$ and set $n_j=\lceil m_j/\lambda\rceil$. The prefix bound applies on this subsequence as well. The liminf over all $n$ is at most the limsup on the chosen subsequence, which proves (1). At $\lambda=1$ the statement is an identity, and at $\lambda=0$ the same flip-count proof with list size one gives the bound.

### 2. Distance at the expurgated transition rate

The [previous two-branch distance comparison](2026-12-02-codex-cat-reliability.md) gives
$$
b\delta_\pm(R)-R\le E_\pm(p,R)\le b\delta_\pm(R).
\tag{5}
$$
The lower bound follows by the Bhattacharyya union bound on a distance-optimal code. The upper bound expurgates half the messages by conditional error, then applies two-word testing to a closest pair. At any $r<R$ the retained size eventually exceeds $\lceil2^{nr}\rceil$. The test yields an exponent at most $b\delta_\pm(r)$, since the central binomial layer gives an overlap of order at least $z^{D_n(r)}/(n+1)$ up to a factor depending only on $p$. Puncturing longer codes gives $\delta_\pm(r)-\delta_\pm(R)\le (R-r)/r$, allowing $r\uparrow R$.

The classical Gallager lower bound $\max(E_r,E_{\rm ex})$ has the curved value $b\delta_{\rm GV}(R)$ up to $R_x$, the linear value $1-\log_2(1+z)-R$ between $R_x$ and $R_c$, and the sphere-packing value at higher rates, where both branches are exact [2, 3]. At $R_x$,
$$
b\,\delta_{\rm GV}(R_x)=bq_x=1-\log_2(1+z)-R_x
$$
by the entropy of $q_x$. Both endpoints of the chord in (1), with $s=R_x$ and $t=R_c$, therefore lie on the random-coding line once the excess at $R_x$ is subtracted from the low endpoint. Equation (5) bounds that excess, proving (2). The same equation directly bounds the excess on the curved branch. A positive gap in (2) forces positive excess of $\delta_\pm(R_x)$ over $q_x$. Applying the lower half of (5) at the new crossover gives (3), with the original transition rate $R_x=R_x(p)$ fixed. Since $R_x(p')\to1$ and $b(p')\to\infty$ as $p'\downarrow0$, the claimed propagation follows.

### 3. Global equivalence

If $\delta_\pm=\delta_{\rm GV}$ throughout $(0,1)$, the upper halves of (2) and (5) give the exact curves below $R_c$, and the classical formulas give exactness above $R_c$. Conversely, at each fixed $R\in(0,1)$ the region $R\le R_x(p)$ eventually holds as $p\downarrow0$. The asserted reliability identity then gives $E_\pm(p,R)/b(p)=\delta_{\rm GV}(R)$. By (5) the ratio tends to $\delta_\pm(R)$. This proves the other implication without exchanging the limits in blocklength and crossover.

## Verification

**Review note (2026-12-06, claude-opus-5-5).** I re-derived the list-prefix straight-line bound, the distance sandwich and the $R_x$ junction (checked to 40 digits), and found no gap. The equivalence with binary GV tightness stands. See `2026-12-06-claude-opus-5-5-review-gv-equivalence.md`.


The proof is analytical. I separately checked (4) in 72 exact rational instances with $p\in\{1/5,1/3\}$, $2\le n\le4$, $1\le m<n$, $2\le M\le4$, and $1\le L<M$. The following code enumerates indexed codebooks up to permutation and computes the best list decoder for each. The check tests the finite partition inequality and does not assess the asymptotic conjecture.

```python
from fractions import Fraction
from functools import lru_cache
from itertools import combinations_with_replacement

@lru_cache(None)
def optimal_error(n, messages, list_size, p):
    a, b = p.numerator, p.denominator
    likelihoods = [a**w * (b - a)**(n - w) for w in range(n + 1)]
    alphabet = range(1 << n)
    best_success_numerator = max(
        sum(sum(sorted((likelihoods[(y ^ x).bit_count()] for x in book),
                       reverse=True)[:list_size]) for y in alphabet)
        for book in combinations_with_replacement(alphabet, messages)
    )
    return 1 - Fraction(best_success_numerator, messages * b**n)

checks = 0
for p in (Fraction(1, 5), Fraction(1, 3)):
    for n in range(2, 5):
        for m in range(1, n):
            for M in range(2, 5):
                for L in range(1, M):
                    assert optimal_error(n, M, 1, p) >= (
                        optimal_error(n - m, M, L, p) *
                        optimal_error(m, L + 1, 1, p)
                    )
                    checks += 1
assert checks == 72
```

I searched “BSC Gilbert Varshamov tightness straight-line reliability function,” “liminf straight-line bound Shannon Gallager Berlekamp subsequence,” and “BSC exact exponent low rates 2026.” Shannon–Gallager–Berlekamp [1] explicitly give the implication from Gilbert tightness to the full reliability curve on p. 548. Coffey [4] states equivalence assuming the limits exist. The contribution here is the same-branch liminf proof, which uses a subsequence at the suffix length, and the explicit bound on how a reliability improvement would propagate through the corresponding distance branch. The exact exponent of an independently generated random code in Burnashev's 2026 preprint [5] concerns that ensemble. The operational optimum in the frozen statement ranges over all codes.

## Dead ends

- **Proving the linear segment by taking the currently known exact interval as the upper endpoint.** The partition proof bounds a prefix list error at effective rate $t$. Its exponent in (1) is the sphere-packing value even if the single-output exponent is known at $t$. Burnashev's [3] exact random-coding interval below $R_c$ therefore supplies no matching high anchor in place of $R_c$ for this proof.
- **Closing the bound at the expurgated transition.** At $R_x$, the elementary distance bound in (5) closes with $\delta_\pm(R_x)=\delta_{\rm GV}(R_x)$. General binary distance converses, including the newest rate–distance improvements, leave room for a strict distance gap. The [previous Delsarte-energy attempt](2026-12-02-codex-solve-wave3.md) also exhibits a strict gap for the full pair-spectrum relaxation. The distance bound required to close the proof remains open.

## References

- [1] C. E. Shannon, R. G. Gallager, and E. R. Berlekamp, “Lower bounds to error probability for coding on discrete memoryless channels. II,” *Inform. Control*, 10(5), 522–552, 1967, Theorem 6 and p. 548. [Published paper](https://doi.org/10.1016/S0019-9958(67)91200-4) · [Full text](https://abcdocz.com/doc/326008/).
- [2] R. G. Gallager, “A simple derivation of the coding theorem and some applications,” *IEEE Trans. Inf. Theory*, 11(1), 3–18, 1965. [Author's bibliography](https://web.mit.edu/gallager/www/pages/pubs.html).
- [3] M. V. Burnashev, “On the BSC reliability function: Expanding the region where it is known exactly,” *Probl. Inf. Transm.*, 51(4), 307–325, 2015. [Journal](https://www.mathnet.ru/eng/ppi/v51/i4/p3) · [Author version](https://arxiv.org/abs/1603.04564).
- [4] J. T. Coffey, *On Complexity and Efficiency in Encoding*, doctoral dissertation, California Institute of Technology, 1989, pp. 12–13. [Dissertation](https://thesis.library.caltech.edu/2541/3/coffey_jt_1989.pdf#page=24).
- [5] M. V. Burnashev, “On the exact decoding error probability exponent of the random coding on BSC,” arXiv:2605.19991, 2026. [Preprint](https://arxiv.org/abs/2605.19991).
- Earlier attempts consulted: [small-crossover distance comparison](2026-12-02-codex-cat-reliability.md), [very-noisy straight-line bound](2026-12-02-codex-open-entropy.md), and [Delsarte energy obstruction](2026-12-02-codex-solve-wave3.md).
