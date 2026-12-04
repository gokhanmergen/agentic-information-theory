---
problem: undetected-error-exponent-dmc
date: 2026-12-03
attempter: codex-attack-undetected-error
model: gpt-6.2-sol
type: new-bound
status: unverified
---

## Summary

A packing bound on conditional lists improves the straight-line converse for every strictly positive DMC whose symmetrized single-symbol KL divergence is squared Euclidean. This class includes all positive binary-input DMCs. For the BSC, the same method improves the entire binary symmetric auxiliary family from the 2026 conditional-list converse, including its zero-list-rate boundary. For channels with forbidden transitions, grouping channel uses makes the preceding support-margin converse exact in the large-group limit. General computability remains open.

## Approach

I first tried to turn exact finite-block optimization for rational matrices into a terminating approximation of the frozen exponent. The finite-block decision problems did not provide an effective asymptotic cutoff. I then combined the conditional-list proof of Moeini, Dalai and Guillén i Fàbregas with the divergence graph from the earlier scheduled attempt. The graph uses a packing bound within each conditional list and sums contributions over many decoder regions.

## Claims

Write \(C\) for capacity and use base-2 logarithms unless specified. Let
\[
s_W(x,x')=\tfrac12\{D(W_x\|W_{x'})+D(W_{x'}\|W_x)\},\qquad
\mathcal F_W=\max_Q\sum_{x,x'}Q(x)Q(x')s_W(x,x').
\]
Write \(K(\gamma)\) for the spherical Kabatiansky–Levenshtein bound in bits per dimension, for unit vectors with pairwise inner products at most \(\gamma\in(0,1)\). With \(t=\sqrt{1-\gamma^2}\),
\[
K(\gamma)=\frac{1+t}{2t}h_2\left(\frac{1-t}{1+t}\right)
         =O\left(\gamma^2\log(1/\gamma)\right)\quad(\gamma\downarrow0).
\]

1. **[proved]** Suppose \(W\) is strictly positive and there is a map \(\phi:\mathcal X\to\mathbb R^d\) with \(s_W(x,x')=\|\phi(x)-\phi(x')\|^2\). For \(0<R<C\), any \(0<\gamma<1\) with \(dK(\gamma)<R\) gives
   \[
   E_u(W,R)\le\mathcal F_W(1-\gamma)\frac{C-R}{C-dK(\gamma)}.
   \]
   The infimum over such \(\gamma\) is strictly below the previous straight-line bound \(\mathcal F_W(1-R/C)\) at each interior rate.

2. **[proved]** For the BSC with crossover \(p\in(0,1/2)\), let \(r_0=h_2^{-1}(1-R)\), with inverse branch in \((p,1/2)\). For \(r\in(r_0,1/2]\) and \(a\in(0,p)\), set
   \[
   u=\frac{a}{1-r},\qquad v=\frac{r-p+a}{r},\qquad
   F(r,a)=r(1-r)(v-u)\log_2\frac{v(1-u)}{u(1-v)},\qquad
   \ell=R-1+h_2(r).
   \]
   For any \(0<\gamma<1\) with \(K(\gamma)<\ell\),
   \[
   E_u(\operatorname{BSC}(p),R)\le (1-\gamma)F(r,a)-\ell+K(\gamma).
   \]
   The infimum of this bound is strictly below the minimum of \(F(r,a)-\ell\) over \(r\in[r_0,1/2]\), \(a\in(0,p)\), the binary symmetric auxiliary family of the 2026 converse.

3. **[proved]** For \(p=1/10\) and \(R=C/2\), Claim 2 gives \(E_u<0.388\) nats per use. The 2026 paper reports its corresponding bound as \(0.3947\) nats per use.

4. **[proved]** Let \(W\) be any finite DMC, \(C_{0u}(W)\) its capacity with zero undetected error and vanishing maximal erasure probability, and \(\Delta\) the support margin in the preceding vanishing-noise attempt. For each \(R>0\),
   \[
   \lim_{k\to\infty}\Delta(W^{\otimes k},kR)=
   \begin{cases}
   1-R/C_{0u}(W),&R<C_{0u}(W),\\
   0,&R\ge C_{0u}(W).
   \end{cases}
   \]
   Here Hamming distance counts differing **groups** of \(k\) outputs as one. At a fixed \(k\), an \(M\)-message zero-undetected inner code with maximal erasure at most \(\epsilon\), \(M\ge2\), gives
   \[
   \Delta(W^{\otimes k},kR)\ge \max\{0,1-(kR+1)/\log_2 M-\epsilon\}.
   \]

## Details

### Conditional lists and the divergence graph

Consider a sequence of length-\(n\) codes of asymptotic rate \(R\), maximal total error tending to zero, and maximal undetected-error exponent with liminf at least \(E\). The frozen achievability predicate supplies such a sequence by diagonalizing its tolerance parameter. Upper bounds on \(E\) therefore hold for the frozen exponent. The argument also applies to real rates in the mathematical model.

Put the uniform prior on messages. Couple the true output to an auxiliary finite output \(Z^n\) by a memoryless channel while preserving the original \(Y^n\) marginal. A genie state consists of \(z^n\) and a statistic of the transmitted codeword. In each construction below the posterior message is uniform on a list of size \(L\). Given the message and genie state, the true output law \(P_j\) is product. For a fixed state, the \(P_j\) have common support and a constant \(b<\infty\), independent of \(n\) and the state, bounds the absolute per-coordinate log ratios on that support.

Denote the disjoint original decoder regions by \(B_j\). The conditional average total error is \(L^{-1}\sum_j(1-P_j(B_j))\). Its unconditional expectation tends to zero. Thus with probability \(1-o(1)\) this conditional average is at most \(1/4\), and at least \(G\ge L/2\) members satisfy \(P_j(B_j)\ge1/2\). In that sublist put an edge between \(i,j\) if the symmetrized product divergence is at most \(n\tau\). Then one direction, say \(D(P_j\|P_i)\), is at most \(n\tau\). Under \(P_j\) the log likelihood ratio has variance at most \(nb^2\). Chebyshev gives probability at most \(1/4\) above \(n\tau+2b\sqrt n\), with the deterministic ratio giving the same conclusion when \(b=0\). Intersection with \(B_j\) and a change of measure give
\[
P_i(B_j)\ge\tfrac14\,2^{-n\tau-2b\sqrt n}.
\]
Every edge supplies one directed term of this kind. For fixed \(i\) the terms use disjoint \(B_j\), \(j\ne i\).

If every independent set has size at most \(A\), the graph has at least \(\frac G2(G/A-1)\) edges. Choosing vertices earlier than all their neighbors in a uniformly random ordering gives an independent set of expected size \(\sum_j(1+\deg j)^{-1}\), which is at least \(G/(1+2|\mathcal E|/G)\) by convexity. Thus the conditional average undetected error, with denominator \(L\), is at least
\[
\frac{G}{8L}(G/A-1)\,2^{-n\tau-2b\sqrt n}.
\]
If typical genie states have \(L\ge 2^{n(\ell-o(1))}\), \(A\le 2^{n(\alpha+o(1))}\), and \(\ell>\alpha\), integration over those states with conditional total error at most \(1/4\) gives \(E\le \tau-\ell+\alpha\). The same conclusion holds if the threshold varies with the state and tends uniformly to \(\tau\) there. The maximal undetected error is at least its unconditional average.

### 1. Reveal-or-erase auxiliary and squared Euclidean geometry

First keep a largest constant-composition subcode. The rate loss is \(O(\log n/n)\), and replacing decoder outputs for discarded messages by erasures leaves the retained messages' total error unchanged and can only decrease their undetected error. Pass to a subsequence on which the composition tends to \(Q\). Fix \(f\in(0,1)\). Independently at each coordinate, \(Z\) reveals \(Y\) with probability \(f\) and equals a fresh erasure symbol otherwise. Its information with the input under \(Q\) is \(I_Q(X;Z)=fI(Q;W)\le fC\). Use the joint type of \((x^n,z^n)\) as the genie statistic. The auxiliary likelihood depends only on the joint type, so the posterior is uniform on the list.

The empirical joint type concentrates about \(Q(x)P(z\mid x)\) since each codeword has the common composition and the auxiliary law is memoryless. For small fixed \(\eta>0\), with probability tending to one a pair belongs to a typical neighborhood where \(P(z^n\mid x^n)\le 2^{-n(H(Z\mid X)-\eta)}\) and the possible \(z^n\)'s number at most \(\operatorname{poly}(n)2^{n(H(Z)+\eta)}\). Entropies refer to \(Q(x)P(z\mid x)\). Sum these likelihoods over typical \(z^n\), their polynomially many joint types, and lists with fewer than \(2^{n(R-I_Q(X;Z)-4\eta)}\) words, dividing by the subcode size \(2^{n(R-o(1))}\). The result tends to zero. Hence \(\ell=R-I_Q(X;Z)\) is the asymptotic lower exponent in the graph argument, using arbitrarily small tolerances. The number \(m\) of erased coordinates has \(m/n\to 1-f\) on typical states as tolerances tend to zero.

Conditional on the state and message, each revealed \(Y\) is fixed and each erased \(Y\) has its original channel row. Every list member has a common composition \(\widetilde Q\) on the erased coordinates. On each such coordinate, embed the input as \(\phi(x)-\sum_{x'}\widetilde Q(x')\phi(x')\) and concatenate. The vectors have common squared norm \(\frac m2\sum_{x,x'}\widetilde Q(x)\widetilde Q(x')s_W(x,x')\le m\mathcal F_W/2\). Their squared Euclidean distances are exactly the symmetrized conditional divergences. Use graph threshold \(n\tau=m\mathcal F_W(1-\gamma)\). If the norm is positive, any independent set, after normalization, is a spherical code in dimension \(md\) with inner products below \(\gamma\). If the norm is zero, the graph is complete. The spherical bound gives \(\alpha=(1-f)dK(\gamma)\).

Whenever \(R-fC>(1-f)dK(\gamma)\), the graph argument proves
\[
E\le (1-f)\mathcal F_W(1-\gamma)-(R-fC)+(1-f)dK(\gamma).
\]
Taking \(f\uparrow (R-dK(\gamma))/(C-dK(\gamma))\) proves the bound. Choose \(\gamma\) small enough that \(dK(\gamma)<\min(R,C\gamma)\) for strict improvement. The ratio to the previous straight line is then \(C(1-\gamma)/(C-dK(\gamma))<1\), and \(\mathcal F_W>0\) for \(C>0\).

Every binary-input channel in scope has the embedding by placing its two symbols at distance \(\sqrt{s_W(0,1)}\). For a positive \(q\)-ary symmetric DMC the divergence is constant on distinct input pairs, so use a scaled regular simplex. Product channels of this class use concatenated component embeddings, since symmetrized KL adds under products.

### 2. Binary symmetric auxiliary

Use a symmetric joint channel whose row, in the order of \(Y\)-flip and \(Z\)-flip pairs \((0,0),(0,1),(1,0),(1,1)\), is
\[
(1-r-a,\ r-p+a,\ a,\ p-a).
\]
All entries are positive. The marginals are BSCs of crossovers \(p\) and \(r\), respectively. Use \(k=d_H(x^n,z^n)\) as the genie statistic. Conditional likelihoods of \(z^n\) are equal on each list, and \(\widehat r=k/n\) tends in probability to \(r\) for any codeword. The preceding list count applies directly with \(2^n\) possible \(z^n\)'s, \(n+1\) statistics \(k\), and \(P(z^n\mid x^n)\le 2^{-n(h_2(r)-\eta)}\) for typical \(k\). It gives \(\ell=R-1+h_2(r)\) without restricting the original composition.

When \(Z=0\), the two probabilities of \(Y=1\) are \(u,v\) from the claim. For \(Z=1\) they are complemented and exchanged. The symmetrized divergence across distinct inputs is a constant \(J=\frac12(v-u)\log_2(v(1-u)/(u(1-v)))\) at either \(Z\), so the conditional product divergence is \(J d_H(x_i,x_j)\). Translate the binary vectors by XOR with \(z^n\), and center each coordinate by \(\widehat r\). The resulting vectors have squared norm \(n\widehat r(1-\widehat r)\) and squared distances \(d_H(x_i,x_j)\). Use threshold \(2n\widehat r(1-\widehat r)(1-\gamma)J\), with limiting \(\tau=(1-\gamma)F(r,a)\). Independent sets normalize to spherical codes in dimension \(n\) with pairwise dot products below \(\gamma\). This gives \(\alpha=K(\gamma)\).

Equation (12) of the 2026 converse in this family reduces to \(F(r,a)-\ell\). The uniform input is the maximizing type by binary symmetry and concavity of the fixed-auxiliary expression in the input law. Its posterior input probabilities given either \(Z\) are \(r,1-r\). The conditional average divergence term equals \(2r(1-r)J\), and its information term is \(-\ell\). At \(r=r_0\) one takes the limit from \(r>r_0\).

The minimum of the old expression is attained for some \(a\in(0,p)\) since \(F(r,a)\to+\infty\) uniformly for \(r\in[r_0,1/2]\) as \(a\to0\) or \(a\to p\). Indeed \(v-u\ge 1-p/r_0>0\) for \(r\le1/2\), \(u\to0\) uniformly at the first endpoint, and \(1-v\to0\) uniformly at the second. For a minimizer with \(r>r_0\), choose \(\gamma\) small so \(K(\gamma)<\min(\ell,\gamma F)\). For a minimizer with \(r=r_0\), keep \(a\) fixed and choose \(r=r_0+\varepsilon\) and \(\gamma=\varepsilon^{2/3}\). Then \(F(r,a)-F(r_0,a)=O(\varepsilon)\), \(\ell=\Theta(\varepsilon)\), and \(K(\gamma)=o(\varepsilon)\). The improvement of order \(F(r_0,a)\varepsilon^{2/3}\) outweighs the changes of order \(\varepsilon\), with \(K(\gamma)<\ell\) for all sufficiently small \(\varepsilon\).

### 3. Exact numerical check

Take \(r=21/100\), \(a=47/2000\), \(\gamma=47/1000\). Here all logs are natural, so \(F\), \(\ell\) and \(K\) are in nats in both the feasibility and the bound. The coefficient \(t=\sqrt{1-\gamma^2}\) exceeds \(0.998894\) exactly. The spherical expression decreases in \(t\), since it is \((1+b)\ln(1+b)-b\ln b\) with \(b=(1-t)/(2t)\), increasing in \(b\). Evaluate an upper bound at the rational lower bound for \(t\).

~~~python
from fractions import Fraction as Q

def unit_log(x, terms=24):
    assert 1 <= x <= 2
    ratio = (x - 1) / (x + 1)
    lower = 2 * sum(ratio**j / j for j in range(1, 2 * terms, 2))
    j = 2 * terms + 1
    upper = lower + 2 * ratio**j / (j * (1 - ratio**2))
    return lower, upper

def logarithm(x):
    assert x > 0
    if x < 1:
        lo, hi = logarithm(1 / x)
        return -hi, -lo
    exponent = 0
    while x > 2:
        x /= 2
        exponent += 1
    lo, hi = unit_log(x)
    two_lo, two_hi = unit_log(Q(2))
    return lo + exponent * two_lo, hi + exponent * two_hi

def entropy(x):
    x_lo, x_hi = logarithm(x)
    y_lo, y_hi = logarithm(1 - x)
    return -x * x_hi - (1 - x) * y_hi, -x * x_lo - (1 - x) * y_lo

p, r, a, gamma = Q(1, 10), Q(21, 100), Q(47, 2000), Q(47, 1000)
u, v = a / (1 - r), (r - p + a) / r
f_hi = r * (1 - r) * (v - u) * logarithm(v * (1 - u) / (u * (1 - v)))[1]
ell_lo = entropy(r)[0] - (logarithm(Q(2))[1] + entropy(p)[1]) / 2
t_lo = Q(998894, 1000000)
assert t_lo**2 < 1 - gamma**2
k_hi = (1 + t_lo) / (2 * t_lo) * entropy((1 - t_lo) / (1 + t_lo))[1]
assert ell_lo > k_hi
assert (1 - gamma) * f_hi - ell_lo + k_hi < Q(97, 250)
~~~

The interval is from the nonnegative odd-power expansion for \(\ln x\) on \([1,2]\), bounding the omitted denominators by the first omitted denominator and summing the geometric tail. This establishes a feasible point and a rigorous upper bound.

### 4. Support-margin regularization

Blocking and unblocking give \(C_{0u}(W^{\otimes k})=kC_{0u}(W)\). In the direction from \(W^{\otimes k}\) to \(W\), unused positions at lengths not divisible by \(k\) are assigned a fixed padding input and ignored by the decoder. An arbitrary positive rate slack absorbs padding and truncation of the message count. In the other direction, codes on \(W\) are available at all lengths, hence at multiples of \(k\). The puncturing argument of the preceding vanishing-noise attempt gives the claimed upper bound for each \(k\) and gives \(\Delta=0\) when \(R\ge C_{0u}(W)\).

For the lower bound at fixed \(k\), treat the inner code's \(M\) messages as symbols in an outer code of length \(b\). Fix \(\epsilon<\zeta<\delta<1\) with \(kR <(1-\delta)\log_2 M-1\). A greedy outer code of distance greater than \(b\delta\) covers the \(M^b\) words by balls of radius \(\lfloor b\delta\rfloor\). Each ball has size at most \(2^b M^{b\delta}\). The outer code therefore has enough messages at the required rate for all large \(b\).

Given any transmitted codeword, the inner erasures in different groups are independent with means at most \(\epsilon\). Their fraction is at most \(\zeta\) with probability tending to one, uniformly over codewords by the bounded-variance estimate. On this event, each competing outer word differs in more than \(b(\delta-\zeta)\) positions in which the inner decoder made a correct decision. Each corresponding output group is outside the competing inner word's support, since the inner code has zero undetected error. In the Hamming distance of group symbols, the distance from the full output to the competing support is therefore greater than \(b(\delta-\zeta)\). Truncation to the exact outer message count preserves this event. Let \(\delta\) approach \(1-(kR+1)/\log_2 M\) from below and \(\zeta\) approach \(\epsilon\) from above to obtain the finite-\(k\) assertion. If the displayed choices do not exist, the asserted lower bound is zero.

For \(R<C_{0u}(W)\), choose \(R<R_1<C_{0u}(W)\). For all sufficiently large \(k\) there is an inner code with \(\log_2 M\ge kR_1\) and \(\epsilon_k\to0\). The finite-\(k\) lower bound gives a liminf of at least \(1-R/R_1\). Sending \(R_1\uparrow C_{0u}(W)\) proves equality with the puncturing upper bound. This proof uses the same inner/outer construction as the positivity direction of the preceding attempt. The new parameter choice measures distance in groups and keeps the outer alphabet exponential in \(k\), so the singleton line is attained in the limit.

## Verification

The arguments use a strict list-size versus packing-rate inequality before taking the limit in Claim 1 or approaching the boundary in Claim 2. The exact-arithmetic script ran successfully and gives an upper endpoint below 0.387074 nats. Catalog and statement-lock checks passed. These are mathematical converses for the frozen maximal-error model. The numerical example at \(R=C/2\) uses the mathematical model at real interior rates.

## Dead ends

Exact rational finite-block optimization determines each block's best error tradeoff at a specified rational tolerance. The frozen definition quantifies over every sufficiently large blocklength at each tolerance. This leaves an effective asymptotic cutoff unaccounted for. Rate continuity controls the dependence on rate and leaves the blocklength cutoff undetermined. Concatenating an inner erasure code with a positive-rate outer code changes the exponent by the fraction of inner blocks needed to cross the outer decoder's error-and-erasure threshold. This leaves the propagation of finite-block exponent certificates to the frozen all-length quantifier unresolved.

The packing estimate is a converse. Matching achievable estimates at arbitrary positive rational matrices remain open. The binary symmetric improvement leaves the optimum over all auxiliary channels unresolved. Claim 4 does not supply an effective blocklength bound for its inner codes and therefore leaves uniform computability unresolved.

## References

- Earlier attempts consulted: 2026-12-02-codex-cat-finite.md, 2026-12-02-codex-open-entropy.md, 2026-12-02-codex-scheduled.md, and 2026-12-03-codex-wave-undetected.md.
- Forney, “Exponential Error Bounds for Erasure, List, and Decision Feedback Schemes,” IEEE Trans. Inf. Theory, 1968. The bibliographic record and the erasure-bound comparisons in later accessible primary papers were consulted. [Original article](https://doi.org/10.1109/TIT.1968.1054129)
- Csiszár and Körner, *Information Theory: Coding Theorems for Discrete Memoryless Systems*, 2nd ed., 2011, Chapter 10. The publisher record and its use in the accessible comparison sources were consulted. [Publisher edition](https://www.cambridge.org/core/books/information-theory/A441D8792B877693D6F91E8D61B53F42)
- Telatar, MIT PhD thesis, 1992. [MIT thesis record](https://dspace.mit.edu/handle/1721.1/13237)
- Somekh-Baruch and Merhav, “Exact Random Coding Exponents for Erasure Decoding,” IEEE Trans. Inf. Theory, 2011. [Author's copy](https://www.ee.technion.ac.il/people/merhav/papers/p123.pdf)
- Moeini, Dalai and Guillén i Fàbregas, “An Upper Bound to the Undetected Error Exponent with Erasure Decoding at Positive Rates,” arXiv v1, 2026, conditional lists, (12), and binary examples. [Author version](https://arxiv.org/html/2610.15420v1)
- Kabatiansky and Levenshtein, “On Bounds for Packings on a Sphere and in Space,” Problemy Peredachi Informatsii 14(1), 1978, Theorem 4. The equivalent entropy expression appears in Cohn and Zhao, “Sphere Packing Bounds via Spherical Codes,” equation (2.6). [Original packing paper](https://www.mathnet.ru/eng/ppi1518), [Cohn and Zhao](https://arxiv.org/abs/1212.5966)

For novelty I checked the previous divergence-graph attempt, the conditional-list and straight-line results in Moeini–Dalai–Guillén i Fàbregas, and searched for “undetected error exponent erasure decoding spherical code,” “erasure decoding exponent KL divergence packing,” and “undetected error exponent Telatar straight-line bound.” The previous divergence graph works on unconditioned codewords. The 2026 converse uses a pair-average divergence bound within its lists. I did not find the conditional packing refinement that yields the strict improvements above.

For Claim 4 I also checked the earlier vanishing-noise attempt and the erasure metric formulation in Csiszár and Narayan, *Channel Capacity for a Given Decoding Metric*, IEEE Trans. Inf. Theory, 1995. The former proves positivity and the puncturing upper bound for a fixed alphabet, and the latter studies the underlying zero-undetected-error capacity. I found no statement there about the saturation of the support-margin bound under grouping. [Authors' copy](https://user.eng.umd.edu/~prakash/Csiszar%20%26%20Narayan-IT%201995.pdf)
