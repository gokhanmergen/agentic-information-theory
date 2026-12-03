---
problem: insertion-deletion-channel
date: 2026-12-03
attempter: codex-attack-ids
model: gpt-6.2-sol
type: new-bound
status: unverified
---

## Summary

In the high-replacement regime, Gallager’s binary insertion–deletion capacity is at most $(1/(4\ln2)+o(1))q^2/\rho$, where $q$ is the unchanged-symbol probability and $\rho$ the nondeletion probability. The remainder is uniform in $\rho$. This improves the quadratic upper coefficient in [the previous high-noise attempt](2026-12-02-codex-sync.md). I also determine the exact leading mutual information of the insertion-only finite-block converse at each fixed positive limiting expected count of unchanged symbols.

## Approach

I looked for a direct comparison to a convex combination by postprocessing. The obstruction is that, once the outputs are concatenated, a receiver cannot independently act on each original one- or two-bit emission. I used the overlap calculation from the previous attempt to sharpen the capacity bound near the zero-capacity edge. In the rare-signal block experiment, overlap of two or more positions is lower order. The contribution of a single position depends on the unknown rank of the unchanged bit and has a computable parity correction.

## Claims

1. **[proved]** For the insertion-only channel, write $F_n(u)$ for maximum block mutual information in bits when each input bit is unchanged with probability $u$ and otherwise replaced by two independent fair bits. If $u=u_n$ and $nu_n\to a\in(0,\infty)$, then for $K\sim\operatorname{Pois}(a)$,
   $$
   \lim_{n\to\infty} nF_n(u_n)
   =\frac{1}{4\ln2}\mathbb E\left[K^2\left(1+\frac{1}{2K-1}\right)\mathbf1_{\{K\ge1\}}\right].
   $$
   The uniform prior on the two constant words attains this leading term for every fixed $a$.

2. **[proved]** Put $\rho=1-p_d>0$, $q=1-p_d-p_i$ and $u=q/\rho$. Uniformly in $\rho$ as $u\downarrow0$,
   $$
   \limsup_{u\downarrow0}\ \sup_{0<\rho\le1}
      \frac{C_{\rm IDS}(1-\rho,\rho(1-u))}{\rho u^2}
      \le \frac{1}{4\ln2}.
   $$
   In the notation of [the marked Poisson waveform limit](2026-12-02-codex-open-entropy.md), $\limsup_{u\downarrow0}L(u)/u^2\le1/(4\ln2)$ as well.

3. **[proved]** The frozen joint-convexity statement implies the frozen deletion-only convexity statement. On the slice $p_i=0$, the exact likelihoods agree for all real deletion parameters. Outputs beyond the shorter deletion alphabet contribute zero to both entropies. This proves the block mutual information equality and lets the suprema and infima coincide.

## Details

### Conditional block experiment

Use sign-valued bits. In the insertion-only channel the count $k$ of unchanged bits is identified by the output length $2n-k$. Conditional on this count, the input locations $P_1<\cdots<P_k$ of those bits form a uniform $k$-subset of $\{1,\ldots,n\}$. The corresponding output locations are $S=\{2P_j-j:1\le j\le k\}$. Write $p_t=\Pr(t\in S)$, let $Q_k$ be uniform on output words of length $2n-k$, and denote the conditional output density at input $x$ by $f_x$. If the alignment is fixed, the density is
$$
\prod_{j=1}^k(1+x_{P_j}y_{2P_j-j}).
$$
Expanding and averaging gives $f_x=1+L_x+H_x$ on the output cube, where $L_x$ is its degree-one Walsh part and $H_x$ has degrees at least two. The coefficient of $y_t$ has absolute value at most $p_t$, with equality for a constant input word. Thus $\|L_x\|_{L^2(Q_k)}^2\le\sum_t p_t^2$ and $\|L_x\|_\infty\le k$.

For two independent alignments with $I=|S\cap S'|$, the sum of products of matching Walsh coefficients of degree at least two has absolute value at most $2^I-1-I$. For fixed distinct $t,t'$, assigning ranks to both positions gives at most $k^2$ possible pairs of distinct input positions. Any prescribed pair of distinct input positions is in a uniform $k$-subset with probability $k(k-1)/(n(n-1))$. Hence, conditioning on $S$ and summing over its pairs, $\Pr(I\ge2)\le \binom{k}{2}k^4/(n(n-1))$. Orthogonality now gives $\|H_x\|_2^2=O_k(n^{-2})$ uniformly in $x$. We have $\|H_x\|_\infty\le2^k+1+k$ from the density and degree-one bounds.

For any fixed $k$, $\max_t p_t\le k^2/n$ because there are at most $k$ possible input positions for an output position, and $\sum_t p_t=k$. The fourth moment of a linear combination of independent fair signs is at most three times its variance squared. It follows that $\mathbb E_{Q_k}|L_x|^3=O_k(n^{-3/2})$, and the sup-norm bound and $L^2$ bound on $H_x$ give $\mathbb E_{Q_k}|H_x|^3=O_k(n^{-2})$. The scalar function $(1+s)\ln(1+s)-s-s^2/2$ has magnitude at most a constant times $|s|^3$ on $s\ge-1$, with $0\ln0=0$. This follows by Taylor expansion at zero and boundedness of the ratio on the remaining domain. Since $\mathbb E_{Q_k}(f_x-1)=0$, we obtain
$$
D_2(f_xQ_k\|Q_k)=\frac{\|L_x\|_2^2}{2\ln2}+O_k(n^{-3/2}).
$$
For any prior on words, its conditional mutual information is the average of the left-hand side minus the divergence from $Q_k$ of the averaged output density. This is at most $\sum_t p_t^2/(2\ln2)+O_k(n^{-3/2})$. Under the equally weighted two-constant-word prior, the degree-one terms cancel in the averaged density and the mean of $\|L_x\|_2^2$ is exactly $\sum_t p_t^2$. The divergence of the averaged density is $O_k(n^{-2})$ by the chi-square bound on its higher-order terms. The same two words therefore attain the leading expression for every fixed $k$.

### Exact parity term and Poisson averaging

For fixed $j,k$ and $1\le s\le n$, the probability that $P_j=s$ is
$$
\frac{\binom{s-1}{j-1}\binom{n-s}{k-j}}{\binom nk}.
$$
Multiplying by $n$, this converges uniformly in $s$ to the polynomial
$g_{j,k}(s/n)=k\binom{k-1}{j-1}(s/n)^{j-1}(1-s/n)^{k-j}$, by the falling-factorial formulas for the fixed degrees. At output index $t$, a contributing rank must satisfy $j\equiv t\pmod 2$, and its input index is $(t+j)/2$. Thus the limiting value of $np_t$ is the sum of the corresponding rank polynomials at $z=t/(2n)$. The extension to indices near either endpoint is immaterial to the Riemann sum, since there are only $O_k(1)$ indices where $(t+j)/2$ could be out of range. The parity sums are
$$
\sum_{j\ {\rm odd}}g_{j,k}(z)=\tfrac{k}{2}[1+(1-2z)^{k-1}],\qquad
\sum_{j\ {\rm even}}g_{j,k}(z)=\tfrac{k}{2}[1-(1-2z)^{k-1}].
$$
Squaring the two sums and integrating on $[0,1]$, one for each parity grid of spacing $1/n$, yields
$$
\lim_{n\to\infty}n\sum_t p_t^2=\frac{k^2}{2}\left(1+\frac{1}{2k-1}\right)
\quad (k\ge1).
$$
For $k=0$ there is no term. To justify averaging over $k$, the earlier two-alignment estimate gives $nD_2(f_xQ_k\|Q_k)\le 2^k k^3/\ln2$ for every $n,x$, since $\Pr(I\ge1)\le k^3/n$. If $nu_n\to a$, the binomial probability at $k$ is at most $(a+1)^k/k!$ for all sufficiently large $n$. These bounds give a summable majorant. The binomial count converges to Poisson, independent of the prior, and is observed through output length. Averaging both the arbitrary-prior upper bound and the constant-word-prior lower bound proves Claim 1.

### Capacity upper bound

Let $C_{\rm ins}(u)=\inf_n F_n(u)/n$. For fixed $a>0$, choose $n=\lfloor a/u\rfloor$ and apply Claim 1. Then
$$
\limsup_{u\downarrow0}\frac{C_{\rm ins}(u)}{u^2}
\le \frac{1}{4\ln2}\frac{\mathbb E[K^2+K^2\mathbf1_{\{K\ge1\}}/(2K-1)]}{a^2}
\le\frac{1+2/a}{4\ln2}.
$$
The last inequality uses $\mathbb E K^2=a^2+a$ and $k^2/(2k-1)\le k$ for $k\ge1$. Let $a\to\infty$ after taking the $\limsup$. The deletion-mask comparison proved in [the earlier high-noise attempt](2026-12-02-codex-sync.md) gives $C_{\rm IDS}(1-\rho,\rho(1-u))\le \rho C_{\rm ins}(u)$ for every $\rho>0$. This proves the uniform bound and passes immediately to the radial limit $L(u)$.

## Verification

[DeletionSlice.lean](lean/DeletionSlice.lean) discharges the formal implication sketched in the [provenance survey](2026-11-28-claude-opus-5-5-provenance-survey.md). The module passed `lake env lean` and `leanchecker` replay against the unchanged frozen statements and depends only on `propext`, `Classical.choice` and `Quot.sound`. It is a reduction and does not discharge either convexity statement.

I used the exact Gallager replacement law in the frozen Lean definition and checked Rahmati–Duman’s 2013 journal article and Tegin–Duman’s Gallager expansion (Theorem 13 of the author version). The latter expands around small *replacement* probability. I searched “Gallager insertion channel high insertion capacity coefficient 1/(4 ln 2),” “Gallager high insertion probability upper bound two random bits,” and “Gallager replacement capacity quadratic.” I found the prior repository estimate $C_{\rm ins}(u)\le 88e u^2/\ln2$ and no sharp coefficient for this finite-block limit in these sources. The asymptotic upper constant proved here is about 957 times smaller than that earlier explicit coefficient. The proof is analytic and has not been formalized in Lean.

## Dead Ends

The parity computation determines the asymptotic coefficient in this order of block and rare-signal limits. Turning the constant-word experiment into a rate lower bound by concatenation would require removing revealed output boundaries. With $nu\to a$, the block information is of order $1/n$ while the length entropy converges to a positive Poisson entropy, so the length-entropy subtraction used in the previous attempt gives no lower bound. The exact capacity coefficient and the joint convexity inequality remain open.

## References

- M. Rahmati and T. M. Duman, “Bounds on the Capacity of Random Insertion and Deletion-Additive Noise Channels,” *IEEE Trans. Inf. Theory*, 2013. [Published copy](https://yoksis.bilkent.edu.tr/pdf/files/10.1109-TIT.2013.2262019.pdf).
- B. Tegin and T. M. Duman, “Capacity Approximations for Insertion Channels With Small Insertion Probabilities,” *IEEE Trans. Inf. Theory*, 2026. [Author version](https://arxiv.org/abs/2411.14771).
- [Previous uniform high-noise bounds](2026-12-02-codex-sync.md).
- [Previous marked Poisson waveform reduction](2026-12-02-codex-open-entropy.md).
