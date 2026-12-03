---
problem: four-source-entropy-characterization
date: 2026-12-03
attempter: codex-attack-four-source
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

The region changes by exactly one input-entropy interval under any refinement of the encoder's source that preserves the observation channels. An explicit continuity estimate then reduces the signed support computability question to uniform inputs of power-of-two size with positive rational observation kernels and conditional independence. A one-shot binning bound also identifies the simultaneous maximum of all three output conditional entropies at each fixed input entropy. It extends the previous exact erasure polytope to arbitrary sources observed through erasures of a common deterministic statistic.

## Approach

The same signed objective can first be optimized over stochastic auxiliaries at any finite blocklength. A deterministic covering construction realizes their entropy vectors in the asymptotic region. This permits couplings to transfer points in both directions across nearby source laws. Random binning controls the entropy coordinate contributed by a refinement and realizes the simultaneous upper output boundary.

## Claims

1. **[proved]** If $U-X^m-(Y_1^m,Y_2^m,Y_3^m)$ for a finite $U$, then the four entropies conditioned on $U$, each divided by $m$, give a point in $\mathcal E(P)$.
2. **[proved]** Suppose $X$ is a deterministic function of $A$ and $A-X-(Y_1,Y_2,Y_3)$. Writing $P'$ for the source with encoder input $A$ and $e_0=(1,0,0,0)$, one has
   $$
   \mathcal E(P')=\mathcal E(P)+[0,H(A\mid X)]e_0,\qquad
   s_{P'}(w)=s_P(w)+H(A\mid X)\max(w_0,0).
   $$
3. **[proved]** For laws $P,Q$ on the same four alphabets, put $\delta=\mathrm{TV}(P,Q)$ and set $k_0=|\mathcal X|$, $k_j=|\mathcal Y_j|$. For $k\ge2$ let $b_k(z)=h_2(a)+a\log_2(k-1)$ where $a=\min\{z,1-1/k\}$, and let $b_1(z)=0$. Every point in either region has a point in the other with coordinate deviations at most $b_{k_0}(\delta)$ and $b_{k_j}(3\delta)$. In particular,
   $$
   |s_P(w)-s_Q(w)|\le |w_0|b_{k_0}(\delta)+\sum_{j=1}^3 |w_j|b_{k_j}(3\delta).
   $$
   Rational signed support values are uniformly computable to arbitrary precision if and only if they are uniformly computable for rational sources with uniform input of cardinality a power of two and strictly positive, conditionally independent observation channels.
4. **[proved]** At every fixed $v_0=H(X)-R$ with $0\le R\le H(X)$ there is a simultaneous coordinatewise maximum of the output coordinates. It is
   $$
   v_j=H(Y_j)+\min\{R,H(X\mid Y_j)\}-R,\qquad 1\le j\le3.
   $$
   Consequently all directions with $w_1,w_2,w_3\ge0$ and arbitrary $w_0$ are optimized over only the breakpoints $R\in\{0,H(X),H(X\mid Y_1),H(X\mid Y_2),H(X\mid Y_3)\}$.
5. **[proved]** Suppose each $Y_j$ reveals the same deterministic statistic $S=d(X)$ with probability $t_j$, and otherwise outputs a distinguished erasure. The mask in each marginal is independent of $X$. The entire region is the Minkowski sum of $[0,H(X\mid S)]e_0$ and the convex hull of
   $$
   (rH(S),\ h_2(t_1)+H(S)\min(t_1,r),\
   h_2(t_2)+H(S)\min(t_2,r),\
   h_2(t_3)+H(S)\min(t_3,r)),\qquad r\in\{0,t_1,t_2,t_3,1\}.
   $$
   Thus signed support values in this case require at most five evaluations and the single explicit input-coordinate correction from Claim 2.

## Details

### 1. Stochastic auxiliary realization

Take $m=1$ first and fix finite $U-X-(Y_1,Y_2,Y_3)$. For a vanishing typicality tolerance, use a deterministic codebook of at most $2^{N(I(X;U)+o(1))}$ sequences on the $U$ alphabet, and let $F$ give the index of the first jointly typical codeword for $X^N$ (using a default index on failure). The covering lemma with an independently $P_U^{\otimes N}$ sampled codebook yields a sequence of such codebooks whose probability of failure tends to zero. In detail, for each sufficiently typical $x^N$, one draw is jointly typical with probability at least $2^{-N(I(X;U)+o(1))}$ by conditional type counting. Taking the rate excess larger than this error term makes the failure probability tend to zero. Choosing a sequence of fixed tolerances and then taking a diagonal gives the stated $o(1)$ rate excess.

The chosen $u^N$ is deterministic given $X^N$. Conditional on a jointly typical $(x^N,u^N)$, the observation sequences are drawn coordinatewise from $P_{Y_1,Y_2,Y_3\mid X}$. The triple type concentrates around its mean conditional on $(x^N,u^N)$, by bounded independent count variances. Thus both $(Y_j^N,u^N)$ and $(X^N,Y_j^N,u^N)$ are jointly typical with probability tending to one, simultaneously for all $j$. Conditional typical set size bounds now give
$$
\begin{split}
H(X^N\mid F)&\le N H(X\mid U)+o(N),\\
H(Y_j^N\mid F)&\le N H(Y_j\mid U)+o(N),\\
H(X^N\mid Y_j^N,F)&\le N H(X\mid Y_j,U)+o(N).
\end{split}
$$
For each estimate split off the typicality indicator. Its entropy is at most one bit and the failure term is bounded by the failure probability times the full log alphabet size. Also $H(X^N\mid F)\ge NH(X)-\log_2|\operatorname{range}F|\ge N H(X\mid U)-o(N)$. The identity
$$
H(Y_j^N\mid F)=NH(Y_j\mid X)+H(X^N\mid F)-H(X^N\mid Y_j^N,F)
$$
follows because $F$ is a function of $X^N$. It gives the matching lower bound for the output entropies, using $U-X-Y_j$. For general $m$, take a whole length-$m$ block as the source letter, use $N$ independent such letters, and normalize by $mN$.

### 2 and 4. Binning and exact refinement

For a finite pair $(D,V)$ and a positive integer $K$, assign each $d$ independently and uniformly to one of $K$ bins. Write $Q(d)=P_{D\mid V=v}(d)$. For a positive-mass $d$, conditional on its bin assignment, the expected total mass in that bin is $Q(d)+(1-Q(d))/K$. The convexity of $-\log_2$ gives
$$
\mathbb E_f H(f(D)\mid V) \ \ge\
\mathbb E_{D,V}\min\{\log_2 K,-\log_2 P(D\mid V)\}-1.
$$
Indeed, the expected negative logarithm is bounded below by the negative log of $Q(d)+1/K$, and this is at least $\min\{-\log_2 Q(d),\log_2 K\}-1$.

For $D=D_1^n,V=V_1^n$ from independent copies, the difference between $\min\{\log_2K,nH(D_1\mid V_1)\}$ and the right-hand expectation before subtracting one is at most $\sqrt n\,\sigma$, where $\sigma^2$ is the conditional surprisal variance under the joint one-letter law. This follows from the one-Lipschitz minimum function and Cauchy–Schwarz. Every deterministic $f$ has nonnegative deficit from $\min\{\log_2K,nH(D_1\mid V_1)\}$. For any fixed finite list of side observations, the same random assignments work in expectation for each. Some deterministic assignment therefore has every deficit bounded by the sum of the bounds $1+\sqrt n\,\sigma$ over the list. This includes constant observations.

Apply the lemma to $D_1=X$ with the three $Y_j$ and the constant observation, and take $K=\max(1,\lfloor 2^{nR}\rfloor)$. Then the normalized entropy of $F=f(X^n)$ converges to $R$ and its normalized entropy conditional on $Y_j^n$ converges to $\min(R,H(X\mid Y_j))$. This yields the vector in Claim 4 by the chain rule. The converse is $H(F\mid Y_j^n)\le\min\{H(F),nH(X\mid Y_j)\}$ for any deterministic encoder. It persists on taking closures. The weighted objective with nonnegative output weights is therefore achieved by this curve, and its affine pieces attain their maxima at the listed breakpoints.

For Claim 2, consider any refined deterministic encoder $F=f(A^n)$. Under the coarse law it is a stochastic auxiliary on $X^n$. Claim 1 places the normalized vector with first coordinate $H(X^n\mid F)/n$ in $\mathcal E(P)$. By the chain rule, replacing its first coordinate by $H(A^n\mid F)/n$ adds $H(A^n\mid X^n,F)/n\in[0,H(A\mid X)]$. The Minkowski sum is compact, proving inclusion for the entire closure.

For the reverse inclusion, take any coarse finite-block encoder point and repeat its encoder on independent blocks, collecting the indices as $G$. This preserves its normalized entropy vector and lets the new blocklength $n$ tend to infinity. For any $0\le R\le H(A\mid X)$ use the binning lemma on $A^n$ with observation $X^n$ at rate $R$. The resulting deterministic index $F$ satisfies $H(F\mid X^n)=nR+o(n)$ and $I(F;X^n)=o(n)$. Since $F-X^n-(G,Y_j^n)$, adjoining $F$ to $G$ reduces any coarse conditional entropy by at most $I(F;X^n)$, by the chain rule and data processing. The extra first-coordinate entropy then converges to $H(A\mid X)-R$, since
$$
H(A^n\mid X^n,G,F)=nH(A\mid X)-H(F\mid X^n).
$$
Every amount in the interval is achieved for every coarse finite-block point, and closure proves the equality. The support identity follows by optimizing the two terms independently.

### 3. Coupling and effective reduction

Couple the source inputs $X,\widetilde X$ maximally, with mismatch probability $d=\mathrm{TV}(P_X,Q_X)\le\delta$. Conditional on inputs $(x,\tilde x)$, take output vectors with respective marginals $P_{\mathbf Y\mid x}$ and $Q_{\mathbf Y\mid\tilde x}$, with a maximal coupling when $x=\tilde x$. This construction gives both cross Markov chains $X-\widetilde X-\widetilde{\mathbf Y}$ and $\widetilde X-X-\mathbf Y$. If $a=P_X(x)$, $b=Q_X(x)$ and $p,q$ are the two conditional output laws at a matched input, then
$$
\min(a,b)\mathrm{TV}(p,q)\le \tfrac12\|ap-bq\|_1+\tfrac12|a-b|.
$$
This follows by adding and subtracting the common-mass vector in the norm. Summing over the matched part gives total output vector mismatch at most $d+\delta+d\le3\delta$, and bounds each output marginal mismatch by the same amount.

Repeat the coupling independently $n$ times. Any deterministic index on the first input block is a finite stochastic auxiliary on the second input block with its original observation channels. Claim 1 applies. For any paired coordinate blocks $B^n,\widetilde B^n$, the chain rule bounds the absolute difference of their conditional entropies given the common index by the maximum of $H(B^n\mid\widetilde B^n),H(\widetilde B^n\mid B^n)$. Each of these is at most $n b_k(\eta)$ if the one-letter mismatch is at most $\eta$. Split on the mismatch indicator in the one-letter conditional entropy and use its entropy bound $h_2(e)+e\log_2(k-1)$ at actual mismatch $e$. The maximum over $e\le \eta$ is $b_k(\eta)$. Swapping the laws gives the other direction, and compactness passes both approximations to the closures. The bound for signed supports follows.

For the reduction, the region depends only on the three pairs $(X,Y_j)$, since every finite-block point is determined by those marginal product laws. Replace the original channel by their conditional product. Approximate $P_X$ by a dyadic law and mix every observation kernel with a small positive rational multiple of the uniform law on its output. Within one letter the total variation error is bounded by the input law error plus the three mixing weights, by first coupling the input and then coupling each output. Choose these quantities effectively small enough to satisfy the desired weighted error budget under the displayed continuity modulus. If the dyadic input probabilities are $m_x/2^k$, take $A$ uniform on $2^k$ letters with $m_x$ letters mapped to $x$. The refined source meets the restricted hypotheses. Claim 2 recovers the dyadic approximation's support by subtracting the computable $H(A\mid X)\max(w_0,0)$. Since the restricted family is itself rational, an algorithm for the full family directly solves the restricted family. Arbitrary precision support estimates and the frozen gap decision interface are equivalent by rational bisection inside the entropy box and comparison of a sufficiently accurate estimate with the threshold. The reduction is mathematical, with no constructive Lean encoding of these simulations supplied here.

### 5. Erasures of a statistic

First take the encoder source to be $S$. Write $L=H(S)$. If $L=0$ the source is constant almost surely and the formula follows directly. Otherwise for deterministic $F=f(S^n)$ use independent Bernoulli-$t$ reveal sets $T$ and define $G(t)=\mathbb E H(S_T\mid F)/(nL)$. The conditional output entropy normalized by $n$ is $h_2(t)+LG(t)$, and $G(1)=H(S^n\mid F)/(nL)$. The submodularity argument in the prior attempt applies with $L=H(S)$, since each marginal increment is $H(S_i\mid S_T,F)$ and lies in $[0,H(S)]$. Thus $G$ is concave on $[0,1]$, vanishes at zero, and has derivative in $[0,1]$. On the distinct knots $0,t_1,t_2,t_3,1$, the slopes of its piecewise linear interpolation decrease in $[0,1]$. Their successive drops are the convex coefficients of $t\mapsto\min(t,r)$ at the interior knots, with the last slope the coefficient at $r=1$ and one minus the first slope the coefficient at $r=0$.

To realize each knot's vector, apply Claim 4 with $R=(1-r)L$. In this erasure model $H(Y_j)=h_2(t_j)+t_j L$ and $H(S\mid Y_j)=(1-t_j)L$, so the output expression is $h_2(t_j)+L\min(t_j,r)$. Block concatenation realizes the entire convex hull. Claim 2 adds the private input-entropy interval when the encoder source is $X$. This covers repeated knots and reveal probabilities zero and one.

## Verification

I checked the deterministic-index entropy identities, zero-mass input letters, one-point alphabets, rates at the endpoints of the binning range, and both directions of the refinement and continuity statements. The prior attempt proves the uniform finite-field erasure case. I checked the searches “four source entropy characterization uniform source refinement continuity,” “Körner Marton erasure entropy characterization,” and “non-asymptotic output statistics random binning conditional surprisal.” The references below contain the erasure and random-binning ingredients. Within these sources I found no statement of the exact refinement identity, the resulting effective restriction of the signed four-source problem, or the arbitrary-statistic erasure polytope. The conditional entropy binning bound uses elementary Jensen and concentration. No formal proof is claimed.

## Dead ends

The stochastic-auxiliary replacement allows a finite block to be viewed as one source letter. It supplies no upper bound on the necessary blocklength for all signs. In particular the universal upper boundary in Claim 4 loses the trade-off with outputs whose weights are negative. The continuity estimate changes the rational instance by a controlled amount but leaves mixed-sign optimization in the uniform positive family. The general frozen support computability question remains open here.

## References

- Prior attempt [2026-12-02-codex-open-entropy.md](2026-12-02-codex-open-entropy.md).
- J. Körner and K. Marton, “Images of a set via two channels and their role in multi-user communication,” *IEEE Trans. Inf. Theory*, vol. 23, no. 6, pp. 751–761, 1977.
- S. Verdú and T. Weissman, “The information lost in erasures,” *IEEE Trans. Inf. Theory*, vol. 54, no. 11, pp. 5030–5058, 2008. [Published text](https://web.stanford.edu/~tsachy/pdf_files/The%20Information%20Lost%20in%20Erasures.pdf)
- M. H. Yassaee, M. R. Aref, and A. Gohari, “Achievability proof via output statistics of random binning,” *IEEE Trans. Inf. Theory*, vol. 60, no. 11, pp. 6760–6786, 2014. [Author version](https://arxiv.org/abs/1203.0730)
- M. H. Yassaee, M. R. Aref, and A. Gohari, “Non-asymptotic output statistics of random binning and its applications,” 2013. [Author version](https://arxiv.org/abs/1303.0695)
