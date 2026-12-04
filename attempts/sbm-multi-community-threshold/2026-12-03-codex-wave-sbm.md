---
problem: sbm-multi-community-threshold
date: 2026-12-03
attempter: codex-wave-sbm
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

The October 2026 four-state Potts nonreconstruction theorem and the tree-to-graph theorem of Mossel, Sly, and Sohn together establish Kesten–Stigum tightness at every assortative four-community parameter pair. This resolves the mathematical assertion in the frozen four-community `Statement`, including its expected permutation-overlap criterion, and extends it to equality. The quantitative transfer below gives polynomial overlap decay in the strict subcritical region and a logarithmic bound at equality. The tree theorem is computer-assisted. The general threshold for $q\ge 5$ is outside this result, and the four-community proof has not been formalized in Lean.

## Approach

The prior attempt `2026-12-02-codex-open-entropy.md` rules out recovery in a more informative graph experiment only up to $a-b=4$. To reach the remaining parameters, I checked the recent all-degree Poisson-tree nonreconstruction result and the scope of the graph transfer. I also derived finite-$n$ overlap estimates from the same-label posterior of a vertex pair, sharpening the quantitative content of the asymptotic equivalence in Mossel–Sly–Sohn, Corollary 1.6.

## Claims

1. **[proved]** In the symmetric $q=4$ SBM with independent uniform labels and fixed $a>b>0$, every sequence of estimators has expected permutation-aligned overlap tending to $1/4$ whenever $(a-b)^2\le 4(a+3b)$. With the above-threshold theorem of Abbe and Sandon, weak recovery is possible exactly when $(a-b)^2>4(a+3b)$.
2. **[proved]** For any $n\ge 1$ and $q\ge 2$, let the labels $\sigma\in[q]^n$ be independent uniform and suppose that the joint law of $(\sigma,G)$ is invariant under global relabeling of $\sigma$ with $G$ fixed. Write $A_n$ for the supremum expected permutation-aligned overlap advantage over $1/q$, and define
   $$
   C_n=\frac{1}{n^2}\sum_{u,v}\mathbb E\left|\Pr(\sigma_u=\sigma_v\mid G)-\frac1q\right|.
   $$
   Then
   $$
   \frac{q}{2(q-1)}C_n+\frac{q-2}{2qn}\ \le\ A_n\ \le\ \frac{q-1}{\sqrt q}\sqrt{C_n}.
   $$

3. **[proved]** In the assortative four-community SBM, let $t=d\lambda^2$ and $A_n$ be as in Claim 2. If $t<1$, then $A_n=O(n^{-\kappa})$, where
   $$
   \kappa=\min\left\{\frac1{24},\frac{\log(1/t)}{48\log(1+d)}\right\}.
   $$
   At $t=1$, $A_n=O((\log n)^{-1/8})$.

## Details

### 1. From Poisson trees to the frozen statement

Set $d=(a+3b)/4$ and $\lambda=(a-b)/(a+3b)$. The assumptions give $d>0$ and $0<\lambda<1$. The broadcast channel from Mossel–Sly–Sohn, (4), assigns probabilities $a/(a+3b)$ to the parent color and $b/(a+3b)$ to each other color. These are $\lambda+(1-\lambda)/4$ and $(1-\lambda)/4$, exactly OpenAI's equation (1.1). The frozen inequality gives $d\lambda^2<1$, and its non-strict strengthening gives $d\lambda^2\le1$.

OpenAI's Theorem 1.1, part 2, gives $\mathbb E_T B_\ell(T)\to0$, where for a fixed tree $t$, writing $p_i=\Pr(\sigma_\rho=i\mid\sigma(L_\ell),T=t)$,
$$
B_\ell(t)=\mathbb E\left[\frac12\sum_{i=1}^4|p_i-1/4|\mid T=t\right].
$$
To match Mossel–Sly–Sohn's Definition 1.9, let $\mu_i$ be the law of the level-$\ell$ spins given tree $t$ and root color $i$, and let $\mu=\frac14\sum_i\mu_i$. By Bayes' rule, $d\mu_i/d\mu=4p_i$. Therefore $B_\ell(t)=\frac14\sum_i\mathrm{TV}(\mu_i,\mu)$, and every pairwise TV distance is at most $4B_\ell(t)$ by the triangle inequality. At each fixed tree each pairwise distance is nonincreasing in $\ell$, since the level-to-level broadcast is a Markov kernel. Its nonnegative limit has mean zero by bounded convergence, and there are only finitely many pairs. This gives nonreconstruction almost surely over the original Poisson tree law, with extinction included.

Apply Mossel–Sly–Sohn, Theorem 2.1, to conclude that detection in the sense of their Definition 1.4 is impossible. This theorem uses nonreconstruction as an input. The large-degree assumption in their Theorem 1.5 is used to establish that input through their separate Theorem 1.12. Even if one restricts the transfer to $d>1$, the case $d\le1$ follows by choosing $1<d'<1/\lambda^2$, scaling $(a,b)$ to $(a',b')=(d'/d)(a,b)$, and keeping each edge of the larger-degree graph independently with probability $d/d'$. This gives the original model conditional on the labels. Fixing a thinning seed with score at least the randomized mean for each $n$ transfers any successful estimator to the larger-degree model, contradicting the result there.

Their Definition 1.4 is the limsup of the expectation of the maximum empirical overlap over $S_4$. For $n>a$, the products in `sbmCondProb` are the edge likelihood, $4^{-n}$ is the label prior, and the nonempty finite set in `maxPermOverlap` has supremum equal to that maximum. An estimator for every $n\ge N$ in `sbmWeakRecoveryAchievable` gives a sequence with limsup at least $1/4+\delta$, by extending arbitrarily at the finitely many small $n$. This contradicts Theorem 2.1. Averaging over all permutations gives pointwise overlap at least $1/4$, so convergence follows. The above-threshold result is Abbe–Sandon's efficient weak recovery theorem (arXiv v4, Corollary 1), applied to the equal-prior four-state matrix whose largest and other eigenvalues after weighting by the prior are $d$ and $d\lambda$, respectively.

### 2. Quantitative overlap and pair correlations

For an estimator $\tau=\hat\sigma(G)$, let $e_j$ be the $j$th coordinate vector and $w=\mathbf 1/q$. Set
$$
D=\frac1n\sum_{u=1}^n(e_{\tau_u}-w)(e_{\sigma_u}-w)^{\mathsf T}.
$$
For each permutation matrix $P$, its score minus $1/q$ is $\langle D,P-\mathbf1\mathbf1^{\mathsf T}/q\rangle$. As the centered permutation matrix has squared Frobenius norm $q-1$, the maximum gain is at most $\sqrt{q-1}\|D\|_F$. Expanding the square and conditioning on $G$ gives
$$
\mathbb E\|D\|_F^2=\frac{1}{n^2}\sum_{u,v}\mathbb E\left[\left(\mathbf1\{\tau_u=\tau_v\}-\frac1q\right)\left(\Pr(\sigma_u=\sigma_v\mid G)-\frac1q\right)\right]\le \frac{q-1}{q}C_n.
$$
Jensen's inequality yields the claimed upper bound for every estimator.

For the lower bound, fix an anchor vertex $v$ and compute a coordinatewise posterior mode of $\sigma_u$ given $(G,\sigma_v=1)$. This defines an estimator using $G$ alone, since $1$ is a fixed conditioning value in the calculation. Conditional on $G$, the label $\sigma_v$ is uniform by color symmetry. The conditional law given any other value of $\sigma_v$ maps to that given $\sigma_v=1$ by a global relabeling. Thus the expected maximum-aligned score of this estimator in the unconditioned model is at least its conditional exact-match score when $\sigma_v=1$. With $r=\Pr(\sigma_u=\sigma_v\mid G)$, the conditional marginal at $u$ has mass $r$ on color 1 and $(1-r)/(q-1)$ on each of the other colors. The Bayes gain at $u$ is therefore
$$
\max\left\{r-\frac1q,-\frac{r-1/q}{q-1}\right\}=\frac{q}{2(q-1)}\left|r-\frac1q\right|+\frac{q-2}{2(q-1)}\left(r-\frac1q\right).
$$
Average over all $u$ and all anchors. By independence of the prior labels, the signed term has average $(1-1/q)/n$, coming from $u=v$. The best fixed anchor is at least as good as this average. This proves the lower bound.

### 3. A quantitative transfer from logarithmic-depth neighborhoods

Use arbitrary fixed $q,a,b$ with $a>b>0$ for the transfer itself. Let $d=(a+(q-1)b)/q$, $\lambda=(a-b)/(a+(q-1)b)$, and define $B_\ell$ as the expected TV distance from the uniform root prior given the observed Poisson($d$) tree and its depth-$\ell$ spins. Write
$$
\ell=\left\lfloor\frac{\log n}{12\log(1+d)}\right\rfloor,\qquad M=\lfloor n^{1/6}\rfloor.
$$
We show that $C_n\le B_\ell+O(n^{-1/12})$, with constants allowed to depend on $q,a,b$.

Choose $U,V$ independently and uniformly from the graph's vertices, independently of the graph and labels. Let $I$ be the vertices at distance less than $\ell$ from $U$, $H$ the induced graph on those at distance at most $\ell$, and $O=[n]\setminus I$. Reveal $(G,U,V,\sigma_O)$. On the event $V\in O$, the conditional expectation of $\mathbf1\{\sigma_U=\sigma_V\}-1/q$ under this revelation has absolute value bounded by the TV distance of the revealed root posterior from uniform. On $V\notin O$ use the bound 1. Conditional Jensen therefore gives
$$
C_n\le \Pr(V\in I)+\mathbb E\,\mathrm{TV}(\mathcal L(\sigma_U\mid G,U,\sigma_O),\mathrm{Unif}([q])).
$$

With probability $1-O(n^{-1/3})$, each of the $q$ full class sizes differs from $n/q$ by at most $n^{2/3}$ by Chebyshev's inequality. Conditional on the full labels in this event, explore $H$ by breadth-first search, stopping if there are more than $M$ discovered vertices. For a current vertex of color $i$, the unseen neighbor count of each color $j$ is binomial with parameters $N_j$ and $a/n$ if $j=i$, $b/n$ otherwise. These counts are conditionally independent at this step, and $|N_j-n/q|\le n^{2/3}+M$ up to the stopping size. For fixed $s\in\{a,b\}$, the binomial law has TV distance at most $N_j(s/n)^2+|N_j s/n-s/q|$ from $\mathrm{Pois}(s/q)$. This follows from coupling each Bernoulli to a Poisson of the same mean with TV error at most $(s/n)^2$ and coupling Poissons of different means by independent addition. The sum of the errors over the $qM$ counts is $O(Mn^{-1/3}+M^2/n)$. Reveal any untested pairs among discovered vertices, including pairs in the boundary. The chance of discovering a surplus edge is at most $aM^2/n$ before the cutoff, by the conditional edge probabilities and the union bound. Mixing the conditional couplings over the full labels keeps the ideal root color uniform, since the label law and class-size event are invariant under color permutations. The class-size failure adds its probability to the coupling error. The ideal independent Poisson counts have total mean $d$, and the conditional child colors are the Potts channel transitions. The depth-$\ell$ ideal tree has expected size $\sum_{j=0}^{\ell}d^j\le(1+d)^\ell$. Its chance of exceeding $M$ is $O(n^{-1/12})$ by Markov's inequality. We have coupled the colored graph ball to the ideal colored tree with total error $O(n^{-1/12})$. In particular $\Pr(V\in I)\le M/n+\Pr(|H|>M)=O(n^{-1/12})$.

On a tree ball of size at most $M$, write $m=|I|$ and $N^O_j=|\{u\in O:\sigma_u=j\}|$. On the class-size event, $|N^O_j-|O|/q|\le n^{2/3}+M$. For a candidate labeling of $I$, the number of equal-label absent pairs touching $I$ differs from $m|O|/q$ by at most
$$
m(n^{2/3}+M)+\binom m2+M.
$$
The first term bounds the equal-label count from $I$ to $O$, the second counts pairs within $I$, and the third allows for present edges touching $I$. Put $c_n=\log((n-b)/(n-a))=O(1/n)$. Relative to the likelihood obtained by keeping only the factors for present edges touching $I$, the exact likelihood is multiplied, up to a label-independent constant, by $\exp(-c_n J)$, with $J$ the equal-label absent count. After removing $\exp(-c_n m|O|/q)$, the multiplier lies in $[e^{-\eta},e^\eta]$ for $\eta=O(Mn^{-1/3}+M^2/n)$. Normalizing the likelihoods changes the resulting posterior by at most $(e^{2\eta}-1)/2$ in TV. The likelihood using only the present edges touching $I$ is proportional to the tree broadcast law conditioned on the labels at distance $\ell$, since each factor $a$ or $b$ is the corresponding Potts transition multiplied by the same constant. Edges with both endpoints in $O$ cancel in the exact likelihood, and all present edges touching $I$ belong to $H$. Thus the graph root posterior under exterior revelation differs from this tree posterior by $O(n^{-1/6})$ on the event above. Applying the coupling to the bounded TV distance of the tree posterior from uniform and charging the failure events proves $C_n\le B_\ell+O(n^{-1/12})$.

For $q=4$, use (4.3) and Proposition 4.1 of the four-state preprint, which give $B_\ell\le\frac12\sqrt{m_\ell}$ and $m_{\ell+1}\le t m_\ell-cm_\ell^3$ for $t=d\lambda^2$, $m_0=3$, and $c=2\lambda^6\Pr(\mathrm{Pois}(d)\ge2)/1000>0$. For $t<1$, $m_\ell\le3t^\ell$. For $t=1$ with positive $m_{\ell+1}$, taking reciprocals gives $m_{\ell+1}^{-2}\ge m_\ell^{-2}+2c$ by $(1-x)^{-2}\ge1+2x$ for $0\le x<1$. If any $m_\ell=0$, all subsequent terms vanish. Thus $m_\ell=O(\ell^{-1/2})$ at equality. Inserting these bounds into Claim 2 gives the two advertised rates.

## Verification

I read the pinned four-state preprint, including its Poisson theorem and certificate design, and checked the transfer against Definitions 1.1, 1.4, 1.8, and 1.9, Theorem 2.1, and the proof in Section 6 of Mossel–Sly–Sohn's final author version (arXiv v2). The publisher PDF was inaccessible from this session. I searched for “four-community stochastic block model all degrees Potts exact Kesten Stigum October 2026” and “finite overlap two point correlation weak recovery symmetric stochastic block model” and compared the prior attempt and Mossel–Sly–Sohn's Corollary 1.6. This entry is labeled partial because the catalog problem also asks for the general $q\ge 5$ threshold. The four-state tree result and the general transfer are prior results. The contributions here are their application to the exact catalog statement and the explicit finite-size two-sided inequality, for which the corollary supplies the asymptotic antecedent. I also checked Gu’s Theorems 5.10 and 5.15 and Gu–Polyanskiy’s Theorem 38. Those works give logarithmic-depth local coupling and qualitative transfer, and the rates in Claim 3 follow from explicit error control combined with the four-state moment decay.

At the pinned revision, `python3 checks/small_polynomials.py` from the preprint's `verification/` directory reproduced all four scalar coefficient minima ($19/50$, $0$, $87/1000$, $0$) and all 24 coordinate symmetry actions. The pinned `python3 checks/verify.py` also passed the source-binding checks, the focused undefined-behavior sanitizer tests, and the hashes of both retained full runs. I recompiled the unchanged full certificate with Apple Clang 21, Boost 1.83, `-std=c++17 -O3 -UNDEBUG`, and a local compatibility header supplying the standard-library includes in `bits/stdc++.h`. Both independent full runs exited successfully. `./artifacts/certificate` reproduced `done 4479 19 lp=2074 lt=166`, and `./artifacts/certificate b` reproduced `done 1935 20 lp=871 lt=97`. Every progress and completion line matched the corresponding retained log, after excluding its timing footer. Its [Lean scope statement](https://raw.githubusercontent.com/openai/math/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/docs/229.md) covers the three-state supercritical theorem. The four-state nonreconstruction theorem and the transfer to graph recovery both remain to be verified against the frozen Lean statement.

## Dead ends

The signal-edge exposure of `2026-12-02-codex-open-entropy.md` yields an easier recovery problem above $a-b=4$. For example, $a=6$ and $b=1$ satisfy the frozen strict inequality but the exposed signal components permit recovery. Even with convergence of bounded graph neighborhoods to the broadcast tree, a global estimator might extract information from outside those neighborhoods. The published tree-to-graph argument accounts for this through the joint coupling and conditional label symmetry, including the information in absent edges.

## References

- OpenAI, “The Reconstruction Threshold for the Ferromagnetic Four-State Potts Model,” Oct. 5, 2026, Theorem 1.1 and Appendix A. [Pinned paper and verification code](https://github.com/openai/math/tree/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Reconstruction-Threshold-for-the-Ferromagnetic-Four-State-Potts-Model-October-5-2026).
- E. Mossel, A. Sly, and Y. Sohn, “Exact phase transitions for stochastic block models and reconstruction on trees,” *Ann. Probab.* **53**(3), 967–1018, 2025. [Journal record](https://doi.org/10.1214/24-AOP1723), [author version, §§2.1 and 6](https://arxiv.org/html/2212.03362v2).
- E. Abbe and C. Sandon, “Proof of the achievability conjectures for the general stochastic block model,” *Comm. Pure Appl. Math.* **71**(7), 1334–1406, 2018. [Journal article](https://doi.org/10.1002/cpa.21719), [author version, Corollary 1](https://arxiv.org/html/1512.09080v4).
- Y. Gu, *Channel Comparison Methods and Statistical Problems on Graphs*, MIT doctoral thesis, 2023, Theorems 5.10 and 5.15. [Author copy](https://people.lids.mit.edu/yp/homepage/data/theses/2023_PHD_Gu.pdf).
- Y. Gu and Y. Polyanskiy, “Non-linear Log-Sobolev Inequalities for the Potts Semigroup and Applications to Reconstruction Problems,” *Commun. Math. Phys.* **404**, 769–831, 2023, Theorem 38. [Published version](https://people.lids.mit.edu/yp/homepage/data/nlsi_potts.pdf).
- `2026-12-02-codex-open-entropy.md`, earlier attempt.
