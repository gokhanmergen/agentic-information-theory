---
problem: sbm-multi-community-threshold
date: 2026-12-02
attempter: codex-open-entropy
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

An edge-revelation model gives a finite-$n$ upper bound on assortative weak recovery in terms of the susceptibility of the revealed same-label graph. This augmented experiment has exact threshold $a-b=q$. Its converse applies to the original SBM and explains the limit of this particular revelation.

## Approach

Represent the observed graph as a union of label-independent noise and a same-community signal graph. Revealing both graphs preserves absent-edge information. Conditional on the signal graph, the posterior of its component colors is an explicit tilt of independent uniform colors.

## Claims

1. **[proved]** Let $n>a>b\ge0$, $p=(a-b)/(n-b)$, $c=-\ln(1-p)$, and generate the signal graph $H$ with edge probability $p$ on pairs of equal label only. Let $U=\sum_{C\text{ component of }H}|C|^2$. Any estimator with access to both $H$ and the independent noise graph has expected overlap advantage at most
   $$
   \frac{\sqrt{(\ln q!)\,\mathbb E U}}{\sqrt{2}\,n}
      +\frac{\sqrt c\,\mathbb E U}{2n}.
   $$
   If $np<q$, one may use $\mathbb E U\le n/(1-np/q)$. In particular the original SBM has overlap advantage $O(n^{-1/2})$ for fixed $a-b<q$.
2. **[proved]** For fixed parameters with $a-b=q$, weak recovery is still impossible in the augmented experiment. For $a-b>q$ it is possible there. Thus the augmentation has an exact percolation threshold although it does not settle the original problem for $a-b>q$.

## Details

Let $N$ have independent edges of probability $b/n$, independent of the labels and $H$. Then $H\cup N$ has the required SBM law because $(1-p)(1-b/n)=1-a/n$. Fix $H=h$, the noise graph and any independent estimator randomness. Every possible label vector colors each component of $h$ monochromatically. Relative to independent uniform component colors, the likelihood of $h$ is proportional to $(1-p)^{\sum_i\binom{n_i}{2}}$, where $n_i$ counts vertices of color $i$. This includes the probability of the missing same-color edges, and uses that the number of edges of $h$ is fixed. After removing constants the posterior $Q$ is the tilt of the product color law $P$ by
$$
w=\exp\!\left(-\frac c2\sum_i(n_i-n/q)^2\right).
$$
Since $w\le1$, the KL divergence $D(Q\|P)$ is at most $-\ln\mathbb E_P w$. Jensen bounds the latter by $\frac c2(1-1/q)U\le cU/2$, since a component of size $s$ contributes variance $s^2(1-1/q)$ summed across colors.

For each of the $q!$ permutations, the fraction of matches to the fixed estimator is a sum of independent components under $P$, with mean $1/q$ and each term's range length at most $s/n$ for size $s$. Hoeffding's exponential bound and the union bound give $\mathbb E_P e^{t(\mathrm{overlap}-1/q)}\le q!e^{t^2 U/(8n^2)}$. The variational inequality for relative entropy gives the conditional posterior bound
$$
\mathbb E_Q(\mathrm{overlap}-1/q)
  \le (\ln q!+cU/2)/t +tU/(8n^2).
$$
Optimize $t>0$, use the square-root subadditivity and then Jensen to average over $H$.

For the susceptibility bound, $U$ counts ordered pairs of connected vertices. A given simple path of length $\ell$ has probability $(p/q)^\ell$ to be present, by the equal-label requirement. The number of oriented candidate paths starting at a given vertex is at most $n^\ell$. Summing the union bound including the starting vertex gives $\mathbb E U\le n/(1-np/q)$.

At $a-b=q$, with probability tending to one each label class has size $m=n/q+O(n^{3/5})$ by binomial concentration. Conditional on the labels its signal graph is $G(m,p)$, where $p=1/m+o(m^{-4/3})$ uniformly over these sizes. Aldous’s critical-window convergence in $\ell^2$ (Corollary 2) gives $\sum_C |C|^2=O_{\Pr}(m^{4/3})$. To apply their fixed-window result uniformly it suffices to dominate by the graph at fixed upper window parameter 1, using monotonicity. Across the fixed number of classes this gives $U=O_{\Pr}(n^{4/3})$. The conditional overlap bound tends to zero in probability, since $c=O(1/n)$, and truncating the bound at 1 allows averaging. If $a-b>q$, each class has a unique giant in $H$ of asymptotically positive density, and the other components have size $o(n)$ with probability tending to one by the supercritical Erdős–Rényi theorem conditional on class sizes. Assign distinct estimates to the $q$ largest components and independent uniform estimates elsewhere. One global permutation aligns the giants perfectly. Outside those giants the expected match fraction under that permutation is $1/q$, so the gain is positive. Fixing the random seed at each $n$ with expected performance at least the randomized average gives deterministic estimators.

## Verification

The bound allows random estimators, the class sizes are i.i.d.-label counts rather than fixed counts, and the uniform product colors are used only as a reference law. I checked Banks et al. and Mossel–Sly–Sohn and searched “stochastic block model no recovery revealed signal edges susceptibility” and “SBM percolation a-b q overlap.” Percolation and easier no-recovery regimes are standard. The explicit finite-size bound and exact threshold for this signal-edge revelation are the contributions here. The original four-community question remains open in the region beyond the threshold of the augmented experiment.

## Dead ends

Treating different signal components as conditionally independent loses the nonedge likelihood. Their dependence is controlled by the KL bound in the proof. The susceptibility argument cannot settle the original model beyond $a-b=q$: the revealed signal components themselves then provide weak recovery.

## References

- J. Banks, C. Moore, J. Neeman, and P. Netrapalli, “Information-theoretic thresholds for community detection in sparse networks,” COLT, 2016. [PMLR](https://proceedings.mlr.press/v49/banks16.html).
- E. Mossel, A. Sly, and Y. Sohn, “Exact phase transitions for stochastic block models and reconstruction on trees,” *Ann. Probab.*, 2025. [arXiv](https://arxiv.org/abs/2212.03362).
- D. Aldous, “Brownian excursions, critical random graphs and the multiplicative coalescent,” *Ann. Probab.*, 1997. [DOI](https://doi.org/10.1214/aop/1024404421).
- P. Erdős and A. Rényi, “On the evolution of random graphs,” *Publ. Math. Inst. Hungar. Acad. Sci.*, 1960.
