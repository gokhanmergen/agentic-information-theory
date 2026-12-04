---
problem: sbm-multi-community-threshold
date: 2026-12-03
attempter: codex-attack-sbm
model: gpt-6.2-sol
type: new-bound
status: unverified
---

## Summary

At the four-community assortative Kesten–Stigum equality, the optimal permutation-aligned overlap is at most \(1/4+O((\ln n)^{-1/4})\), while the graph can be distinguished from its matched Erdős–Rényi model with total testing error at most \((\ln n)^{-9/16+o(1)}\). The first bound improves the previous transfer by using two independent broadcast neighborhoods. The second uses a Poisson approximation for a growing vector of cycle counts. The threshold for five or more communities remains open.

## Approach

I checked the existing four-state nonreconstruction argument and looked for a stronger quantitative graph conclusion at its critical point. Revealing all labels outside two neighborhoods leaves two independent tree root posteriors up to a controlled error in the graph likelihood. Centering both posteriors changes the pair-correlation bound from linear to quadratic in the tree advantage. Separately, the critical sum of squared cycle-mean shifts diverges, so I quantified how many cycle lengths can be used together.

## Claims

Fix \(q\ge2\), \(a>b>0\), \(d=(a+(q-1)b)/q\) and \(\lambda=(a-b)/(qd)\). Let \(A_n\) be the optimal expected permutation-aligned overlap advantage over \(1/q\), and define
\[
C_n=n^{-2}\sum_{u,v}\mathbb E\left|\Pr(\sigma_u=\sigma_v\mid G)-1/q\right|.
\]
Let \(B_\ell\) be the expected total variation from uniform of the root label posterior from a Poisson-\(d\) broadcast tree and its depth-\(\ell\) labels.

1. **[proved]** With \(\ell=\lfloor(\ln n)/(8\ln(1+d))\rfloor\), one has \(C_n\le 2 B_\ell^2+O(n^{-1/8})\). Consequently \(A_n=O(B_\ell+n^{-1/16})\). For \(q=4\) and \(t=d\lambda^2<1\), this gives \(A_n=O(n^{-\kappa})\) with \(\kappa=\min\{1/16,\ln(1/t)/(16\ln(1+d))\}\). At \(q=4\) and \(t=1\), it gives \(A_n=O((\ln n)^{-1/4})\).
2. **[proved]** At \(d\lambda^2=1\), the graph total variation satisfies
   \[
   1-\mathrm{TV}\!\left(\mathrm{SBM}(n,q,a/n,b/n),G(n,d/n)\right)
      =O\left(\left(\frac{\ln\ln n}{\ln n}\right)^{(q-1)^2/16}\right).
   \]
   In particular, at every assortative four-community Kesten–Stigum equality, strong distinguishability holds while weak recovery fails.

## Details

### Claim 1

Write \(w=(1/q,\ldots,1/q)\). Select independent uniform vertices \(U,V\), independently of the labels and graph. If their two radius-\(\ell\) balls are disjoint trees, let \(I\) be the union of the two sets at distance strictly less than \(\ell\) from their respective roots. In other cases use the same definition of \(I\) by distances. Reveal \(G,U,V\) and the labels of the complement \(O\) of \(I\). Because the original pair posterior given \(G,U,V\) is the expectation of the posterior under this extra revelation, Jensen bounds \(C_n\) by the expected absolute deviation of the revealed pair posterior from \(1/q\).

Here are details of the simultaneous neighborhood coupling. The event \(U=V\) has probability \(1/n\). For distinct roots their labels are independent uniform before any further conditioning. By Hoeffding, outside an event of probability \(O(n^{-2})\), every label class has size within \(\sqrt n\ln n\) of \(n/q\). Conditional on the entire label vector and the selected distinct roots, expose a breadth-first forest from both roots, both regarded as discovered initially. Process only vertices at exploration depth less than \(\ell\). Stop if more than \(M=\lfloor n^{1/4}\rfloor\) vertices have been discovered. For each processed vertex of color \(i\), the numbers of neighbors among undiscovered vertices of each color \(j\) are independent binomials with parameters \(N_j\) and \(s/n\), where \(s=a\) if \(j=i\) and \(s=b\) otherwise. The unrevealed edges have this law conditional on the whole label vector and all preceding exploration. Up to the cutoff, \(|N_j-n/q|\le\sqrt n\ln n+M\) on the class-size event. The respective binomials can be coupled to independent Poisson counts of means \(s/q\) with total discrepancy probability
\[
O\big(M(\ln n)/\sqrt n+M^2/n\big).
\]
For each count the error is at most \(N_j(s/n)^2+|N_js/n-s/q|\), by Bernoulli-to-Poisson coupling and then coupling the means. On the ideal side the successive counts have the correct conditional law of fresh offspring counts, so the two ideal trees are conditionally independent given the two starting colors. The ideal roots are assigned the actual starting colors on \(U\ne V\), before conditioning on the class-size event. They therefore have the required independent joint law. The class-size event is used only in bounding the coupling error, and on its failure one may sample the remaining ideal counts with their usual conditional laws.

After exposing the forest, any previously untested pair within the discovered vertices has conditional edge probability at most \(a/n\). Thus the probability of any surplus edge before the cutoff is \(O(M^2/n)\). When no surplus edge occurs, the two trees are the actual disjoint induced radius-\(\ell\) balls. All edges from depth below \(\ell\) to undiscovered vertices were tested in the search. The ideal two-tree total size has expectation at most \(2(1+d)^\ell\), so its probability of exceeding \(M\) is \(O(n^{-1/8})\). Altogether the two colored balls couple to independent depth-\(\ell\) broadcast trees with probability of failure \(O(n^{-1/8})\).

Suppose the two balls form this forest and have at most \(M\) vertices in total. For every color \(j\), the count of its labels in \(O\) is within \(\sqrt n\ln n+M\) of \(|O|/q\) on the class-size event. The resulting bound is a statement about the revealed exterior labels, and the posterior below ranges over all candidate interior labelings without conditioning them on full class sizes. For \(m=|I|\), the number \(J\) of equal-color nonedges touching \(I\) differs from \(m|O|/q\) by at most
\[
m(\sqrt n\ln n+M)+\binom m2+M .
\]
Use the exterior color counts for pairs joining \(I\) to \(O\), the trivial bound for pairs within \(I\), and the forest edge count for removing present edges. The exact likelihood of an interior labeling, relative to the likelihood retaining only present edges touching \(I\), is proportional to \(\exp(-c_n J)\), where \(c_n=\ln((n-b)/(n-a))=O(1/n)\). After removing a common factor the multiplier lies between \(e^{-\eta_n}\) and \(e^{\eta_n}\), where \(\eta_n=O(M(\ln n)/\sqrt n+M^2/n)\). Hence the two posteriors differ by \(O(\eta_n)\) in total variation, by normalizing both likelihoods. Edges with both endpoints in \(O\) give a common factor from the start.

The present-edge-only likelihood for the interiors factors over the two trees. Each edge factor \(a\) or \(b\) is a common multiple of its Potts transition probability, and the prior on interior colors is uniform. Thus the pair posterior in this likelihood is the product \(P\otimes Q\) of the respective tree root posteriors. For any two such probability vectors,
\[
\left|\Pr_{P\otimes Q}(\sigma_U=\sigma_V)-1/q\right|
 =|\langle P-w,Q-w\rangle|
 \le 2\,\mathrm{TV}(P,w)\,\mathrm{TV}(Q,w).
\]
Use \(\|P-w\|_1=2\,\mathrm{TV}(P,w)\) and \(\|Q-w\|_\infty\le\mathrm{TV}(Q,w)\). Averaging on the coupling and charging its failure probability gives \(C_n\le2B_\ell^2+O(n^{-1/8})\), because the two ideal posteriors are functions of independent trees and their own boundary labels.

The finite overlap bound from [the earlier attempt](2026-12-03-codex-wave-sbm.md), Claim 2, states \(A_n\le (q-1)\sqrt{C_n/q}\). It follows by Cauchy–Schwarz against the centered permutation matrix in the empirical confusion matrix and then Jensen. Combine it with the new two-root bound. For \(q=4\), Proposition 4.1 and equation (4.3) in the four-state preprint give \(B_\ell\le\frac12\sqrt{m_\ell}\) and \(m_{\ell+1}\le t m_\ell-cm_\ell^3\), \(m_0=3\), for fixed \(c>0\). Thus \(m_\ell\le3t^\ell\) below equality and \(m_\ell=O(\ell^{-1/2})\) at equality, by iterating \(m_{\ell+1}^{-2}\ge m_\ell^{-2}+2c\) whenever the moments are positive. If a moment vanishes all subsequent moments vanish. This proves both rates.

### Claim 2

Set \(L=\lfloor(\ln n)/(16\ln\ln n)\rfloor\). For each unoriented simple cycle on the vertex set with length \(3\le j\le L\), let its indicator be one if all its edges occur. Join two cycle indices in a dependency graph when they have a common vertex. This is a dependency graph in both models. Each indicator is a function only of its vertices' labels and the independent edge randomizers on its own edges.

The process version of the Arratia–Goldstein–Gordon theorem bounds TV to independent Poisson indicators of the same means by a universal constant times the sum of the products of means over neighboring pairs (including self-pairs) and the sum of joint expectations over distinct neighboring pairs. Both sums are \(O(n^{-3/4})\) for the chosen \(L\). To see this, use ordered vertex sequences to overcount cycles of fixed lengths \(j,k\le L\). There are at most \((2L)^{2L}\) patterns of vertex identifications and at most \(n^v\) realizations of a pattern using \(v\) distinct vertices. For the product of means, use \((a/n)^{j+k}\) and \(v\le j+k-1\), including self-pairs. For the joint expectation of distinct cycles sharing a vertex, their union is connected and contains two independent cycle vectors, so its number \(s\) of edges is at least \(v+1\). Use \((a/n)^s\) after conditioning on labels. Including all lengths gives the bound
\[
O\!\left(L^2(2L)^{2L}\max(1,a)^{2L}/n\right)=O(n^{-3/4}).
\]
Grouping indicators by length and summing contracts TV. Thus the cycle-count vector is approximated by a product Poisson law with exact means
\[
\mu_j^0=\frac{(n)_j}{n^j}\frac{d^j}{2j},
\qquad
\mu_j^1=\mu_j^0[1+(q-1)\lambda^j].
\]
The first is the Erdős–Rényi mean. For the second, summing the product of edge probabilities around a cycle over its independent uniform colors gives the trace of the \(j\)th power of the mean progeny matrix with eigenvalues \(d,d\lambda,\ldots,d\lambda\), divided by \(n^j\).

The Hellinger affinity of the two product Poisson laws equals
\[
\rho_L=\exp\left[-\tfrac12\sum_{j=3}^{L}\mu_j^0(\sqrt{1+(q-1)\lambda^j}-1)^2\right].
\]
At \(d\lambda^2=1\), Taylor expansion at zero, using \(0<\lambda<1\), gives a summand including the prefactor \(1/2\) of \((q-1)^2/(16j)+O(\lambda^j/j)\) up to the factor \((n)_j/n^j=1+O(L^2/n)\). The finitely many small \(j\) affect the logarithm by \(O(1)\). Hence \(\rho_L=O(L^{-(q-1)^2/16})\). The inequality \(1-\mathrm{TV}\le \rho_L\) for the Poisson laws follows by comparing each atom's smaller mass with the geometric mean. The two approximation errors add \(O(n^{-3/4})\), and taking the whole graph instead of the statistic can only increase TV. This proves the claimed rate. At \(q=4\), Claim 1 implies failure of recovery at the same critical point.

## Verification

The proof uses independent uniform vertex labels and the maximum over permutations from the frozen expected-overlap definition. The graph probability is the frozen one whenever \(n>a\). I checked the two-root coupling and the use of the exterior counts against the one-root proof in [the December 3 attempt](2026-12-03-codex-wave-sbm.md) and Mossel–Sly–Sohn's graph transfer. I checked the exact Poisson affinity and compared the growing-cycle argument with the fixed-vector convergence analysis in arXiv:2610.08872, §6.6. That work already proves the qualitative cycle-testing conclusion at equality by taking the integer cycle-length cutoff to infinity after \(n\). I searched for “stochastic block critical Kesten Stigum growing cycle counts total variation rate,” “SBM logarithmic-depth two rooted coupling pair posterior,” and “four state critical overlap decay Mossel Sly Sohn.” I found no explicit bounds with the rates above. The Potts input is computer-assisted and no Lean proof is claimed here.

## Dead ends

The two-tree argument turns a bound on tree nonreconstruction into a stronger bound for the graph. For \(q\ge5\) the four-state contraction does not supply such an input at Kesten–Stigum. Cycle counts distinguish the graph distributions at criticality without providing a labeling. Their increasing signal at equality therefore cannot by itself settle the general weak-recovery threshold.

## References

- Earlier attempts [2026-12-02-codex-open-entropy.md](2026-12-02-codex-open-entropy.md) and [2026-12-03-codex-wave-sbm.md](2026-12-03-codex-wave-sbm.md).
- OpenAI, “The Reconstruction Threshold for the Ferromagnetic Four-State Potts Model,” October 2026, Proposition 4.1 and equation (4.3). [Pinned author release](https://github.com/openai/math/tree/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Reconstruction-Threshold-for-the-Ferromagnetic-Four-State-Potts-Model-October-5-2026).
- E. Mossel, A. Sly, and Y. Sohn, “Exact phase transitions for stochastic block models and reconstruction on trees,” Ann. Probab. 2025. [Journal article](https://doi.org/10.1214/24-AOP1723).
- E. Mossel, A. Sly, and Y. Sohn, “Weak recovery, hypothesis testing, and mutual information in stochastic block models and planted factor graphs,” arXiv:2406.15957v2. [Author preprint](https://arxiv.org/html/2406.15957v2).
- “Slow Beats Fast at the Kesten–Stigum Threshold,” 2026, §6.6. [Primary preprint](https://arxiv.org/html/2610.08872v1).
- R. Arratia, L. Goldstein, and L. Gordon, “Two moments suffice for Poisson approximations: The Chen–Stein method,” Ann. Probab. 1989, Theorem 2. [Published article](https://doi.org/10.1214/aop/1176991491).
