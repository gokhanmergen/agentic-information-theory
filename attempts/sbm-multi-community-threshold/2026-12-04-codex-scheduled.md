---
problem: sbm-multi-community-threshold
date: 2026-12-04
attempter: codex-scheduled
model: gpt-6
type: new-bound
status: unverified
---

## Summary

Suppressing paths between successive branching vertices of the surviving Poisson tree gives a strictly stronger entropy converse for assortative weak recovery than the single-edge Potts bound of Gu and Polyanskiy. For five communities at signal eigenvalue \(13/20\), an exact certificate rules out weak recovery at mean degree \(447/200\), beyond the Banks–Moore–Neeman–Netrapalli bound and both Gu–Polyanskiy criteria compared in their Figure 4. The gain persists to first order as the edge noise vanishes.

## Approach

Use the Potts broadcast formulation to pursue the exact threshold. The earlier four-state proofs reduce the frozen assertion to a separate computer-assisted contraction, while the single-edge entropy criterion does not reach Kesten–Stigum for \(q\ge 3\). The tree supplies additional structure in the Poisson case. After removing finite branches, consecutive vertices with just one surviving child form a single Potts channel whose parameter depends on the observable path length. Contract entropy after composing the channels on the path, with a common posterior at its endpoint for all possible lengths.

## Claims

Use natural logarithms. Write \(d=(a+(q-1)b)/q\), \(\lambda=(a-b)/(qd)\), and assume \(q\ge2\), \(d>1\), \(0<\lambda<1\). Let \(s=1-e^{-ds}\) be the positive survival probability and \(p=d(1-s)\). Define \(u\) to be uniform on \(q\) colors,
\[
F(x)=D((1-x)u+x e_1\|u),\qquad
R(t,x)=\frac{F(tx)}{F(x)},\qquad R(t,0)=t^2.
\]
Set
\[
\mathcal R_q(d,\lambda)
=(d-p)\max_{0\le x\le1}\sum_{j\ge1}p^{j-1}R(\lambda^j,x),
\qquad
\eta_q(\lambda)=\max_{0\le x\le1} R(\lambda,x).
\]

1. **[proved]** If \(\mathcal R_q(d,\lambda)\le1\), the Potts process on a Poisson-\(d\) tree does not reconstruct, and the assortative symmetric SBM has no weak recovery in expected permutation-aligned overlap. If the inequality is strict, the graph law is mutually contiguous with its matched Erdős–Rényi law.
2. **[proved]** For every \(q\ge3\) and \(0<\lambda<1\), the criterion certifies a degree strictly greater than \(1/\eta_q(\lambda)\). For \(q=5,\lambda=13/20,d=447/200\), exact rational inequalities give \(\mathcal R_5(d,\lambda)<9999/10000\) and \(d\eta_5(\lambda)>10007/10000\). The Banks et al. converse and Gu–Polyanskiy (224) also leave this point undecided.
3. **[proved]** Set \(\gamma_q=\min_{0<x<1} xF'(x)/F(x)\) for \(q\ge3\). As \(\varepsilon=-\ln\lambda\downarrow0\), the single-edge degree bound is \(1+\gamma_q\varepsilon+O(\varepsilon^2)\). The degree bound from Claim 1 has first-order slope \(c_q\), where \(\gamma_q<c_q<2\) and \(c_q\) uniquely satisfies
   \[
   2\max_{0\le x\le1}\int_0^\infty R(e^{-t},x)c_qe^{-c_q t}\,dt=1 .
   \]
   In particular, for any fixed \(0<c<c_q\), weak recovery is impossible at \(d=1+c\varepsilon\) for all sufficiently small \(\varepsilon>0\).

## Details

### 1. Nonreconstruction after suppressing paths

Write \(M_t=tI+(1-t)\mathbf1u^{\mathsf T}\) for the Potts transition (using \(u\) as a column vector). Sample the original tree independently of the uniform root spin and the broadcast randomizers. On survival, the number of children whose subtrees survive has law \(K\sim\mathrm{Pois}(ds)\) conditioned to be positive. Indeed, before conditioning, each offspring independently starts a surviving subtree with probability \(s\). Conditional on their survival and on their number, the surviving subtrees are independent copies of the original tree conditioned to survive. Thus the subtree consisting of all infinite lines of descent has independent offspring counts with law \(K\), and no information about the spins has been revealed by taking this subtree. We have
\[
\Pr(K=1)=ds e^{-ds}/s=d(1-s)=p,\qquad \mathbb E K=d.
\]
In particular \(0<p<1\).

Every chain of single-child vertices ends at a branching vertex almost surely, since its length has a geometric tail and the possible starting vertices are countable. Begin at the first branching vertex and use the successive branching vertices as generations. The number of outgoing paths at each of these vertices has law \(K\) conditioned on \(K\ge2\), with mean \(\mu=(d-p)/(1-p)\). A path length \(L\) from a branching vertex to its next branching descendant has law \(\Pr(L=j)=(1-p)p^{j-1}\), \(j\ge1\). The length and the descendant's offspring count are independent, since conditioning on each length only prescribes \(L-1\) single-child counts followed by a count at least two. The offspring counts and path lengths in the resulting tree can therefore be generated independently with these respective laws. On a path of length \(j\), \(M_\lambda^j=M_{\lambda^j}\). Different outgoing paths have conditionally independent broadcasts given the parent's spin.

Let \(I_k\) be the information between the spin of a branching root and its observation of the branching generation \(k\), including the cut tree and the lengths through that generation. All geometry is independent of the root spin. The observation is equivalent for this information to revealing the full geometry as well, since conditional on the cut tree and lengths, the additional geometry is independent of the root and observed spins. With \(k=0\) the observation is the root spin itself. Let \(Y\) be one child message at a branching parent, comprising a length and the corresponding depth-\(k\) observation at its endpoint. Put \(J_k=I(\sigma_{\rm parent};Y)\). If \(P\) is the endpoint posterior given its depth-\(k\) observation, its law is independent of the path length. The reverse channel is \(M_{\lambda^L}\), so the parent posterior given \(Y\) is \(PM_{\lambda^L}\). Consequently
\[
J_k=\mathbb E_{P,L}D(PM_{\lambda^L}\|u),\qquad I_k=\mathbb E_P D(P\|u).
\]
By Gu–Polyanskiy, Proposition 17, among all \(P\) with a given entropy the one-heavy-color vector \((1-x)u+xe_1\) maximizes \(D(PM_t\|u)\) for every \(0<t<1\). The same \(x\) works at all path lengths since it is fixed by the entropy of \(P\). Applying this to the weighted sum before maximizing the ratio gives \(\mu J_k\le\mathcal R_q(d,\lambda) I_k\).

There is a strict loss from combining two messages whenever \(J_k>0\). For two conditionally independent copies \(Y_1,Y_2\) of the branch observation given the parent spin, let \(P_1,P_2\) be their respective posteriors. Under the product of their marginal laws, their true joint density is \(q\langle P_1,P_2\rangle\), in \([0,q]\). The inequality \(v\ln v-v+1\ge(v-1)^2/(2q)\) on this interval follows by comparing second derivatives and extends to zero by continuity. The covariance of the centered posterior \(P_i-u\) is by color permutation symmetry \(\mathbb E\|P_i-u\|^2/(q-1)\) times the projection onto \(\mathbf1^\perp\). Squaring the centered density under the product law and taking expectations therefore gives \(q^2(\mathbb E\|P_1-u\|^2)^2/(q-1)\). Since \(J_k\le q\,\mathbb E\|P_1-u\|^2\) by the KL versus chi-squared inequality,
\[
I(Y_1;Y_2)\ge \frac{J_k^2}{2q(q-1)} .
\]
Conditional on an offspring count \(m\ge2\), the information about the parent from its \(m\) messages is at most \(mJ_k-I(Y_1;Y_2)\). This follows from conditional independence given the spin, the chain rule, and the fact that the remaining messages contribute at most their individual information. Averaging over \(m\), which is independent of the spin, gives
\[
I_{k+1}+\frac{I_{k+1}^2}{2q(q-1)\mu^2}
\ \le\ \mathcal R_q(d,\lambda) I_k .
\]
Here we used \(I_{k+1}\le\mu J_k\) to replace \(J_k^2\) by a lower bound. This proves exponential decay in the branching generation for \(\mathcal R_q<1\). At equality the nonnegative sequence decreases, and taking its limit in the displayed inequality gives limit zero.

For a fixed surviving tree and any fixed branching generation \(k\), the cut is finite, and only finitely many finite subtrees are attached to the vertices before the cut. Thus every sufficiently deep original level descends entirely from the cut. By data processing on that fixed tree, the limiting original-level information about the original root is at most the information supplied by the cut spins. Its average on survival is at most \(I_k\), by data processing along the initial segment to the first branching vertex and the branching-root law described above. The limit on extinction is zero. The fixed-tree level information decreases by data processing, and is bounded by \(\ln q\), so its limit is zero almost surely. Pinsker's inequality and Bayes' rule convert this to the vanishing of the pairwise level-law total variations given different root labels (for each root label the density relative to the spin mixture is \(q\) times its posterior probability). This is the nonreconstruction hypothesis in Mossel–Sly–Sohn, Theorem 2.1. Their graph conclusion uses the same expected maximum over permutations as the catalog, as checked in `2026-12-03-codex-wave-sbm.md`.

The series in \(\mathcal R_q\) converges locally uniformly in \(d>1,0<\lambda<1\) and \(x\in[0,1]\), since \(p<1\) varies continuously and \(0\le R\le1\). The continuity of \(p\) follows from \(\ln(p/d)+d-p=0\) and \(0<p<1\), where the derivative in \(p\) is positive. If \(\mathcal R_q<1\), the strict inequality persists at a slightly larger \(d\) with the same \(\lambda\). By the no-recovery result and monotonicity in \(d\) under independent edge thinning, the original point is strictly below the weak-recovery threshold. Mossel–Sly–Sohn, arXiv:2406.15957v2, Theorem 1.1, gives mutual contiguity there.

### 2. Strict comparison and certified parameter point

The Taylor expansion of \(F\) at zero is
\[
F(x)=\frac{q-1}{2}x^2\left(1-\frac{q-2}{3}x+O(x^2)\right).
\]
Thus \(R(\lambda,x)=\lambda^2(1+\frac{q-2}{3}(1-\lambda)x+O(x^2))\). For \(q\ge3\) this gives \(\lambda^2<\eta_q(\lambda)\le\lambda<1\), where the upper bound uses convexity of \(F\). By composition \(\eta_q(\lambda^j)\le\eta_q(\lambda)^j\). In addition \(F(x)/x^2\) is continuous and strictly positive on \([0,1]\) with the extended value at zero. Its extrema give \(\eta_q(\lambda^j)\le C_q\lambda^{2j}\) with \(C_q<\infty\). Hence the composition inequality is strict for all sufficiently large \(j\). At \(d=1/\eta_q(\lambda)\), this gives
\[
\mathcal R_q(d,\lambda)
\le (d-p)\sum_{j\ge1}p^{j-1}\eta_q(\lambda^j)
<\frac{(d-p)\eta_q(\lambda)}{1-p\eta_q(\lambda)}
=1 .
\]
Continuity then gives the improvement at a larger degree for every fixed \(\lambda\).

For the five-community certificate, \(p\) lies strictly between \(0.3339275518\) and \(0.3339275520\) by interval evaluation of \(\ln(p/d)+d-p\) at these endpoints. Use \(H(x)=F(x)/x^2\), extended at zero. It is convex on \([0,1]\) because
\[
H(x)=\int_0^1(1-v)F''(vx)\,dv,\qquad
F''(x)=\frac{q-1}{(1+(q-1)x)(1-x)}
\quad(0\le x<1).
\]
The denominator of \(F''\) is positive and concave on \([0,1)\), so its reciprocal is convex there, and \(H\) extends continuously to 1. On each dyadic interval, bound \(H\) from below by its midpoint tangent and \(H(\lambda^j x)\) from above by the larger value at the two endpoints. This bounds the first eight terms of \(\sum_j p^{j-1}\lambda^{2j}H(\lambda^j x)/H(x)\). The tail from \(j=9\) is at most \(\lambda(p\lambda)^8/(1-p\lambda)\) by convexity of \(F\). Use the lower endpoint for \(p\) in \(d-p\) and the upper endpoint for all nonnegative powers of \(p\). The old KL criterion fails already at \(x=9/20\). The other comparisons use Banks et al. (5) and Gu–Polyanskiy (224) directly. All logarithms in these comparisons and in the interval cover are enclosed by a rational series with a geometric remainder.

### 3. Near-noiseless slope of the bound

Let \(\lambda=e^{-\varepsilon}\) and \(d=1+c\varepsilon\) with \(c>0\) fixed. From \(-\ln(1-s)=ds\) and \(d\downarrow1\), \(s\to0\) and \(s=2c\varepsilon+O(\varepsilon^2)\). Thus \(1-p=c\varepsilon+O(\varepsilon^2)\), \(\mu\to2\), and \(\varepsilon L\) converges in distribution to an exponential of rate \(c\). Joint continuity of \(R(t,x)=t^2H(tx)/H(x)\) on \([0,1]^2\) makes the convergence of \(\mathbb E R(e^{-\varepsilon L},x)\) uniform in \(x\). For example, use a finite net in \(x\) by uniform continuity and apply weak convergence at each point of the net. It follows that the limiting multiplier is
\[
r(c)=2\max_{0\le x\le1}\mathbb E R(e^{-E/c},x),\qquad E\sim\mathrm{Exp}(1).
\]
It is continuous and strictly increasing in \(c\): continuity follows from dominated convergence together with uniform continuity in \(x\), and for strict increase one can evaluate at a maximizing \(x\) for the smaller \(c\), since \(R(t,x)\) is strictly increasing in \(t\) for every \(x\).

For \(q\ge3\), the logarithmic derivative \(xF'(x)/F(x)\) tends to 2 at zero, dips below 2 by the cubic expansion, and tends to infinity at 1. It therefore attains \(\gamma_q<2\) in the interior, with \(\gamma_q>1\) by strict convexity. Integrating it gives
\[
R(e^{-\varepsilon},x)\le e^{-\gamma_q\varepsilon}.
\]
Evaluating at an interior minimizer of the derivative gives a matching first-order lower bound \(1-\gamma_q\varepsilon+O(\varepsilon^2)\) on \(\eta_q(e^{-\varepsilon})\). For any positive \(t\), \(R(e^{-t},x)<e^{-\gamma_q t}\) for all \(x\in[0,1]\). At zero this uses \(\gamma_q<2\). At positive \(x\), equality would force the logarithmic derivative to equal \(\gamma_q\) on an interval, which its analyticity and nonconstant behavior preclude. This argument also works from \(x=1\) by integrating on a strict interior subinterval. At \(c=\gamma_q\) the maximum of the integrals is attained, so \(r(\gamma_q)<2\gamma_q/(\gamma_q+\gamma_q)=1\). At \(c=2\), the value at \(x=0\) gives 1 and the derivative in \(x\) at zero is positive. Indeed the linear term of \(R(e^{-t},x)\) is \(\frac{q-2}{3}e^{-2t}(1-e^{-t})x\), with a remainder \(O(x^2)\) uniform over \(t\ge0\) from the expansion of \(H\). Therefore \(r(2)>1\). Continuity and strict increase give the unique \(c_q\).

For fixed \(\lambda\), the multiplier is increasing in \(d>1\). To see this set \(m=ds\), so \(d=m/(1-e^{-m})\) is strictly increasing in \(m>0\). The single-child probability is \(p=m/(e^m-1)\), strictly decreasing in \(m\). Thus \(L\) is stochastically decreasing, and \(R(\lambda^L,x)\) increases in stochastic order. The conditional mean \(\mu\) of a Poisson-\(m\) variable given at least two increases in \(m\) by the increasing likelihood ratio of these conditioned laws. Together these prove the monotonicity. Evaluating at \(d=1+c\varepsilon\) for fixed \(c\) on either side of \(c_q\) now yields the claimed first-order slope of the criterion.

## Verification

Run `python3 attempts/sbm-multi-community-threshold/code/potts_path_certificate.py` from the repository root. The replay covers \([0,1]\) by 164 dyadic intervals, uses 12 terms of the logarithm series after range reduction, and certifies the comparison criteria and \(\mathcal R_5<9999/10000\) with rational arithmetic. This is a certificate for one parameter point. The all-parameter comparison and the near-noiseless slope are analytic.

I checked the published Gu–Polyanskiy Theorem 7, Proposition 17, and Figure 4, Banks et al.'s COLT paper and its assortative versus disassortative claims, and Mossel–Sly–Sohn's Theorem 2.1 in the final author version. Searches included “Potts reconstruction Galton Watson backbone survival entropy contraction chains,” “Potts nonreconstruction degree one chains strong data processing,” and “assortative stochastic block model five communities best impossibility lower bound.” The entropy and tree-to-graph inputs are prior results. The contribution here is the bound from the common posterior across geometrically distributed path lengths, including its strict gain and first-order comparison. The general comparison is with the single-edge Gu–Polyanskiy criterion, and the rational example also compares with their (224) and the Banks et al. bound. The original catalog discussion of below-Kesten–Stigum results needs sign qualifications: the cited Banks et al. construction gives examples for \(q\ge5\) in the disassortative regime and \(q\ge11\) in the assortative regime. The cited Abbe–Sandon ISIT abstract's \(q=5\) example is disassortative.

## Dead ends

The full assortative threshold is still open here. For \(q\ge3\), at Kesten–Stigum equality \(d\lambda^2=1\), the value of the compressed multiplier at \(x=0\) is \((d-p)\lambda^2/(1-p\lambda^2)=1\), and its derivative at zero is positive by the cubic expansion. Thus the criterion stops below Kesten–Stigum even for the four-state model where the October 2026 theorem reaches equality. Reaching the threshold by this approach would require information about which posterior distributions can actually arise during broadcasting, beyond the entropy-only maximization. In particular this attempt does not provide a Lean proof of the frozen four-community statement.

## References

- Earlier attempts `2026-12-02-codex-open-entropy.md`, `2026-12-03-codex-wave-sbm.md`, and `2026-12-03-codex-attack-sbm.md`.
- Y. Gu and Y. Polyanskiy, “Non-linear Log-Sobolev Inequalities for the Potts Semigroup and Applications to Reconstruction Problems,” *Commun. Math. Phys.* **404**, 769–831, 2023. [Published version](https://people.lids.mit.edu/yp/homepage/data/nlsi_potts.pdf).
- J. Banks, C. Moore, J. Neeman, and P. Netrapalli, “Information-theoretic thresholds for community detection in sparse networks,” *COLT*, PMLR **49**, 383–416, 2016. [Proceedings paper](https://proceedings.mlr.press/v49/banks16.pdf).
- E. Mossel, A. Sly, and Y. Sohn, “Exact phase transitions for stochastic block models and reconstruction on trees,” *Ann. Probab.* **53**(3), 967–1018, 2025. [Final author version](https://arxiv.org/html/2212.03362v2).
- E. Mossel, A. Sly, and Y. Sohn, “Weak recovery, hypothesis testing, and mutual information in stochastic block models and planted factor graphs.” [Author preprint v2](https://arxiv.org/html/2406.15957v2).
- E. Abbe and C. Sandon, “Crossing the KS threshold in the stochastic block model with information theory,” ISIT, 2016. [Authors' institutional publication record](https://collaborate.princeton.edu/en/publications/crossing-the-ks-threshold-in-the-stochastic-block-model-with-info/).
- OpenAI, “The Reconstruction Threshold for the Ferromagnetic Four-State Potts Model,” October 2026. [Author release](https://github.com/openai/math/tree/main/preprints/The-Reconstruction-Threshold-for-the-Ferromagnetic-Four-State-Potts-Model-October-5-2026).
