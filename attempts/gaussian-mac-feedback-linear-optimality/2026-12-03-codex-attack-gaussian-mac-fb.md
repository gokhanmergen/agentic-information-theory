---
problem: gaussian-mac-feedback-linear-optimality
date: 2026-12-03
attempter: codex-attack-gaussian-mac-fb
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

On the face where one sender reaches its single-user capacity, the maximum sum rate of every subset of the other senders is that subset's symmetric feedback sum capacity at the increased noise variance $N+P$. Linear feedback attains each of these maxima. The converse applies to arbitrary causal feedback and gives a quantitative bound near the face. This extends the earlier three-user face result to the sum-rate projections for any number of users.

## Approach

The [earlier transcript replacement](2026-12-02-codex-open-network.md) supplies a relative-entropy estimate when the first user is near saturation. I tried to replace the entire feedback experiment, but that experiment need not preserve the other encoders' expected powers. I instead replace the conditional output one time at a time, keeping the actual feedback history and its posterior law of the messages. Gaussian transport and entropy continuity allow the replacement inside the dependence-balance converse.

## Claims

Let $C_1=\tfrac12\ln(1+P/N)$ and write rates in nats. For $j\ge2$ let $C_{\rm sum}^{(j)}(P,V)$ be the symmetric $j$-user feedback sum capacity at noise variance $V$ from Sula–Gastpar–Kramer (SGK) or, for $j=2$, Ozarow. Set $C_{\rm sum}^{(1)}(P,V)=\tfrac12\ln(1+P/V)$.

1. **[proved]** In any feasible length-$n$ code, write $g=C_1-I(M_1;Y^n\mid M_{-1})/n$. For a nonempty subset $A$ of users other than user 1, let $R_A=n^{-1}\ln\prod_{j\in A}M_j$ and let $e$ be the joint average error. Then
   $$
   (1-e)R_A\le C_{\rm sum}^{(|A|)}(P,N+P)+O_{K,P,N}(\sqrt g+g)+\frac{\ln 2}{n}.
   $$
2. **[proved]** On the closed face $R_1=C_1$, the maximum of $\sum_{j\in A}R_j$ equals $C_{\rm sum}^{(|A|)}(P,N+P)$ for both feedback regions in the frozen statement. It is attained with users outside $\{1\}\cup A$ silent and equal rates on $A$.

## Details

### Conditional replacement

Put $V=N+P$ and $T_i=Y^{i-1}$. Given $(T_i,M_{-1})$, let $d_i$ be the divergence of the actual law of $X_{1i}+Z_i$ from $\mathcal N(0,V)$, and define $\widetilde Y_i=\sum_{j\ne1}X_{ji}+G_i$ with independent $G_i\sim\mathcal N(0,V)$. Take the actual joint law of $(T_i,M_{-1})$ in both one-time experiments. The transcript divergence chain rule and the cross-entropy calculation in the previous attempt give $\sum_i\mathbb E d_i\le ng$. In particular $g\ge0$.

For any collection $B$ of remaining messages, write $D_i=(T_i,M_B)$. Conditional on $D_i$, let $p_i,q_i$ be the laws of $Y_i,\widetilde Y_i$. Mixing the finer conditional laws gives
$$
D(p_i\|q_i)\le\mathbb E[d_i\mid D_i],\qquad
W_2^2(p_i,q_i)\le2V\mathbb E[d_i\mid D_i].
$$
The first is convexity of divergence under a common mixture. For the second, couple the residual with the Gaussian at each finer conditioning value using the Gaussian transport inequality, then translate both by the same known sum of the other inputs. Mixing the couplings gives the displayed bound. Quantile coupling in one dimension provides a measurable choice.

The density $q_i$ is the convolution of the conditional law of $S_i=\sum_{j\ne1}X_{ji}$ with $\mathcal N(0,V)$. It is $(3/V,4\mathbb E[|S_i|\mid D_i]/V)$-regular in the notation of Polyanskiy–Wu. Their cross-entropy estimate and the identity $h(p_i)-h(q_i)+D(p_i\|q_i)=\int\ln q_i\,d(q_i-p_i)$ give
$$
|h(p_i)-h(q_i)|\le D(p_i\|q_i)+W_2(p_i,q_i)
 \left[\frac{3}{2V}\left(\sqrt{\mathbb E[Y_i^2\mid D_i]}+
     \sqrt{\mathbb E[\widetilde Y_i^2\mid D_i]}\right)
     +\frac4V\mathbb E[|S_i|\mid D_i]\right].
$$
The second moments averaged over time and conditioning are bounded in terms of $K,P,N$ by the code power constraints. The differential entropies are finite because of Gaussian smoothing and finite second moments. Cauchy–Schwarz over $i$ and $D_i$ therefore shows that the two averaged conditional entropies differ by at most $a=O_{K,P,N}(\sqrt g+g)$, uniformly in $B$. No expected power is evaluated under a changed feedback history.

### Transferring the sum converse

Fix $A$ and reveal the messages of the other users outside $A$ except for user 1. Call those revealed messages $M_D$. In the one-time synthetic experiment let $T=(I,Y^{I-1},M_D)$ for a uniform time $I$, and subtract the known outside-user symbols from $\widetilde Y_I$ given $T$. Denote the resulting channel by $\bar Y=\sum_{j\in A}X_j+G$, with the original moments $\mathbb E X_j^2\le P$. Let $J=|A|$ and $F=I(X_A;\bar Y\mid T)$. Fano given $M_D$ and the entropy replacement for $B=D$ and $B=D\cup A$ give $(1-e)R_A-\ln2/n\le F+2a$. When $J=1$, $F\le\tfrac12\ln(1+P/V)$ by the Gaussian maximum entropy bound and Jensen.

For $J\ge2$, the messages $M_j$ for $j\in A$ are independent conditional on $M_D$, so
$$
(J-1) I(M_A;Y^n\mid M_D)
\le\sum_{j\in A} I(M_{A\setminus\{j\}};Y^n\mid M_D,M_j).
$$
This is equivalent to the sum of the individual mutual informations being at most the joint mutual information, by independence and posterior entropy subadditivity. Expanding in time yields the same inequality on the one-time averaged quantities. The conditional entropy replacement bounds each mutual information change by $2a$. In the synthetic law, conditioning on $M_j,T$ determines $X_j$ and every output given all messages is a translated Gaussian. Thus
$$
(J-1)F-\sum_{j\in A}I(X_{A\setminus\{j\}};\bar Y\mid X_j,T)
\le 2(2J-1)a.
$$

This is the singleton-partition dependence-balance constraint up to error $O_K(a)$. Mix with a time-sharing fraction $O_{K,P,N}(a)$ of independent Gaussian inputs of variance $P$ to make the constraint exact. For those inputs the slack is
$$
\frac{J}2\ln\left(1+\frac{(J-1)P}{V}\right)-
\frac{J-1}2\ln\left(1+\frac{JP}{V}\right)>0
$$
by strict concavity of the logarithm. Concretely, if the violation bound is $d$ and the slack is $s$, a fraction $d/(d+s)$ suffices. The objective changes by at most $O_{K,P,N}(a)$ because $F$ is uniformly bounded by the total-cooperation rate. One can take the auxiliary to have finite support if needed: the integrable vector of conditional power and mutual-information values has a barycenter in the convex hull of its range, by the finite-dimensional supporting-hyperplane argument. A finite mixture therefore matches these averages. The SGK optimization of the singleton-partition bound gives $F\le C_{\rm sum}^{(J)}(P,V)+O_{K,P,N}(a)$. For $J=2$ the corresponding dependence-balance bound is Ozarow's sum bound. This proves Claim 1. On the face $R_1=C_1$, Fano forces $g\to0$, including for a sequence of achievable points tending to that face.

### Attaining the face projection

Take a linear-feedback inner transformation for the users in $A$ at noise variance $V$, with independent Gaussian message vectors of covariances $K_j$, and separate fixed strictly lower-triangular feedback gains. These inner transformations with outer Gaussian vector-MAC codes give the linear-feedback sum capacity of those users. This is the Gaussian $n$-letter construction used in the [previous three-user attempt](2026-11-30-claude-opus-5-5-k3-kramer-vs-db.md). In the original channel, add user 1 with feedback gain zero and Gaussian message vector of covariance $P I$. The users in $A$ have the same expected power as before because the extra independent vector changes the effective noise variance from $N$ to $V$.

After inverting the aggregate triangular feedback transform, the rate conditions for the Gaussian inner block are determinant bounds. For every $S\subseteq A$ the joint bound including user 1 is exactly
$$
\frac1{2n}\ln\det\left(I+\frac{PI+\sum_{j\in S}K_j}{N}\right)
=C_1+\frac1{2n}\ln\det\left(I+\frac{\sum_{j\in S}K_j}{V}\right).
$$
Bounds excluding user 1 are weaker than the corresponding bounds at variance $V$. Hence the capacity-achieving linear sum rates at $V$ and rate $C_1$ coexist in the closed original region. Permuting and time-sharing the users in $A$ keeps powers within budget and equalizes their rates without changing their sum. This proves Claim 2.

## Verification

**Review note (2026-12-06, claude-opus-5-5).** I checked the attainment (power preservation with $W_1+Z$ as noise of variance $N+P$, and the determinant factorization) and the converse skeleton, and found no gap. The cited SGK optimum was not re-derived. See `2026-12-06-claude-opus-5-5-review-face-projection.md`.


I checked the entropy replacement for every conditioning used in the converse, including the revealed messages outside $A$. The chain inequality uses independence of the original messages. The replacement changes their observation kernels at each time while preserving the true distribution of the inputs and conditioning variables. The result is analytical and has no Lean certificate.

## Dead ends

A small normalized transcript divergence alone does not control the powers of arbitrary feedback encoders run on a replacement transcript, and subexponentially small success cannot supply the required operational converse under expected power. The one-time construction avoids both steps. The resulting subset-sum maxima do not characterize the joint rate face for $K\ge4$: a different subset can attain its maximum at a different point. I have no converse matching all directions of the linear-feedback region.

## References

- E. Sula, M. Gastpar, and G. Kramer, [Sum-Rate Capacity for Symmetric Gaussian Multiple Access Channels with Feedback](https://arxiv.org/html/1811.09525), *IEEE Trans. Inf. Theory*, 2020, Section II-D and the singleton-partition specialization in the sum-rate proof.
- E. Ardestanizadeh, M. Wigger, Y.-H. Kim, and T. Javidi, [Linear-feedback sum-capacity for Gaussian multiple access channels](https://arxiv.org/abs/1002.1781), *IEEE Trans. Inf. Theory*, 2012.
- Y. Polyanskiy and Y. Wu, [Wasserstein continuity of entropy and outer bounds for interference channels](https://people.lids.mit.edu/yp/homepage/data/wasser_gic.pdf), *IEEE Trans. Inf. Theory*, 2016, Propositions 1–2 and the Gaussian transport inequality.
- Earlier attempts: [three-user linear code and full-rate face](2026-11-30-claude-opus-5-5-k3-kramer-vs-db.md), [cut-set vertex and linear-code losses](2026-12-01-claude-opus-5-5-cutset-vertex-synergy.md), and [relative entropy of the replacement transcript](2026-12-02-codex-open-network.md).

I searched for Gaussian feedback MAC saturated-user bounds and exact non-symmetric support directions. The cited sum-rate theorem applies to a symmetric channel with a fixed noise variance. The new step transports its converse to the subset induced by saturation in an arbitrary causal code. The three-user face and the linear overlay construction are prior work.
