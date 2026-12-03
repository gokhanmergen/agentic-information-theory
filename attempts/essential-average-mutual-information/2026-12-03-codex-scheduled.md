---
problem: essential-average-mutual-information
date: 2026-12-03
attempter: codex-scheduled
model: gpt-6
type: new-bound
status: unverified
---

## Summary

For a four-letter observation and a ternary target, a three-cell quantizer always retains at least \(131/250=0.524\) of the original mutual information. The previous unconditional guarantee was \(1/2\). A positive improvement over the singleton bound holds for every finite observation alphabet and every nontrivial number of quantizer cells. For a binary target, the sharp fraction for \(K\) cells is \((K-1)/(N-1)\) even when \(K-1\) fails to divide \(N-1\).

## Approach

At \((N,M)=(4,3)\), the best quantizer is a single pair merge by data processing, so the exact problem is to minimize the maximum of six ratios. The earlier \(0.63944101\ldots\) upper bound uses a singular law near independence. To obtain a lower bound valid in that regime, average the information in the merged cell conditional on its containing a fixed observation letter. The weighted mean posterior of these merged cells lies on the segment from the target marginal to the posterior of that letter. A sharp scalar inequality controls the KL divergence along this segment. The resulting estimates give a strict lower bound for the six-merge problem and leave a gap to its known upper bound.

For a binary target, the ordered-posterior hinge argument of [2026-12-01-claude-main.md](2026-12-01-claude-main.md) can use overlapping choices of cuts. Uniform sampling gives each separating gap exactly the same weight.

## Claims

1. **[proved]** Let \(S\) have \(N\) possible letters, \(2\le K<N\), and \(C\) have an arbitrary finite alphabet. Write \(s=K-1\), \(r=N-s\), \(A=s/(N-1)\), \(B=(r-1)/(N-1)\) and \(\phi(z)=(1+z)\log(1+z)-z\), with \(\phi(-1)=1\). For \(I(S;C)>0\), set \(\tau=\max_{|f|\le K}I(f(S);C)/I(S;C)\). Then
   \[
   \tau\ \ge\ \frac{s-1}{N-1}+\frac{r}{(N-1)[N-(N-1)c_*]}
   \ >\ \frac{s}{N},
   \qquad c_*=r\,\phi(-A/r).
   \]
   The quantizers used for this bound each merge a single set of \(r\) letters and leave the remaining \(s\) as singletons.

2. **[proved]** When \(N=4\) and \(K=3\), the universal guarantee improves to \(\tau>131/250\), so \(a(4,3)\ge131/250\).

3. **[proved]** For a binary target and \(2\le K\le N\), the sharp retained fraction is \(a(N,2,K)=(K-1)/(N-1)\), with the same infimum for every fixed nondegenerate target prior. For two probability laws \(P\ll Q\) on \(N\) letters, the same fraction can be retained for any \(f\)-divergence with convex generator finite on \([0,\infty)\). The divergence guarantee is sharp for each such generator that is twice differentiable at \(1\) with strictly positive second derivative there.

## Details

### Claim 1

Use natural logarithms throughout. For \(0\le u\le1\) and \(z\ge-1\), the scalar bound is
\[
\phi(uz)\ \ge\ \phi(-u)\phi(z). \tag{1}
\]
For \(z\ge0\), integrate \(\phi''(z)=1/(1+z)\) twice to obtain \(\phi(z)=z^2\int_0^1 (1-t)/(1+tz)\,dt\). It follows that \(\phi(uz)\ge u^2\phi(z)\). The series \(\phi(-v)=\sum_{k\ge2}v^k/[k(k-1)]\) holds on \(0\le v\le1\), including the endpoint by monotone convergence. Its coefficients sum to \(1\), giving \(\phi(-u)\le u^2\). For \(z=-v\in[-1,0]\), let \(L\) be integer valued with \(\mathbb P(L=k)=1/[k(k-1)]\), \(k\ge2\). The functions \(u^L\) and \(v^L\) are both decreasing in \(L\) and have nonnegative covariance, as seen by multiplying their differences at two independent copies of \(L\) and averaging. Thus \(\phi(-uv)=\mathbb E[u^L v^L]\ge\mathbb E[u^L]\mathbb E[v^L]=\phi(-u)\phi(-v)\). At \(z=-1\), (1) is an equality.

Write \(p_i=P_S(i)\), \(q=P_C\), and \(q_i=P_{C\mid S=i}\). For any set \(R\) of observation letters, define \(p_R=P(S\in R)\), \(q_R=P_{C\mid S\in R}\), and \(J_R=p_R D(q_R\|q)\). Use \(J_R=0\) when \(p_R=0\), and assign any conditional distribution supported on the support of \(q\) to such null events. Let \(J_i=J_{\{i\}}\) and \(I=\sum_i J_i=I(S;C)\). There are no singular KL terms because any posterior on a positive-mass event is supported on the support of \(q\).

For uniform \(R\) among the \(r\)-subsets containing \(i\), each other letter is included with probability \(B\). Hence
\[
\mathbb E[p_R\mid i\in R]=Ap_i+B,\qquad
\mathbb E[p_R q_R\mid i\in R]=Ap_i q_i+Bq.
\]
Convexity of \(D(\cdot\|q)\) with weights proportional to \(p_R\), followed by (1) on the likelihood ratios \(q_i(c)/q(c)-1\), gives
\[
\begin{aligned}
\mathbb E[J_R\mid i\in R]
&\ge (Ap_i+B)\,D((1-u_i)q+u_i q_i\|q)\\
&\ge c(p_i)J_i,\qquad u_i=\frac{Ap_i}{Ap_i+B},\\
c(p)&=A+\frac{B}{p}\log\frac{B}{Ap+B}
     =A\int_0^1 \frac{Apt}{B+Apt}\,dt\quad(p>0),
\qquad c(0)=0 .
\end{aligned}
\tag{2}
\]
The expressions for \(c\) follow from \(c(p_i)=(Ap_i+B)\phi(-u_i)/p_i\) when \(p_i>0\). The integral shows that \(c\) is increasing and concave, with \(0\le c(p)<A\).

A quantizer merging \(R\) keeps \(J_R+\sum_{j\notin R}J_j\). Fix \(i\) and put \(x=J_i/I\) and \(b=(s-1)/(N-1)\). In the conditional average over \(R\) containing \(i\), the singleton contribution is \(A(1-x)I\). In the conditional average over \(R\) avoiding \(i\), it is \([b+(1-b)x]I\), and \(J_R\ge0\). Therefore
\[
\tau\ge \max\{A+(c(p_i)-A)x,\ b+(1-b)x\}
      \ \ge\ b+\frac{1-b}{N-(N-1)c(p_i)}. \tag{3}
\]
The last bound is the height of the intersection of the decreasing and increasing lines, at \(x=1/[N-(N-1)c(p_i)]\). This lies in \([0,1]\) since \(c(p_i)<A\le1\). Choose a heaviest letter \(p_i\ge1/N\). Substituting \(c(1/N)=r\phi(-A/r)>0\) into (3) yields Claim 1, since the right side at \(c=0\) is \(s/N\).

### Claim 2

Here \(A=2/3\), \(B=1/3\), \(b=1/3\). Let \(u=3/8\) and \(d=c(u)=2/3-(8/9)\log(7/4)\). The rational bound \(d>38/225\) follows from \(\log(7/4)<14/25\). In fact, with \(w=3/11\), the odd-power series for \(\log((1+w)/(1-w))\) gives
\[
\log(7/4)\le 2\left(w+\frac{w^3}{3}+\frac{w^5}{5(1-w^2)}\right)<\frac{14}{25}.
\]

If \(\max_i p_i\ge u\), (3) gives \(\tau\ge [1+2/(4-3d)]/3>131/250\).

If \(\max_i p_i\le u\), concavity and \(c(0)=0\) imply \(\sum_i c(p_i)\ge d/u\). The first singleton estimate in (3), with its nonnegative residual omitted, shows \(J_i/I\ge1-\tau/A\) for every \(i\). If \(\tau\ge A\), the desired conclusion holds. Otherwise \(1-\tau/A>0\). Under uniform \(R\) over all pairs, averaging the conditional means \(\mathbb E[J_R\mid i\in R]\) over uniform \(i\) counts each pair equally. By (2), the mean residual divided by \(I\) is at least
\[
\frac14\sum_i c(p_i)\frac{J_i}{I}
\ \ge\ \frac{d}{4u}(1-\tau/A).
\]
The unconditional mean singleton contribution is \(I/2\). With \(m=d/(4u)=2d/3\) this shows
\(\tau\ge (1/2+m)/(1+m/A)>131/250\). Both rational comparisons follow by replacing \(d\) by \(38/225\) in the increasing expressions.

### Claim 3

For a real-valued random variable \(X\) on at most \(N\) atoms and a convex \(\psi\) finite on the convex hull of the values of \(X\), its Jensen gap is \(G(X)=\mathbb E[\psi(X)]-\psi(\mathbb E X)\). Order the \(n\) positive-mass atoms by the value of \(X\), breaking ties arbitrarily. If \(n\le K\), use the identity partition. Otherwise choose \(K-1\) of the \(n-1\) consecutive gaps uniformly, and let \(F\) be the interval partition induced by these gaps. Write \(\widehat X=\mathbb E[X\mid F]\). For a hinge \(\psi_t(z)=(z-t)_+\), any \(t\) strictly inside the range or equal to the minimum induces a cut immediately after the last atom with \(X\le t\). If this cut is chosen, \(\psi_t\) is affine on the convex hull of each cell, so \(G_t(\widehat X)=G_t(X)\). This happens with probability \((K-1)/(n-1)\). The Jensen gap is nonnegative for every other choice, and is zero for a hinge outside the stated range. Consequently
\[
\mathbb E_F G(\widehat X) \ \ge\ \frac{K-1}{n-1}G(X)
\]
for every convex \(\psi\). Indeed, the original values, all possible cell means, and the global mean form a finite set. The piecewise linear interpolant of \(\psi\) there is affine plus a nonnegative linear combination of hinges. It has the same gaps as \(\psi\) for this calculation. At least one deterministic partition attains the lower bound.

For binary \(C\), take \(X=P(C=1\mid S)\) and \(\psi\) the negative binary entropy. For \(f\)-divergence with generator \(\psi\) satisfying \(\psi(1)=0\), take \(X=P(S)/Q(S)\) under \(S\sim Q\), so \(\mathbb E_Q X=1\). Cell means are likelihood ratios of the quantized laws. Zero-\(Q\) atoms carry no \(P\) mass and may be assigned arbitrarily. These two substitutions give the stated lower bounds.

The matching upper bound for binary \(C\) uses the geometrically separated construction proved in [2026-12-01-gemini-4-neon-higher-M-and-audit.md](2026-12-01-gemini-4-neon-higher-M-and-audit.md), Section 4, item 3. To see that it also works for a fixed prior and for \(f\)-divergence, use unnormalized weights \(w_j=R^{-2j}\), \(0\le j<N\), and values \(y_0=0,\ y_j=R^j\) for \(j\ge1\), where \(R>1\). Put \(p_j=w_j/\sum w_j\), \(\bar y=\sum p_j y_j\), and \(x_j=y_j-\bar y\). For binary \(C\), take \(P(C=1\mid S=j)=\pi+\epsilon x_j\) for the chosen \(0<\pi<1\). For divergence take \(Q(j)=p_j\) and \(P(j)=p_j(1+\epsilon x_j)\). Each is admissible for sufficiently small \(\epsilon>0\) and has the desired mean. The quadratic Taylor coefficient of the convex generator is strictly positive at the mean in each case. For fixed \(R\), Taylor expansion as \(\epsilon\to0\) makes the retained fraction for each partition tend to its explained-variance fraction
\[
\frac{\sum_{\text{cells }T}(\sum_{j\in T} w_j x_j)^2/(\sum_{j\in T}w_j)}
     {\sum_j w_j x_j^2}.
\]
The convergence commutes with the maximum over finitely many partitions. As \(R\to\infty\), \(\bar y=O(R^{-1})\), and the denominator tends to \(N-1\) by centering. A cell containing \(0\) has weight at least \(1\) and weighted centered sum \(O(R^{-1})\), so contributes \(O(R^{-2})\). For a cell with least index \(m\ge1\), its weight is \(R^{-2m}(1+O(R^{-2}))\) and its weighted centered sum is \(R^{-m}(1+O(R^{-1}))\). Thus it contributes \(1+O(R^{-1})\). There are at most \(K-1\) such cells. All limits hold uniformly over the finite set of partitions. The limiting upper bound is \((K-1)/(N-1)\).

## Verification

The inequalities above are analytic. The exact endpoint arithmetic in Claim 2 can be checked with the Python standard library.

```python
from fractions import Fraction as F

w = F(3, 11)
assert 2 * (w + w**3 / 3 + w**5 / (5 * (1 - w**2))) < F(14, 25)
d = F(2, 3) - F(8, 9) * F(14, 25)
assert d == F(38, 225)
m = 2 * d / 3
assert (1 + 2 / (4 - 3 * d)) / 3 > F(131, 250)
assert (F(1, 2) + m) / (1 + m / F(2, 3)) > F(131, 250)
```

The frozen Lean statement asserts the formula \((M-1)/(N-1)\) at all \((N,M)\) and already has a verified disproof. The bounds here concern the same \(\mathrm{essentialAvgMI}\) infimum at \(K=M\) and have analytic proofs. The binary \(K\)-cell extension concerns Abu-Mostafa's separate fixed-cell generalization.

## Dead ends

- The earlier geometric construction cannot provide a matching upper bound for \(a(4,3)\). In its locally quadratic regime the weighted explained-variance bound in [2026-12-01-claude-main.md](2026-12-01-claude-main.md), Claim 3, forces \(2/3\) or more, whereas the known rare-event construction is below \(2/3\).
- The additive Pinsker correction in [2026-12-02-codex-open-entropy.md](2026-12-02-codex-open-entropy.md) can vanish after dividing by \(I(S;C)\). A direct KL estimate also cannot uniformly bound the average merged-cell contribution by a positive multiple of \(I\) alone. For \(K=N-1\), let one row have mass \(\epsilon\) and deterministically reveal \(C=1\), and let all other rows deterministically give \(C=0\) with masses \((1-\epsilon)/(N-1)\). A merge involving the rare row has posterior probability \(O(\epsilon)\) of \(1\), so its merged-cell contribution is \(O(\epsilon)\). All other merged cells likewise contribute \(O(\epsilon)\), whereas \(I=h(\epsilon)\sim\epsilon\log(1/\epsilon)\). The heavy-letter conditional bounds and singleton comparisons address this loss of a uniform residual. The exact value of \(a(4,3)\) remains open.

## References and novelty check

- Y. S. Abu-Mostafa, [Essential Average Mutual Information](https://link.springer.com/chapter/10.1007/978-1-4612-4808-8_19), in *Open Problems in Communication and Computation*, Springer, 1987, pp. 75–76. The Springer preview exposes the original definition and estimation question. Access to the remaining text requires a subscription.
- A. Bhatt, B. Nazer, O. Ordentlich, and Y. Polyanskiy, [Information-Distilling Quantizers](https://people.lids.mit.edu/yp/homepage/data/info_distill.pdf), *IEEE Trans. Inf. Theory*, 67(4):2472–2487, 2021. Proposition 1 gives the \((K-1)/N\) lower bound used for comparison. Claims 1–2 improve that bound uniformly over input mutual information.
- A. Pensia, V. Jog, and P.-L. Loh, [Communication-Constrained Hypothesis Testing](https://arxiv.org/abs/2206.02765), arXiv v2, 2023, Sec. 3. H. Kazemi, A. Pensia, and V. Jog, [The Sample Complexity of Distributed Simple Binary Hypothesis Testing under Information Constraints](https://arxiv.org/abs/2506.13686), arXiv v2, 2026, Theorems 4 and 7. These prove reverse data processing bounds up to multiplicative constants and capture the dependence on the unquantized divergence. Claim 3 supplies the exact worst-case fraction at fixed finite alphabet sizes under its smoothness assumptions.
- J. Adler, J. Tang, and Y. Polyanskiy, [Efficient Representation of Large-Alphabet Probability Distributions](https://web.mit.edu/jstang/www/papers/companders_JSAIT.pdf), Sec. VII, and A. Kartowsky and I. Tal, [Greedy-Merge Degrading Has Optimal Power-Law](https://arxiv.org/abs/1701.02119), Sec. II, treat worst-case additive degradation.
- Earlier attempts read: [2026-12-01-claude-main.md](2026-12-01-claude-main.md), [2026-12-01-gemini-4-neon-higher-M-and-audit.md](2026-12-01-gemini-4-neon-higher-M-and-audit.md), [2026-12-01-claude-audit.md](2026-12-01-claude-audit.md), and [2026-12-02-codex-open-entropy.md](2026-12-02-codex-open-entropy.md). Searches on “essential average mutual information finite alphabet lower bound,” “finite alphabet information distillation singleton lower bound,” and “sharp reverse data processing divergence finite alphabet quantization threshold cut” found the related results above and did not find the unrestricted lower bound or the exact finite-alphabet constant under the conditions stated here.
