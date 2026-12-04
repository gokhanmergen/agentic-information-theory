---
problem: sdpi-kl-vs-chisq-equality
date: 2026-12-03
attempter: codex-wave-sdpi
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

I determine the fixed-reference and channel-level KL contraction constants of sign-linear channels. The class includes arbitrary-rank couplings of two fair sign cubes and gives two-sided KL/$\chi^2$ equality throughout the strictly positive part of that family. The channel-level constant can exceed the fixed-reference one by a factor as large as the number of input coordinates.

## Approach

The frozen ribbon implication already has a kernel-checked disproof. I addressed the remaining equality question, starting with the Gibbs dual test for a general finite channel from `2026-12-02-codex-scheduled.md`. Its rational-exponent decision argument does not directly handle irrational maximal correlation or describe the equality set structurally. I extended the earlier rank-one sign-cube construction by interpolating a matrix norm at every even order. The entropy cost of specifying the input means is exactly separable under the reference law.

## Claims

Let $Q$ be uniform on $\{-1,1\}^n$ with $n\ge1$, $R$ a finite law of full support, and $a:\mathcal Y\to\mathbb R^n$ such that $a(Y)$ under $R$ has a centrally symmetric law. Suppose $\kappa=\max_y\|a(y)\|_1<1$. Write
$$W(y\mid x)=R(y)(1+x^\top a(y)),\qquad M=\mathbb E_R[a(Y)a(Y)^\top],\qquad c=\lambda_{\max}(M).$$
Use natural logarithms, and let $d(t)=D(\mathrm{Bern}((1+t)/2)\Vert\mathrm{Bern}(1/2))$ on $[-1,1]$.

1. **[proved]** At reference $Q$, $s_{\mathrm{KL}}(Q,W)=s_{\chi^2}(Q,W)=c$. For every input $P$ with means $m_i=\mathbb E_P X_i$,
   $$cD(P\Vert Q)-D(PW\Vert R)\ \ge\
     cD\left(P\middle\Vert\bigotimes_i P_i\right)
       + c(1-\kappa^2)\sum_i\big[d(m_i)-m_i^2/2\big]. \tag{1}$$
   If $c>0$, the gap is strictly positive for every $P\ne Q$. For fixed $m$, the product law with these means minimizes this gap.
2. **[proved]** If $Y$ is uniform on $\{-1,1\}^k$ and $a(y)=Ay$ for a real $n\times k$ matrix with $\max_{x,y}|x^\top Ay|<1$, then two-sided equality holds with all four coefficients equal to $\|A\|_{2\to2}^2$. The mean-zero conditional expectation has rank $\operatorname{rank}(A)$.
3. **[proved]** For the general channel above, the channel-level coefficient is
   $$\eta_{\rm KL}(W)=\eta_{\chi^2}(W)=\max_{x\in\{-1,1\}^n}x^\top M x. \tag{2}$$
   If $M\ne0$, the ratio of channel-level to fixed-reference constants lies in $[\operatorname{tr}(M)/c,n]$. The upper endpoint is attained at every dimension by strictly positive two-sided examples.

## Details

### Claims 1 and 2

The symmetry gives $\mathbb E_R a(Y)=0$, so the rows sum to one. The assumption on $\kappa$ makes every entry positive. Since the uniform input has mean zero, $QW=R$. For an input density $1+h$ relative to $Q$, its output density is $1+L m$, with
$$m_i=\mathbb E_Q[h(X)X_i],\qquad (Lm)(y)=a(y)^\top m.$$
The coordinate signs form an orthonormal family in $L^2(Q)$, so $\|m\|_2\le\|h\|_{L^2(Q)}$. Thus the $\chi^2$ quotient is at most $c$. If $c>0$, take a unit top eigenvector $u$ of $M$ and use the feasible inputs $1+\varepsilon u^\top X$ for sufficiently small positive $\varepsilon$. Their $\chi^2$ quotient is exactly $c$. A second-order expansion of $(1+z)\ln(1+z)$ along these inputs shows that their KL quotients converge to $c$. Independence handles $c=0$.

The law of $Lm$ under $R$ is symmetric, so averaging the two signs gives $D(PW\Vert R)=\mathbb E_R d(Lm)$. As a map from counting measure on $[n]$ to measure $R$, $L$ has $\ell^2\to L^2$ norm $\sqrt c$ and $\ell^\infty\to L^\infty$ norm $\kappa$. The formulas also hold for the complex extensions by the positive semidefinite quadratic form and the absolute row sums. Riesz–Thorin at $p=2j$ gives
$$\mathbb E_R |Lm|^{2j}\le c\kappa^{2j-2}\sum_i |m_i|^{2j}\qquad(j\ge1).$$
On $[-1,1]$ the series $d(t)=\sum_{j\ge1} t^{2j}/[2j(2j-1)]$ follows by integrating the power series of $\operatorname{arctanh}(t)$ and using continuity and monotone convergence at the endpoints. Consequently
$$D(PW\Vert R)\le
c\sum_i\{m_i^2/2+\kappa^2[d(m_i)-m_i^2/2]\}.$$
The entropy chain identity
$$D(P\Vert Q)=D\left(P\middle\Vert\bigotimes_i P_i\right)+\sum_i d(m_i)$$
now gives (1). It follows by expanding the log ratio on the support of $P$, which is contained in the support of the product of its marginals. Each nonzero $m_i$ gives $d(m_i)>m_i^2/2$ from the fourth-order term. If all means vanish, the product reference is $Q$ and the first term of (1) is strictly positive for $P\ne Q$. For fixed $m$ the output law is fixed, and the independent law realizes the lowest possible input divergence.

In the cube-to-cube case $M=AA^\top$. The reverse density relative to the reverse product marginals has the same form with $A^\top$, so the preceding proof applies again. The conditional expectation on mean-zero functions factors through the full coordinate span of $X$ and has image given by applying $A^\top$ to that span in the coordinate span of $Y$. This proves the rank assertion. Taking $A=\rho ab^\top$ with unit vectors $a,b$ recovers the earlier weighted sign-cube family.

### Claim 3

By Ordentlich and Polyanskiy's binary-support theorem for $f$-divergences, it suffices to compute the $\chi^2$ channel-level coefficient on every two-row subchannel. Their theorem applies directly to Pearson $\chi^2$. Equality of the channel-level KL and $\chi^2$ coefficients then follows from the standard channel-level identity.

For two distinct inputs $x,x'$ set $u=(x+x')/2$, $v=(x-x')/2$ and write $U=a(Y)^\top u$, $V=a(Y)^\top v$. The two row densities relative to $R$ are $1+U+V$ and $1+U-V$. With reference probability $b$ for the first row, put $s=2b-1$. The fixed-binary-input $\chi^2$ coefficient is
$$K(b)=(1-s^2)\mathbb E_R\frac{V^2}{1+U+sV}
       =(1-s^2)\mathbb E_R\frac{V^2}{1-(U+sV)^2}. \tag{3}$$
The first equality follows by taking the squared output density change and dividing by the input $\chi^2$ change $(b'-b)^2/[b(1-b)]$. The second averages the two signs of $(U,V)$. Since $|U|+|V|\le\kappa<1$, all denominators are positive. For every $s\in[-1,1]$,
$$\frac{(1-s^2)V^2}{1-(U+sV)^2}\le
\frac{(1+s)(U+V)^2+(1-s)(U-V)^2}{2}. \tag{4}$$
To prove it, put $H=U+sV$ and $S=U^2+2sUV+V^2$. The right side of (4) is $S$, which is a convex combination of squares of numbers of absolute value at most one. Since $S-H^2=(1-s^2)V^2$, (4) is equivalent to $H^2(1-S)\ge0$. Taking expectations in (4) bounds $K(b)$ by the convex combination of $x^\top M x$ and $(x')^\top M x'$. This bound holds for every interior $b$. The two-row coefficient is the supremum over these $b$, since a reference point mass admits no distinct absolutely continuous alternative.

To attain (2), use a maximizing $x$, its antipode $-x$, and the fair binary reference. Then $u=0$, $v=x$, and $s=0$ in (3), giving $K(1/2)=x^\top M x$. Averaging $x^\top M x$ over the uniform sign cube gives $\operatorname{tr}(M)$. The upper bound $x^\top M x\le nc$ follows from $\|x\|_2^2=n$. For $A=\delta I_n$ with $0<\delta<1/n$, $\kappa=n\delta<1$ and $M=\delta^2 I_n$, so equality holds in both ratio bounds. These examples have $n$ maximal singular directions and positive entries.

## Verification

The proof treats arbitrary probability vectors, including inputs with zero masses. The comparison of fixed and channel-level constants uses the same $W$ in each case. At a fixed reference with $c>0$ the KL value is approached at the reference, as required by the strict gap elsewhere. The new claims are mathematical arguments with no independent peer review or Lean certification.

## Dead ends

The general equality classification remains open. A direct attempt using the exponential dual reduces to checking a multivariate inequality over all real test vectors. Clearing its exponents requires commensurability, which fails in general even at rational joint laws. The moment argument here uses both central symmetry of the output scores and the separable sharp entropy lower bound of independent input signs. A general singular-vector embedding does not supply either property. Also, channel-level maximality of the uniform input would have been sufficient for Claim 1, but Claim 3 rules out that route whenever $M$ has rank greater than one.

## References and novelty check

- Prior attempts read: `2026-11-27-antigravity-counterexample.md`, `2026-11-27-claude-known-lean-disproof-feasibility.md`, `2026-11-27-gemini-4-neon.md`, `2026-11-28-claude-opus-5-5-review-gemini-circulant-paper.md`, `2026-12-01-claude-opus-5-5-audit.md`, `2026-12-02-codex-open-network.md`, and `2026-12-02-codex-scheduled.md`. The preceding rank-one sign construction and the binary-output and rational tests are the closest results.
- M. Raginsky, [Strong data processing inequalities and $\Phi$-Sobolev inequalities for discrete channels](https://arxiv.org/html/1411.3575v4), IEEE Trans. Inf. Theory 62(6), 3355–3389, 2016, final author version. The local maximal-correlation comparison and tensorization results are standard. The present coupling generally has shared interaction across coordinates.
- A. Makur and L. Zheng, [Comparison of contraction coefficients for $f$-divergences](https://arxiv.org/html/1510.01844v4), Probl. Inf. Transm. 56, 103–156, 2020, author version. Their equality examples include Gaussian laws.
- Y. Polyanskiy and Y. Wu, [Strong data-processing inequalities for channels and Bayesian networks](https://people.lids.mit.edu/yp/homepage/data/simple-IMA.pdf), Theorem 4 for the unrestricted-reference identity.
- O. Ordentlich and Y. Polyanskiy, [Strong data processing constant is achieved by binary inputs](https://dspace.mit.edu/entities/publication/7c65a1f4-380d-4e0a-a0bc-7acbef9fb721), IEEE Trans. Inf. Theory 68(3), 1480–1481, 2022, Theorem 2 in the accepted version. The reduction to two rows is theirs. The antipodal optimizer and its quadratic formula are specific to the class here.
- Searches on December 3 for rank-one and higher-rank finite SDPI equality, Rademacher and linear conditional expectations, and fixed-reference KL contraction turned up the references above and binary constructions. The September 2026 preprint [Contraction of Rényi divergences for discrete channels](https://arxiv.org/abs/2609.34570) places its equality theorem in the distribution-independent setting. I found no earlier statement of (1) or (2) for this sign-linear class.
