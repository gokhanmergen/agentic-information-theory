---
problem: bernoulli-capacity-prior-atoms
date: 2026-12-02
attempter: codex-open-codes
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

At the endpoint scale \(x=n\theta\), a capacity-achieving Bernoulli prior has at most \(O(1+M)\) atoms with \(x\le M\), with an absolute constant for all \(n,M\). A scaled divergence formula also shows that every subsequential limit of the rescaled priors satisfies a Poisson contact condition and has unbounded, locally discrete support.

## Claims

Use natural logarithms. Let \(\pi_n^*\) be the capacity-achieving prior, \(Q_n\) its output law, and \(\mu_n\) the pushforward of \(e^{C_n}\pi_n^*\) under \(\theta\mapsto n\theta\).

1. **[proved]** There are absolute constants \(A,c>0\) such that for all \(n\ge1\) and \(0\le M\le n\) the number of atoms of \(\pi_n^*\) in \([0,M/n]\) is at most \(A(1+M)\). There is no atom with \(0<n\theta<c\). The same conclusions hold at the right endpoint by reflection.
2. **[proved]** The \(\mu_n\) are vaguely relatively compact on \([0,\infty)\). Every subsequential limit \(\mu\) along \(n\to\infty\) induces strictly positive scaled Poisson output masses \(a_s=\int e^{-x}x^s/s!\,\mu(dx)\), with \(a_0=1\). The function
\[
 F(x)=\sum_{s=0}^{\infty}\frac{e^{-x}x^s}{s!}
              \log\frac{e^{-x}x^s/s!}{a_s}
\]
satisfies \(F(x)\le0\) for all \(x\ge0\) and \(F=0\) on the support of \(\mu\). This support is discrete on every compact interval and unbounded.

## Details

### Uniform bounds on the scaled output

The arcsine support attempt's Part 2 gives two estimates at zero gap. The capacity satisfies \(e^{C_n}=O(\sqrt n)\), and every unit interval in the coordinate \(2\sqrt{n+1}\arcsin\sqrt\theta\) receives prior mass \(O(n^{-1/2})\). An interval \([0,x]\) in the scaled parameter \(n\theta\) maps into a rescaled arcsine interval of length \(O(\sqrt x)\). Therefore \(\mu_n([0,x])\le C(1+\sqrt x)\) uniformly for \(x\ge0\), also beyond \(x=n\).

Set \(a_{n,s}=e^{C_n}Q_n(s)\), \(0\le s\le n\). These numbers are positive by the KKT inequality, since an interior input gives positive mass to each count. The endpoint KKT equality gives \(a_{n,0}=1\). We have
\[
 a_{n,s}\ \le C_1\sqrt{s+1},\qquad
 -\log a_{n,s}\ \le C_2\sqrt{s+1}\log(s+2).
 \tag{1}
\]
For the first inequality, the contribution from \(x=n\theta\le2(s+1)\) is at most the \(\mu_n\)-mass there. On \(x>2(s+1)\), the binomial lower-tail bound gives \(\Pr_{\theta=x/n}(Y=s)\le e^{-x/8}\). Integrating this against \(\mu_n\), using the cumulative mass bound on integer unit intervals, bounds that contribution by a constant. For the second inequality test the KKT inequality at \(\theta=s/n\), giving \(\mathbb E[-\log a_{n,Y}]\le H(Y)\) for \(Y\sim\operatorname{Bin}(n,s/n)\). Isolate the term \(Y=s\):
\[
 -\Pr(Y=s)\log a_{n,s}\ \le\ H(Y)+\mathbb E \log^+ a_{n,Y}.
\]
The entropy is at most \(1+\log(s+1)\) by comparison to the geometric law of mean \(s\), with \(s=0\) immediate. The upper bound in (1) and Jensen likewise bound the other term by \(O(1+\log(s+1))\). Since \(s\) is a mode, \(\Pr(Y=s)\ge c'/\sqrt{s+1}\) follows from the variance bound \(\operatorname{Var}(Y)\le s\) and Chebyshev on an interval of width \(O(\sqrt{s+1})\). This proves (1).

### Zero counting at the endpoint

For \(0<x<n\), the normalized divergence \(F_n(x)=D(\operatorname{Bin}(n,x/n)\Vert Q_n)-C_n\) can be written \(x\log x+H_n(x)\), where
\[
 H_n(z)=(n-z)\log(1-z/n)+
 \sum_{s=0}^n\binom ns (z/n)^s (1-z/n)^{n-s}
       \left[\log\!\left(\frac{\binom ns}{n^s}\right)-\log a_{n,s}\right].
 \tag{2}
\]
This is analytic for \(|z|<n\) using the logarithm power series centered at zero, and \(H_n(0)=0\). Because \(\binom ns/n^s\) is between \(s^{-s}\) and \(1/s!\) for \(s\ge1\), the bracket is bounded in absolute value by \(C_3(s+1)^2\) by (1). For \(|z|\le R\le n/2\) the absolute binomial coefficient term outside the bracket is at most \(R^s e^R/s!\). The first term of (2) is bounded by \(3R\). It follows that \(\sup_{|z|\le R}|H_n(z)|\le C_4(1+R^2)e^{2R}\). Cauchy's estimate on a fixed disk gives \(H_n(x)=O(x)\) uniformly for \(0\le x\le1/4\) and all \(n\ge2\). Since \(x\log x\) dominates this error near zero, \(F_n(x)<0\) for all \(0<x<c\) with an absolute \(c>0\). KKT rules out atoms there.

For \(1\le M\le n/8\), the analytic function
\[
 G_n(z)=1+zH_n''(z)
\]
equals \(xF_n''(x)\) at positive real \(x\). It has \(G_n(0)=1\) and \(\sup_{|z|\le2M}|G_n(z)|\le e^{C_5(1+M)}\) by Cauchy's estimate with radius 1. Jensen's formula bounds its number of zeros in \(|z|\le M\) by \(C_5(1+M)/\log 2\). Any atom is a zero of \(F_n\), and two uses of Rolle's theorem bound the number of distinct real zeros of \(F_n\) on \([0,M]\) by the number of such zeros of \(G_n\) plus two. Rolle's theorem only needs continuity at zero for its first use. This proves the atom bound in this range. For \(M<1\) use monotonicity of the count, and for \(M>n/8\) use the \(n+1\) global support bound. The finitely many small \(n\) are absorbed by increasing \(A\).

### The limiting contact condition

The bound on \(\mu_n([0,x])\) gives vague relative compactness by weak compactness on compact intervals and a diagonal subsequence. For each fixed \(s\), the binomial kernel at parameter \(x/n\) tends to \(e^{-x}x^s/s!\) uniformly on compact sets of \(x\). The lower-tail bound above gives a uniformly negligible contribution from \(x\) beyond any diverging cutoff in its integral against \(\mu_n\). Therefore \(a_{n,s}\to a_s\) along the chosen vague subsequence, and (1) passes to the limit.

For fixed \(z\), the coefficients in (2) tend to those for the Poisson law. The same factorial domination proves locally uniform convergence of \(H_n(z)\) to the entire function
\[
 H(z)=-z+e^{-z}\sum_{s=0}^{\infty}\frac{z^s}{s!}[-\log(s!)-\log a_s].
\]
Thus \(F_n\) converges locally uniformly on \([0,\infty)\) to \(F(x)=x\log x+H(x)\), using continuity at \(0\). This is the series in Claim 2. The KKT inequality gives \(F\le0\). Any compact subinterval on which \(F<0\) receives no \(\mu_n\)-mass for all sufficiently large indices on the subsequence, so the support of \(\mu\) lies in the contact set. The contact set has no positive points near zero by \(H(x)=O(x)\), and its positive points are isolated because \(F\) is real analytic on \((0,\infty)\) and strictly negative near zero. Finally, a bounded support in \([0,B]\) would give \(a_s\le \mu([0,B])B^s/s!\), contradicting the lower bound from (1) as \(s\to\infty\). This proves unboundedness.

## Dead ends

The endpoint zero count costs order \(M\) because the analytic bound grows exponentially with the radius in \(x=n\theta\). At macroscopic distances from the endpoints this gives a linear-in-\(n\) ceiling, so it does not prove the proposed \(n^{2/3}\) scaling. The Poisson contact argument also does not establish uniqueness of the limiting measure on the half-line.

## Verification and literature

The proof uses the local mass estimate already proved in 2026-12-02-codex-arcsine-support.md, Part 2, and the endpoint and KKT facts of Favano et al. Their Proposition 11 bounds the number of atoms immediately next to the endpoint in \((0,1/n]\). The result here treats intervals with any \(M\), and passes to a rescaled Poisson contact condition. I searched for binomial-channel endpoint scaling, boundary priors and Poisson contact equations, and found the Gaussian-interior and Poisson-endpoint discussion in Abbott–Machta. I did not find a limit theorem for the optimal endpoint-scaled priors in those sources. The proof is analytical and unreviewed.

- A. Favano et al., [The binomial channel: On capacity, optimal inputs, and beta-binomial approximation](https://arxiv.org/abs/2607.02683), Lemma 1 and Section VI-D.
- M. C. Abbott and B. B. Machta, [A scaling law from discrete to continuous solutions of channel capacity problems in the low-noise limit](https://arxiv.org/abs/1710.09351).
- Prior attempts: 2026-12-01-claude-opus-5-5-kkt-continuation-and-literature.md, 2026-12-02-codex-arcsine-support.md, and 2026-12-02-codex-scheduled.md.
