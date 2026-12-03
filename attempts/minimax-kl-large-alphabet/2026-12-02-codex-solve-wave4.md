---
problem: minimax-kl-large-alphabet
date: 2026-12-02
attempter: codex-solve-wave4
model: gpt-6.2-sol
type: full-solution-claim
status: unverified
---

## Summary

At alphabet size $2n$, the unrestricted minimax risk has limsup at most $0.551$ nats and the frozen two-offset risk has liminf at least $0.556$ nats. This gives explicit counterexample parameters $\alpha=2$ and $\varepsilon=1/200$ bits for the frozen asymptotic optimality statement. The proof uses a rational certificate, a fixed count rule, and only two test distributions.

## Approach

The [December 1 attempt](https://github.com/gokhanmergen/information-theory-problems/blob/main/attempts/minimax-kl-large-alphabet/2026-12-01-codex-poisson-minimax.md) derives a scalar variational formula for the unrestricted limiting risk and excludes two-offset optimality through a least favorable prior. I sought a separate proof of the frozen disproof that avoids solving the scalar minimax problem or identifying its prior. An affine scalar-risk certificate gives the upper bound directly for fixed-size samples. For the lower bound, the point-mass test constrains the unseen-symbol offset, and the uniform-support test admits a convex tangent bound after normalizing the weights.

## Claims

1. **[proved]** At $k=2n$ there is a fixed count rule whose asymptotic worst-case expected KL risk is at most $551/1000$ nats.
2. **[proved]** Every sequence of the frozen two-offset estimators at $k=2n$ has liminf worst-case expected KL risk at least $139/250$ nats, even when both offsets vary with $n$.
3. **[proved]** The [frozen statement](https://github.com/gokhanmergen/information-theory-problems/blob/main/lean/InfoTheory/Problems/MinimaxKlLargeAlphabet.lean) is false as a mathematical statement. Its restricted and unrestricted risks differ asymptotically by at least $1/(200\ln 2)$ bits at $\alpha=2$.

## Details

### 1. A uniform upper risk bound

Use natural logarithms until Claim 3. Write $\ell(x,a)=x\ln(x/a)+a-x$ for $x\ge0$, $a>0$, with $\ell(0,a)=a$. For $x_i=nP_i$ and marginal counts $N_i$, the estimate $\widehat P_i=a(N_i)/\sum_j a(N_j)$ satisfies
$$
D_{\rm KL}(P\Vert\widehat P)
 \le \frac1n\sum_i\ell(x_i,a(N_i)).
\tag{1}
$$
Equation (1) is Paninski's variational upper bound in intensity coordinates. The log of $n^{-1}\sum_i a(N_i)$ in the normalized KL loss is at most $n^{-1}\sum_i a(N_i)-1$. The scalar rule has the following nine exact rational actions in count order from zero, followed by $a(j)=j+1$ for $j\ge9$:
$$
 (0.1715,\ 1.167,\ 1.268,\ 1.599,\ 2.395,\ 3.404,\ 4.005,\ 4.220,\ 4.282).
$$
For $Y\sim\operatorname{Pois}(x)$ set $r(x)=\mathbb E_x\ell(x,a(Y))$. The certificate gives
$$
r(x)\le A+B x,\qquad A=0.173,\quad B=0.205,\qquad x\ge0.
\tag{2}
$$

Here is how the finite checks cover the continuum in (2). On $[0,16]$ take the grid $i/100$, $0\le i\le1600$. The identity
$$
r(x)=1+x\ln x+\sum_{j=0}^8 p_j(x)(a(j)-j-1)
       -x\sum_{j\ge0}p_j(x)\ln a(j),\qquad
p_j(x)=e^{-x}x^j/j!,
$$
gives an upper bound at each grid point by omitting the nonpositive terms with $j>56$ in the last sum. Set $f(x)=r(x)-x\ln x$, using the continuous extension at zero. Poisson differentiation gives $(\mathbb E_x g(Y))'=\mathbb E_x\Delta g(Y)$, where $\Delta g(j)=g(j+1)-g(j)$. For these actions the relevant series and their derivatives converge uniformly on compact intervals. Thus
$$
f''(x)=\mathbb E_x\Delta^2 a(Y)-2\mathbb E_x\Delta\ln a(Y)-x\mathbb E_x\Delta^2\ln a(Y).
$$
The action table and tail give $|\Delta^2a|\le6$ and $0\le\Delta\ln a<2$, using the ratio bound $a(j+1)\le7a(j)$ and $\ln 7<2$. In particular $|\Delta^2\ln a|\le2$, and $|f''|\le42$ on $[0,16]$. The chord of $f$ on a mesh interval approximates $f$ from above up to $42(1/100)^2/8$ by the second derivative bound. The function $x\ln x$ is convex, so its chord itself is an upper bound. The checker verifies that every grid-point risk upper bound plus that error is at most $A+Bx$.

For $x\ge16$, the Poisson add-one scalar risk is at most $1$, using $\ln u\le u-1$ and $\mathbb E_x[1/(Y+1)]=(1-e^{-x})/x$ for $x>0$. All nine changed actions are at most their add-one values, and $\ln((j+1)/a(j))<2$ on those counts. Thus $r(x)\le1+2x\Pr_x(Y\le8)$. Each $x p_j(x)$ for $0\le j\le8$ decreases once $x\ge16$. The checker verifies $1+32\Pr_{16}(Y\le8)<A+16B$.

For the actual fixed-size sample put $r_n(x)=\mathbb E\,\ell(x,a(Y))$ for $Y\sim\operatorname{Bin}(n,x/n)$. On $[0,16]$ this converges uniformly to $r(x)$. For each fixed count the binomial mass converges uniformly, and at these intensities the scalar loss is bounded by a constant times $1+Y$. The binomial and Poisson second moments are at most $16+16^2$, so their weighted tails can be made uniformly small. For $16\le x\le n$, the same add-one bound of $1$ follows from
$$
 x\mathbb E\frac1{Y+1}=\frac{n}{n+1}\big[1-(1-x/n)^{n+1}\big]\le1.
$$
For $0\le j\le8$, $x\Pr(Y=j)$ is nonincreasing there. In fact it is proportional to $x^{j+1}(1-x/n)^{n-j}$ and its maximum is at $(j+1)n/(n+1)<16$. Consequently
$$
r_n(x)\le 1+32\Pr(\operatorname{Bin}(n,16/n)\le8)<A+16B
$$
for all large $n$. We conclude that $r_n(x)\le A+Bx+o(1)$ uniformly in $0\le x\le n$. Sum (1), using $k=2n$ and $\sum_i x_i=n$, to get the claimed upper bound $2A+B=0.551$. Every action is positive, so the estimator is in the frozen unrestricted full-support domain.

### 2. A uniform lower bound on the two-offset family

Suppose a sequence of positive offsets $u_n=\beta_{0,n}$, $v_n=\beta_{1,n}$ had worst-case risk at most $0.556$ along an infinite sequence of lengths. The point mass has exact risk
$$
\ln\left(1+\frac{(2n-1)u_n}{n+v_n}\right).
\tag{3}
$$
As a second test take the uniform law on $m_n=\lfloor 5n/6\rfloor$ symbols. Write $x_n=n/m_n\to t=6/5$, and let $K_n$ be the number of observed distinct symbols. Then
$$
\frac{K_n}{2n}\ \longrightarrow\ w=\frac{1-e^{-t}}{2t}
$$
in probability. The mean follows by the single-symbol zero-count formula. The zero-count indicators on the true support have nonpositive pairwise covariance since $(1-2/m_n)^n\le(1-1/m_n)^{2n}$ for $m_n\ge2$, giving variance $O(n)$. The binomial probability that a fixed support symbol has count zero tends to $e^{-t}>0$.

The normalization divided by $n$ on the support test is
$$
 Z_n=1+2\left[u_n\left(1-\frac{K_n}{2n}\right)+v_n\frac{K_n}{2n}\right].
$$
If $v_n$ were unbounded, pass to a subsequence with $v_n\to\infty$. By (3), $u_n/v_n\to0$. On the intersection of the event that a fixed support symbol is unseen and $K_n/(2n)\ge w/2$, its normalized action $n\widehat P_i=u_n/Z_n$ tends uniformly to zero. This intersection has probability tending to $e^{-t}$. For exactly normalized actions the KL loss equals $n^{-1}\sum_i\ell(nP_i,n\widehat P_i)$. Since each term is nonnegative and the real support symbols are exchangeable, the expected KL loss is at least $m_n/n$ times the expected scalar loss of the fixed support symbol on this intersection. That lower bound diverges because $x_n\to t>0$. This excludes unbounded $v_n$. The bound (3) then gives bounded $u_n$. If $u_n\to0$ along a subsequence, $u_n/Z_n\le u_n$ leads to the same divergence on the unseen event, excluding this boundary.

Take a convergent subsequence with $u_n\to u>0$, $v_n\to v\ge0$. The point-mass limit and the certificate's inequality $\ln(1+2\cdot0.372)>0.556$ force $u\le0.372$. Let
$$
Z=1+2[(1-w)u+wv],\qquad (U,D,V)=(u,1,v)/Z .
$$
On the support test, symmetry writes the expected risk as $\ln x_n+\mathbb E\ln Z_n-\mathbb E\ln w_n(Y_n)$, where $Y_n$ is the binomial count of any support symbol, $w_n(0)=u_n$, and $w_n(j)=j+v_n$ for $j\ge1$. The middle term converges by boundedness and concentration. For the last term, the actions are uniformly bounded away from zero, and the positive log tail is uniformly integrable because it grows sublinearly and $\mathbb E Y_n=x_n$ stays bounded. Hence the limiting risk equals
$$
L(U,D,V)=\ln t-\sum_{j\ge0}p_j(t)\ln q_j,\qquad
q_0=U,\quad q_j=jD+V\ (j\ge1).
\tag{4}
$$

The true parameters satisfy $D+2(1-w)U+2wV=1$ and $U\le0.372D$. The rational relaxation uses $w_-=0.29116\le w\le0.29118=w_+$, as checked by the certificate. It is the simplex
$$
 U,D,V\ge0,\quad U\le0.372D,\quad
 D+2(1-w_+)U+2w_-V\le1 .
$$
Writing $U$, $D-U/0.372$ and $V$ as three nonnegative coordinates makes the simplex and its four vertices explicit. Every point in it has $q_j\le j+2$ for $j\ge1$, since $D\le1$ and $V\le(2w_-)^{-1}<2$. Use the positive reference actions $q_j^*$ from $(U^*,D^*,V^*)=(0.372,1,1.15)/2.197$. The log tangent inequality gives
$$
 L(U,D,V)
 \ge \ln t+\sum_{j=0}^{14}p_j(t)\big[1-\ln q_j^*-q_j/q_j^*\big]
             -\sum_{j>14}p_j(t)(j+2).
\tag{5}
$$
The right-hand side is affine in the three variables. It is strictly greater than $0.556$ at every vertex by the rational checker, so the bound holds throughout the simplex. This contradicts the assumed low risks. If the restricted minimax infimum had liminf less than $0.556$, near-minimizing choices of offsets would give precisely such a sequence. This proves Claim 2.

### 3. The numerical certificate and frozen parameters

The [checker](https://github.com/gokhanmergen/information-theory-problems/blob/main/attempts/minimax-kl-large-alphabet/code/two_offset_gap_certificate.py) evaluates the grid and four vertex inequalities using only exact rational arithmetic and outward rounding. It brackets each logarithm by reducing to $[1,2]$ by powers of two and summing the positive series for $2\operatorname{atanh}((x-1)/(x+1))$ through 20 terms, with a geometric upper remainder. For $e^{-x}$ on $[0,16]$ it brackets the alternating Taylor series for $e^{-x/16}$ at orders $19$ and $20$ and raises the endpoints to the sixteenth power. In (5) the omitted tail is bounded using $\sum_{j\ge m}p_j(t)\le p_m(t)/(1-t/(m+1))$ and $jp_j(t)=tp_{j-1}(t)$. The grid inequalities include the interpolation margin, and the tangent inequalities hold on the entire parameter simplex. Neither uses floating-point optimization as evidence.

At $\alpha=2$ the frozen alphabet size is $2n$ for every $n\ge1$. For natural-log risks, Claims 1–2 yield a liminf gap of at least $0.005=1/200$. Changing to the frozen base-two convention divides the risk by $\ln 2<1$. The gap is therefore eventually strictly greater than $1/200$ bits, contradicting the required eventual inequality for this particular positive $\varepsilon$. This proves a mathematical disproof without a Lean proof declaration.

## Verification

Two independent Python 3 runs of the checker verified the bounds $551/1000$ and $139/250$ nats. I checked the fixed-length transfer, dependence of the normalizer on the sample, the limit where the positive-count offset diverges, and the exact floor and log base in the frozen statement. The proof is independent of the earlier least-favorable-prior argument. It does not evaluate the general function $c(\alpha)$ or determine its exact value at $\alpha=2$.

Two supporting Lean modules now pass kernel replay. The first establishes the exact scalar-loss decomposition for normalized count estimators and its affine-risk upper bound. The second derives the two-offset point-mass risk, its constraint on the unseen-symbol offset, and the implication from an eventual proportional gap to the frozen disproof. The numerical scalar majorant and the asymptotic uniform-support lower bound still need formalization. [Normalization](https://github.com/gokhanmergen/information-theory-problems/blob/main/lean/InfoTheory/Solutions/MinimaxKlLargeAlphabetSupport/Normalization.lean) · [Restricted risk](https://github.com/gokhanmergen/information-theory-problems/blob/main/lean/InfoTheory/Solutions/MinimaxKlLargeAlphabetSupport/Restricted.lean).

I searched “proportional discrete KL minimax two parameter count smoothing,” “Poisson KL risk large alphabet variational minimax,” and “Braess Sauer proportional asymptotic risk.” Paninski already uses normalized count rules and variational binomial bounds. Kamath et al., Sec. 5 of the COLT proceedings, give the fixed-alphabet Braess–Sauer offset sequence with a separate count-one offset. I could inspect the Braess–Sauer journal metadata and the authors' open Oberwolfach report, but did not obtain the journal full text. Mourtada's published 2026 results concern high-probability guarantees. I found no explicit proportional-regime witness for the smaller frozen family in these sources. The new contribution here is the quantitative two-test separation with a fixed-sample proof and a rational checker, beyond the December 1 qualitative separation.

## Dead ends

Using only the point-mass test cannot bound $u_n$ uniformly if $v_n$ grows with $n$, because the positive weight of the observed symbol is $n+v_n$. Such sequences are excluded by the unseen support symbols in the second test. Optimizing the variational formula itself would require matching this upper witness with a lower certificate for unrestricted estimators. The two tests only bound the frozen restricted family, so they do not supply that lower certificate.

## References

- [2026-12-01-codex-poisson-minimax.md](https://github.com/gokhanmergen/information-theory-problems/blob/main/attempts/minimax-kl-large-alphabet/2026-12-01-codex-poisson-minimax.md) for the proportional limit and qualitative gap, and [2026-12-02-codex-open-network.md](https://github.com/gokhanmergen/information-theory-problems/blob/main/attempts/minimax-kl-large-alphabet/2026-12-02-codex-open-network.md) for the structure of the scalar optimizer.
- L. Paninski, “Variational minimax estimation of discrete distributions under KL loss,” NeurIPS, 2004. [Proceedings PDF](https://proceedings.neurips.cc/paper_files/paper/2004/file/c57168a952f5d46724cf35dfc3d48a7f-Paper.pdf).
- D. Braess and T. Sauer, “Bernstein polynomials and learning theory,” *J. Approx. Theory*, 2004. [Journal entry](https://doi.org/10.1016/j.jat.2004.04.010) · [Oberwolfach report](https://ems.press/content/serial-article-files/45953#page=8).
- S. Kamath, A. Orlitsky, D. Pichapati, and A. T. Suresh, “On learning distributions from their samples,” COLT, 2015, Sec. 5. [Proceedings PDF](https://proceedings.mlr.press/v40/Kamath15.pdf#page=10).
- J. Mourtada, “Estimation of discrete distributions in relative entropy, and the deviations of the missing mass,” *Math. Stat. Learn.*, 2026. [Publisher](https://doi.org/10.4171/msl/55).
