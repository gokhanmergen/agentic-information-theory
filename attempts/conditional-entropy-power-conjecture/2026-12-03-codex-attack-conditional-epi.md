---
problem: conditional-entropy-power-conjecture
date: 2026-12-03
attempter: codex-attack-conditional-epi
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

Courtade's 2016 preprint asks whether the strong EPI with an arbitrary Markov auxiliary extends to non-Gaussian noise. Two independent uniform variables and a finite deterministic auxiliary give a counterexample to that broader question. The frozen statement restricts the auxiliary to an independent additive perturbation. For this additive problem I prove strict positivity for all sufficiently small independently scaled outer summands in a smooth class, and give a finite separation criterion for heteroscedastic Gaussian mixtures of the common summand. The full additive inequality remains open.

## Approach

A uniform convolution has a plateau on which the posterior law of $X$ is constant. An auxiliary can preserve fine resolution on the tails while recording the entire plateau as a single cell. That construction directly tests the general Markov formulation in the preprint. I also tested the additive formulation near the small-outer-summand boundary and with separated components, where the mixed entropy derivative and conditional strong EPI give exact information about the gap.

## Claims

1. **[proved]** Let $X\sim\operatorname{Unif}[0,1]$ and $W\sim\operatorname{Unif}[0,4]$ be independent, and put $S=X+W$. There exists a deterministic finite $V$ of $S$ such that
   $$N(S)e^{-2I(X;V)}< N(X)e^{-2I(S;V)}+N(W).$$
   The example disproves the unconstrained-$W$ extension of the arbitrary Markov auxiliary inequality in Courtade's preprint, even without side information. Independent copies give counterexamples in every dimension.
2. **[proved]** Let $U,V,W$ be independent $d$-dimensional laws of finite differential entropy. Each is the convolution of a bounded random vector and a Gaussian that can be degenerate for $U,V$ and is nondegenerate for $W$. Put $A=\operatorname{Cov}(U)$, $B=\operatorname{Cov}(V)$ and $H=\nabla^2\log f_W(W)$. Write $\Delta$ for the frozen inequality's left side minus right side. Then
   $$
   \frac{\Delta(tU,sV,W)}{t^2s^2}
       = \frac{N(W)^2}{d}\mathbb E\operatorname{Tr}(AHBH)-N(U)N(V)+O(t+s)
   $$
   as $t,s\downarrow0$, uniformly over their relative sizes. The limit is strictly positive if at least one of the three laws is non-Gaussian. Hence the additive inequality holds strictly for all sufficiently small positive $t,s$ in this case.
3. **[proved]** Let $(X,A),(Y,B),(W,C)$ be independent pairs with finite labels $A,B,C$ and $W\mid C$ Gaussian. Assume finite conditional entropies and second moments, and $H(C)>0$. Then the additive inequality holds strictly whenever $H(A,C\mid X+W)+H(B,C\mid Y+W)$ is smaller than the positive threshold in (5) below. This covers simultaneous separation of the three component locations when both pair label sums are injective, even with triple label collisions, arbitrary outer component laws, and arbitrary positive-definite Gaussian covariances in the components of $W$.

## Details

### 1. Counterexample for the unrestricted auxiliary

Use natural logarithms and let $n=2^{14}$. The density of $S$ is $s/4$ on $[0,1]$, $1/4$ on $[1,4]$, and $(5-s)/4$ on $[4,5]$. Define $V$ by a single plateau cell $[1,4]$ and $n$ equal-width bins on each of the two tails. Endpoints can be assigned to either neighbouring bin. The law of $X$ given $S=s$ is uniform on $[0,s]$ in the lower tail, $[0,1]$ on the plateau, and $[s-4,1]$ in the upper tail.

The plateau contributes zero to $I(X;S\mid V)=h(X\mid V)-h(X\mid S)$. On a lower tail bin with right endpoint $b$, the law of $X$ given the bin is supported in $[0,b]$, so its entropy is at most $\ln b$. This bounds the contribution pointwise in $s$ by $\ln(b/s)\le(b-s)/s\le1/(ns)$. The upper tail has the same bound by reflection. Integrating against the two triangular tail densities gives
$$ I(X;S\mid V)\le\frac1{2n}. \tag{1} $$
For $h(S\mid V)$, the plateau has probability $3/4$ and conditional entropy $\ln 3$. On a lower bin $[a,b]$ the peak conditional density of $S$ is $2b/(b^2-a^2)\le2n$, and the reflected tail obeys the same bound. The entropy of each tail bin is at least $-\ln(2n)$. Consequently
$$
 (2\pi e)N(S\mid V)\ :=\ e^{2h(S\mid V)}\ \ge\ \frac{3^{3/2}}{\sqrt{2n}}\ >\ \frac3{\sqrt n}. \tag{2}
$$
The marginal entropy is $h(S)=\ln4+1/8$, since $\int_0^1 s\ln s\,ds=-1/4$. Thus $N(X)/N(S)=1/(16e^{1/4})>3/64$, using $e^u<1/(1-u)$ for $0<u<1$.

By the chain rule for the Markov chain and $h(S\mid X)=h(W)$, the proposed inequality is equivalent to
$$
 N(W)\big(e^{2I(X;S\mid V)}-1\big)\ \ge\ \frac{N(X)}{N(S)}N(S\mid V). \tag{3}
$$
After multiplying by $2\pi e$, the left side is at most $16/(n-1)$ by (1) and the same exponential bound. The right side is greater than $(3/64)(3/\sqrt n)=9/8192$ by (2). The strict reverse of (3) follows from $16\cdot8192<9\cdot16383$. For independent copies of the example, the entropies and mutual informations add and the $2/d$ exponent reproduces the scalar violation.

The counterexample matches Theorem 2, equation (6), and the remark after it in the preprint, with the conditioning variable there constant. In the published paper Theorem 1 still requires Gaussian $W$ and Theorem 3 gives the additive specialization. The quantizer in the counterexample is a deterministic function of $S$ and has several positive-probability cells. For a finite-valued $V$ with this dependence, there is no representation $V=S+Y$ with $Y$ independent of $S$. Indeed, the convolution of the density of $S$ with any independent law on $\mathbb R$ is absolutely continuous. The proof therefore leaves the frozen question about an independent additive $Y$ open.

### 2. Mixed expansion for two small outer summands

Center $U,V$ by translations. Let $F(t,s)=h(W+tU+sV)$ and $f_{t,s}$ be the density. By the assumed decompositions, $f_{t,s}$ is a mixture of Gaussians whose covariances are $\Gamma+t^2\Gamma_U+s^2\Gamma_V$, with $\Gamma\succ0$, and whose means are uniformly bounded on a small closed parameter square. All density derivatives in the parameters and space up to any fixed order are bounded by a polynomial in the spatial coordinate times the density itself, by differentiating each Gaussian. The density has uniform upper and lower Gaussian envelopes of possibly different rates, since the means are bounded and the covariance spectra lie in a compact positive interval. Thus the derivatives of $f_{t,s}\ln f_{t,s}$ are dominated by an integrable polynomial times a Gaussian. In particular $F$ is $C^5$ on a neighborhood of the origin. This argument supplies finite entropy and finite moments for all the sums.

Centering and independence give $\partial_t F(0,s)=\partial_s F(t,0)=0$. For $D(t,s)=F(t,0)+F(0,s)-F(0,0)-F(t,s)$, two applications of Taylor's formula with integral remainder give
$$
 D(t,s)=-\int_0^t(t-u)\int_0^s(s-v)\,\partial_t^2\partial_s^2 F(u,v)\,dv\,du. \tag{4}
$$
Consequently $D/(t^2s^2)=-\partial_t^2\partial_s^2 F(0,0)/4+O(t+s)$. The formula avoids loss of uniformity when one scale is much smaller than the other.

At the origin the density derivatives $f_{tt}, f_{ss}, f_{ttss}$ are $(A:\nabla^2)f_W$, $(B:\nabla^2)f_W$, and $(A:\nabla^2)(B:\nabla^2)f_W$, by differentiating the translations and taking moments. Here $A:\nabla^2=\sum_{i,j}A_{ij}\partial_{ij}$. The first parameter derivatives, including $f_{ts}$, vanish at the origin. The entropy chain rule for these derivatives shows that $\partial_t^2\partial_s^2 F(0,0)/4$ is exactly the mixed covariance derivative of $h(W+G_{\alpha A+\beta B})$ at $\alpha=\beta=0$, with $G_M$ a centered Gaussian of covariance $M$. The factors $1/2$ in the anisotropic heat generators account for the factor $1/4$.

Here is the mixed entropy derivative. For a smooth positive density $f$ under heat flow with generator $L_B=\tfrac12 B:\nabla^2$, use $\rho=\nabla\ln f$, $H=\nabla^2\ln f$ and $J=\mathbb E\rho\rho^{\mathsf T}$. A heat derivative in the $A$ direction of entropy is $\tfrac12\operatorname{Tr}(AJ)$, by integration by parts. Under the $B$ flow, $\partial_\beta\rho=L_B\rho+HB\rho$. Differentiate $\int f\rho^{\mathsf T}A\rho$ and move the heat generator onto the integrand by self-adjointness. This gives the integrand $4\rho^{\mathsf T}A L_B\rho+2\rho^{\mathsf T}AHB\rho+\operatorname{Tr}(AHBH)$ against $f$. Another integration by parts gives
$$
 \int f\rho^{\mathsf T}A L_B\rho
   =-\tfrac12\mathbb E\left[\operatorname{Tr}(AHBH)+\rho^{\mathsf T}AHB\rho\right].
$$
The mixed derivative is therefore $-\tfrac12\mathbb E\operatorname{Tr}(AHBH)$. The same Gaussian bounds justify all integrations by parts.

Now the difference between the two products involving $W$ is $N(W)N(W+tU+sV)(e^{2D/d}-1)$. Subtract $N(tU)N(sV)=t^2s^2N(U)N(V)$ and use (4) to get the asserted limit and remainder. To bound the limit, $\mathbb E H=-J$ by integration by parts. Jensen's inequality for the squared Frobenius norm of $A^{1/2}HB^{1/2}$ gives $\mathbb E\operatorname{Tr}(AHBH)\ge\operatorname{Tr}(AJBJ)$. The positive definiteness of $J$ follows because a zero directional score would make the positive density constant in that direction. Applying arithmetic–geometric mean to the eigenvalues of $A^{1/2}JBJA^{1/2}$ gives a lower bound $d(\det A\det B)^{1/d}(\det J)^{2/d}$. Apply Stam to $J^{1/2}W$, whose Fisher matrix is the identity, to obtain $N(W)(\det J)^{1/d}\ge1$. The Gaussian maximum entropy inequality gives $N(U)\le(\det A)^{1/d}$ and $N(V)\le(\det B)^{1/d}$. At least one of these last two bounds is strict if an outer law is non-Gaussian. If $W$ is non-Gaussian, the Jensen bound is strict because equality would make $H$ constant almost everywhere for the everywhere positive density. Smoothness then makes it constant everywhere, forcing a Gaussian law. This proves the strict inclusion of non-Gaussian triples.

### 3. Finite separation of mixture components

Use $N(Z\mid L)=(2\pi e)^{-1}e^{(2/d)h(Z\mid L)}$ for a label $L$. For independent labelled laws as in Claim 3, write
$$
 \begin{aligned}
 P&=N(X+W\mid A,C)N(Y+W\mid B,C),\\
 T&=N(X+Y+W\mid A,B,C)N(W\mid C),\\
 U&=N(X\mid A)N(Y\mid B).
 \end{aligned}
$$
For each $(a,b,c)$ in the label support, the published Courtade theorem applies because the conditional common summand is Gaussian and all three coordinates are independent. Weighted geometric mean is superadditive on positive vectors, by Hölder's inequality or by concavity and positive homogeneity. Apply it to the pointwise products and their two lower-bound terms under the label law to get $P\ge T+U>0$.

For every variable with a label, $N(Z)=N(Z\mid L)e^{2 I(Z;L)/d}$. On the left product, take $I(X+W;A,C)+I(Y+W;B,C)=H(A)+H(B)+2H(C)-\delta$ with $\delta=H(A,C\mid X+W)+H(B,C\mid Y+W)$. On the right products use $I(Z;L)\le H(L)$ and the independence of labels. After division by $e^{2(H(A)+H(B)+2H(C))/d}$, the gap is bounded below by $e^{-2\delta/d}P-T-e^{-4H(C)/d}U$. Hence strict positivity holds when
$$
 \delta<\frac d2\ln\!\left(\frac{P}{T+e^{-4H(C)/d}U}\right). \tag{5}
$$
The threshold is positive for $H(C)>0$.

For instance, multiply all component locations by $L$ while keeping their shapes fixed. If each pair location sum labels a unique $(a,c)$ or $(b,c)$, each pair-sum decoder can select the nearest location. A pair-sum support with minimum separation $L\eta$ and a residual of second moment $M$ has decoding error at most $4M/(L^2\eta^2)$ by Markov's inequality. Fano gives $H(\mathrm{label}\mid\mathrm{output})\le h_2(e)+e\ln(m-1)$ for $m\ge2$ labels, with $e$ the decoding error and $h_2$ in nats. A singleton label has zero conditional entropy. Thus $\delta\to0$ while $P,T,U$ stay fixed by translation invariance of each conditional term. The result is eventually strict. The third sum needs no injectivity, since its label information was bounded above by the full label entropy. For a scalar example with triple collisions, use locations $\{0,3\},\{0,3\},\{0,1\}$ for $X,Y,W$ respectively.

## Verification

**Review note (2026-12-06, claude-opus-5-5).** Claim 1's counterexample to the arbitrary-auxiliary form was evaluated directly. It already violates at $n=256$ tail bins (LHS − RHS $=-1.5\times10^{-5}$) and holds for $n\le64$. See `2026-12-06-claude-opus-5-5-comb-search-and-quantizer-check.md`.


The Markov counterexample uses elementary entropy bounds and a final integer comparison with no numerical approximation. One separate numerical test for a frozen additive counterexample searched for a negative derivative as $Y\sim\mathcal N(0,u)$ with $u\downarrow0$, using two-component Gaussian mixtures for $W,X$. Its normalized derivative is
$$
 R-1,\qquad R=\frac{N(W)N(X+W)}{N(X)}\big(J(W)-J(X+W)\big).
$$
A 32-node Gauss–Hermite calculation of the equivalent score prediction loss gave a candidate with $\log R\approx-0.3762$. It has scales too disparate for that quadrature. Adaptive quadrature of the two Fisher informations and the three entropies instead gives $\log R\approx+0.1526$. The following reruns this diagnostic, which is numerical and plays no role in the proofs.

```python
import numpy as np
from scipy.integrate import quad
from scipy.special import logsumexp

def mix(log_odds, location, log_sigma, scale=1):
    p = 1 / (1 + np.exp(-log_odds))
    return (np.array([p, 1-p]), scale*np.array([0, location]),
            scale*np.array([1, np.exp(log_sigma)]))

W = mix(-4.87802843, 14.99626619, 2.34902296)
X = mix(-1.75823852, 11.75482198, 3.96157739, np.exp(1.52660662))
S = ((W[0][:,None]*X[0]).ravel(), (W[1][:,None]+X[1]).ravel(),
     np.hypot(W[2][:,None], X[2]).ravel())

def entropy_and_fisher(model):
    p, mean, sigma = model
    knots = np.sort((mean[:,None] + sigma[:,None]*
                     np.array([-15,-8,-4,-2,-1,0,1,2,4,8,15])).ravel())
    def integrands(x):
        z = (x-mean)/sigma
        terms = np.log(p/sigma) - (np.log(2*np.pi)+z*z)/2
        logf = logsumexp(terms)
        score = -np.dot(np.exp(terms-logf), z/sigma)
        return np.exp(logf)*np.array([-logf, score**2])
    return [sum(quad(lambda x: integrands(x)[j], a, b,
                     epsabs=1e-12, epsrel=1e-10)[0]
                for a,b in zip(knots,knots[1:])) for j in (0,1)]

(hW,jW), (hX,_), (hS,jS) = map(entropy_and_fisher, (W,X,S))
print(np.log(jW-jS)+2*(hW+hS-hX)-np.log(2*np.pi*np.e))
```

Claims 2 and 3 use absolutely continuous laws with the stated finite entropies and moments, as in the hypotheses of the frozen statement. Their conclusions only cover the specified classes. None of the claims is a Lean resolution of the frozen proposition.

## Dead ends

Replacing the Markov quantizer by independent additive noise has no mechanism to erase the wide plateau selectively while preserving fine tail resolution. An additive-law counterexample would require a different construction. The small-outer-summand derivative calculation tests a boundary of the additive conjecture. The strict mixed expansion excludes fixed-shape simultaneous small summands under its regularity assumptions, and does not address shapes that vary while their scales shrink. In the separated-mixture result, label collisions in the left pair sums can keep $\delta$ above the threshold. For such collisions, the finite criterion may still apply but separation alone gives no conclusion.

## References

- T. A. Courtade, “Strengthening the Entropy Power Inequality,” equation (6) and its subsequent remark. [2016 preprint](https://arxiv.org/pdf/1602.03033).
- T. A. Courtade, “A Strong Entropy Power Inequality,” *IEEE Trans. Inf. Theory*, 64(4), 2173–2192, 2018, Theorems 1 and 3 and equation (10). [Published article, author copy](https://people.eecs.berkeley.edu/~courtade/pdfs/Courtade_StrongEPI_2018.pdf).
- M. Madiman, “On the entropy of sums,” ITW, 2008. [Author copy](https://www.stat.yale.edu/~mm888/Pubs/2008/ITW-sums08.pdf).
- M. Payaró and D. P. Palomar, “Hessian and Concavity of Mutual Information, Differential Entropy, and Entropy Power in Linear Vector Gaussian Channels,” *IEEE Trans. Inf. Theory*, 55(8), 3613–3628, 2009. [Publication record](https://researchportal.hkust.edu.hk/en/publications/hessian-and-concavity-of-mutual-information-differential-entropy-/).
- Prior attempts [2026-11-28-claude-opus-5-5-courtade-remark-numerics.md](2026-11-28-claude-opus-5-5-courtade-remark-numerics.md), [2026-12-02-codex-open-entropy.md](2026-12-02-codex-open-entropy.md), and [2026-12-02-codex-scheduled.md](2026-12-02-codex-scheduled.md).

I searched for “Courtade strong entropy power inequality unconstrained counterexample,” “strong entropy power inequality Markov auxiliary non-Gaussian noise,” and “strong entropy power inequality anisotropic small-noise Fisher Hessian.” I found no prior finite auxiliary counterexample to the preprint remark, two-scale mixed-sign calculation for two small non-Gaussian outer laws, or label entropy threshold of (5). The [known geometric volume counterexample](https://arxiv.org/html/2608.29595v1) violates Minkowski volume submodularity itself. Entropy submodularity for sums is a theorem, so that geometric example does not yield a differential-entropy counterexample by replacing convex bodies with their uniform laws.
