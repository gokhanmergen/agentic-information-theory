---
problem: minimax-kl-large-alphabet
date: 2026-12-03
attempter: codex-attack-minimax-kl
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

I determine the sharp exponentially small difference between the unrestricted scalar Poisson minimax value and its best prior on zero and one positive intensity in the sparse limit. The optimal two-point formula captures every algebraic term of the proportional minimax constant as the alphabet-to-sample ratio tends to infinity. A third, very high intensity is necessary to detect the difference on the exponential scale.

## Approach

The frozen comparison with two count offsets has a kernel-verified disproof, so I address the main mathematical question about the unrestricted limiting risk. I optimize the zero-plus-one-intensity prior exactly, then use its Bayes rule up to a large count threshold. Beyond the threshold an ordinary Poisson estimate keeps the pointwise risk bounded by an affine function. A third atom just above the intensity where the two-point rule crosses that affine function gives the matching exponential rate.

## Claims

Use nats, and let $V(\mu)$ denote the variational value in [the Poisson reduction](2026-12-01-codex-poisson-minimax.md). Thus $V(\mu)$ is the supremum of Bayes risks for $Y\mid X=x\sim\mathrm{Pois}(x)$ and loss $\ell(x,a)=x\ln(x/a)+a-x$ over priors of mean at most $\mu$. Put $L=\ln(1/\mu)$. Define $B(\mu)$ as the best Bayes risk among priors of mean $\mu$ supported on zero and one positive value.

1. **[proved]** If $0<\mu<1$, then
   $$
   B(\mu)=\max_{t\ge\mu}\mu e^{-t}\left[L+\ln t+t+\ln\left(1-\mu\frac{1-e^{-t}}{t}\right)\right].
   $$
   The optimizer is unique. As $\mu\downarrow0$ it satisfies $Lt\to1$, and $B(\mu)/\mu=L-\ln L-1+o(1)$.
2. **[proved]** For all sufficiently small $\mu>0$, $V(\mu)>B(\mu)$, and
   $$
   \lim_{\mu\downarrow0}-\mu L\ln\left(\frac{V(\mu)-B(\mu)}{\mu}\right)=e^{-1}.
   $$
   In particular, using the proportional limit $c(\alpha)=\alpha V(1/\alpha)$, its gap above the explicit two-point approximation $\alpha B(1/\alpha)$ is
   $$
   \exp\left[-(e^{-1}+o(1))\frac{\alpha}{\ln\alpha}\right].
   $$

## Details

### Exact two-point optimum

For the prior with mass $\mu/t$ at $t$ and its remaining mass at zero, the probability of count zero is $b(t)=1-\mu(1-e^{-t})/t$. Its Bayes action at zero is $a_0(t)=\mu e^{-t}/b(t)$, and at every positive count it is $t$. The posterior mean minimizes conditional expected loss, as is seen by differentiating in the action. Only count zero contributes to the Bayes risk. The linear terms cancel at its optimum, giving the formula in Claim 1.

For this paragraph write $B_t=\mu e^{-t}h(t)$, with $h(t)=L+\ln t+t+\ln b(t)$. The derivative of $B_t$ has the sign of $h'(t)-h(t)$. Write $b(t)=1-\mu\int_0^1e^{-st}\,ds$. Then $b'(t)>0$, $b''(t)<0$, and $0<b'/b\le\mu/[2(1-\mu)]$. The expression
$$
h'(t)-h(t)=1/t+1+b'/b-L-\ln t-t-\ln b
$$
is strictly decreasing because $(\ln b)''<0$ and $(\ln b)'>0$. It is positive at $t=\mu$ where $h=0$, and negative for large $t$. The unique interior optimizer is the root. At $t=(1\pm\zeta)/L$ for any fixed $0<\zeta<1$, the leading term $1/t-L$ gives opposite signs. Thus $Lt\to1$. Substituting into $B_t/\mu$ gives $L-\ln L-1+o(1)$.

Hereafter fix this optimizer $t$, put $a_0=a_0(t)$, and let $r_*(x)$ be the conditional risk of the two-point prior's Bayes rule at intensity $x$. Define $G(x)=(r_*(x)-a_0)/x$ for $x>0$. Expansion of the two count cases gives
$$
G(x)=\ln(x/t)-1+e^{-x}\ln(t/a_0)+(t-a_0)\frac{1-e^{-x}}{x}.
\tag{1}
$$
In particular $B(\mu)=a_0+\mu G(t)$. Write $\eta=G(t)$ and
$$
x_c=t\exp(1+\eta)\sim\frac{e^{L-1}}{L^2}.
\tag{2}
$$
Here $a_0/\mu\to1$, so $\eta=L-\ln L-2+o(1)$. Also $G'(t)=0$. To see this, temporarily keep both actions $(a_0,t)$ fixed and vary the positive prior point $s$ and its mass $\mu/s$. Its risk is $a_0+\mu G(s)$. The optimal Bayes risk curve $B_s$ is below this smooth curve with equality at $s=t$. Since $B_t'=0$ at its interior maximum, the tangent derivative of the fixed-rule curve is zero too.

### Upper bound by switching the action above a threshold

Fix $0<\gamma<1/2$ and let $K=\lfloor(1-\gamma)x_c\rfloor$. Use the patched rule that retains $a_0$ at zero, uses $t$ at counts from one through $K$, and uses $y+1$ above $K$. Write $r_K(x)$ for its risk and $G_K(x)=(r_K(x)-a_0)/x$.

On $0<x\le1$, the maximum of $G$ is $\eta$. For $0<x\le1/(2\sqrt L)$ its second derivative is strictly negative for small $\mu$: (1) gives $-1/x^2+e^{-x}\ln(t/a_0)+(t-a_0)\int_0^1s^2e^{-sx}ds$, and the last two terms are at most $L+o(L)$. The stationary point $t$ is in that interval. On $[1/(2\sqrt L),1]$ its derivative is negative since $1/x\le2\sqrt L$, $e^{-x}\ln(t/a_0)\ge e^{-1}(L-o(L))$, and the remaining derivative is nonpositive. The positive part of the loss increase when replacing $t$ by $y+1$ is at most $y+1$. Hence
$$
G_K(x)-G(x)\le \sum_{y>K}(y+1)x^{y-1}/y!\le 2e/K!\qquad(0<x\le1).
\tag{3}
$$

For $x\ge1$, a positive increase of the loss on any changed count requires $y+1>x\ln((y+1)/t)\ge xL/2$ for small $\mu$. The mean of $(Y+1)e^Y$ at $x$ is $(ex+1)\exp(x(e-1))$. It follows that the total possible loss increase divided by $x$ is $O(e^{-L/3})$, uniformly on $x\ge1$. For $1\le x\le L$, (1) bounds $G(x)$ by $e^{-1}L+O(\ln L)$, strictly below $\eta$. For $L\le x\le(1-\gamma/2)x_c$, (1) and (2) bound it by $\eta+\ln(1-\gamma/2)+o(1)$. Therefore $G_K(x)\le\eta$ throughout these two ranges for small $\mu$.

For $x\ge(1-\gamma/2)x_c$, compare the patched rule with $y+1$ at all counts. The latter risk is at most one, by $\ln u\le u-1$ and $\mathbb E_x[1/(Y+1)]=(1-e^{-x})/x$. The extra loss of patching counts $y\le K$ is at most $x\ln((K+1)/a_0)$ on those counts. The lower Poisson tail satisfies $\Pr_x(Y\le K)\le\exp(-c_\gamma x)$ for some $c_\gamma>0$ by the exponential moment bound, since $K/x$ is uniformly below one. Thus $G_K(x)\le1/x+O(L)e^{-c_\gamma x}<\eta$ on the remaining range. At zero the risk is exactly $a_0$.

Together the bounds give $r_K(x)\le a_0+x(\eta+2e/K!)$ for all $x\ge0$. The slope is positive, so taking expected loss for all priors of mean at most $\mu$ gives $V(\mu)-B(\mu)\le 2e\mu/K!$. Stirling's formula and (2) give
$$
\liminf_{\mu\downarrow0}-\mu L\ln[(V(\mu)-B(\mu))/\mu]\ge (1-\gamma)/e .
\tag{4}
$$

### Matching lower bound by a third atom

Fix $0<\gamma,\zeta<1/2$. Set $x=(1+\gamma)x_c$ and
$$
w=\exp[-(1+\zeta)x\ln(x/t)].
$$
Perturb the optimizing two-point prior by adding mass $w$ at $x$, subtracting mass $wx/t$ at $t$, and putting the remaining mass at zero. All masses are nonnegative for small $\mu$, since $wx=o(\mu)$ and $t\sim1/L$. The mean stays $\mu$. Under the old rule the risk increases by $wx(G(x)-\eta)\ge wx\ln(1+\gamma)$, using (1), $t>a_0$, and the definition of $x_c$.

It remains to control the savings when the Bayes rule is reoptimized. Let $b_y'$ and $a_y'$ be the new count probability and posterior mean. For any old action $a_y$, the improvement in integrated loss at count $y$ is $b_y'\ell(a_y',a_y)$ by the posterior-mean identity. At zero the numerator of the posterior mean changes by $wx(e^{-x}-e^{-t})$, and the denominator changes by $w[(x/t)(1-e^{-t})-(1-e^{-x})]$. Both are $O(wx)$, and both count-zero probabilities tend to one. Thus $|a_0'-a_0|=O(wx)$, and the improvement at zero is $O((wx)^2/\mu)=o(wx)$ by the quadratic expansion of the loss about $a_0\sim\mu$.

At $y\ge1$, $a_y=t\le a_y'\le x$. The inequality $\ell(a,t)\le(a-t)\ln(a/t)$ for $a\ge t$ and the posterior identity $b_y'(a_y'-t)=w(x-t)\Pr_x(Y=y)$ give
$$
b_y'\ell(a_y',t)\le wx\Pr_x(Y=y)\ln(a_y'/t).
$$
For $y\le(1+\zeta/2)x$, the likelihood ratio $\Pr_x(Y=y)/\Pr_t(Y=y)$ is at most $\exp((1+\zeta/2)x\ln(x/t))$. The remaining prior mass at $t$ is $(\mu-wx)/t$. Thus
$$
0\le\frac{a_y'-t}{t}
\le \frac{xw}{\mu-wx}\exp((1+\zeta/2)x\ln(x/t))=o(1)
$$
uniformly on these counts, and their total improvement is $o(wx)$. Larger counts have $\ln(a_y'/t)\le\ln(x/t)$ and have Poisson probability at most $\exp(-c_\zeta x)$ at intensity $x$, so their total improvement is also $o(wx)$. Hence $V(\mu)-B(\mu)\ge \tfrac12\ln(1+\gamma)wx$ for small $\mu$. This is positive, and (2) yields
$$
\limsup_{\mu\downarrow0}-\mu L\ln[(V(\mu)-B(\mu))/\mu]\le (1+\zeta)(1+\gamma)/e .
$$
Let $\zeta$ and $\gamma$ decrease to zero here and in (4). This proves Claim 2.

## Verification

The argument is analytic. The probabilities at zero are retained in the exact two-point objective and the perturbation. The bounds on high and low Poisson counts are uniform in the intensity where the proof uses them. The limit is for the scalar value first, and for $c(\alpha)$ after the fixed-ratio large-sample limit already proved in the December 1 attempt. I use the frozen disproof only to identify the scope of the remaining mathematical question.

## Dead ends

The two-point Bayes rule cannot itself produce a global affine upper bound. Equation (1) gives $G(x)\sim\ln(x/t)-1$ at high intensity, so the rule eventually exceeds its tangent slope by an arbitrarily large amount. Using a fixed number of small-count actions before reverting to $y+1$ only makes the upper bound close on an algebraic scale in $1/L$. A threshold near $x_c$ and a perturbation with Poisson likelihood ratio on the same scale give the matching exponential estimate.

## References

- L. Paninski, [Variational Minimax Estimation of Discrete Distributions under KL Loss](https://proceedings.neurips.cc/paper_files/paper/2004/hash/c57168a952f5d46724cf35dfc3d48a7f-Abstract.html), NeurIPS 2004. Sections 2–4 give variational and Dirichlet-prior bounds, including the sparse leading order.
- S. Kamath, A. Orlitsky, V. Pichapati, and A. T. Suresh, [On Learning Distributions from their Samples](https://proceedings.mlr.press/v40/Kamath15.html), COLT 2015, Section 4.
- J. Mourtada, [Estimation of discrete distributions in relative entropy, and the deviations of the missing mass](https://doi.org/10.4171/msl/55), for sparse-support and high-probability risk results.
- Prior attempts. [Scalar Poisson reduction](2026-12-01-codex-poisson-minimax.md), [structural prior analysis](2026-12-02-codex-open-network.md), [two-offset comparison](2026-12-02-codex-solve-wave4.md), [Lean certificate](2026-12-02-codex-solve-wave6.md), and [algebraic sparse expansion and size-biased localization](2026-12-03-codex-wave-minimax-kl.md).
- I searched for proportional minimax KL risk, Poisson least favorable priors under a mean constraint, and sparse two-point prior asymptotics. The earlier algebraic expansion gives an $O((\ln L)^2/L^2)$ comparison to a fixed two-point prior. The new statements optimize that family and quantify the residual on its sharp exponential scale. I found no such exponential estimate in the cited literature.
