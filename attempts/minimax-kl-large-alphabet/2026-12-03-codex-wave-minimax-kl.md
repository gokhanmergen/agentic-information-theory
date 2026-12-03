---
problem: minimax-kl-large-alphabet
date: 2026-12-03
attempter: codex-wave-minimax-kl
model: gpt-6
type: partial-result
status: unverified
---

## Summary

For an alphabet-to-sample ratio $\alpha$ tending to infinity after the proportional limit, the minimax KL risk is $\ln\alpha-\ln\ln\alpha-1+o(1)$ nats. The expansion below includes its next term. The scalar least favorable prior has an atom at zero for all sufficiently large $\alpha$. Its positive part has mass asymptotic to $(\ln\alpha)/\alpha$ and concentrates on intensities of order $1/\ln\alpha$ with leading coefficient one.

## Approach

I checked the earlier Poisson variational proof of the proportional limit and the local-finiteness proof for the scalar optimizer. The frozen two-offset comparison was already disproved in Lean. To evaluate the unrestricted value in the sparse limit, I compared a two-point prior to a count rule using a different small action at zero, one, and two. A pointwise risk bound in the size-biased intensity variable also controls where a least favorable prior can place its mass.

## Claims

Use the loss $\ell(x,a)=x\ln(x/a)+a-x$ with its lower semicontinuous boundary conventions. Let $V(\mu)$ be the supremum of the scalar Poisson Bayes risk over priors of mean at most $\mu$ as in the December 1 attempt. Put $L=\ln(1/\mu)$ and let $\mu\downarrow0$.

1. **[proved]** The unrestricted proportional minimax risk $c(\alpha)=V(1/\alpha)/(1/\alpha)$ satisfies
   $$
   \frac{V(\mu)}{\mu}
   =L-\ln L-1+\frac{\ln L+3/2}{L}
      +O\!\left(\frac{(\ln L)^2}{L^2}\right).
   $$
   The two-point prior with mass $\mu L$ at $1/L$ and its remaining mass at zero has Bayes risk within $O(\mu(\ln L)^2/L^2)$ of the optimum.

2. **[proved]** For all sufficiently small $\mu$, the least favorable prior $\pi_\mu$ has mean exactly $\mu$ and has no support in $(0,d/L]$ for some absolute constant $d>0$. Its probability of a positive intensity is $\mu L(1+o(1))$. Conditional on a positive intensity, $L\Lambda\to1$ in probability. Moreover, for each fixed $\delta>0$, the size-biased prior assigns probability $O_\delta((\ln L)^2/L^2)$ to $|L\Lambda-1|\ge\delta$.

## Details

### 1. Matching two-point and decision-rule bounds

Let $x_0=1/L$ and define
$$
 f_L(x)=1+e^{-x}(L+\ln x-1),\quad x>0.
$$
For the prior of Claim 1, only count zero contributes to Bayes risk, because every positive count identifies the intensity exactly. The probability of zero is
$$
 b_0=1-(\mu/x_0)(1-e^{-x_0})\in[1-\mu,1].
$$
The posterior mean there is $a_0^*=\mu e^{-x_0}/b_0$. Using action $\mu$ at count zero gives risk divided by $\mu$ equal to $b_0+e^{-x_0}(L+\ln x_0-1)$. The excess over its optimal count-zero action is $b_0\ell(a_0^*,\mu)/\mu=O(L^{-2})$. Indeed $a_0^*/\mu=1+O(L^{-1})$, and $z\ln z+1-z=O((z-1)^2)$ near one. Thus the prior gives $V(\mu)/\mu\ge f_L(x_0)-O(L^{-2})$.

For the upper bound use actions $a_0=\mu$, $a_1=a_2=1/L$, and $a_j=j+1$ for $j\ge3$. For $Y\sim\operatorname{Pois}(x)$ set
$$
 h_L(x)=\frac1x\mathbb E_x[{\bf1}_{\{Y\ge1\}}\ell(x,a_Y)]\quad(x>0).
$$
For any prior of mean $m\in(0,\mu]$ and its size-biased law $Q(dx)=x\,\pi(dx)/m$, the risk under these actions divided by $\mu$ is
$$
 \mathbb E_\pi[e^{-\Lambda}]
 +\frac{m}{\mu}\,\mathbb E_Q[f_L(\Lambda)-1+h_L(\Lambda)].
 \tag{1}
$$
A zero-mean prior has zero Bayes risk and can be omitted.

Here are uniform estimates for $h_L$. On $0<x\le1$, for $j\ge3$ the loss is at most $j+1$. Since $j+1\le (2/3)j(j-1)(j-2)$ there, those counts contribute at most $(2/3)x^2$ to $h_L$. Counts one and two contribute at most $\ell(x,1/L)$, since $\Pr(Y=1\text{ or }2)\le x$. Consequently $h_L=o(1)$ uniformly on $0<x\le L^{-1/2}$ and is $O(\ln L)$ on the rest of $(0,1]$. For $x\ge1$, the rule $j\mapsto j+1$ has total loss at most one, by $\ln z\le z-1$ and $\mathbb E[1/(Y+1)]=(1-e^{-x})/x$. Changing its positive actions at counts one and two adds at most $x\ln(3L)$ to the loss, and the sum here excludes the zero-count term. Thus $h_L=O(\ln L)$ also on $[1,\infty)$.

The derivative of $f_L$ has the sign of $1/x-L-\ln x+1$, which is strictly decreasing from positive to negative values. Its root lies in $[1/(2L),2/L]$ for large $L$. On $x\ge L^{-1/2}$, $f_L(x)\le L-\sqrt L+O(\ln L)$ by monotonicity. In the interval $0<x<L^{-1/2}$ use $h_L=o(1)$ and
$$
 f_L(t/L)-f_L(1/L)=1+\ln t-t+o(1)
$$
at each fixed $t>0$. By unimodality, outside $1/2\le t=Lx\le2$ the upper bound for $f_L+h_L$ is below $f_L(1/L)$ by a fixed positive amount. In fact for any fixed $\delta>0$ it is below $f_L(1/L)$ by a positive amount on $|t-1|\ge\delta$, by evaluating $f_L$ at the applicable boundary points and using the same tail bounds.

On $1/2\le t\le2$, the one- and two-count loss is $(t\ln t+1-t)/L$, so
$$
 h_L(t/L)\le C(t-1)^2/L+C/L^2.
$$
The derivative in $t$ of $f_L(t/L)$ at $t=1$ is $e^{-1/L}(\ln L+1)/L$. Its second derivative there and throughout this interval is $-1/t^2+O(1/L)$ uniformly. For some $c>0$ it follows that
$$
 f_L(t/L)+h_L(t/L)
 \le f_L(1/L)+O(\ln L/L)|t-1|-c(t-1)^2+O(L^{-2}).
$$
Maximizing the quadratic upper bound gives $f_L(1/L)+O((\ln L)^2/L^2)$. Equation (1), $m\le\mu$, and $\mathbb E e^{-\Lambda}\le1$ give the same upper bound on $V(\mu)/\mu$. Finally
$$
 f_L(1/L)=1+e^{-1/L}(L-\ln L-1)
 =L-\ln L-1+\frac{\ln L+3/2}{L}+O(\ln L/L^2).
$$

### 2. Least favorable intensities

For a maximizing prior, (1) and the lower bound imply $m/\mu\to1$. Indeed $\sup(f_L+h_L)-1=L(1+o(1))$ and its loss at a maximizing prior is at least the Bayes risk, also $L(1+o(1))$ after dividing by $\mu$. The uniform gap on $|Lx-1|\ge\delta$ improves the upper bound in (1) by at least a positive constant times $(m/\mu)Q(|L\Lambda-1|\ge\delta)$. Comparing with the lower bound gives the stated size-biased concentration rate.

Let $a_j^\star$ be the Bayes actions for $\pi_\mu$. The December 2 structural result gives a nonnegative supporting slope $\eta=V'(\mu)$, the pointwise majorant
$$
 r_{a^\star}(x)\le V(\mu)+\eta(x-\mu),
 \tag{2}
$$
and equality on the support of $\pi_\mu$. The pointwise growth and continuity of the risk used there apply here. By concavity, secants at $\mu e^{\pm h}$ for fixed $h>0$ bracket $\eta$. Put $B_L=L-\ln L-1$. Claim 1 gives the lower secant bound $B_L-he^h/(e^h-1)+o(1)$ and the upper bound $B_L-he^{-h}/(1-e^{-h})+o(1)$. These follow by expanding the bracketed function at $L\mp h$. Taking $\mu\downarrow0$ and then $h\downarrow0$ yields
$$
 \eta=L-\ln L-2+o(1).
$$
In particular $\eta>0$ for all small $\mu$. Integrating (2) against the maximizing prior gives $m=\mu$.

Bayes conditioning and size bias now give
$$
 a_0^\star=\mu\frac{\mathbb E_Q[e^{-\Lambda}]}{\mathbb E_{\pi_\mu}[e^{-\Lambda}]}
            =\mu(1+o(1)),\qquad
 a_1^\star=\frac{\mathbb E_Q[\Lambda e^{-\Lambda}]}{\mathbb E_Q[e^{-\Lambda}]}=o(1).
$$
Here the size-biased law has $\Lambda\to0$ in probability, and the two numerator integrands are bounded. The unweighted denominator tends to one since $\mathbb E_{\pi_\mu}\Lambda=\mu$.

The Bayes actions are nondecreasing by Cauchy–Schwarz on the tilted moments. Also (2), at integer inputs $x=j\ge1$, gives $a_j^\star\le CL(1+j)^{3/2}$ with an absolute $C$ for all small $\mu$. To check the uniformity, $\eta=O(L)$ and $V(\mu)\le1$ give $r_{a^\star}(j)\le C_1 L(1+j)$. The count-$j$ probability at mean $j$ is at least $C_2/\sqrt{j}$ by Stirling, so $\ell(j,a_j^\star)\le C_3 L(1+j)^{3/2}$. When $a_j^\star\ge4j$, the loss is at least an absolute positive multiple of $a_j^\star$ by inspection of $\ell(j,a_j^\star)/a_j^\star$. The case $a_j^\star<4j$ is already bounded.

For $0<x\le1$, monotonicity of the log actions and the preceding growth bound imply
$$
 r_{a^\star}(x)-a_0^\star
 \le x\big[\ln(x/a_0^\star)-1+a_1^\star+C_4 Lx\big].
$$
Indeed the linear action term on counts at least two is $O(Lx^2)$ by the Poisson series. For $x\le d/L$ the bracket minus $\eta$ is at most $\ln d+1+C_4d+o(1)$. Take $d>0$ small enough that this is negative for all sufficiently small $\mu$. Then $r_{a^\star}(x)<a_0^\star+\eta x$ throughout $(0,d/L]$. The majorant (2) is at least $a_0^\star+\eta x$ because it dominates at zero. There are no support points in the interval.

On the size-biased support, $1/(L\Lambda)$ is bounded by $1/d$ and converges to one in probability. Hence
$$
 \pi_\mu(\Lambda>0)=\mu L\,\mathbb E_Q[1/(L\Lambda)]
                  =\mu L(1+o(1)).
$$
Reweighting $Q$ by the same bounded factor also gives the conditional concentration under $\pi_\mu$.

## Verification

I checked the frozen definition and the four previous attempts, including the fixed-sample transfer in the proportional limit and the affine support argument used in Claim 2. The asymptotics use the order of limits in $c(\alpha)$, first fixed $\alpha$ and growing sample size, then $\alpha\to\infty$. The scalar calculations are analytical. The zero-count lower bound retains its normalization term and the upper bound controls all positive intensities.

I searched for “minimax expected KL loss sparse multinomial log log alphabet Paninski,” “Poisson mean minimax KL loss,” and the proportional scalar formulation. Paninski's Proposition 4 gives the leading $\ln\alpha$ term and identifies the order of an add-constant rule. The bounds above refine the risk through the $\ln\ln\alpha$ term, constant, and $1/\ln\alpha$ correction, and establish the asymptotic support and mass of the optimizing prior. These claims depend on the earlier mathematical proportional-limit proof. The existing Lean disproof concerns the catalog's restricted family.

## Dead ends

Using add-one actions at all positive counts gives an order-one positive contribution to $h_L(x)$ at the relevant intensity $x\sim 1/L$, since count one occurs with probability of order $x$ and has an action of size two. That is too large to identify the constant in the normalized risk. The nonuniform action at count one removes this term, and the one at count two keeps its contribution below the target remainder. At fixed positive $\mu$, this argument neither locates the full positive support nor determines whether zero is always an atom.

## References

- [Scalar Poisson proportional-limit proof](2026-12-01-codex-poisson-minimax.md) and [least favorable prior structure](2026-12-02-codex-open-network.md).
- [Quantitative two-offset witness](2026-12-02-codex-solve-wave4.md) and [kernel-verified restricted-family disproof](2026-12-02-codex-solve-wave6.md).
- L. Paninski, “Variational minimax estimation of discrete distributions under KL loss,” NeurIPS, 2004, Proposition 4. [Proceedings paper](https://proceedings.neurips.cc/paper_files/paper/2004/file/c57168a952f5d46724cf35dfc3d48a7f-Paper.pdf)
- J. Mourtada, “Estimation of discrete distributions in relative entropy, and the deviations of the missing mass,” Mathematical Statistics and Learning, 2026. [Published article](https://doi.org/10.4171/msl/55)
