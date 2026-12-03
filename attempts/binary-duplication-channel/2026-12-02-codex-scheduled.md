---
problem: binary-duplication-channel
date: 2026-12-02
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

Geometric binary duplication capacity is strictly convex on a right neighborhood
of zero duplication. On that neighborhood the Cheraghchi–Ribeiro dual bound is
exponentially accurate as the duplication probability tends to zero. This gives
a matching converse to the known first-order fair-input rate, determines the
capacity through order $p^2$, and quantifies the leading gain from optimizing
the input. Convexity on the full parameter interval remains open.

## Approach

Invert the triangular run-length channel on a growing finite set of output
coordinates. The zero-intercept member of the Cheraghchi–Ribeiro dual family
has sufficiently slow decay for the inversion to yield positive input masses
on the first $\lfloor1/(10p)\rfloor$ coordinates. An exponential tail bound then controls
the information loss. To prove convexity, differentiate the rate at a fixed
prior and evaluate its curvature at each parameter's optimizer. The output
Fisher information is $o(1/p)$ there, so it cannot cancel the singular positive
curvature of the row entropy term.

## Claims

Use nats per input bit, $C(p)=(\ln 2)C_{\mathrm{dup}}(p)$, and put
$q=1-p$ and $h(p)=-p\ln p-q\ln q$. Write $g_p$ for the
Cheraghchi–Ribeiro function defined in (1).

1. **[proved]** For all sufficiently small $p>0$, there is a unique root
   $z(p)$ near $\ln 2$ of $\sum_{s\ge1}\exp(g_p(s)-z(p)s)=1$.
   The dual bound $U(p)=(z(p)-h(p))/q$ satisfies
   $$
   0\le U(p)-C(p)\le K e^{-c/p}
   $$
   for some constants $K,c>0$. A prior supported on
   $\{1,\ldots,\lfloor 1/(10p)\rfloor\}$ achieves the same error bound.
2. **[proved]** Let $G(s)=2^{-s}$, let $E_G$ denote expectation under $G$,
   and define
   $$
   f(s)=s\ln s,\qquad
   k(s)=-\binom{s+1}{2}\ln\!\left(\frac{2(s+1)}s\right),\qquad
   a=\tfrac12 E_G f,\qquad b=\tfrac12 E_G k+\tfrac14 E_G[(f-a s)^2].
   $$
   Then, as $p\downarrow0$,
   $$
   C(p)=\ln 2+p\ln p+(\ln 2+a-1)p
        +p^2\ln p+(\ln 2+a+b-\tfrac12)p^2+O(p^3|\ln p|).
   $$
   If $F(G,p)$ is the rate of the fair i.i.d. bit input, whose run law is
   $G$, then
   $$
   C(p)-F(G,p)=\tfrac{p^2}{4}E_G[(s-2-f+a s)^2]+O(p^3).
   $$
   The coefficient of this gain is strictly positive.
3. **[proved]** For every $\lambda<1$, there exists $\epsilon>0$ such that
   $p\mapsto C(p)-\lambda p\ln p$ is strictly convex on $(0,\epsilon)$.
   In particular the geometric binary duplication capacity in the frozen
   statement is strictly convex on such an interval.

## Details

### 1. Approximation of the dual law by an attainable output

Write $W_p$ for the negative binomial run channel,
$Q_{P,p}=PW_p$ for the output law of a prior $P$, and $\mu_P=E_P R$
for its mean run length. By Mitzenmacher [1], $C(p)$ is the supremum of
$F(P,p)=I_P(R;S)/\mu_P$ over finite-mean priors. Equations (13), (14), (16),
and (23) of the author version of [2] give the following function, with
$u=1-t$:
$$
g_p(s)=\int_0^1
  \frac{1-(1+pt)^{-s}+u^{s-1}[1-(1-pt)^{-s}]}{-t\ln u}\,dt.
\tag{1}
$$
Their Lemma 6 gives $E[g_p(S)\mid R=r]=E[\ln\binom{S-1}{r-1}\mid R=r]$.
It follows directly from the row likelihood and $E[S\mid R=r]=r/q$ that
$$
F(P,p)=\frac{H(Q_{P,p})+E_{Q_{P,p}}g_p}{\mu_P}-\frac{h(p)}q.
\tag{2}
$$

Here are bounds on (1) uniform for $p$ near zero. For $0\le p\le1/2$,
$g_p(s)$ is nondecreasing in $s$. The difference between the numerators
for $s+1$ and $s$, divided by $t$, is
$$
p(1+pt)^{-s-1}-u^{s-1}
     +q u^{s-1}(1-pt)^{-s-1}.
$$
Divide by $u^{s-1}$ and use $u^{s-1}\le1$. The remaining lower bound is
$p(1+pt)^{-s-1}+q(1-pt)^{-s-1}-1$, which is nonnegative by Jensen's
inequality since $p(1+pt)+q(1-pt)\le1$ and $x^{-s-1}$ is convex and
decreasing. In particular $g_p(s)\ge g_p(1)$, which is bounded uniformly
on $0\le p\le1/2$ by (1). At $s=1$ the numerator equals
$-2(pt)^2/(1-(pt)^2)$.

For the upper bound, compare the $\Lambda_1,\Lambda_2$ integrals in [2]
with the same log-Gamma integral used there. The inequalities
$(u/(1-pt))^s\le u^{qs}$ and $(1+pt)^{-s}\ge u^{ps}$ follow from
concavity of $\ln$. In the difference integrands for
$\Lambda_1(s)-\ln\Gamma(qs)$ and
$\Lambda_2(s)-\ln\Gamma(1+ps)$, the respective numerators are
$(u/(1-pt))^s-u^{qs}$ and $u^{ps}-(1+pt)^{-s}$, with negative
denominators. Both differences are therefore nonnegative. Hence
$$
g_p(s)\le \ln\Gamma(s)-\ln\Gamma(qs)-\ln\Gamma(1+ps)
      \le s h(p)+K_0
\tag{3}
$$
with an absolute $K_0$ for $p\le1/2$. For the second inequality apply
Stirling's bound with bounded remainder at $s,qs\ge1/2$, and use
$\ln\Gamma(1+y)\ge y\ln y-y-O(1)$ for $y\ge0$. This last bound follows
from Stirling for $y\ge1$ and continuity on $[0,1]$, taking
$y\ln y=0$ at zero. The Stirling terms at $s,qs$ leave
$\tfrac12\ln q\le0$.

Because $g_0=0$, (3) and dominated convergence bracket the root
$z(p)$ strictly between $\ln(3/2)$ and $\ln 3$ for all sufficiently
small $p$. The sum is continuous and strictly decreasing in $z$ on
this bracket. The same argument with smaller brackets gives
$z(p)\to\ln 2$. The normalized law $Q^*_p(s)=\exp(g_p(s)-z(p)s)$
has uniformly exponential tails by (3) and $-\ln Q^*_p(s)\le K_1(1+s)$
by the lower bound on $g_p$. For every finite-mean prior all terms
below are finite, since the output has finite mean and its entropy
is at most that of a geometric law of equal mean. Substituting the
dual law in (2) gives the identity
$$
F(P,p)=\frac{z(p)-h(p)}q-\frac{D(Q_{P,p}\|Q^*_p)}{\mu_P}.
\tag{4}
$$
The chosen reference is the member of [2]'s dual family with zero
normalization intercept in the row divergence. For small $p$ it also
gives their upper bound (30). To see this, for a member $Y$ of that
family the expression in (30) is
$(H(Y)+E_Y g_p-h(p)E_Y S)/(q E_Y S)$, which is at most $U(p)$
by the same entropy identity. Equality holds for $Y=Q^*_p$, which
satisfies the mean constraint in (30) for sufficiently small $p$
because $E_{Q^*_p}S\to 2$ and $1/q\to1$. The parameter denoted
$q$ in (30) is $\exp(h(p)-z(p))$ for this member.

Let $M=\lfloor 1/(10p)\rfloor$. To match the first $M$ output values,
define unnormalized input weights
$$
\widetilde P_r=q^{-r}\sum_{j=1}^r\binom{r-1}{j-1}(-p)^{r-j}Q^*_p(j)
\quad (1\le r\le M),
\qquad
\widetilde P_r=0\quad(r>M).
\tag{5}
$$
The binomial inversion formula follows by multiplying the two triangular
matrices. The coefficient for output index $s$ and initial index $j$
in their product is
$\binom{s-1}{j-1}p^{s-j}\sum_{i=0}^{s-j}\binom{s-j}{i}(-1)^i$,
which is zero for $j<s$ and one for $j=s$.
In (5), monotonicity of $g_p$ gives
$Q^*_p(r-i)/Q^*_p(r)\le e^{z(p)i}$. The sum of the absolute values
of all terms except the diagonal, divided by the diagonal, is at most
$$
(1+p e^{z(p)})^{r-1}-1\le e^{3/10}-1<1.
$$
Thus the weights are positive on $1\le r\le M$ and at most
$2q^{-r}Q^*_p(r)$. Since $q^{-r}\le e^{2pr}\le e^{1/5}$ there,
$\widetilde P$ has a uniform exponential envelope.

Let $\widetilde Q=\widetilde PW_p$ and $T=\sum_r\widetilde P_r$.
The conditional exponential moment of the output is
$(q e^\theta/(1-pe^\theta))^r$ for $pe^\theta<1$. A fixed sufficiently
small $\theta>0$ therefore gives a uniform exponential moment for
$\widetilde Q$ as $p\downarrow0$, by the envelope just proved.
Since $\widetilde Q(s)=Q^*_p(s)$ on $1\le s\le M$, comparison of
the two tails gives $|T-1|=O(e^{-c_1 M})$ for some $c_1>0$.
Normalize $P=\widetilde P/T$. Its output $Q$ has uniformly
exponential tails and satisfies $Q(s)=Q^*_p(s)/T$ for $s\le M$.
The head contribution to $D(Q\|Q^*_p)$ is bounded above by
$|\ln T|$ and the tail contribution by
$\sum_{s>M}Q(s)K_1(1+s)$. Both are $O(e^{-c_2M})$ for some
$c_2>0$. Equation (4), $\mu_P\ge1$, and $M=\lfloor 1/(10p)\rfloor$
give Claim 1.

### 2. Small-duplication expansion

The first three $p$-derivatives of (1) are uniformly bounded by a
polynomial in $s$ for $0\le p\le1/2$, with right derivatives at zero.
For derivative orders $j=2,3$, differentiation gives $j$ factors
of $t$ and a rising factorial of degree $j$ in $s$.
The factors $(1+pt)^{-s-j}$ and $u^{s-1}(1-pt)^{-s-j}$ are
uniformly bounded since $u/(1-pt)\le1$, and
$t^{j-1}/(-\ln u)\le t^{j-2}$. For order one the integrand is
$s[(1+pt)^{-s-1}-u^{s-1}(1-pt)^{-s-1}]/(-\ln u)$.
The bracket vanishes at $t=0$ and is $O(st)$ for $t\le1/2$
by differentiating in $t$ on that interval. It is bounded for
$t\ge1/2$. These estimates give integrable domination and justify
the derivatives. At zero, the elementary identity
$\int_0^1(u^{v-1}-u^{w-1})/(-\ln u)\,du=\ln(w/v)$ for $w,v>0$
gives
$$
\partial_p g_0(s)=s\int_0^1\frac{1-u^{s-1}}{-\ln u}\,du=f(s),\qquad
\tfrac12\partial_p^2 g_0(s)
=-\binom{s+1}{2}\int_0^1\frac{(1-u)(1+u^{s-1})}{-\ln u}\,du=k(s).
$$
The identity itself follows by integrating $u^{x-1}$ over $x$
from $v$ to $w$ before integrating in $u$.

The partition sum and its derivatives through order three converge
uniformly on the stated $z$-bracket for sufficiently small $p$, by
the derivative estimates and (3). The coefficients of $p,p^2$ in the
partition sum at $z=\ln2+a p+b p^2$ are respectively
$E_G[f-a s]$ and $E_G[k-b s+(f-a s)^2/2]$, which vanish by the
definitions of $a,b$ and $E_G S=2$. The $z$-derivative of the sum
is negative and bounded away from zero there, by its $s=1$ term.
The mean-value theorem gives $z(p)=\ln2+a p+b p^2+O(p^3)$.
Expand $U(p)=z(p)/q+\ln q+(p/q)\ln p$ and apply Claim 1.

For the fair input $G$, the binomial theorem gives output
$Q_{G,p}(s)=2^{-s}q(1+p)^{s-1}$.
The derivatives at zero of this output and $Q^*_p$, divided by $G(s)$,
are respectively $s-2$ and $f(s)-a s$.
The function $D(Q_{G,p}\|Q^*_p)$ has bounded continuous derivatives
through order three on a small right interval. Indeed it equals
$\sum_s Q_{G,p}(s)[\ln Q_{G,p}(s)-g_p(s)+z(p)s]$.
Here the geometric factors dominate all polynomial terms above, and
implicit differentiation of the partition sum bounds the first three
derivatives of $z$, since its $z$-derivative stays away from zero.
At $p=0$ the two laws coincide, and both first derivatives sum to
zero. Differentiating the divergence twice at that point gives
$\sum_s G(s)(s-2-f(s)+a s)^2$. This is positive since $s\ln s$
is not affine in $s$. Equation (4), $\mu_G=2$, and Claim 1 give
the stated gain.

### 3. Strict convexity near zero duplication

Use the optimizer attainment and envelope $P_p(r)\le e^{-C(p)r}$
proved in [the Gamma-limit attempt](2026-12-02-codex-sync-duplication.md).
Claim 2 implies $C(p)\to\ln 2$; thus the envelope gives
$P_p(r)\le e^{-r(\ln2)/2}$ and bounded mean $\mu_{P_p}$ for small $p$.
Since $H(P)=\mu_P\ln2-D(P\|G)$ and $I_P(R;S)\le H(P)$,
$$
D(P_p\|G)\le \mu_{P_p}(\ln 2-C(p))\longrightarrow 0.
\tag{6}
$$
Pinsker's inequality gives $P_p\to G$ in total variation. In particular
$P_p(1)\ge1/4$ for small $p$.

In all derivatives that follow, the prior $P$ is held fixed. Consider
priors satisfying the common exponential envelope and the lower bound
at 1 just proved, and write $Q=Q_{P,p}$. On small compact subintervals
of $0<p<1$, these priors give a uniform exponential moment of the
output by the conditional moment formula in §1. The birth equation
$$
q\,\partial_p W_p(s\mid r)
   =(s-1)W_p(s-1\mid r)-s W_p(s\mid r)
\tag{7}
$$
follows by differentiating the row formula (with zero mass below $r$).
Differentiating (7) once more bounds the absolute second derivative
by a fixed constant times $(s+1)^2$ times the sum of row probabilities
at $s,s-1,s-2$, uniformly for $p\le1/2$. The same bound holds for
$Q''_s$ using output probabilities. Thus
$\sum_s (s+1)|Q''_s|$ and
$\big|\partial_p^2 E_P\ln\binom{S-1}{R-1}\big|$ are uniformly
bounded as $p\downarrow0$, using $\ln\binom{s-1}{r-1}\le s\ln2$.

The row-1 contribution gives $Q_s\ge \tfrac14 q p^{s-1}$, hence
$|\ln Q_s|\le O(1)+s|\ln p|$. The output Fisher information
$J(P,p)=\sum_s (Q'_s)^2/Q_s$ is finite. Indeed, if $K=S-R$, the row
score is $V=K/p-R/q$, and $(Q'_s)^2/Q_s\le
\sum_r P(r)W_p(s\mid r)V^2$ by Cauchy–Schwarz. The negative
binomial variance gives $E[V^2\mid R=r]=r/(p q^2)$.
These estimates justify termwise differentiation of entropy twice
on compact interior intervals. For the Fisher term, the row-score
bound gives a uniformly summable tail there because
$|V|\le O(S)$ on each such interval and the output has a uniform
exponential moment. The resulting formula is
$H(Q)''=-\sum_s Q''_s\ln Q_s-J(P,p)$.
In the equivalent form of (2) using the log binomial coefficient,
this proves
$$
\partial_p^2 F(P,p)=\frac1p-\frac{J(P,p)}{\mu_P}+O(1+|\ln p|),
\tag{8}
$$
uniformly over the given priors. The $1/p$ term comes from
$\partial_p^2[(p/q)\ln p+\ln q]$; its error is $O(1+|\ln p|)$.

Now evaluate $pJ(P_p,p)$ at the optimizer without differentiating
the optimizer. For $s\le N$, $Q_s\ge P_p(s)q^s$ stays bounded
away from zero and $Q'_s$ remains bounded by (7), so $p$ times
the finite sum tends to zero. For $s>N$, apply the row-score bound.
The contribution of rows $r\ge N$ to $pJ$ is bounded by
$q^{-2}\sum_{r\ge N}rP_p(r)$. For $r<N$, the event $s>N$
requires $K\ge2$. Using $K^2\le2K(K-1)$ there and the factorial
moment $E[K(K-1)\mid r]=r(r+1)(p/q)^2$ gives
$$
pE[V^2\mathbf 1_{\{S>N\}}\mid r]
 \le \frac4p E[K(K-1)\mid r]+\frac{2p r^2}{q^2}
 =O_N(p).
$$
First let $p\downarrow0$, then $N\to\infty$ using the exponential
envelope. This proves $p J(P_p,p)\to0$, and (8) gives
$p\,\partial_p^2F(P_p,p)\to1$.

Fix $\lambda<1$ and choose an interval where
$\partial_p^2F(P_p,p)-\lambda/p>0$.
For any two points in that interval consider the chord of
$C(p)-\lambda p\ln p$. Continuity of $C$ on the interior follows
from [the differentiability attempt](2026-12-02-codex-open-entropy.md).
If strict convexity failed for that chord, the difference from the
chord would attain a nonnegative maximum at an interior point $x$.
The twice differentiable function $F(P_x,p)-\lambda p\ln p$
touches $C(p)-\lambda p\ln p$ from below at $x$, so its difference
from the chord would have a local maximum there as well. Its second
derivative at $x$ is positive, a contradiction. This argument
allows changes in the support of $P_p$.

## Verification

The arguments apply to the negative binomial channel and mean cost in
`InfoTheory.Problems.BinaryDuplicationChannel.Statement`, after
multiplying the rate by $\ln 2$. The convexity claim covers a subinterval
of the frozen statement. These proofs await independent review and Lean
formalization.

For a numerical check of the series coefficients, the following
finite sums reproduce $a\approx0.893141820870$,
$b\approx-1.191084444170$, the linear coefficient
$0.845836234890$ in bits, and the gain coefficient
$0.091113825917$ in nats. The code also checks the finite triangular inversion with exact fractions
at three rational parameter values. The decimals are floating-point checks.
The matching converse, the expansion, and the strict positivity of the gain
follow from the proofs above.

```python
from fractions import Fraction
from math import comb, fsum, log

def mean(function):
    return fsum(2.0**(-s) * function(s) for s in range(1, 257))

def f(s):
    return s * log(s)

def k(s):
    return -s * (s + 1) * log(2 * (s + 1) / s) / 2

a = mean(f) / 2
b = mean(k) / 2 + mean(lambda s: (f(s) - a * s)**2) / 4
linear_bits = (log(2) + a - 1) / log(2)
gain_nats = mean(lambda s: (s - 2 - f(s) + a * s)**2) / 4
print(a, b, linear_bits, gain_nats)

target = {s: Fraction(s + 1, 3**s) for s in range(1, 25)}
for p in (Fraction(1, 10), Fraction(1, 3), Fraction(7, 10)):
    q = 1 - p
    weights = {}
    for r in target:
        weights[r] = sum(
            comb(r - 1, j - 1) * (-p)**(r - j) * target[j]
            for j in range(1, r + 1)
        ) / q**r
    for s in target:
        assert target[s] == sum(
            weights[r] * comb(s - 1, r - 1) * q**r * p**(s - r)
            for r in range(1, s + 1)
        )
print("Exact channel inversion checked at 72 output coordinates.")
```

I checked [1] §§II and IV–VI, [2] author version §3, and [3] Corollary 24
and its proof. I also checked the two newer families [4, 5] and the
synchronization-channel survey [6]. Searches included “geometric sticky
channel small duplication capacity asymptotic converse,” “geometric sticky
channel capacity convexity,” and “geometric replication small duplication
first-order capacity.” The earlier published first-order expansion in [3]
is an achievable rate for fair input. The dual law in [2] gives a capacity
upper bound and discusses its numerical tightness. I found no matching
small-$p$ converse, exponentially small bound on the gap between that
dual bound and capacity, second-order fair-input gain, or proof of
strict convexity on a parameter interval in these sources.

## Dead ends

Exact attainment of the Cheraghchi–Ribeiro dual output would give an exact
capacity formula. The binomial inverse is unique as a sequence, but the
diagonal dominance used here only guarantees positivity through order
$1/p$. The term $(1+p e^{z(p)})^{r-1}-1$ in the bound on the inverse
grows with $r$. The argument leaves feasibility of the full inverse
unresolved. Extending the curvature argument away from zero would require
a different comparison to control the negative output Fisher information
and the remaining terms in (8). The earlier fixed-input counterexample
in the differentiability attempt rules out proving convexity by treating
all fixed-prior rates as convex.

## References

- [1] M. Mitzenmacher, “Capacity bounds for sticky channels,” *IEEE Trans.
  Inf. Theory*, vol. 54, no. 1, pp. 72–77, 2008. [Published author copy](https://www.eecs.harvard.edu/~michaelm/postscripts/toit2008a.pdf).
- [2] M. Cheraghchi and J. Ribeiro, “Sharp analytical capacity upper bounds
  for sticky and related channels,” *IEEE Trans. Inf. Theory*, vol. 65,
  no. 11, pp. 6950–6974, 2019. [Journal record](https://ieeexplore.ieee.org/document/8727914), [author version](https://arxiv.org/abs/1806.06218v2).
- [3] A. R. Iyengar, P. H. Siegel, and J. K. Wolf, “On the capacity of
  channels with timing synchronization errors,” *IEEE Trans. Inf. Theory*,
  vol. 62, no. 2, pp. 793–810, 2016. [Published author copy](https://cmrr-star.ucsd.edu/static/pubs/Capacity_TI.pdf).
- [4] C. Bouette, S. Pearson, R. Con, and J. Ribeiro, “Capacity of
  additive-noise sticky channels,” 2026. [arXiv](https://arxiv.org/abs/2608.01433).
- [5] M. Kovačević, “The capacity of a family of sticky channels,” 2026.
  [arXiv](https://arxiv.org/abs/2607.28281).
- [6] M. Cheraghchi and J. Ribeiro, “An overview of capacity results for
  synchronization channels,” *IEEE Trans. Inf. Theory*, 2020.
  [Author version](https://arxiv.org/abs/1910.07199v2).
- Earlier attempts consulted in full are the
  [grid numerics](2026-11-28-claude-opus-5-5-convexity-numerics.md),
  [certified bounds](2026-11-30-claude-opus-5-5-certified-bounds.md),
  [Gamma-limit analysis](2026-12-02-codex-sync-duplication.md), and
  [capacity differentiability](2026-12-02-codex-open-entropy.md).
