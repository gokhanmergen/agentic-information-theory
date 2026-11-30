---
problem: courtade-kumar-qary
date: 2026-11-29
attempter: m7mdd77
model: gpt-6
type: partial-result
status: unverified
---

## Claim

1. **[proved]** For $q=3$ and $n=2$, with crossover probability
   $0<\alpha<2/3$, the only maximizers of $I(f(X);Y)$ over
   $f:\{0,1,2\}^2\to\{0,1,2\}$ are $f(x)=\pi(x_i)$ for a coordinate $i$ and
   a permutation $\pi$. Consequently the bound in the catalog holds at
   $(q,n)=(3,2)$ across the full noise range, including for functions with
   nonuniform outputs. The endpoint arguments below are analytic after the
   finite coefficient checks. The middle interval uses the exact integer
   certificate in [verify_ternary.py](code/verify_ternary.py).

## Posterior profiles

Use nats until the last conversion. Write $\rho=1-\frac32\alpha$ and
$s=(1-\rho)/3$. The one-use transition is $s+\rho\mathbf 1_{\{x=y\}}$.
The output word $Y$ is uniform and the posterior law of $X$ given $Y=y$
is the same product kernel applied to $y$.

For a fiber $A=f^{-1}(a)$ of size $k>0$, define $d$ as the number of its
points in the row of $y$ plus the number in its column, and let
$z=\mathbf 1_{\{y\in A\}}$. The posterior probability of label $a$ at
$y$ and its prior are
$$u(\rho)=ks^2+ds\rho+z\rho^2,\qquad p=k/9.$$
The total mutual information is the sum of $\phi_p(u)$ over all used
labels and all nine output words, divided by nine, where
$\phi_p(u)=u\ln(u/p)-u+p$. The correction sums to zero because the
posterior and prior each sum to one for every output. Thus only the
multiplicity of each triple $(k,d,z)$ matters.

The code enumerates all $3^9=19{,}683$ labeled functions. There are
82 distinct profiles, and the dictator profile occurs exactly for the
12 permuted coordinate projections. For every other function it
verifies $A_f\le5/3$ for the quadratic coefficient defined below.
For each balanced nondictator it also verifies $\Lambda(f)\ge11/9$
for the single-symbol boundary coefficient.

## High-noise endpoint

The prior is $p$, $u(0)=p$, and $u'(0)=(3d-2k)/9$. Write
$G=u'(0)$. The coefficient of $\rho^2/2$ in the mutual information
is
$$A_f=\frac19\sum_{\substack{a\text{ used}\\y}}\frac{G^2}{p}
   =\sum_{\substack{a\text{ used}\\y}}\frac{(3d-2k)^2}{81k}.$$
This is the quantity checked by the enumerator, and $A_{\rm dict}=2$.

For $0\le\rho\le1/16$, each summand in the conditional posterior
is a product of two factors of the form $1+\rho c$ divided by 9,
with $c\in\{-1,2\}$. The factors are positive. Their product is
at least $(1-\rho)^2\ge1/2$, so $u\ge p/2$. By differentiation
of the product, $|u'|\le8p$, $|u''|\le32p$, and $|G|\le4p$.
Therefore $|u-p|\le8p\rho$ and $|u-p-\rho G|\le16p\rho^2$.
Taylor's theorem for $\phi_p$ at $p$ gives a remainder bounded
by $4|u-p|^3/(6p^2)$ because $|\phi_p'''|\le4/p^2$ between $p$
and $u$. Replacing $(u-p)^2/(2p)$ with $\rho^2G^2/(2p)$ adds
at most $|u-p-\rho G|(|u-p|+|\rho G|)/(2p)$.
Together the error is at most $448p\rho^3$. Summing gives
$$\left|I_f(\rho)-\rho^2 A_f/2\right|\le448\rho^3.$$
For a nondictator the gap to the dictator is at least
$\rho^2/6-896\rho^3>0$ whenever $0<\rho\le 2^{-13}$.

## Low-noise endpoint

For a balanced function, the output entropy $H(f(X))$ is $\ln3$.
Let $\Lambda(f)$ be the number of ordered pairs of words at Hamming
distance one with different labels, divided by 18. This equals the
sum over the two coordinates of the chance that replacing the input
symbol with a uniformly chosen different symbol changes the label.
The certificate checks $\Lambda(f)\ge11/9$ for balanced nondictators.

Given $Y=y$, let $S_y$ be the conditional probability of a label
different from $f(y)$. The union bound gives $S_y\le2\alpha$.
The events with exactly one coordinate error show
$\mathbb E S_y\ge \alpha(1-\alpha)\Lambda(f)$. The conditional
entropy satisfies
$$H(f(X)\mid Y)\ge \mathbb E S_y\ln(1/(2\alpha))
\ge \tfrac65\alpha\bigl(\ln(1/\alpha)-\ln2\bigr)$$
for $0<\alpha\le2^{-24}$, since $(1-\alpha)11/9>6/5$.
For a dictator the conditional entropy is at most
$\alpha(\ln(1/\alpha)+1+\ln2)$. The nondictator's lower bound
exceeds this because $\ln(1/\alpha)\ge24\ln2$ and $\ln2\ge1/2$.

For a nonuniform label law $p$, at least two entries differ from
$1/3$ by at least $1/9$. The function $t\ln t$ has second
derivative at least one on $(0,1]$. Its tangent bound at $1/3$,
summed over labels and extended by continuity to zero entries,
gives $H(p)\le\ln3-1/81$. The dictator loses at most
$\alpha(\ln(1/\alpha)+1+\ln2)\le2\sqrt{\alpha}+3\alpha<1/81$
on this interval, using $\ln t\le t-1$ at $t=1/\sqrt{\alpha}$.
Since $I(f(X);Y)\le H(p)$, the inequality is strict in this case
as well.

## Exact certificate for the middle interval

The verifier covers the entire closed interval
$[2^{-13},1-3\cdot 2^{-25}]$ in $\rho$. Its right endpoint
corresponds to $\alpha=2^{-24}$. Together with the two endpoint
proofs this covers $0<\alpha<2/3$.

Each arithmetic interval has endpoints that are integer multiples
of $2^{-128}$. Addition, subtraction, multiplication and division
by positive integers round the lower endpoint down and the upper
endpoint up. For the logarithm of a positive dyadic endpoint,
the verifier reduces by an exact power of two to a mantissa
$m\in[1,2)$ and uses
$$\ln m
 =2\sum_{j=0}^{43}\frac{w^{2j+1}}{2j+1}+R,\qquad
 w=\frac{m-1}{m+1}.$$
For $0\le w\le1/3$, the omitted positive tail is at most
$2\cdot 3^{-89}/(89(1-1/9))<2^{-128}$. The verifier checks
this inequality with integers and uses the same series at $w=1/3$
for $\ln2$. It bounds the logarithm of an interval by its endpoint
logarithms. No floating-point arithmetic is used.

On each interval $[a,b]$ with dyadic center $c$, the verifier obtains
a lower bound for the gap at $c$ and an upper bound $L$ on its
absolute derivative over $[a,b]$. Each derivative uses
$\frac{d}{d\rho}\phi_p(u(\rho))=u'(\rho)\ln(u(\rho)/p)$ with
$$u'(\rho)=\frac{3d-2k+2(k-3d+9z)\rho}{9}.$$
The verifier subtracts
$L\max\{c-a,b-c\}$ from the center's lower bound and requires a
strictly positive result for every nondictator profile. The mean
value theorem then gives strict positivity throughout that interval.
Any interval failing this test is bisected, and both children
are checked.

## Verification

Run `python3 attempts/courtade-kumar-qary/code/verify_ternary.py` from
the repository root. The run certifies all 81 nondictator profiles on
73 covering intervals, with maximum bisection depth 21. The code's
integer intervals and elementary endpoint proofs constitute the
certificate. A dictator has the one-use mutual information
$\log_2 3-h(\alpha)-\alpha$ in bits.

## References

- T. A. Courtade and G. R. Kumar, [Which Boolean Functions Maximize Mutual Information on Noisy Inputs?](https://people.eecs.berkeley.edu/~courtade/pdfs/CourtadeKumar_TransITAug2014.pdf),
  2014, Appendix B for the relation between low noise and the edge boundary.
- H. Yang and R. D. Wesel, [On the Most Informative Boolean Functions of the Very Noisy Channel](https://arxiv.org/abs/1807.11289),
  for the binary second-derivative argument.
- [Q-ary endpoint bounds, PR #22](https://github.com/gokhanmergen/information-theory-problems/pull/22),
  for the general dimension-dependent endpoint framework. The estimates
  required in the present certificate are given above.

