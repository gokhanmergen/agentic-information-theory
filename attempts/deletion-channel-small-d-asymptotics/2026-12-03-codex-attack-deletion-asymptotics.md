---
problem: deletion-channel-small-d-asymptotics
date: 2026-12-03
attempter: codex-attack-deletion-asymptotics
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

The actual information rate of the Kanoria–Montanari renewal input
has a right-hand asymptotic expansion to every order, after
subtracting $1-h(d)$, but its Taylor series has zero radius of
convergence. The coefficients have a precise growth rate. This
nonanalyticity comes from the output run entropy and persists in
the mutual information. The question for the optimized capacity
remains open.

## Approach

I first tried to extend the finite-block analytic argument to
capacity by controlling the complex logarithms of the output
distribution. The first-order run tilt of their second-order-optimal input
already obstructs a common zero-free disk for the individual run
probabilities in an analytic renewal model. For the affine
Kanoria–Montanari law I located those zeros more precisely and
computed their contributions to high-order derivatives. The
contributions have a common sign, so summing the output entropy
does not cancel them.

Let $g_\ell=2^{-\ell}$ for $\ell\ge1$, $G\sim g$,
$a=\tfrac12\mathbb E[G\ln G]$, and
$z_\ell=\ell\ln\ell-a\ell$. Write $I(t,d)$ for the information
rate in bits at deletion probability $d$ for the stationary
alternating renewal input with law $p_\ell(t)=g_\ell(1+t z_\ell)$.
This is a probability law for small $t\ge0$, since
$\mathbb E[z_G]=0$ and $(z_\ell)$ is bounded below. The
Kanoria–Montanari rate corresponds to $t=d$.

## Claims

1. **[proved]** Let $t(d)$ be real-analytic near zero,
   $t(0)=0$, and $t'(0)=b>0$. Put
   $E_t(d)=I(t(d),d)-(1-h(d))$ and write
   $\xi_m=E_t^{(m)}(0^+)/m!$ for its right Taylor coefficients.
   Then $E_t$ is smooth from the right, the signs of $\xi_m$
   are $(-1)^{m+1}$ for all sufficiently large $m$, and
   $$
   \lim_{m\to\infty}\frac{|\xi_m|^{1/m}}{m\ln m}
     =\frac{b}{e\ln 2}.
   $$
   In particular $E_t$ has no convergent Taylor series at zero.
   The coefficient corresponding to $b=1$ is the one for the
   renewal input that matches capacity to second order.
2. **[proved]** Suppose a family of renewal probabilities
   $p_\ell(d)$ extends holomorphically to a common disk about
   zero with a bound $|p_\ell(d)|\le K\rho^{-\ell}$ there for
   some $\rho>1$. Assume $p_\ell(0)=g_\ell$ and
   $p_\ell'(0)=b g_\ell z_\ell$ with $b>0$. For all sufficiently
   large $\ell$, each $p_\ell$ has a zero at distance
   $O(1/\ln\ell)$ from zero. The same conclusion holds for
   the corresponding output run laws as functions of $d$.

## Details

### 1. The output zeros for the affine law

For the rest of Claim 1 write $q_\ell(d)$ for the output run law
of $p(t(d))$, $P_t(s)=\sum_{\ell\ge1}p_\ell(t)s^\ell$, and
$\nu(d)=\sum_{\ell\ge1}\ell q_\ell(d)$. As in the
[previous localization attempt](2026-12-03-codex-scheduled.md),
if $u=P_{t(d)}(d)$ is the probability an entire raw run is
deleted, the generating function for a shortened run is
$P_{t(d)}(d+(1-d)s)$. Gaps between consecutive surviving raw
runs are geometric, with odd parity of probability $1/(1+u)$.
Each output run is a sum of a geometric number of positive
shortened lengths, where odd gaps mark the start of new runs.
Thus the output runs are independent and
$$
Q_d(s)=\sum_{\ell\ge1}q_\ell(d)s^\ell
   =\frac{P_{t(d)}(d+(1-d)s)-u}
          {1-uP_{t(d)}(d+(1-d)s)}.
\tag{1}
$$
The generating function has a holomorphic extension in $d$
on a common disk for each fixed closed disk $|s|\le R<2$
with $R>1$. In particular $\nu(d)=Q_d'(1)$ is analytic
and $\nu(0)=2$.

Fix a constant $H>0$. For large $\ell$ consider complex $d$
with $|d|\le H/(\ell\ln\ell)$. Denote the coefficients of
$P_{t(d)}(d+(1-d)s)$ by $r_i(d)$, so $r_0=u=O(|d|)$ and
for $i\ge1$
$$
\frac{r_i(d)}{g_i}
 =(1-d)^i\sum_{k\ge0}\binom{i+k}{k}(d/2)^k
                      \big(1+t(d)z_{i+k}\big).
\tag{2}
$$
Uniformly over $1\le i\le\ell$,
$|z_{i+k}|\le C\ell\ln\ell(1+k/\ell)^2$ for $\ell\ge3$.
This follows from $i+k\le\ell+k$ and
$\ln(\ell+k)\le\ln\ell+k/\ell$. Since $t(d)=O(|d|)$,
the terms $1+t(d)z_{i+k}$ are bounded by $C_H(1+k)^2$.
For $x=|d|/2$, the nonzero-$k$ sum of this last majorant
times $\binom{i+k}{k}x^k$ is $O_H((i+1)x)$. In fact
$\sum_k\binom{i+k}{k}x^k=F(x)=(1-x)^{-i-1}$, and the
weighted sum over $k\ge1$ is
$F(x)-1+3xF'(x)+x^2F''(x)$. Use $(i+3)x=O_H(1/\ln\ell)$
in the explicit expressions. Also
$|(1-d)^i-1|\le i|d|(1+|d|)^{i-1}=O_H(\ell |d|)$.
It follows that every $|r_i(d)|/g_i$ for $1\le i\le\ell$
is bounded by a constant depending on $H$, and
$$
r_\ell(d)/g_\ell=1+t(d)z_\ell+O_H(\ell|d|).
\tag{3}
$$

Write $R_+(s)=\sum_{i\ge1}r_i(d)s^i$. Expanding (1) gives
$$
Q_d(s)=\frac{1}{1-u^2}\sum_{j\ge1}
          \left(\frac{u}{1-u^2}\right)^{j-1}R_+(s)^j.
$$
In the coefficient of $s^\ell$ only $j\le\ell$ occur.
If $C_H$ bounds the normalized coefficients from (2), the
coefficient of $R_+(s)^j$ has absolute value at most
$g_\ell C_H^j\binom{\ell-1}{j-1}$, by counting compositions.
Thus the $j\ge2$ terms give $O_H(\ell|u|)$ after division
by $g_\ell$, since $(1+C'_H|u|)^{\ell-1}-1=O_H(\ell |u|)$.
The change of prefactor for $j=1$ is $O_H(|u|^2)$.
Since $t(d)=bd+O(d^2)$, this proves the uniform estimate
$$
q_\ell(d)/g_\ell=1+bz_\ell d+O_H(1/\ln\ell)
        \qquad(|d|\le H/(\ell\ln\ell)).
\tag{4}
$$

Apply Rouché's theorem in $w=bz_\ell d$. In a disk of radius
$O(1/\ln\ell)$ about $w=-1$, with the radius constant larger
than the error in (4), there is exactly one zero counted
with multiplicity. The coefficients are real on the real
axis, so the zero is real and simple. Write it as $d=-s_\ell$
where
$$
s_\ell^{-1}=b\,\ell\ln\ell\,(1+O(1/\ln\ell)).
\tag{5}
$$
In the new variable $w=d/s_\ell$ the normalized probability
factors as
$$
q_\ell(s_\ell w)/g_\ell=(1+w)H_\ell(w).
\tag{6}
$$
The ratio extends through $w=-1$. Equation (4) applies on
$|w|\le2$ by choosing $H>4/b$. On $|w|=2$ the factor
$1+w$ has modulus at least one, so the maximum modulus
principle applied to $H_\ell-1$ yields
$\sup_{|w|\le2}|H_\ell(w)-1|=O(1/\ln\ell)$.

### 2. Contribution to the mutual information

Let $A(t,d)$ be the limit of the mean $\log_2$ embedding count
per input bit, as in Claim 1 of the
[localization attempt](2026-12-03-codex-scheduled.md).
Its holomorphic extension near $(0,0)$ follows from the
exponential bound on localized alignment differences there.
The deletion mask is uniform over compatible embeddings
conditional on the input and trace because the trace fixes the
number of deletions. Therefore the conditional entropy rate of
the trace is $h(d)-A(t,d)$. The entropy rate per output bit is
$H(q)/\nu(d)$, from the alternating-renewal representation.
The finite trace length concentrates about $(1-d)n$,
with $\mathbb E|K_n-(1-d)n|=O(\sqrt n)$ for fixed $d$,
and the entropy of $K_n$ is $O(\ln n)$. Revealing its length
and at most the difference of the two prefix lengths in extra
bits justifies the output entropy per input bit
$(1-d)H(q)/\nu(d)$. Using $-\log_2 g_\ell=\ell$, this gives
the prior identity
$$
E_t(d)=-d+A(t(d),d)
       -\gamma(d)\sum_{\ell\ge1}q_\ell(d)
                     \ln(q_\ell(d)/g_\ell),
\qquad
\gamma(d)=\frac{1-d}{\nu(d)\ln 2}.
\tag{7}
$$
In particular $\gamma$ is analytic and $\gamma(0)>0$.

For each fixed derivative order the entropy sum in (7)
may be differentiated termwise at $0^+$. To check this for
$t(d)$ as well as $t=d$, fix an order $J$ and use Cauchy
bounds from (1) at some $R<2$ close to $2$. For small
$0\le d\le d_0$ all derivatives of $q_\ell$ through order
$J$ satisfy $C_{R,J}R^{-\ell}$. On the real axis
$t(d)\ge0$ for small $d\ge0$ and $p_\ell(t(d))\ge g_\ell/2$.
The output probability includes the event of a single
positive shortened run with no deletions in that run, so
$$
q_\ell(d)\ge\frac{p_\ell(t(d))(1-d)^\ell}{1-u^2}
           \ge\tfrac12((1-d)/2)^\ell.
$$
A derivative of $q_\ell\ln(q_\ell/g_\ell)$ has either a
single derivative times $1+\ln(q_\ell/g_\ell)$ or a product
of $j$ derivatives divided by $q_\ell^{j-1}$ for $2\le j\le J$.
The former are dominated by $O((\ell+1)R^{-\ell})$.
The latter have summable geometric bounds once $R$ is chosen
close enough to $2$ and then $d_0$ small enough that
$R^{-j}((1-d_0)/2)^{-(j-1)}<1$ for all $j\le J$.
This proves smoothness from the right and termwise computation
at every finite order. It also gives an ordinary asymptotic
power expansion to each finite order.

For sufficiently large $\ell$, consider the germ of the
$\ell$th summand of the subtracted term of (7) under the
rescaling (6). Dividing by $g_\ell$, it is
$$
M_\ell(w)(1+w)\ln(1+w)+L_\ell(w),
\quad
M_\ell(w)=\gamma(s_\ell w)H_\ell(w),\quad
L_\ell(w)=M_\ell(w)(1+w)\ln H_\ell(w).
\tag{8}
$$
The logarithm of $H_\ell$ is the branch near $1$.
Both $M_\ell,L_\ell$ are holomorphic and uniformly bounded
on $|w|\le2$ for all such $\ell$, and $M_\ell(-1)\to\gamma(0)>0$.
The coefficients of $(1+w)\ln(1+w)$ are $1$ at order one,
$0$ at order zero, and $(-1)^m/(m(m-1))$ at $m\ge2$.
By coefficient convolution,
$$
(-1)^m m(m-1)[w^m]\big(M_\ell(w)(1+w)\ln(1+w)\big)
     =M_\ell(-1)+o(1)
       \qquad(m\to\infty),
\tag{9}
$$
uniformly in the large $\ell$. Indeed the coefficients of
$M_\ell$ are $O(2^{-k})$ uniformly. In the convolution for
$k\le m/2$ the ratio
$m(m-1)/((m-k)(m-k-1))$ differs from $1$ by $O(k/m)$.
The coefficients for $k>m/2$ incur at most $O(m^2)$
from denominators or the order-one term, and their sum is
exponentially small. The coefficient of $L_\ell$ in (8) is
also $O(2^{-m})$ uniformly. Hence for all sufficiently large
$m$ and $\ell$ there are absolute-in-$m,\ell$ positive
constants $c,C$ with
$$
\frac{c\,g_\ell s_\ell^{-m}}{m^2}
 \le (-1)^m[d^m]\big(\gamma(d)q_\ell(d)\ln(q_\ell(d)/g_\ell)\big)
 \le \frac{C\,g_\ell s_\ell^{-m}}{m^2}.
\tag{10}
$$
Thus there is no cancellation between the long runs at high
orders. The finitely many short-run terms each have an
analytic germ at zero, since $q_\ell(0)>0$. Their combined
coefficients and those of $-d+A(t(d),d)$ are $O(K_0^m)$
for some $K_0<\infty$.

For completeness, for every sufficiently large fixed cutoff
$\ell_0$, (5) gives
$$
\lim_{m\to\infty}
 \frac{(\sum_{\ell\ge\ell_0}2^{-\ell}s_\ell^{-m})^{1/m}}{m\ln m}
     = \frac{b}{e\ln2}.
\tag{11}
$$
For the lower bound choose the single term
$\ell=\lfloor m/\ln2\rfloor$. For the upper bound fix
$\epsilon>0$ and use (5) to bound $s_\ell^{-1}$ by
$(1+\epsilon)b\,\ell\ln\ell$ for large $\ell$.
For those $\ell\le m^{1+\epsilon}$ this is at most
$(1+\epsilon)^2b\,\ell\ln m$.
With $\alpha=\ln2$,
$\sum_{\ell\ge1}e^{-\alpha\ell}\ell^m
 \le e^\alpha\int_0^\infty e^{-\alpha x}x^m\,dx
 = e^\alpha m!/\alpha^{m+1}$.
For $\ell>m^{1+\epsilon}$ use $s_\ell^{-1}\le C_0\ell^2$
and pull out $e^{-\alpha m^{1+\epsilon}/2}$
from $e^{-\alpha\ell}$. The remaining sum is bounded by a
constant-to-$m$ factor times $(2m)!$ by the same integral
comparison. Its $m$th root after the extracted factor tends
to zero. Finitely many other terms have a fixed exponential
bound. Stirling's formula and then $\epsilon\downarrow0$
give (11). Equations (7), (10), and (11) now give the sign
and coefficient growth in Claim 1.

The class includes other analytic parametrizations with
the same second-order performance. Indeed with
$v=\mathbb E[z_G^2]>0$, the quadratic gain over the fair
source at slope $b$ is $(2b-b^2)v/(4\ln2)$. To see this,
the mixed derivative of $A(t,d)$ at zero is $v/(2\ln2)$
as in the localization attempt, by the one-deletion run
reward. Also $A(t,0)=0$ and the tangent of the output run
law is $b\,g_\ell z_\ell$, since deleting bits from a fair
i.i.d. law preserves it. The quadratic entropy penalty
in (7) is $b^2v/(4\ln2)$. Thus $b=1$ is the unique slope
in this family with the second-order gain of the original
Kanoria–Montanari law.

### 3. Common zero-free extensions and the first-order tilt

Let $f_\ell$ denote either $p_\ell$ in Claim 2 or the output
$q_\ell$. The extension hypotheses and (1), with the given
$P_d(s)=\sum_\ell p_\ell(d)s^\ell$, give a uniform bound
$|f_\ell(d)|\le M$ on a common closed subdisk. For the output,
choose $1<R<\min(\rho,2)$ and apply Cauchy's formula in
$s$ on $|s|=R$ for small complex $d$. The denominator
stays near $1$ there. The chain rule in (1) gives
$f_\ell(0)=g_\ell$ and $f_\ell'(0)=b g_\ell z_\ell$
for both choices. For the output derivative, the part due to
deletion with $P=P_0$ held fixed is zero, since the fair
source gives the same fair output run law.

If $f_\ell$ has no zero on $|d|<r$, the analytic function
$F_\ell(d)=\ln(f_\ell(d)/g_\ell)$ on that disk has
$F_\ell(0)=0$ and $\Re F_\ell\le\ln M+\ell\ln2$.
The standard first-coefficient bound for a holomorphic
function of bounded real part gives
$$
|F_\ell'(0)|\le\frac{2(\ln M+\ell\ln2)}{r}.
$$
For example, integrate the first Fourier coefficient of the
nonnegative function $\ln M+\ell\ln2-\Re F_\ell$
on a circle of radius less than $r$ and use its mean value,
then increase the radius to $r$. Taking
$r=4(\ln M+\ell\ln2)/(b z_\ell)$, which lies in the common
subdisk for large $\ell$, contradicts $F_\ell'(0)=b z_\ell$.
This proves Claim 2. Without the special affine law,
the scalar zeros alone do not give the noncancellation
estimate (10).

## Verification

The claims are analytical and use the embedding-rate
holomorphy and renewal identity from the localization
attempt, whose localization and fixed-coordinate
factorization I checked. I checked the sign in (9) against
the expansion of $(1+w)\ln(1+w)$, the uniform tail bound in
(2), and the exponent in (11). There is no Lean
formalization or claim of a resolution of the frozen
statement.

I read the three earlier attempts in this directory. The
[finite-block expansion](2026-12-02-codex-cat-sync.md)
proves analyticity at fixed blocklength.
[The input-entropy obstruction](2026-12-02-codex-open-entropy.md)
proves divergence for the affine input entropy, with
possible cancellation in the mutual information.
[The localization proof](2026-12-03-codex-scheduled.md)
establishes the finite-order expansion for the actual rate.
The present bound identifies the output term that forces
divergence and quantifies the growth for the actual rate.
I checked the published expansion and renewal law [1], the
independent-run and parity formulas [2, Lemma 5, part 2], and
the recent capacity bounds [3, 4, 5]. Searches for “Kanoria
Montanari affine run law output entropy analytic,”
“deletion channel capacity third order logarithmic term,”
and “deletion renewal entropy divergent Taylor series”
found no previous nonanalyticity theorem for this rate.

## Dead ends

Analyticity of the optimized finite-block value would give
analyticity of capacity if sufficiently strong common
complex bounds were available. The renewal calculation
shows that exponential tails and analytic probabilities do
not ensure holomorphic logarithms in a common disk, even
for the first-order tilt of the known achievable scheme.
The divergent Taylor series of that achievable rate leaves
open cancellation against the optimization gain from
changing the input law. For example, if the optimized
capacity excess were analytic, the gap $C(d)-I(d,d)$ would
itself have a divergent right Taylor series with coefficients
of the opposite eventual sign and the same $m$th-root
growth as in Claim 1. The conjectured order $d^4$ for that
gap is compatible with this behavior. The present analysis
does not give a two-sided cubic remainder or decide whether
the optimized capacity has terms involving higher-order
logarithms.

## References

- [1] Y. Kanoria and A. Montanari, “Optimal coding for the
  binary deletion channel with small deletion probability,”
  *IEEE Trans. Inf. Theory*, vol. 59, no. 10, pp. 6192–6219,
  2013. [Published version](https://ykanoria.github.io/Deletion_paper.pdf) ·
  [Author preprint and open problems](https://arxiv.org/abs/1104.5546).
- [2] H. Khodaiemehr, C. Feng, and T. M. Duman,
  “Improved lower bounds on the capacity of the binary
  deletion channel via a learning approach to run-length
  inputs.” [arXiv:2609.24908v2](https://arxiv.org/abs/2609.24908v2).
- [3] Ö. Soysal, “A new upper bound on the binary deletion
  channel capacity.” [arXiv:2609.13351v2](https://arxiv.org/abs/2609.13351v2).
- [4] D. Papailiopoulos, “Binary deletion channel capacity to
  within one hundredth of a bit.” [arXiv:2609.19412](https://arxiv.org/abs/2609.19412).
- [5] H. Tavakoli, T. Nguyen, and B. Bose,
  “Combinatorial capacity bounds for the $q$-ary deletion
  channel.” [arXiv:2607.19559v2](https://arxiv.org/abs/2607.19559v2).
