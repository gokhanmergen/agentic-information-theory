---
problem: hypercontractivity-ribbon-discrete
date: 2026-12-04
attempter: codex-scheduled
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

For a fixed finite input law and squared maximal correlation, a single
binary-output channel maximizes the hypercontractive norm for all
$1<p\le2\le q<\infty$. It can signal one least-probable input symbol and
never signals any other symbol. This reduces the sharp universal ribbon
test in that exponent range to one scalar variable, regardless of the
rank of the sources being bounded. The thresholds at $(2,3)$ and $(2,4)$
are algebraic and depend only on the least input mass.

## Approach

The remaining catalog question asks for a tractable boundary for an
individual source. The Euler-equation reduction in
[the low-rank attempt](2026-12-02-codex-open-network.md) still leaves a
dimension that grows with the rank. I tried replacing each input and its
conditional expectation by scalar laws with matching first and second
moments. This gives a sharp comparison across sources. The $(p,q)$
range allows the same third-order moment bound to decrease the input
norm and increase the output norm. The least input mass supplies a
common upper endpoint for both replacements.

## Claims

Let $X$ have a fixed finite law $\pi$ with at least two positive atoms,
discarding any zero-mass atoms. Write
$\delta=\min_x\pi(x)$, $r=(1-\delta)/\delta\ge1$ and
$T f=\mathbb E[f(X)\mid Y]$. Write $v$ for a prescribed bound on
squared maximal correlation, in $[0,1]$.

1. **[proved]** Among all finite-output sources with input law $\pi$
   and squared maximal correlation at most $v$, the largest
   $p\to q$ norm for $1<p\le2\le q<\infty$ is
   $$
   \max_{0\le u\le1}
   \frac{\left(\frac{v(1+ru)^q+r(1-vu)^q}{r+v}\right)^{1/q}}
        {\left(\frac{(1+ru)^p+r(1-u)^p}{1+r}\right)^{1/p}}.
   $$
   A single channel attains the maximum for every pair in this range.
   For a fixed $x_*$ of mass $\delta$, its output is $1$ with probability
   $v(1+r)/(r+v)$ given $X=x_*$ and with probability zero given $X\ne x_*$.
   The channel has squared maximal correlation exactly $v$.

2. **[proved]** For $0<v<1$ the same value is the supremum with squared
   maximal correlation exactly $v$, strictly positive joint law, and
   conditional-expectation operator of full column rank.

3. **[proved]** The sharp universal membership threshold on squared
   maximal correlation at $(2,3)$ is the unique positive root of
   $v^4/r+(r+3)v^2-1=0$. At $(2,4)$ it is the unique root in $(0,1/3)$ of
   $$
   v^4+(r-1)v^3+r(r+1)v^2-r(r+3)v+r=0.
   $$
   As $\delta\downarrow0$ these thresholds are asymptotic to
   $\sqrt\delta$ and $\delta$, respectively. For $\delta=1/2$ the
   equations give the uniform binary thresholds in
   [the preceding scheduled attempt](2026-12-03-codex-scheduled.md).

## Details

### 1. Comparing the input and output moments

Use the following form of the upper third-order moment bound of
Denuit–Lefèvre–Shaked (Theorem 5.2). For a centered variable $Z$ on
$[L,M]$ with $L\le0<M$ and variance $w$, put
$$
 U_w=M\quad\text{with probability }\frac{w}{M^2+w},
 \qquad U_w=-w/M\quad\text{otherwise}.
$$
It has mean zero and variance $w$. The expectation of
$(Z-L)(M-Z)\ge0$ gives $w\le-LM$, so both points are in the interval.
For $g'''\ge0$ on $[L,M]$, the quadratic interpolating $g,g'$ at
$-w/M$ and $g$ at $M$ is an upper bound for $g$: the Hermite remainder
is $g'''(\xi)(z+w/M)^2(z-M)/6$. Taking expectations of this quadratic
gives $\mathbb E g(Z)\le\mathbb E g(U_w)$ because its expectation
depends only on the first two moments and is exact on $U_w$. For
$g'''\le0$ apply the result to $-g$. For the powers below at zero,
apply the argument to the power after adding a positive constant to
its base and let that constant tend to zero. Also, for any convex $g$
on an interval containing $-v/M,-w/M,M$ with $w\le v$,
$\mathbb E g(U_w)\le\mathbb E g(U_v)$. The chord between the endpoints
of $U_v$ dominates $g$ and has the same expectation for both
centered laws.

Fix a nonzero nonnegative test $f$ with mean $a$ and standard deviation
$\sigma$. A constant test has ratio one, so assume $\sigma>0$ and
let $h=(f-a)/\sigma$. Since $h$ is centered of variance one,
Cauchy–Schwarz applied to its covariance with the indicator of $x$
gives $h(x)\le\sqrt{(1-\pi(x))/\pi(x)}\le M=\sqrt r$.
The nonnegativity of $f$ gives $h\ge-a/\sigma$. Applying the preceding
variance bound to $h$ itself gives $a/\sigma\ge1/M$. Thus the base
$a+\sigma z$ is nonnegative at all comparison nodes with $w\le1$.

The upper endpoint law for $h$ is $U_1$, realized by the normalized
indicator
$$
H(X)=
\begin{cases}
M & X=x_*,\\
-1/M & X\ne x_*.
\end{cases}
$$
For $1<p\le2$, the function $(a+\sigma z)^p$ has third derivative
nonpositive on its positive domain. The reversed moment bound gives
$\|f\|_p\ge\|a+\sigma H\|_p$. On the output side $Th$ lies on the
same interval as $h$, is centered, and has variance $w\le v$ by the
variational definition of squared maximal correlation. Since the
third derivative of $(a+\sigma z)^q$ is nonnegative for $q\ge2$,
the moment bound followed by the convex-order comparison gives
$$
\|Tf\|_q\le\|a+\sigma U_w\|_q\le\|a+\sigma U_v\|_q.
$$
All norms here are taken under the corresponding variable's law.
Positivity of conditional expectation allows the operator norm over
real functions to be computed on nonnegative inputs.

For the proposed binary output $Y_*$, the marginal probability of
a signal is $v/(r+v)$. The conditional expectation of $H$ is $M$
on the signal and $-v/M$ otherwise. Its law is $U_v$. On the centered
input space the operator annihilates every function orthogonal to
$H$, because the channel depends only on the indicator of $x_*$. Its
squared maximal correlation is therefore $\mathbb E U_v^2=v$,
including the degenerate independent case $v=0$.

The comparison for each $f$ is realized by $a+\sigma H$ under this
one channel. Normalize by $a>0$ and set $u=\sigma/(aM)\in[0,1]$.
Its input values are $1+ru,1-u$ with probabilities $1/(1+r),r/(1+r)$,
and the corresponding output values are $1+ru,1-vu$. Conversely,
every $u\in[0,1]$ gives an admissible test on $Y_*$. Compactness
and the positive denominator give the asserted maximum.

### 2. Strict positivity and full rank

Choose $0<\lambda<1$ tending to one with $\lambda^2>v$
and choose $\eta>0$ tending to zero with $\eta<v$. Set
$s=(v/\lambda^2-\eta)/(1-\eta)\in(0,1)$.
First take an independent branch label that reveals $X$ with
probability $\eta$ and uses the binary channel of Claim 1 with parameter
$s$ otherwise, with disjoint labeled outputs. In $L^2(\pi)$, on the
centered input space, its Gram operator is
$\eta I+(1-\eta)s H\otimes H$. Here $H$ has unit norm, and
$(H\otimes H)f=H\langle H,f\rangle_\pi$.
The top eigenvalue is $v/\lambda^2$ and all eigenvalues are positive.

Precede that channel by resampling its input from $\pi$ with
probability $1-\lambda$, leaving it unchanged otherwise. The
intermediate input still has law $\pi$. Conditional expectation from
the original input to the intermediate input is $S_\lambda f
=\lambda f+(1-\lambda)\mathbb E_\pi f$. Thus the Gram operator on
centered functions is scaled by $\lambda^2$. Its largest eigenvalue
is exactly $v$ and the full operator is injective because it is also
the identity on constants. For each labeled output its positive
marginal contributes a strictly positive independent term to the
joint law under resampling. Finally, on any fixed test the two
binary output contributions converge to those for $Y_*$, since
$s\to v$ and $S_\lambda\to I$. The contributions from the reveal
branch tend to zero. Using a maximizing test from Claim 1 gives
the lower bound on the supremum. Claim 1 supplies the upper bound.

### 3. The algebraic thresholds

Use $p=2$, $t=Mu$ and the normalization $a=1$ from Claim 1. The
squared input norm is $1+t^2$. Define
$$
C(v)=v(M-v/M),\qquad
A(v)=1-v(r-v+v^2/r),\qquad
h_0(t)=\sqrt{1+t^2}+\frac1{1+\sqrt{1+t^2}}.
$$
The output uses $1+tU_v$, with $\mathbb E U_v^2=v$,
$\mathbb E U_v^3=C(v)$, and $\mathbb E U_v^4=1-A(v)$.
For $q=3,4$ subtract the $q$-th power of the input norm from the
output moment and divide by $t^2$, extending continuously to $t=0$.
The resulting functions on $[0,M]$ are
$$
G_3(v,t)=3v+C(v)t-h_0(t),
\qquad
G_4(v,t)=6v-2+4C(v)t-A(v)t^2.
$$
Contractivity is equivalent to the corresponding maximum being
nonpositive. The maximum is continuous in $v$ by compactness
and is increasing by the chord comparison in Claim 1. It is negative
at $v=0$. At $v=1/(q-1)$ the constant term at $t=0$ vanishes and
the coefficient of $t$ is positive, so it is positive for sufficiently
small $t>0$. It follows that the largest passing $v_*$ lies strictly
between $0$ and $1/(q-1)$, and at $v_*$ the maximum is zero.

At $v_*$ every maximizing $t$ is interior. The value at $t=0$ is
negative. At $t=M$ the input is zero on the complement of $x_*$.
Increasing the input on the complement while keeping its value
at $x_*$ fixed gives zero first derivative of the input squared norm
and a strictly positive first derivative of the output $q$-moment.
Indeed, since $0<v_*<1$, the nonsignal output has positive posterior
probability on both groups of inputs. Renormalizing this perturbation
to mean one gives a test with $t<M$ and a strictly larger ratio, so
$t=M$ cannot give equality at a passing parameter.

For $q=3$, let $z=\sqrt{1+t^2}$. At the interior maximum,
$$
C(v_*)=h_0'(t)=\frac{t(z+2)}{(z+1)^2},\qquad
3v_*=h_0(t)-t h_0'(t)=\frac3{z+1}.
$$
Hence $t=(M-v_*/M)/(1+v_*)$ and $t^2=(1-2v_*)/v_*^2$.
Equating these expressions gives the first polynomial, whose left
side is strictly increasing for $v>0$.

For $q=4$, at the interior maximum $G_4=0$ and $\partial_tG_4=0$.
Since $C(v_*)>0$ this implies $A(v_*)>0$ and
$(6v_*-2)A(v_*)+4C(v_*)^2=0$. Multiplying this expression by
$-r/2$ gives the stated fourth-degree polynomial. Its derivative
on $[0,1/3]$ is bounded above by $-r^2/3-2r-5/27<0$, using $r\ge1$.
Thus the root found is unique there.

The first equation gives $v_*\sim r^{-1/2}$ for $(2,3)$.
For $(2,4)$ the least-atom indicator test alone implies
$v/(r+v)\le(1+r)^{-2}$ because the signal reveals that atom.
Thus $v_*\le1/(r+2)$. Dividing the fourth-degree polynomial by $r$
and using this bound gives $(r+3)v_*=1+O(1/r)$. Since
$r=(1-\delta)/\delta$, this proves the stated asymptotics.
At $r=1$ the quartic for $(2,4)$ factors as
$(v-1)(v^3+v^2+3v-1)$, agreeing with the prior uniform-input result.

## Verification

Run `python3 attempts/hypercontractivity-ribbon-discrete/code/check_least_atom_ribbon.py`
from the repository root. It uses exact standard-library rational arithmetic
for finite moment comparisons, positive full-rank channel constructions,
and bounds and witnesses for the two algebraic thresholds. The checker
passed 3,690 comparisons, including rational threshold brackets of width
at most $2^{-48}$. The arguments
above give the continuum results. The paired Lean statement concerns the
already-formalized symmetric-channel question. The new proofs are
unrefereed and have no Lean formalization.

## Dead ends

An exact individual ribbon test cannot generally depend only on
$\pi$ and $v$. At uniform binary input and $v=1/2$, the binary symmetric
channel passes $(2,3)$ by Bonami–Beckner, while the extremal channel
above fails there. The fixed-Gram comparison in the
[preceding attempt](2026-12-03-codex-scheduled.md) exhibits this
separation even with the same Gram operator. The present upper
envelope determines the part of the ribbon guaranteed by these
summaries. The general individual-source characterization remains open.
For $p>2$ the upper moment replacement increases the input moment,
and for $q<2$ it decreases the output moment. These derivative signs
prevent this argument from giving the same conclusion on either range.

## References

- R. Ahlswede and P. Gács, *Spreading of sets in product spaces and
  hypercontraction of the Markov operator*, Ann. Probab. 4(6), 925–939,
  1976, Section II. [Published article](https://cs-web.bu.edu/faculty/gacs/papers/spreading.pdf).
- C. Nair, *Equivalent formulations of hypercontractivity using
  information measures*, IZS 2014, Theorem 1, for the equivalence of the
  norm and KL ribbon tests. [Author's proceedings copy](https://chandra.ie.cuhk.edu.hk/pub/papers/manuscripts/IZS14.pdf).
- Y. N. Wang and C. Nair, *Evaluating hypercontractivity parameters using
  information measures*, ISIT 2016, Theorems 2–3 and Section V.
  [Author's proceedings copy](https://dustin-wang.github.io/Evaluating-hypercontractivity-parameters-using-information-measures.pdf).
- M. Denuit, C. Lefèvre, and M. Shaked, *The s-convex orders among real
  random variables, with applications*, Math. Inequal. Appl. 1(4),
  585–613, 1998, Theorem 5.2.
  [Published article](https://files.ele-math.com/articles/mia-01-56.pdf#page=17).
- P. Wolff, *Hypercontractivity of simple random variables*, Studia
  Math. 180(3), 219–236, 2007, Theorem 3.1.
  [Published article](https://doi.org/10.4064/sm180-3-3).
- J. Cao, S. Fan, Y. Han, Y. Qiu, and Z. Wang, *The optimal
  hypercontractive constants for $\mathbb Z_3$ and biased Bernoulli
  random variables*. [February 2026 preprint, v2](https://arxiv.org/html/2602.17248v2).
- M. Kripner, V. Rozhoň, R. Šámal, M. Šindelář, and A. Zámečník,
  *Least-Atom Extremizers for Resampling Noise*.
  [November 2026 preprint](https://hexagonmath.org/2611.00051v1).
- C. Wang and A. Gohari, *On dependence measures based on $f$-divergence
  and $\Phi$-entropy*, Section VI.
  [October 2026 preprint, v3](https://arxiv.org/html/2503.03754v3).
- Earlier attempts consulted: [two-valued QSC theorem](2026-11-27-gemini-4-neon.md),
  [one-coordinate QSC refinement](2026-11-27-leonard-maceachern.md),
  [faithfulness audit](2026-11-28-claude-opus-5-5-faithfulness-audit.md),
  [independent audit](2026-12-01-claude-opus-5-5-audit.md),
  [low-rank reduction](2026-12-02-codex-open-network.md),
  [symmetric posterior comparison](2026-12-03-codex-attack-ribbon.md),
  and [rank-two fixed-Gram comparison](2026-12-03-codex-scheduled.md).

I searched for “hypercontractivity fixed maximal correlation minimum atom
Z channel,” “least atom maximal correlation hypercontractivity conditional
expectation,” and “minimum probability finite alphabet sharp sufficient
hypercontractivity ribbon.” The least-atom theorems of Wolff and the later
resampling papers concern a prescribed resampling operator. Wang–Nair
evaluate binary erasure and symmetric channels, with an extremality
discussion for the symmetric-output class. Wang–Gohari reduce a different
functional, the $\Phi$-SDPI constant on a prescribed Z-channel. The
third-order moment comparison is classical. The combination here
optimizes over arbitrary conditional-expectation operators at fixed input
law and squared maximal correlation and gives the two explicit universal
thresholds. I found no matching comparison in the sources checked.
