---
problem: courtade-kumar-qary
date: 2026-12-06
attempter: sol-lean-ck-qary-highnoise
model: gpt-6
type: partial-result
status: unverified
---

## Summary

I independently checked the proof in
[2026-12-06-codex-scheduled.md](2026-12-06-codex-scheduled.md) and
formalized the high-noise theorem against the repository's
`mutualInfoQSC` definition. The proof holds for all $q\ge2$ and
$n\ge1$ at $0<\rho\le2^{-17}/q$, with a degree-at-least-two deficit
and equality exactly for relabeled coordinate projections. The
$q^{-5}$ comparison is to the strongest earlier dimension-independent
bound I found for unrestricted quantizers on the equal-alphabet
symmetric channel.

## Approach

I checked the stopping-time, spectral, curvature, and rare-fiber
estimates, then checked the channel parameter, output alphabet, and
logarithm base against the frozen Lean statement. The Lean proof uses
a finite first-crossing argument with a fourth-moment suffix estimate
in place of the original geometric tail sum.

## Claims

1. **[proved]** If $F$ is an indicator of mass $p>0$ and degree-at-least-two
   squared energy $\varepsilon$, then
   \[
     G_\rho(p)-\mathbb E\phi_p(T_\rho F)
     \ge \frac{\rho^2\varepsilon}{6p}
   \]
   for $0<\rho\le\min\{p/256,1/(4\sqrt q)\}$, including both endpoints
   of the non-strict upper bounds.
2. **[proved]** For $0<\rho\le2^{-17}/q$, the tangent at $1/q$ exceeds
   the information contribution of every fiber of mass below $2^{-9}/q$
   by at least $\rho^2/80$, including unused labels.
3. **[proved]** For $f:[q]^n\to[q]$, write $p_z$ and $\varepsilon_z$
   for the mass and higher-degree energy of its label-$z$ fiber.
   In nats, the projection benchmark minus $I(f(X);Y)$ is at least
   \[
     \frac{\rho^2}{6}\sum_{z:\,p_z\ge 2^{-9}/q}\frac{\varepsilon_z}{p_z}
     +\frac{\rho^2}{80}\#\{z:p_z<2^{-9}/q\}.
   \]
   Equality in the information comparison holds exactly for
   $f(x)=\pi(x_i)$. Divide the deficit by $\ln 2$ for the bound in bits.
4. **[proved]** The residual moment bound strengthens to
   $\mathbb E|J|^3\le20\varepsilon$ using a fourth moment of the
   remaining sum after a first crossing.

## Details

### Fiber estimate

Let $W=F-p$, $S=\sum_i(\mathbb E[F\mid X_i]-p)$, and $J=W-S$.
The orthogonal splitting over subsets of coordinates gives
$\mathbb E S^2\le p(1-p)\le 1/4$ and $\varepsilon=\mathbb E J^2\le1/4$.
Each increment belongs to $[-1,1]$. In the scheduled argument, a first
crossing of $h+1$ lies in $(h+1,h+2]$. Conditional on its prefix, the
remaining sum $R$ has its original centered law and variance $v\le1/4$.
The bound $\Pr(R\ge1)\le(v+v^2)/(1+v)^2=v/(1+v)$ follows by bounding
$(R+v)^2$ below on that event. The same bound for $-R$ shows that a
crossing finishes above $h$ with probability at least $4/5$ and
above $h+3$ with probability at most $1/5$. The latter event requires
a crossing. The two signs give the claimed factor $1/4$ on the absolute
tails. At $|S|>5$, $|J|>4$, so the initial tail is at most
$\varepsilon/16$. The polynomial in the geometric sum is
$27(k^3+7k^2+15k+9)$ and its sum against $4^{-k}$ is $688$, giving
$6\varepsilon+(688/16)\varepsilon=49\varepsilon$.

For $t=1/(2q^{1/4})$, the one-coordinate fourth-moment coefficients
are bounded by $6t^2+2t^3\sqrt q\le7/4$ and
$q t^4+2t^3\sqrt q\le5/16$. To see the mixed-norm step, apply the
triangle inequality in $L^2_y$ to $\mathbb E_x|u(x,y)|^2$. This
yields $\|\|u\|_{2,x}\|_{4,y}\le\|\|u\|_{4,y}\|_{2,x}$, and
induction gives the product bound. The self-adjoint operator gives
the dual bound. With $Q=p+\rho W$, $P=T_\rho F$, and
$H=P-Q=(T_\rho-\rho)J$, the degree restriction gives
$\|T_\rho J\|_3\le\rho\sqrt{\varepsilon}$ when $\rho\le t^2$.
The triangle inequality and $49^{1/3}<4$ give
$\mathbb E|H|^3\le125\rho^3\varepsilon$.

The scalar cubic bound has a proof without a logarithm series. For
$0<v\le1$, comparing derivatives gives
$\ln v\le2(v-1)/(v+1)$, and hence
$v\ln v-v+1\le(1-v)^2/(1+v)\le(1-v)^2(2-v)/2$.
For $v\ge1$, derivative comparison gives $\ln v\le(v-1/v)/2$
and the quadratic bound alone. At $v=0$ the cubic bound holds by
continuity. Take $v=P/Q$.

With $A=-\mathbb EFH$, the spectral coefficients give
$A\ge\rho(1-\rho)\varepsilon$ and $\mathbb EH^2\le\rho A$.
The slope gap is $\ln(Q_1/Q_0)\ge\rho/Q_1$, since $Q_1-Q_0=\rho$
and $\ln x\ge1-1/x$. If $A>0$, normalize the Bregman inequality
by $\rho A/p$. The linear gain is at least $256/257$. The quadratic
and cubic costs are at most $128/255$ and
$(125/512)(256/255)^3$. Their signed sum exceeds $1/5$.
Since $1-\rho\ge255/256$, this gives the claimed $1/6$.
If $A=0$, then $\varepsilon=0$ and $P=Q$.

### A finite first-crossing moment estimate

Let $c_+$ be the probability a partial sum first crosses 5.
The crossing prefix has value $a\in(5,6]$. The remaining centered
sum $R$ has variance $v\le1/4$ and fourth moment at most
$v+3v^2\le1/2$. In the fourth-power expansion only the individual
fourth moments and six times the unordered variance pair products
survive. Each individual fourth moment is at most its variance
because the increment is bounded in absolute value by one.

On $R\le-1$, $(-R+1/4)^2\ge25/16$ and the expectation is at most
$5/16$, so this event has conditional probability at most $1/5$.
Thus $(4/5)c_+\le\Pr(S>4)$. Define $e(u)=(u+1)^2(u-5)_+$.
A path with no crossing contributes zero to $e(S)$. After a crossing,
$e(a+R)\le(7+|R|)^2(1+|R|)$. For $u\ge0$ the latter polynomial in
$u=|R|$ is at most $81+47u^2+u^4$, by $2u\le1+u^2$ and
$2u^3\le u^2+u^4$. Its conditional expectation is at most 100.
Hence $\mathbb E e(S)\le100c_+$. Applying this to $-S$ gives
$\mathbb E e(-S)\le100c_-$ and $(4/5)c_-\le\Pr(-S>4)$.

The pointwise bound $|J|^3\le6J^2+e(S)+e(-S)$ follows from
$|J|\le1+|S|$. On either of the disjoint tails $\pm S>4$, $|J|>3$,
so their combined probability is at most $\varepsilon/9$. Consequently
$\mathbb E|J|^3\le(6+125/9)\varepsilon\le20\varepsilon$.
Combining this with $\mathbb E|T_\rho J|^3\le\rho^3\varepsilon$
using $(u+v)^3\le4(u^3+v^3)$ gives the comparator cubic estimate
with constant 84, which suffices for the original constant 125.

### Small fibers, summation, and equality

For a positive-mass fiber, the chi-square estimate and the centered
spectral contraction at $\rho/t$ bound the score by
$\rho^2t^{-2}\sqrt p$. The dual hypercontractive step uses
$\|T_t F\|_2\le p^{3/4}$ and subtracting the mean decreases the
squared norm. For $p<2^{-9}/q$, the result is at most
$(\sqrt2/8)\rho^2<(3/16)\rho^2$. An empty fiber has posterior and
score identically zero.

Writing $s=1/q$, $a=1-\rho$, and $c=\rho/a$, differentiate
$G_\rho(p)=p\ln a+ap(p+c)\ln(1+c/p)$ to get
$G_\rho'(p)=\ln a+a[(2p+c)\ln(1+c/p)-c]$.
The second derivative has the sign of
$2\ln(1+x)-x(2+x)/(1+x)$ at $x=c/p>0$. This expression vanishes
at zero and has derivative $-x^2/(1+x)^2$. The tangent is strict
away from $s$ for positive masses. At zero it equals
$as^2[c/s-\ln(1+c/s)]\ge\rho^2/[2(a+\rho/s)]$, by the rational
logarithm bound at $v=1+c/s$. At $s$, using the curvature lower
bound $1/(s+\rho)$ between the two comparator masses gives
$\rho^2(1-s)/[2(1+\rho/s)]$. Both endpoints are at least
$\rho^2/5$ since $s\le1/2$ and $\rho/s\le1/256$. Affinity gives that
lower bound throughout $[0,s]$. The difference $1/5-3/16=1/80$
is the asserted rare-fiber gap.

For every other fiber, $\rho\le p/256$ and
$\rho\le1/(4\sqrt q)$ follow from the global cutoff. For the
channel with off-diagonal probability $\alpha/(q-1)$,
$\rho=1-q\alpha/(q-1)$. Symmetry and bistochasticity give output
probability $q^{-n}$ and posterior $T_\rho F$ for every output string.
The linear masses in $\phi_p(P)$ cancel in expectation.
The label masses sum to one, so the tangents sum to $qG_\rho(s)$.
A single-coordinate projection attains this sum. Its one-use row
entropy is $h_{\mathrm{nat}}(\alpha)+\alpha\ln(q-1)$, giving exactly
the frozen right-hand side after conversion to bits.

Equality forces every fiber to be nonempty and have zero higher-degree
energy. The residual then vanishes pointwise. An additive indicator
can have at most one nonconstant summand: increasing two separate
coordinates successively from a lower to a higher summand value would
produce three distinct indicator values. Each fiber thus depends on
one coordinate. Two nonempty fibers depending on different coordinates
would intersect by assigning their symbols independently. Therefore
all share a coordinate, and the induced map of the $q$ symbols is
surjective because every label has a nonempty fiber. It is a permutation.
Conversely, every such projection has the benchmark information.

## Verification

The [Lean module](../../lean/InfoTheory/PaperProofs/CourtadeKumarQaryHighNoise.lean)
states the fiber estimate as `fiber_deficit`, the rare-fiber bound as
`small_fiber_gap`, and the global results as
`mutualInfoQSC_high_noise_deficit` and `mutualInfoQSC_high_noise`.
The corollary `frozen_inequality_high_noise` uses the exact right-hand
side of the frozen statement. The proof's degree projections are the
tensor products of the single-coordinate uniform averaging projection
and its orthogonal complement. The top module guards the main
declarations against nonstandard axioms. The repository build, kernel
replay with `lake env leanchecker` on all 12 new modules, the
169-file statement lock, and the catalog check passed.

I reran `python3 attempts/courtade-kumar-qary/code/verify_inverse_alphabet_noise.py`.
The rational interval checks passed for 766 nonempty fibers at two noise
levels each, 19,939 quantizers, and two rare singleton bounds. These
finite checks supplement the proof for all blocklengths.

## Dead ends

The balanced $[4]^2$ product fiber in
[2026-12-06-codex-scheduled.md](2026-12-06-codex-scheduled.md) has
a posterior below the lower comparator atom on a set of positive
measure for each interior retention. The positive-part test at that
atom separates the distributions in convex order. The cubic error in
the entropy proof costs $\rho/p$ relative to the leading term and
gives no all-noise extension. The general $q\ge3$ conjecture beyond
the audited interval remains open.

## References and novelty check

- [Courtade and Kumar, IEEE Trans. Inf. Theory 60(8), 2014, pp. 4515–4525](https://people.eecs.berkeley.edu/~courtade/pdfs/CourtadeKumar_TransITAug2014.pdf).
  I checked the journal version's Conjectures 1 and 2 and Section IV.
  The original noisy-input conjecture uses a BSC and Boolean summaries.
  I found no statement there of this equal-alphabet q-ary product-channel
  conjecture.
- [Samorodnitsky, On the Entropy of a Noisy Function, IEEE Trans. Inf.
  Theory 62(10), 2016, pp. 5446–5464](https://doi.org/10.1109/TIT.2016.2584625).
  I used the [June 2016 author revision](https://arxiv.org/pdf/1508.01464v4)
  and checked the companion [high-noise Theorem 1.2](https://arxiv.org/pdf/1510.08656).
  The entropy comparison and near-dictator argument concern binary input
  coordinates and give a dimension-independent binary interval.
- [Pichler, Piantanida, and Matz, Ann. Appl. Probab. 28(5), 2018,
  pp. 3094–3101, Theorem 1](https://imstat.org/publications/aap/aap_28_5/aap_28_5.pdf#page=36).
  The journal theorem bounds the information between two Boolean
  compressions of correlated Rademacher strings.
- [Barnes and Özgür, ISIT 2020](https://ieeexplore.ieee.org/document/9174063/).
  The [author text, Theorems 1–2](https://arxiv.org/pdf/2004.01277),
  proves equivalences between balanced Boolean stability or
  Courtade–Kumar formulations and the corresponding Li–Médard
  conjectures. The norm exponent varies on the binary alphabet.
- [Yu, arXiv:2410.10147, first posted 2024, revised author text](https://arxiv.org/html/2410.10147).
  The local theorem concerns balanced functions on the binary cube.
  The revision's computer-assisted balanced Courtade–Kumar range is
  $\rho\le0.914$.
- [Chen et al., arXiv:2609.24931v2, Theorem 1.1 and Section 1.1](https://arxiv.org/html/2609.24931v2),
  [Ky and Tran, arXiv:2609.24184, Theorems 1.1–1.3](https://arxiv.org/html/2609.24184),
  [Mahdavifar and Beirami, arXiv:2609.26444](https://arxiv.org/pdf/2609.26444),
  and [Kramer and Sağlam, arXiv:2611.05430, Theorem 1.1](https://arxiv.org/html/2611.05430).
  I checked the 2026 preprints' main theorem statements. Their full
  Courtade–Kumar results are binary. Ky–Tran and their
  [stability follow-up](https://arxiv.org/html/2609.31797) give binary
  quantitative statements. Mahdavifar–Beirami's multibit counterexamples
  still use BSC inputs.
- [Abawonse, Hązła, and O'Donnell, arXiv:2508.06940v1](https://arxiv.org/html/2508.06940v1).
  Their general product-space comparison treats noisy norms of order
  at least two. I found no same-mass entropy deficit or bound on the
  information of all deterministic q-output quantizers there.

I searched for “q-ary Courtade Kumar most informative functions symmetric
channel high noise,” “most informative functions general alphabet
resampling noise,” and the named sources. The earlier unrestricted,
dimension-independent cutoff in
[2026-12-03-codex-attack-q-ary-ck.md](2026-12-03-codex-attack-q-ary-ck.md)
is $\max\{2^{-42}q^{-21/4},2^{-48}q^{-5}\}$. The new cutoff is
$2^{31}q^4$ times its $q^{-5}$ branch and $2^{25}q^{17/4}$ times
the other branch. The improvement over the stronger branch is the
minimum of those factors. The earlier finite-dimensional, Cartesian
fiber, small-output, and decision-tree attempts have larger noise
ranges for particular dimensions or restricted classes. The
[December 6 local search](2026-12-06-claude-opus-5-5-local-search-beyond-certified.md)
reports numerical evidence outside some previously certified cases.
