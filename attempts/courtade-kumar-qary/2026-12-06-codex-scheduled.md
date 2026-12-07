---
problem: courtade-kumar-qary
date: 2026-12-06
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

The q-ary Courtade–Kumar inequality holds for all blocklengths when the
retention parameter satisfies $0<\rho\le 2^{-17}/q$. Coordinate
projections up to relabeling are the unique maximizers in this interval.
The previous dimension-independent cutoff recorded here scales as
$q^{-5}$. The proof also bounds the information deficit by the
degree-two-and-higher Fourier energies of the fibers with sufficiently
large probability.

## Approach

Write the mutual information as a sum of the scores of the fibers of a
quantizer. Compare each fiber's noisy indicator $T_\rho F$ with
$p+\rho(F-p)$, where $p$ is its probability. The comparator has the
two-value distribution of a noisy one-coordinate event of the same
probability, even when $p$ is not a multiple of $1/q$. The Bregman
expansion about this comparator makes both the linear loss and the
remainder proportional to the high-degree energy. For small fibers, a
hypercontractive estimate suffices to compare their scores with a
supporting line to the comparator curve.

## Claims

1. **[proved]** Let $F:[q]^n\to\{0,1\}$ have mean $p>0$ and let
   $\varepsilon$ be the squared $L^2$ norm of its orthogonal component
   in degrees at least two. Put $\phi_p(u)=u\ln(u/p)-u+p$, with its
   continuous value at zero, and define
   $G_\rho(p)=\mathbb E\phi_p(p+\rho(F-p))$. If
   $0<\rho\le\min\{p/256,1/(4\sqrt q)\}$, then
   $$
   G_\rho(p)-\mathbb E\phi_p(T_\rho F)
   \ \ge\ \frac{\rho^2\varepsilon}{6p}.
   $$
2. **[proved]** Let $q\ge2$, $n\ge1$, $f:[q]^n\to[q]$ and
   $\rho=1-q\alpha/(q-1)$. Write $C_q(\rho)=I(X_1;Y_1)$ in nats,
   $p_z=\Pr(f(X)=z)$, $\varepsilon_z$ for the high-degree energy
   in the fiber of label $z$, and $\tau=2^{-9}/q$. If
   $0<\rho\le 2^{-17}/q$, then
   $$
   C_q(\rho)-I(f(X);Y)\ \ge\
   \frac{\rho^2}{6}\sum_{z:\,p_z\ge\tau}
   \frac{\varepsilon_z}{p_z}
   +\frac{\rho^2}{80}\#\{z\in[q]:p_z<\tau\}.
   $$
   The information bound is attained only by $f(x)=\pi(x_i)$ for a
   single coordinate $i$ and a permutation $\pi$.

## Details

### 1. Comparison at a given fiber probability

All expectations and norms use the uniform product law. The one-coordinate
resampling operator keeps its input with probability $\rho$ and otherwise
draws a uniform symbol. It is self-adjoint under the uniform law, and
the product operator gives the posterior $P=T_\rho F$. On the
orthogonal decomposition by coordinate sets it multiplies degree $k$ by
$\rho^k$. To see this, split each coordinate space into constants and
mean-zero functions and take their tensor products.

Write $W=F-p=S+J$, with $S=\sum_i b_i(X_i)$,
$b_i=\mathbb E[F\mid X_i]-p$, and $J$ the degree-at-least-two part.
Thus $\varepsilon=\mathbb E J^2\le p(1-p)\le1/4$.

**A residual moment bound.** The independent centered terms $b_i$ are
bounded in absolute value by one, and $\mathbb ES^2\le1/4$. For any
$h\ge0$, stop the partial sums of $S$ at their first crossing above
$h+1$. On a crossing the partial sum is at most $h+2$. Given the
crossing prefix, the remaining sum is centered and of variance at most
$1/4$. Either one-sided tail beyond distance $1$ has probability at
most $1/5$: for variance $v$, apply Markov's inequality to $(R+v)^2$
on $R\ge1$ to get $v/(1+v)$, then apply it to $-R$ for the other
tail. Conditional on a crossing, the final sum is above $h$ with
probability at least $4/5$, and is above $h+3$ with probability at most
$1/5$. The event $S>h+3$ requires a crossing. The same argument for
$-S$ and addition give
$$
\Pr(|S|>h+3)\le \tfrac14\Pr(|S|>h).
$$
Since $|W|\le1$, on $|S|>5$ one has $|J|>4$, hence
$\Pr(|S|>5)\le\varepsilon/16$. The function
$u\mapsto u^2(u-6)_+$ is nondecreasing on $[0,\infty)$. Its value at
$|J|$ vanishes on $|S|\le5$ and is at most
$(9+3k)^2(3+3k)$ when $5+3k<|S|\le8+3k$. Consequently
$$
\mathbb E|J|^3
 \le 6\varepsilon+\frac{\varepsilon}{16}
     \sum_{k\ge0}4^{-k}(9+3k)^2(3+3k)
 =49\varepsilon .
$$
The geometric sum is $688$ by expanding the cubic polynomial. This
bound uses no lower bound on the atom probabilities of the product
space.

**Smoothing.** Set $t=1/(2q^{1/4})$. The $L^2\to L^4$ inequality
$\|T_t U\|_4\le\|U\|_2$ follows by the one-coordinate moment argument
of [the previous high-noise attempt](2026-12-03-codex-attack-q-ary-ck.md).
For a one-coordinate variable $U=m+B$ with centered $B$ and
$v=\mathbb E B^2$, use $|\mathbb E B^3|\le\sqrt q\,v^{3/2}$ and
$\mathbb E B^4\le qv^2$. In $\mathbb E(m+tB)^4$, the cubic term
is at most $2t^3\sqrt q(m^2v+v^2)$. The resulting coefficients of
$m^2v$ and $v^2$ are at most $7/4$ and $5/16$, respectively, so the
fourth moment is at most $(m^2+v)^2$. For two blocks, first apply the
bound to the first block with the other fixed, use Minkowski to bound
the mixed norm $L^4$ of $L^2$ by $L^2$ of $L^4$, and then apply the
bound to the other block. This proves the product bound by induction.
The adjoint bound is $\|T_t U\|_2\le\|U\|_{4/3}$.

Define $Q=p+\rho W$ and $H=P-Q=(T_\rho-\rho)J$. For $\rho\le t^2$,
$$
\|T_\rho J\|_3\le\|T_\rho J\|_4
 \le \|T_{\rho/t}J\|_2\le (\rho/t)^2\sqrt{\varepsilon}
 \le \rho\sqrt{\varepsilon}.
$$
The residual moment bound, the triangle inequality, and
$\varepsilon\le1$ give $\mathbb E|H|^3\le125\rho^3\varepsilon$.

**Entropy comparison.** Define $A=-\mathbb EFH$, and let
$\varepsilon_k$ denote the squared norm of the degree $k$ part of $F$.
Then
$$
A=\sum_{k\ge2}(\rho-\rho^k)\varepsilon_k\ge\rho(1-\rho)\varepsilon,
\qquad
\mathbb EH^2=\sum_{k\ge2}(\rho-\rho^k)^2\varepsilon_k\le\rho A .
$$
The slope $\phi_p'(Q)=\ln(Q/p)$ takes two values. Their difference
$L=\ln[(p+\rho(1-p))/(p(1-\rho))]$ is at least
$\rho/(p+\rho(1-p))$. The linear term is
$\mathbb E[\phi_p'(Q)H]=-LA$, since $\mathbb EH=0$.

For $u\ge-1$, the function $(1+u)\ln(1+u)-u$ is at most
$u^2/2+|u|^3/2$. For $u\ge0$, its second derivative is at most one.
For $-1\le u\le0$, its series in $|u|$ has coefficients
$1/[j(j-1)]$ for $j\ge2$, and the coefficients after the quadratic
sum to $1/2$. With $u=H/Q$ this gives
$$
\mathbb E\phi_p(P)
 \le G_\rho(p)-LA+\frac{\mathbb EH^2}{2p(1-\rho)}
       +\frac{\mathbb E|H|^3}{2p^2(1-\rho)^2}.
$$
Under $\rho\le p/256$, the resulting deficit is at least
$\rho A/p$ times
$$
\frac{256}{257}-\frac{128}{255}
  -\frac{125}{512}\Big(\frac{256}{255}\Big)^3 > \frac15 .
$$
Together with $A\ge\rho(1-\rho)\varepsilon$ this gives Claim 1.
For $\varepsilon=0$, $P=Q$ identically.

### 2. Summation over the output labels

Let $s=1/q$, $a=1-\rho$, and $c=\rho/a$. For $p>0$ the two
values in the comparator give
$$
G_\rho(p)=p\ln a+a p(p+c)\ln(1+c/p).
$$
This also defines $G_\rho(0)=0$ by continuity. Its second derivative
for $p>0$ is
$a[2\ln(1+x)-x(2+x)/(1+x)]$, where $x=c/p$. The bracket
is zero at $x=0$ and has derivative $-x^2/(1+x)^2$, so
$G_\rho$ is strictly concave. Write $\ell(p)=G_\rho(s)+(p-s)G_\rho'(s)$.
One has $qG_\rho(s)=C_q(\rho)$. Indeed, for a coordinate projection
each fiber has probability $s$ and its noisy indicator equals its
two-value comparator. The one-use channel row has entropy
$h_{\rm nat}(\alpha)+\alpha\ln(q-1)$ and the output is uniform, which
gives the benchmark in nats. The mutual information of $f(X)$ with
$Y$ is $\sum_{z:p_z>0}\mathbb E\phi_{p_z}(T_\rho\mathbf1_{\{f=z\}})$,
by expanding the divergence from the prior and using
$\mathbb E T_\rho\mathbf1_{\{f=z\}}=p_z$. Since the $q$ fiber masses
sum to one, $\sum_z\ell(p_z)=C_q(\rho)$.

For $p\ge\tau$, both hypotheses of Claim 1 hold in the stated range
of $\rho$. The loss from $\ell(p)$ to the fiber's information is
at least $\rho^2\varepsilon/(6p)$, with an additional strictly
positive loss $\ell(p)-G_\rho(p)$ whenever $p\ne s$.

For $0<p<\tau$, the inequality $\ln v\le v-1$ gives
$\mathbb E\phi_p(P)\le\|P-p\|_2^2/p$. Apply $T_t$ first, then
$T_{\rho/t}$ on the centered part. By adjoint hypercontractivity
$\|T_t(F-p)\|_2\le\|T_tF\|_2\le p^{3/4}$. Thus
$$
\mathbb E\phi_p(P)\le \rho^2t^{-2}\sqrt p
 < (\sqrt{2}/8)\rho^2 < (3/16)\rho^2 .
$$
Unused labels have zero information. The tangent endpoints satisfy
$$
\begin{aligned}
\ell(0)
 &= a s^2\,[c/s-\ln(1+c/s)]
 \ \ge\ \frac{\rho^2}{2(a+\rho/s)},\\
\ell(s)=G_\rho(s)
 &\ge \frac{\rho^2(1-s)}{2(1+\rho/s)}.
\end{aligned}
$$
For the first bound integrate $u/(1+u)$ from zero to $c/s$.
For the second use $\phi_s(s)=\phi_s'(s)=0$ and
$\phi_s''(v)\ge 1/(s+\rho)$ between $s$ and either comparator value.
Since $\rho/s\le 1/256$ and $s\le1/2$, both endpoints are at least
$\rho^2/5$. By affinity the same bound holds for $0\le p<\tau$.
This gives the gap $\rho^2/80$ for each such label and proves the
inequality after summation.

If equality holds in the information bound, every mass is $s$ and
every $\varepsilon_z=0$. An indicator that is a sum of
one-coordinate functions and a constant can have at most one
nonconstant summand. Otherwise, holding all other inputs fixed and
using a lower and a higher value in each of two nonconstant summands
produces three strictly increasing values. A fiber of probability
$1/q$ therefore fixes one coordinate to one symbol. Fibers that fix
different coordinates intersect, so all fix the same coordinate and
the labels form a permutation. The bit version follows by division by
$\ln 2$.

## Verification

The proof is analytic. The [exact arithmetic checker](code/verify_inverse_alphabet_noise.py)
checks the constants, the residual and spectral bounds, and encloses
the fiber-score gaps for every nonempty fiber on $[2]^3$ and $[3]^2$ at
both the applicable endpoint of Claim 1 and the global cutoff. At the
global cutoff it also encloses the information comparison for every
quantizer on those two grids and checks two fibers below the mass
threshold. This covers 766 fibers at two retention parameters each and
19,939 quantizers. Run from the repository root with
`python3 attempts/courtade-kumar-qary/code/verify_inverse_alphabet_noise.py`.
The logarithm enclosures use five terms of the
inverse-hyperbolic-tangent series and a rational geometric bound on its
tail. These finite checks test the formulas and constants. The
dimension-independent result follows from the proof above.

The range in Claim 2 is a restriction of the frozen
[Lean statement](../../lean/InfoTheory/Problems/CourtadeKumarQary.lean).
The full statement for $q\ge3$ remains open. This attempt has no Lean proof
or independent referee review.

## Dead ends

A comparison with the two-value reference in convex order fails even for
a simple balanced fiber. On $[4]^2$, take the product of two symbol
subsets each of size two. Its mass is $1/4$. At positions outside both
subsets, the posterior is $(1-\rho)^2/4$ while the reference is everywhere
at least $(1-\rho)/4$. The convex function
$u\mapsto((1-\rho)/4-u)_+$ has positive average for the posterior and
zero average for the reference. The specific entropy curvature is
therefore essential to this argument.

Expanding at the prior $p$ produces an error for the reference fiber
itself, even when the high-degree energy is zero. The
[previous analysis](2026-12-03-codex-attack-q-ary-ck.md) needed a separate
stability and local comparison to handle that case. Expanding at the
two-value reference makes the error vanish with $\varepsilon$.
The resulting cubic estimate still requires small $\rho/p$, and the
supporting line only controls rare fibers in the stated range.

## References and novelty check

- T. A. Courtade and G. R. Kumar, “Which Boolean functions maximize
  mutual information on noisy inputs?” *IEEE Trans. Inf. Theory*,
  60(8):4515–4525, 2014. The published Conjecture 1 and Section IV
  address binary inputs and Boolean quantizers. [Journal text](https://people.eecs.berkeley.edu/~courtade/pdfs/CourtadeKumar_TransITAug2014.pdf)
- A. Samorodnitsky, “The ‘Most informative boolean function’
  conjecture holds for high noise,” Theorem 1.2. The argument treats
  the uniform binary cube. [Author text](https://arxiv.org/pdf/1510.08656)
- Z. Chen et al., “A proof of the most informative Boolean function
  conjecture,” v2, Sections 1 and 1.1. The full-noise result uses a two-point Bellman
  inequality for the binary cube. [Author text](https://arxiv.org/html/2609.24931v2)
- O. S. Abawonse, J. Hązła, and R. O'Donnell, “Generalized Samorodnitsky
  noisy function inequalities, with applications to error-correcting
  codes,” v1, Sections 1.1 and 3. The product comparison bounds
  noisy norms of order at least two by partial coordinate
  observation. [Author text](https://arxiv.org/html/2508.06940v1)
- Earlier attempts on [Cartesian and complement fibers](2026-11-29-m7mdd77-cartesian-fibers.md),
  [noise endpoints](2026-11-29-m7mdd77-noise-endpoints.md),
  [dimension-independent high noise](2026-12-03-codex-scheduled.md),
  [the strongest prior cutoff](2026-12-03-codex-attack-q-ary-ck.md),
  and [finite local search](2026-12-06-claude-opus-5-5-local-search-beyond-certified.md).
  The other earlier attempts treat small-dimensional slice profiles,
  few output labels, or decision trees with prescribed leaf histograms.

I searched for “q-ary Courtade Kumar high noise dimension free,”
“most informative function q-ary symmetric channel,” and “resampling
noise q-ary noisy indicator entropy.” Among the sources checked, the
strongest explicit dimension-independent general-$q$ range is
$\max(2^{-42}q^{-21/4},2^{-48}q^{-5})$ in
[2026-12-03-codex-attack-q-ary-ck.md](2026-12-03-codex-attack-q-ary-ck.md).
The change here is an inverse-alphabet cutoff and an energy gap for
individual fibers. The hypercontractive estimates and the concavity of
$G_\rho$ also appear in earlier attempts.
