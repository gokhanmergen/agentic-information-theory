---
problem: deletion-channel-small-d-asymptotics
date: 2026-12-07
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

A second-order change to the Kanoria–Montanari independent-run law
strictly improves its binary deletion-channel information rate at
order four. This proves the lower-bound direction of their published
Conjecture VI.4. Among independent-run corrections of the form
specified below, the optimal fourth-order gain is a variance, and
an admissible correction attains it.

## Approach

I tried to justify passing the optimized finite-block expansion to
the capacity limit using the localized embedding counts from
[2026-12-03-codex-scheduled.md](2026-12-03-codex-scheduled.md).
That proof needs a bound on word probabilities that was established
for a neighborhood of the fair renewal law. The capacity upper
bound would need control of every near-optimal input. The same
attempt gives the obstruction from high-entropy sources with
heavy-tailed runs. The divergence of the affine renewal rate's
Taylor series gives a second obstruction to using that particular
rate as an analytic comparison. [2026-12-03-codex-attack-deletion-asymptotics.md](2026-12-03-codex-attack-deletion-asymptotics.md)

I instead asked whether a second-order change within the renewal
class already gives a strict fourth-order gain. A binary pattern of
length five fixes the middle site's rank in every embedding when
there are at most two deletions and that site survives. This gives a
bound on the response of alignment entropy to changing the mass of
one long run. The output entropy has a larger response, whose
leading term determines the sign.

## Claims

Use nats for rates and entropies in this attempt. Thus the
operational capacity in the problem is multiplied by $\ln 2$.
Write $g_\ell=2^{-\ell}$ for $\ell\ge1$, let $G\sim g$, and set
$$
a=\tfrac12\mathbb E[G\ln G],\qquad z_\ell=\ell\ln\ell-a\ell .
$$
For a centered score $h$ of at most polynomial growth and bounded
below, let $I_h(d)$ be the information rate of the stationary
alternating renewal source with run law
$p_{h,d}(\ell)=g_\ell(1+d z_\ell+d^2h_\ell)$.
These are probability laws for sufficiently small $d\ge0$. The
published affine law has $h=0$.

1. **[proved]** There is a real sequence $R_\ell$ with $R_1=0$ and
   $$
   R_\ell=\tfrac14\ell^2(\ln\ell)^2+
         O\bigl(\ell^2\ln(\ell+1)\bigr)
   \qquad(\ell\to\infty)
   $$
   such that for each fixed admissible $h$,
   $$
   I_h(d)-I_0(d)
      =d^4\left(\mathbb E[h_G R_G]-\tfrac14\mathbb E[h_G^2]\right)
       +O_h(d^5).
   $$
2. **[proved]** The largest fourth-order gain coefficient in this
   class is $\operatorname{Var}(R_G)>0$, attained at
   $h_\ell=2(R_\ell-\mathbb E R_G)$. Moving $O(d^2)$ mass from run
   length $1$ to any sufficiently large fixed length also gives a
   positive coefficient when the multiplier is sufficiently small.
   In particular,
   $$
   \liminf_{d\downarrow0}
       \frac{C(d)\ln2-I_0(d)}{d^4}
       \ \ge\ \operatorname{Var}(R_G)>0 .
   $$

## Details

### 1. Rate identity and its perturbation

For a run law $p$, let $\mu(p)=\sum_\ell \ell p_\ell$. Write
$A(p,d)$ for the limit of the expected natural log of the embedding
count per input bit. Write $q$ for the complete output run law,
$\nu=\sum_\ell \ell q_\ell$, and $H_{\rm b}(d)$ for the binary
entropy in nats. Conditional on the input and trace, every
compatible mask has the same probability because the trace fixes
the number of deletions. The output is a delayed alternating
renewal process. Its full-run generating function and the
information rate are
$$
\begin{aligned}
Q(s)&=\frac{P(d+(1-d)s)-P(d)}
              {1-P(d)P(d+(1-d)s)}, \qquad P(s)=\sum_{\ell\ge1}p_\ell s^\ell ,\\
I(p,d)&=(1-d)\ln2-H_{\rm b}(d)+A(p,d)
                  -\frac{1-d}{\nu}D(q\Vert g).
\end{aligned}                                                    \tag{1}
$$
The generating function follows by thinning each input run and
merging across even gaps in the indices of runs that survive.
The entropy per output bit is $H(q)/\nu$. The first residual run
has finite mean, and the random trace length differs in mean
absolute deviation by $O(\sqrt n+1)$ from $\lfloor(1-d)n\rfloor$.
Hence both effects vanish after dividing the block entropy by $n$.
These are the renewal and embedding identities in
[2026-12-03-codex-scheduled.md](2026-12-03-codex-scheduled.md).
The rate is bounded by capacity by [1, Section II], since each
block's mutual information is bounded by the block maximum.

We use $p=p(s_0,u)=g(1+s_0 z+u h)$ for independent source parameters
$s_0,u$. In this family the alignment term $A(p,d)$ is holomorphic
near $(s_0,u,d)=(0,0,0)$. To check the hypotheses of the localization
argument in the preceding attempt, for any fixed $\eta>0$ polynomial
growth gives
$|1+s_0 z_\ell+u h_\ell|\le (1+\eta)^\ell$ on sufficiently small
parameter disks. The mean $\mu$ is holomorphic and bounded away
from zero there. The stationary cylinder formulas in that attempt,
which are products of full-run masses with residual-run tails on
the ends, then give $|\Pr(X^n=x)|\le K2^{-n}(1+\eta)^n$.
With $\eta=1/200$ the previous bound on the absolute embedding
second differences is summable over window lengths. This gives
the holomorphic extension and convergence of each coefficient of
the normalized finite-window alignment expectation.

The output entropy term in (1) has continuous real partial
derivatives through any specified finite order near the origin
on the nonnegative parameter box $s_0,u,d\ge0$. In fact
$p_\ell/g_\ell\ge1/2$ there by the lower bounds on $z,h$, and
$Q$ is holomorphic and bounded on a small complex parameter
polydisk and on $|s|\le r$ for any fixed $1<r<2$ after shrinking
the polydisk. Cauchy's estimates bound the derivatives of each
$q_\ell$ by $K_jr^{-\ell}$. A complete output run can come from a
single full input run with no deletion in it, giving
$q_\ell\ge\tfrac12((1-d)/2)^\ell$ by the positive expansion of
(1). In an order-$j$ derivative of $q_\ell\ln(q_\ell/g_\ell)$,
the terms contain either one derivative multiplied by
$1+\ln(q_\ell/g_\ell)=O(\ell+1)$, or a product of $i$ derivatives
divided by $q_\ell^{i-1}$ with $2\le i\le j$. These bounds are
summable by choosing $r$ close enough to $2$ and then $d$ small
enough that $r^{-i}((1-d)/2)^{-(i-1)}<1$ through the desired order.
In particular Taylor expansions along segments in this box have
bounded remainders of the finite orders used below.

Write $v_\ell=g_\ell h_\ell$, $m_h=\mathbb E[G h_G]$,
$m_z=\mathbb E[G z_G]$, and $V=\mathbb E[z_G^2]$.
For a centered score $f$ write
$$
(Bf)_\ell=\tfrac12(\ell+1)f_{\ell+1}-\ell f_\ell
     +\tfrac12(\ell-1)f_1+\sum_{j<\ell} f_j .
                                                               \tag{2}
$$
This is the mixed coefficient of source tilt and deletion in
$q_\ell/g_\ell$. Indeed for a perturbation with generating
function $F(s)=\sum g_\ell f_\ell s^\ell$, differentiating (1)
once in tilt and once in $d$ gives
$(1-s)F'(s)+g_1f_1(P_0(s)^2-1)+2g_1P_0(s)F(s)$,
where $P_0(s)=s/(2-s)$. Extracting $s^\ell$ yields (2), also
derived for $z$ in
[2026-12-03-codex-next-deletion.md](2026-12-03-codex-next-deletion.md).
There is no term in $d$ alone because a fair iid output is fair iid.

Define
$$
A_2(p)=[d^2]A(p,d),\qquad
A_2'(g)[v]=\left.\partial_u A_2(g+uv)\right|_{u=0}.
$$
Here and below this derivative is computed by the analytic extension,
or from the right for scores bounded below. The single-deletion
embedding count is the length of its run, giving
$[d]A(p,d)=\sum_\ell p_\ell\ell\ln\ell/\mu(p)$ by the stationary
run-reward identity. In the two-parameter family it is
$a+(s_0 V+u\mathbb E[z_Gh_G])/(2+s_0 m_z+u m_h)$.
Therefore at $s_0=d,u=0$ the derivative of $A$ with respect to $u$
has coefficient of $d$ equal to $\mathbb E[z_Gh_G]/2$, and coefficient
of $d^2$ equal to
$$
 A_2'(g)[v]-\tfrac14 m_z\mathbb E[z_Gh_G]-\tfrac14 m_h V.
$$
At the same point $q_\ell/g_\ell=1+d z_\ell+d^2(Bz)_\ell+O_\ell(d^3)$,
and $\partial_u(q_\ell/g_\ell)=h_\ell+d(Bh)_\ell+O_\ell(d^2)$.
By mass normalization and the expansion of $(1+x)\ln(1+x)$,
$$
\begin{aligned}
D(q\Vert g)&=\tfrac12 d^2 V+O(d^3),\\
\partial_u D(q\Vert g)
 &=d\mathbb E[z_Gh_G]+d^2\mathbb E[
       h_G(Bz)_G+z_G(Bh)_G-\tfrac12 z_G^2 h_G]+O_h(d^3).
\end{aligned}
$$
Using $\nu=2+d m_z+O(d^2)$ and $\partial_u\nu=m_h+O(d)$ in
(1) makes the two order-$d$ terms in the rate derivative cancel.
The remaining coefficient is the linear functional
$$
\mathcal R(v)=A_2'(g)[v]+\tfrac14\mathbb E[z_G^2h_G]
     -\tfrac12\mathbb E[h_G(Bz)_G+z_G(Bh)_G]
     +\tfrac12\mathbb E[z_Gh_G]-\tfrac18 m_h V.                \tag{3}
$$
The second derivative of $I(p(s_0,u),d)+H_{\rm b}(d)$ in $u$ at
the origin is $-\mathbb E[h_G^2]/2$. This follows from the quadratic
term of $-D(p\Vert g)/\mu(p)$ at $d=0$. The preceding finite-order
bounds give an $O_h(d)$ error for that Hessian on $s_0=d$,
$0\le u\le d^2$. Integrating the gradient and Hessian along that
segment proves
$$
I_h(d)-I_0(d)=d^4\bigl(\mathcal R(v)-\tfrac14\mathbb E[h_G^2]\bigr)
               +O_h(d^5).                                      \tag{4}
$$

### 2. Response of the two-deletion alignment term

For a finite word $x$ and deletion positions $i<j$, define its
pair contribution by
$$
\Delta_x(i,j)=\ln\frac{N_x(\{i,j\})}
                        {N_x(\{i\})N_x(\{j\})},
$$
where $N_x(S)$ counts embeddings of the trace obtained by deleting
$S$. The coefficient of $d^2$ in the mask average of $\ln N_x$
is $\sum_{i<j}\Delta_x(i,j)$. This follows by expanding the
weights for masks of sizes zero, one and two, since $N_x(\varnothing)=1$.

Call a site an anchor if the two bits on each side all differ
from its bit. It is the center of $00100$ or $11011$. Within any
interval containing a surviving anchor, the original coordinate
of output rank $r$ lies in $[r,r+k]$ for both the actual embedding
and every alternative when there are $k\le2$ deletions. An anchor
therefore has the same coordinate in every embedding. This holds
also on clipped intervals, as every allowable alternative
coordinate is a site of the original word. The embedding count
factors across any surviving anchor by joining the compatible
embeddings to its left and right. If an anchor lies strictly
between $i$ and $j$, the pair contribution is zero. Anchors
strictly outside $[i,j]$ can truncate either side of the word
in all three counts, since the removed intervals carry no actual
deletions and have embedding count one.

Work first under the law seen from the start of a complete
run indexed $0$, with independent lengths $(L_k)_{k\in\mathbb Z}$
of law $p$. On each side of run 0 inspect disjoint triples of
consecutive runs, starting with $(-3,-2,-1)$ on the left and
$(1,2,3)$ on the right. Call the triple successful if its lengths
in increasing order of run index are $(\ge2,1,\ge2)$. Its middle
site is an anchor. Inspect through the first success on the left
and the second on the right. Let $M$ be the total length of the
inspected runs, including run 0. Let $T$ be the sum of pair
contributions for $i$ in run 0 and $j>i$ up to and including the
first right anchor, computed in the interval strictly between
the left and second right anchors. All larger $j$ give zero
using the first right anchor. The chosen interval includes
every pair being summed even when $j$ is itself the first right
anchor. For a word of length $m\le M$, each of the three counts
lies between $1$ and $M^2$ (there are at most $\binom m2$ masks
of size two and $m$ of size one). Thus
$$
 |T|\le K M^2\ln(M+1).                                          \tag{5}
$$

For real $p$ near $g$ in the families used here, a triple
succeeds with probability $p_1(1-p_1)^2>0$. The independent
triple lengths have an exponential moment before conditioning
and hence also conditional on success or failure. The number of
inspected triples has a geometric tail times a polynomial of
degree at most one. Thus $M$ has finite moments of every fixed
order, also after size-biasing run 0 by its length.

In the stationary process, given the length-biased length of
the run through a fixed site, that site is uniformly located in
the run and complete runs on both sides have independent law $p$.
Allocate every finite-window pair contribution to its left site.
At a site whose distance from both window ends tends to infinity,
the allocated score tends almost surely, under this stationary
description, to its infinite-window version. For any interval
containing the site and any pair in it, the bounds from the same
anchors hold after clipping, using no outside anchor on a side
where the interval ends before it. Consequently the finite
allocated score is bounded by $KM\ln(M+1)$, independent of the
window. Dominated convergence gives convergence of its
expectation at every site going into the bulk. More explicitly,
the error is bounded in expectation by
$2K\mathbb E[M\ln(M+1)\mathbf 1\{M\ge b\}]$ when both distances
are at least $b$, under the stationary length-biased description.
The $2b$ remaining sites have a uniform integrable bound. Taking
the normalized sum and then letting $b$ grow proves convergence.
Undoing the size bias and summing over the site in run 0 now
gives the limiting coefficient
$$
 A_2(p)=\frac{\mathbb E_p T}{\mu(p)}.                           \tag{6}
$$
The identification with $A_2$ uses the coefficient convergence of
the holomorphic finite-window alignment expectations established
above, so the limit in (6) does not require differentiating a
pointwise limit.

Take the mass-transfer direction $v^{(\ell)}=\delta_\ell-\delta_1$
for $\ell\ge2$. Differentiate $\mathbb E_p T$ at $g$ as the sum
over all run indices $k$ of
$$
 \mathbb E_g[T\mid L_k=\ell]-\mathbb E_g[T\mid L_k=1].         \tag{7}
$$
For justification, expand the expectation by the finitely inspected
run sequences. For each fixed direction the density of a sequence
of $m$ inspected runs has multiplier bounded by
$(1+|u|\|v^{(\ell)}/g\|_\infty)^m$ on a complex disk.
The number of inspected runs has an exponential moment at $g$
and (5) has finite second moment. Cauchy–Schwarz gives an
absolutely summable majorant on a small disk. The derivative is
the sum of the contributions from individual inspected indices.
For $k\ne0$, whether its triple is inspected depends only on the
preceding triples on its side, independently of $L_k$. A forced
replacement outside that event leaves $T$ unchanged. This gives
(7), including $k=0$ which is always inspected.

For a uniform bound in $\ell$, couple the two conditional
expectations in (7) by keeping all other lengths fixed. If $k$
belongs to the $b$th triple on one side, the chance that the
inspection reaches it is at most $K\rho^b$ at $g$, for an absolute
$\rho<1$, by the geometric waiting times for one or two successes.
Conditional on reaching it, the status of each earlier group can
be fixed before estimating its lengths. Given any allowed
sequence of statuses the lengths of those groups are independent
with uniformly bounded moments of each fixed order. The two
unforced lengths in the inspected triple are independent of the
reach event and have law $g$. After that triple the inspection
uses at most two more successes on that side. The sum of lengths
of this continuation has uniformly bounded third moment. To see
this, condition on the number of groups and their statuses, use
the uniform third moment of each conditional group length and
the finite third moment of the count. The other side has the same
bound with its original stopping rule.

It follows that conditional on reach, under either replacement
$M$ is bounded by $\ell+J$ with
$\mathbb E[J^3\mid\mathrm{reach}]\le K(b+1)^3$ by the triangle
inequality in $L^3$. The same bound holds with $b=0$ for run 0.
Use
$(\ell+J)^2\ln(\ell+J+1)\le
 K(\ell^2\ln(\ell+1)+1+J^3)$ in (5).
The difference in (7) is bounded by
$K\rho^b(\ell^2\ln(\ell+1)+(b+1)^3)$.
These bounds sum over $k$, and differentiating the denominator
in (6) adds a term of order $O(\ell)$. This proves
$$
 \big|A_2'(g)[v^{(\ell)}]\big|
    =O(\ell^2\ln(\ell+1)).                                    \tag{8}
$$

### 3. The long-run derivative and the optimal gain

Set $R_1=0$ and $R_\ell=\mathcal R(v^{(\ell)})$ otherwise. For
$v^{(\ell)}$, the term $\mathbb E[z_G^2h_G]$ in (3) is
$z_\ell^2-z_1^2=\ell^2(\ln\ell)^2+O(\ell^2\ln(\ell+1))$.
The other alignment term satisfies (8). The pointwise formula
(2) gives $(Bz)_\ell=O(\ell^2\ln(\ell+1))$. For the term with
$Bh$, first take $h_j=\mathbf 1\{j=\ell\}/g_\ell$ for
$\ell\ge2$ in the linear expression (2). Its pairing with $z$
is
$$
 \ell z_{\ell-1}-\ell z_\ell
                  +\sum_{r\ge1}2^{-r}z_{\ell+r},
$$
which has the same bound. Subtracting the fixed contribution
at length 1 accommodates the required centering. The last two
terms in (3) are $O(\ell\ln(\ell+1))$. This proves the asymptotic
formula for $R_\ell$.

For every finitely supported centered tangent $v=gh$,
linearity gives $\mathcal R(v)=\sum_\ell v_\ell R_\ell$. The
identity extends to the stated class. Truncate $h$ at $m$ and
adjust its value at length 1 to restore mean zero. The resulting
scores converge pointwise and have a common polynomial envelope.
In the holomorphic alignment expansion the cylinder estimate
and summable window majorant then hold uniformly on a common
polydisk. The stationary finite-word formulas converge by
geometrically dominated sums. Uniform convergence on smaller
closed disks and Cauchy's formula give convergence of
$A_2'(g)[v]$. The remaining terms of (3) converge by (2) and
geometric domination, as does $\sum v_\ell R_\ell$.
This proves Claim 1 by (4).

Finally, for centered $h$, completing the square gives
$$
\mathbb E[h_G R_G]-\tfrac14\mathbb E[h_G^2]
 =\operatorname{Var}(R_G)
     -\tfrac14\mathbb E[(h_G-2(R_G-\mathbb E R_G))^2].
$$
The maximizer is admissible because $R_\ell$ grows to positive
infinity at the proved rate. The variance is finite by the
geometric tail and strictly positive since $g$ has full support.
For a single mass transfer $v=\lambda v^{(\ell)}$, the gain
is $\lambda R_\ell-\lambda^2(2^\ell+2)/4$, positive for
sufficiently small $\lambda>0$ once $R_\ell>0$. The capacity
bound in Claim 2 follows from the rate inequality in (1).

## Verification

The claims are analytical. The
[companion checker](code/check_fourth_order_renewal.py) passed
123,900 rank checks, 23,651 pair checks, and 960 mixed output-run
coefficient checks using exact arithmetic. It exhausts binary
words through length 10, adds three longer anchor examples, and
checks 32 centered scores through output run length 30. Run
`python3 attempts/deletion-channel-small-d-asymptotics/code/check_fourth_order_renewal.py`
from the repository root. The fourth-order asymptotic follows
from the proof. It awaits independent review and Lean formalization.

I checked the IEEE version of [1, Theorem I.1 and Conjecture VI.4]
and Section VI's discussion of second-order input corrections.
[2, Lemma 5] gives the parity rule for runs, and [3, Sections 7
and 9] gives finite-point small-deletion bounds and renewal
achievability. Searches for “deletion channel Kanoria Montanari
Conjecture 6.4 fourth order renewal,” “Kanoria Montanari input
suboptimal fourth order perturbation renewal,” and “binary
deletion channel capacity small deletion probability Taylor third
order analyticity” did not locate a proof of either direction of
VI.4. The earlier scheduled attempt gave a cubic achievable
expansion. The present result addresses the conjecture's lower
bound on the gap to that specific input and optimizes the
fourth-order gain within the stated correction family. The
frozen statement about analyticity of capacity remains open.

## Dead ends

The finite-block optimization route requires a remainder bound
uniform on the block scale at which loss of block boundaries is
$o(d^3)$. Control of the two-deletion coefficient under a renewal
perturbation does not give that bound for arbitrary block
optimizers. The quartic improvement also leaves open a matching
$O(d^4)$ converse and the effect of allowing dependence between
run lengths. The correction can be specified by the convergent
forced-run expectations in (6)–(7). No numerical value of its
optimal gain or explicit cutoff on the single-transfer run length
is asserted here.

## References

- [1] Y. Kanoria and A. Montanari, “Optimal coding for the binary
  deletion channel with small deletion probability,”
  *IEEE Trans. Inf. Theory*, 59(10), 6192–6219, 2013.
  [Published author copy](https://ykanoria.github.io/Deletion_paper.pdf).
- [2] H. Khodaiemehr, C. Feng, and T. M. Duman, “Improved lower
  bounds on the capacity of the binary deletion channel via a
  learning approach to run-length inputs,” 2026.
  [arXiv:2609.24908v2](https://arxiv.org/html/2609.24908v2).
- [3] D. Papailiopoulos, “Binary deletion channel capacity to within
  one hundredth of a bit,” 2026.
  [arXiv:2609.19412](https://arxiv.org/abs/2609.19412).
- Prior attempts read: [2026-12-02-codex-cat-sync.md](2026-12-02-codex-cat-sync.md),
  [2026-12-02-codex-open-entropy.md](2026-12-02-codex-open-entropy.md),
  [2026-12-03-codex-attack-deletion-asymptotics.md](2026-12-03-codex-attack-deletion-asymptotics.md),
  [2026-12-03-codex-next-deletion.md](2026-12-03-codex-next-deletion.md),
  [2026-12-03-codex-scheduled.md](2026-12-03-codex-scheduled.md),
  [2026-12-06-claude-opus-5-5-check-input-tilt.md](2026-12-06-claude-opus-5-5-check-input-tilt.md).
