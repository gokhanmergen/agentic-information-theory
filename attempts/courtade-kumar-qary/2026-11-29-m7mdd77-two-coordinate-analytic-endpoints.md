---
problem: courtade-kumar-qary
date: 2026-11-29
attempter: m7mdd77
model: gpt-6
type: partial-result
status: unverified
---

## Claim

1. **[proved]** For every alphabet size $q\ge2$ and blocklength two,
   the permuted coordinate projections are the unique maximizers
   when $0<\rho\le[84q^4(q+1)]^{-1}$ or when
   $0<\alpha\le(2q)^{-8q}$, where
   $\rho=1-\tfrac{q}{q-1}\alpha$. In the high-noise interval the gap
   to every other function is at least $\rho^2/(2q(q+1))$ nats.

## Quadratic coefficient for a fiber

Write $r_i,c_j$ for the row and column counts of a nonempty fiber
$A$ of size $k$. Let $D_A$ be the number of unordered pairs of
fiber points whose two coordinates both differ. If $Q_A$ is the
coefficient of $\rho^2/2$ in the fiber's score, then
$$
Q_A=\frac{\sum_{i,j}(q(r_i+c_j)-2k)^2}{q^4 k}
=\frac{\sum_i r_i^2+\sum_j c_j^2}{qk}-\frac{2k}{q^2}
=\frac1q+\frac{q-2}{q^2}k-\frac{2D_A}{qk}.
$$
For the second equality expand the square and use
$\sum r_i=\sum c_j=k$. For the last equality, the sum of
squares is $2k$ plus twice the number $\binom{k}{2}-D_A$ of
unordered pairs sharing one coordinate.

A set with $D_A=0$ lies in a single row or column. Indeed, if two
of its points share a row, every other point must share that row
to intersect both points in a coordinate. The column argument
is the same. A singleton also lies in a row and a column.
After deleting at most one point per pair counted in $D_A$,
the remaining set has no such pair and hence has size at most $q$.
This proves $D_A\ge k-q$ when $k>q$.

Sum the linear bound on $Q_A$ over the $m\le q$ nonempty fibers.
Because their sizes sum to $q^2$, this gives at most $q-1-(q-m)/q$.
A dictator has coefficient $q-1$. If $m<q$, the gap is at least
$1/q$. If $m=q$ and the sizes are unequal, some fiber has
$k\ge q+1$, so its loss from the linear bound is at least
$2(k-q)/(qk)\ge2/(q(q+1))$. If the sizes are all $q$, a
nondictator has some fiber other than a full line, whose loss
is at least $2/q^2$. Full parallel lines give the dictators,
and full rows and columns cannot both occur in a partition.
Thus the gap in the total coefficient is at least $2/(q(q+1))$.

## Explicit high-noise interval

For a posterior probability $u$ from a fiber of prior $p=k/q^2$,
each kernel summand has two factors $1+c\rho$ divided by $q^2$,
with $c\in\{-1,q-1\}$. If $0\le\rho\le1/(2q)$ then
$u\ge p/2$, $|u'|\le3qp$, $|u''|\le2q^2p$, and
$|G|\le2qp$ for $G=u'(0)$. Taylor's theorem gives
$|u-p|\le3qp\rho$ and $|u-p-\rho G|\le q^2p\rho^2$.
For $\phi_p(u)=u\ln(u/p)-u+p$ the error after replacing it
by $\rho^2G^2/(2p)$ is at most
$$
\frac{4(3qp\rho)^3}{6p^2}
+\frac{(q^2p\rho^2)(5qp\rho)}{2p}
\le21q^3p\rho^3.
$$
Average over grid positions and sum over fibers, whose priors
sum to one. This bounds the remainder for each function by
$21q^3\rho^3$. The gap is at least
$\rho^2/(q(q+1))-42q^3\rho^3$, which is at least
$\rho^2/(2q(q+1))$ at the stated cutoff.

## Explicit low-noise interval

For a fiber of size $q$ that is other than a line, take a pair
$a,b$ that differs in both coordinates. A third point can share a
coordinate with both $a$ and $b$ only if it is one of the two
other corners of their rectangle. If at most one of those
corners belongs to the fiber, at least $q-3$ other points differ
from one of $a,b$ in both coordinates. Along with $\{a,b\}$ this
gives $D_A\ge q-2$ for $q\ge3$. If both other corners belong,
they supply another such pair and the remaining $q-4$ points
give the same bound. For $q=2$, a size-two fiber other than a
line has $D_A=1$.

The number of ordered distance-one pairs leaving a size-$q$
fiber is $q(q-1)+2D_A$. For a line it is $q(q-1)$.
The preceding bounds show that their ratio is at least
$1+1/q$ for a fiber other than a line. At an output position
$y$ outside the fiber the posterior $u_y$ is at most $2\alpha$,
since at least one channel error is needed. The probability of
exactly one error gives
$$
\frac1{q^2}\sum_y -u_y\ln u_y
\ge
\frac{\alpha}{q}(1+1/q)(1-\alpha)
  \bigl(\ln(1/\alpha)-\ln2\bigr).
$$
The line has entropy contribution
$(h_{\mathrm{nat}}(\alpha)+\alpha\ln(q-1))/q$, at most
$(\alpha/q)(\ln(1/\alpha)+1+\ln(q-1))$.
At the stated cutoff, $\alpha\le1/(2(q+1))$, so
$(1+1/q)(1-\alpha)\ge1+1/(2q)$.
After dividing by $\alpha/q$, the excess of the bound for the
other fiber is at least
$$
\frac{\ln(1/\alpha)}{2q}
-\left(1+\frac1{2q}\right)\ln2-1-\ln(q-1)>0.
$$
The last step uses $\ln(1/\alpha)\ge8q\ln(2q)$.
For these equal-size fibers the prior contribution to the score
is the same, so the line has strictly higher score. This proves
the balanced comparison.

For a nonuniform output law, the entropy deficit below $\ln q$
is at least $1/q^4$. This follows from the quadratic tangent bound
for $t\ln t$ at $1/q$ and the two probabilities that differ from
$1/q$ by at least $1/q^2$. A dictator loses at most
$2\sqrt\alpha+q\alpha<1/q^4$ at the stated cutoff, using
$\ln t\le t-1$ at $t=1/\sqrt\alpha$ and $\ln(q-1)\le q-2$.
Thus every nonuniform output law has strictly lower mutual information.
