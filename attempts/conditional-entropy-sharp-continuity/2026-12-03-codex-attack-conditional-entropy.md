---
problem: conditional-entropy-sharp-continuity
date: 2026-12-03
attempter: codex-attack-conditional-entropy
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

I determine the exact trace-distance saturation threshold for quantum
conditional mutual information when both quantum systems have dimension $d$
and the conditioning register is classical with at least two available
letters. The threshold is $(15+6\sqrt2)/34$ for $d=2$,
$(20+4\sqrt3)/33$ for $d=3$, and $\sqrt{1-1/d}$ for every $d\ge4$.
The first two are attained with two flags. The previous two-qubit
construction achieved approximately $0.69344$ without a matching converse.

## Approach

The frozen conditional entropy inequality already has a Lean proof. I
compared it to Theorem 1.1 of Berta et al. and checked the isotropic
equality example directly. For the open conditional mutual information
question I tested saturation, where the upper endpoint forces maximally
entangled states in each classical block and the lower endpoint forces
product states. The blocks carry different probabilities in the two states.
I optimized the scaled distance to a product state first, then used
supporting lines to optimize the probabilities of the blocks.

## Claims

1. **[proved]** Let $P$ be a maximally entangled pure-state projector in
   dimension $d\times d$. For $p>0$, $q\ge0$ and $r=q/p$, the minimum of
   $p^{-1}\operatorname{Tr}(pP-q\omega_A\otimes\omega_B)_+$ over all product
   states is $\min_{1\le k\le d} f_k(r)$, where
   $$f_k(r)=\frac{1-r/k^2+
       \sqrt{(1+r/k^2)^2-4r/(kd)}}2.$$
   For each $k$ the corresponding product is formed from the uniform states
   on conjugate $k$-dimensional subspaces.
2. **[proved]** For $d_A=d_B=d\ge2$ and any fixed classical conditioning
   alphabet with at least two letters, the smallest trace distance for which
   $|I(A;B\mid C)_\rho-I(A;B\mid C)_\sigma|=2\log d$ is
   $$\varepsilon_d^*=\begin{cases}
   (15+6\sqrt2)/34 & d=2,\\
   (20+4\sqrt3)/33 & d=3,\\
   \sqrt{1-1/d} & d\ge4.
   \end{cases}$$
   With one conditioning letter, the threshold is $\sqrt{1-1/d}$ for all
   $d\ge2$. This agrees with the previously known quantum mutual information
   saturation threshold.

## Details

### 1. Distance to a scaled product

The operator $P-r\omega_A\otimes\omega_B$ has at most one positive
eigenvalue, since its quadratic form is nonpositive on the orthogonal
complement of the vector $\Phi$ defining $P$. Its positive-part trace is
therefore the least $\lambda\ge0$ for which
$P\le\lambda I+r\omega_A\otimes\omega_B$. For $\lambda>0$, conjugation by
the inverse square root of the right-hand side makes this equivalent to
$$\langle\Phi|(\lambda I+r\omega_A\otimes\omega_B)^{-1}|\Phi\rangle\le1.
\tag{1}$$
Fix the spectra $\alpha_i,\beta_j$ of the two factors. In their eigenbases
the expression in (1) is an average of $(\lambda+r\alpha_i\beta_j)^{-1}$
with weights $|V_{ij}|^2/d$ for a unitary $V$. The matrix $|V_{ij}|^2$ is
doubly stochastic. Birkhoff's theorem bounds the minimum below by the
minimum over permutations, and each permutation is realized by choosing
the relative eigenbases. After permuting the second spectrum, put
$s_i=\sqrt{\alpha_i\beta_i}$. By Cauchy–Schwarz, $\sum_i s_i\le1$. Increasing
these entries to sum to one can only decrease the sum of reciprocals, and
the increased entries can be realized by taking both spectra equal to
them. The minimum in (1) thus reduces to
$$\frac1d\min_{s_i\ge0,\;\sum_i s_i=1}\sum_{i=1}^d(\lambda+r s_i^2)^{-1}.
\tag{2}$$

Suppose $r>0$. If two positive entries are unequal and sum to $S$, write
them as $S(1+x)/2,S(1-x)/2$ with $0<|x|<1$. Put $b=rS^2/4$,
$a=\lambda+b$ and $z=x^2$. The sum of their two reciprocals is
$$\frac{2}{a+bz-4b^2z/(a+bz)}.$$
The denominator is positive and strictly convex in $z\in[0,1]$, with second
derivative $8ab^3/(a+bz)^3>0$. Thus it is strictly improved at one endpoint,
corresponding to making the entries equal or combining them into one.
Every minimizer of (2) must consequently be uniform on its positive
support. For support size $k$, (1) becomes
$$\frac{k/d}{\lambda+r/k^2}+\frac{1-k/d}{\lambda}\le1.$$
The least positive threshold is the nonnegative root in Claim 1, with
$f_d(r)=(1-r/d^2)_+$ at full rank. The case $r=0$ is immediate. At a threshold
of zero, the rank-$d$ uniform product attains it; alternatively the
equivalence for all $\lambda>0$ gives it by continuity.

### 2. Classical conditioning and the optimal thresholds

For classical $C$, the conditional mutual information is the weighted
average of its block mutual informations. If the total spread is
$2\log d$, the higher state must have each positive block maximally
entangled and pure, because both marginal entropies are at most $\log d$
and the joint entropy is nonnegative. Each positive block of the lower
state must be product, by the relative entropy expression for mutual
information. Apply block-local unitaries to put the higher blocks into
the same maximally entangled form. If the two block weights are $p_i,q_i$,
the trace distance is
$$\frac12\sum_i\|p_i P-q_i\omega_{A,i}\otimes\omega_{B,i}\|_1
 =\sum_i\operatorname{Tr}(p_iP-q_i\omega_{A,i}\otimes\omega_{B,i})_+.$$
The equality uses $\sum_i(p_i-q_i)=0$. A block with $p_i=0$ contributes zero
on the right. Claim 1 makes the positive part for $p_i>0$ at least
$p_i\min_k f_k(q_i/p_i)$. Any lower affine bound on all $f_k$ with a
nonpositive slope sums over all blocks, including $p_i=0$.

For $d=2$, set $a=(10+4\sqrt2)/17$. The function $f_1(r)$ is convex, as it
is the top positive eigenvalue of an affine Hermitian pencil, and the
line $a(1-r/4)$ is tangent to it at $r_0=(6\sqrt2-4)/7\in(0,1)$. Direct
differentiation of $f_1(r)=(1-r+\sqrt{1+r^2})/2$ gives the identity and
matching slope. The other function $f_2(r)=(1-r/4)_+$ is also above the
line. Summing yields distance at least $3a/4$.

For $d=3$, use $a=(15+3\sqrt3)/22$ and the line $L(r)=a(1-r/9)$.
For $r\in[0,9]$ the equation for $f_k$ is the nonnegative root of
$$G_k(z,r)=z^2+(r/k^2-1)z-(r/k^2)(1-k/3).$$
Thus $G_k(L(r),r)\le0$ proves the lower bound by $L$ when $k<3$.
For $k=1$ this quadratic in $r$ has negative leading coefficient and
discriminant $4(22a^2-30a+9)/81=0$. Its unique zero $r_0$ lies in $(0,1)$.
For $k=2$ the coefficients in descending order are
$$a^2/81-a/36,\qquad -2a^2/9+13a/36-1/12,\qquad a^2-a.$$
The rational bounds $918/1000<a<919/1000$ imply the first and last
coefficients are less than $-15/1000$ and $-74/1000$, respectively, and
the middle coefficient lies between $0$ and $62/1000$. Thus the
discriminant is negative. For $k=3$ the line lies below $(1-r/9)_+$.
The line is nonpositive for $r\ge9$, giving the global bound. The summed
distance is at least $8a/9$.

For either $d=2$ or $d=3$, take two flags with $q_i/p_i$ equal to $r_0$
and $d^2$. The first positive-part function uses $k=1$, and the second
uses $k=d$. Set $p_1=(d^2-1)/(d^2-r_0)$ and $p_2=1-p_1$, so the two
ratios give total $q$ weight one. Both flags lie on the same supporting
line, attaining the claimed lower bound.

For $d\ge4$, put $a=\sqrt{1-1/d}$, $b=(1-a)/2\le1/14$. The tangent to
$f_1$ at $r=1$ is $L(r)=1-b(1+r)$, since $f_1(1)=a$ and
$f'_1(1)=(a-1)/2$. For $k\ge4$, evaluation on $\Phi$ gives
$f_k(r)\ge 1-r/(dk)$, using the overlap $1/(dk)$ with the product in
Claim 1. This lower bound is at least $L(r)$ because
$b=1/[2d(1+a)]\ge1/(4d)$. To check $k=2,3$ where $L>0$, insert it in the
characteristic quadratic and divide by $b$. Using $1/d=4b(1-b)$ gives
$$-(1-b)+\left[-1+2b+4(1-b)/k-1/k^2\right]r+(b-1/k^2)r^2.$$
For $k=2$ the discriminant is $-7/16+5b-4b^2<0$. For $k=3$ it is at most
$(17/63)^2-4(13/14)(5/126)<0$. Both leading coefficients are negative.
When $L\le0$ the lower bound is immediate. Summing $L$ now gives distance
at least $1-2b=a$, and a single flag with equally weighted maximally
entangled and pure aligned product states attains it.

With one flag the distance is $\min_k f_k(1)$. The same bounds show
$f_k(1)\ge f_1(1)$ also for $d=2,3$: the uniform product gives
$1-1/d^2>f_1(1)$, and for $d=3,k=2$ evaluation on $\Phi$ gives
$f_2(1)\ge1-1/6>\sqrt{2/3}$.

## Verification

The fixed frozen statement matches Theorem 1.1 of Berta et al. by taking
its distance budget equal to the actual trace distance. For its equality
example, the maximally entangled projector and the state obtained by
spreading mass $\varepsilon$ uniformly into its orthogonal complement
have the same $B$-marginal. The difference of the conditional entropies
is therefore $h(\varepsilon)+\varepsilon\log(d^2-1)$ by their spectra,
and their trace distance is $\varepsilon$.

The small rational comparisons for the saturation calculation can be
checked directly.

```python
from fractions import Fraction as F

lo, hi = F(918, 1000), F(919, 1000)
assert (22*lo - 15)**2 < 27 < (22*hi - 15)**2
assert 0 < 22*lo - 15
assert hi**2/81 - lo/36 < -F(15, 1000)
assert lo*(1-hi) > F(74, 1000)
assert -2*hi**2/9 + 13*lo/36 - F(1, 12) > 0
assert -2*lo**2/9 + 13*hi/36 - F(1, 12) < F(62, 1000)
assert F(62, 1000)**2 < 4*F(15, 1000)*F(74, 1000)
assert (10*lo - 2*hi**2 - 6)/9 > 0
assert (10*hi - 2*lo**2 - 6)/9 < 2*(lo/9-hi**2/81)
assert F(2, 9) + F(2, 3)*F(1, 14) == F(17, 63)
assert F(17, 63)**2 < 4*F(13, 14)*F(5, 126)
```

## Dead ends

The classical register permits blockwise reduction. Dephasing a quantum
conditioning register need not preserve either conditional mutual
information endpoint, so this route does not settle arbitrary quantum
conditioning. The supporting-line method also uses the endpoint structures
and does not determine the continuity modulus below saturation. The
small-distance two-free-state mutual information question remains separate.

## References and novelty check

- M. Berta, P. Costa Rico, G. Kossmann, L. Lami and J. A. Zeiss,
  *Sharp Continuity of Quantum Conditional Entropy*, Theorem 1.1 and
  Proposition 2.1. [December review used arXiv v2](https://arxiv.org/html/2607.24687v2).
- M. Berta, L. Lami and M. Tomamichel, *Continuity of Entropies via
  Integral Representations*, IEEE Trans. Inf. Theory 71(3), 1896–1908,
  2025, Eq. (106). [Author's version](https://arxiv.org/html/2408.15226v2).
- M. E. Shirokov, *Tight Continuity Bounds for the Quantum Conditional
  Mutual Information, for the Holevo Quantity and for Capacities of
  Quantum Channels*, J. Math. Phys. 58, 102202, 2017.
  [Author's version](https://arxiv.org/abs/1512.09047).
- Prior attempts [survey](2026-11-27-antigravity-resolution-survey.md),
  [previous binary-flag example and unconditioned threshold](2026-11-27-gemini-4-neon.md),
  [frozen proof plan](2026-11-28-claude-opus-5-5-lean-proof-plan.md),
  [preprint check](2026-11-28-claude-opus-5-5-preprint-verification.md),
  [mutual-information review](2026-11-28-claude-opus-5-5-review-gemini-mi.md),
  [coverage audit](2026-12-02-claude-opus-5-5-paper-lean-coverage.md),
  [fixed Bell reference](2026-12-02-codex-open-entropy.md), and
  [fixed maximally entangled reference](2026-12-03-codex-wave-conditional-entropy.md).

I searched for exact quantum conditional-mutual-information saturation,
classical conditioning flags, and scaled trace-distance minimization from
a maximally entangled state to product states. The earlier binary-flag
example already proves a strict drop in $d=2$. The new conclusions are the
exact scaled-product optimization, the matching converse in $d=2$, the
strict drop in $d=3$, and the absence of a drop in every equal dimension
$d\ge4$.
