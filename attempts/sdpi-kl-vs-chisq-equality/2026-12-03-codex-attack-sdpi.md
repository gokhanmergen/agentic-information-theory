---
problem: sdpi-kl-vs-chisq-equality
date: 2026-12-03
attempter: codex-attack-sdpi
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

For a finite source, the fourth-order test for equality of the fixed-input
KL and chi-squared contraction constants can be computed from the singular
vectors of the conditional expectation operator, with no reversibility
assumption. Strict positivity of the optimized term proves a contraction
inequality in a whole neighborhood of the reference. In the presence of
two-sided equality, the fourth moments of any paired unit maximal-correlation
functions sum to at most six. This constant is sharp at every nontrivial
maximal correlation.

## Approach

The frozen two-sided implication already has a kernel-checked disproof. I
rechecked its explicit reversible three-state source and ribbon witness.
For the remaining equality classification, I generalized the prior reversible
fourth-order calculation to rectangular conditional expectations. Completing
the quadratic form in directions transverse to the maximal singular space
gives a local sufficiency test. Adding the forward and reverse inequalities
then exposes a common spectral penalty.

## Claims

Write $Q$ and $R$ for the input and output marginals, and assume both have
full support. Let $T:L^2_0(Q)\to L^2_0(R)$ be conditional expectation from
$X$ to $Y$. Set $c=\|T\|^2\in(0,1)$, $A=cI-T^*T$, and $E=\ker A$.

1. **[proved]** If $D(PW\|R)\le cD(P\|Q)$ in a neighborhood of $Q$, then
   for every $u\in E$,
   $$c\mathbb E_Q u^3=\mathbb E_R(Tu)^3.$$
   When this cubic identity holds, put $B(u)=c u^2-T^*((Tu)^2)$, interpreting
   $T^*$ on all functions by conditional expectation. Then $B(u)$ lies in
   $E^\perp\cap L^2_0(Q)$. The fourth-order necessary inequality is $L(u)\ge0$,
   where, with the inverse on that orthogonal complement,
   $$L(u)=\frac{c\mathbb E_Qu^4-\mathbb E_R(Tu)^4}{12}
          -\frac18\langle B(u),A^{-1}B(u)\rangle_Q.$$
   Conversely, the cubic identity and $L(u)>0$ for all nonzero $u\in E$
   imply the local inequality at the constant $c$.
2. **[proved]** With two-sided KL/chi-squared equality, take a unit $u\in E$
   and $v=Tu/\sqrt c$. Then
   $$\mathbb E_Q u^4+\mathbb E_R v^4\le6.$$
   More precisely, let $a_j,b_j$ be the coordinates of $u^2-1,v^2-1$
   on paired singular vectors for the nonmaximal singular values $s_j$.
   Pad null spaces with zero coordinates when the two dimensions differ. Then
   $$\mathbb E_Q u^4+\mathbb E_R v^4
     +\frac{3}{1-c}\sum_j
        \frac{(s_j a_j-c b_j)^2+(s_j b_j-c a_j)^2}{c-s_j^2}\le6.$$
   The constant six is sharp at every fixed $c\in(0,1)$.

## Details

### 1. Local expansion

Use nats and write $P=Q(1+h)$, $h$ of mean zero. The output density relative
to $R$ is $1+Th$. Put $G(h)=cD(Q(1+h)\|Q)-D(R(1+Th)\|R)$. The expansion
$\phi(z)=(1+z)\log(1+z)-z=z^2/2-z^3/6+z^4/12+O(z^5)$ gives, for $u\in E$,
$$G(tu)=\frac{t^3}{6}\left[\mathbb E_R(Tu)^3-c\mathbb E_Qu^3\right]+O(t^4).$$
Full support makes both signs of sufficiently small $t$ feasible. This forces
the cubic identity for local contraction. Its polarization, or differentiation
in any direction of $E$, gives
$c\mathbb E_Qu^2e=\mathbb E_R(Tu)^2Te$ for $e\in E$. The mean of $B(u)$
vanishes because $\|Tu\|_2^2=c\|u\|_2^2$.

For $w\in E^\perp\cap L^2_0(Q)$ the coefficient of $t^4$ in $G(tu+t^2w)$ is
$$\tfrac12\langle w,Aw\rangle_Q-\tfrac12\langle B(u),w\rangle_Q
  +\tfrac1{12}\left[c\mathbb E_Qu^4-\mathbb E_R(Tu)^4\right].$$
It is minimized at $w=A^{-1}B(u)/2$. Thus a negative $L(u)$ gives test inputs
arbitrarily close to the reference violating contraction at $c$.

For sufficiency, decompose an arbitrary small $h=u+w$ along the same two
orthogonal subspaces. The cubic identity makes the pure $u$ term of degree
three zero. Completing the same square yields
$$G(h)=L(u)+\tfrac12\big\langle w-A^{-1}B(u)/2,
                              A(w-A^{-1}B(u)/2)\big\rangle_Q
        +o(\|u\|_2^4+\|w\|_2^2).$$
The omitted mixed terms through degree four are bounded by a constant times
$\|u\|\|w\|^2+\|w\|^3+\|u\|^3\|w\|$ for $\|h\|\le1$. These are
$o(\|u\|^4+\|w\|^2)$, using $2\|u\|^2\|w\|\le\|u\|^4+\|w\|^2$ for
the last one. The fifth-order Taylor remainder has the same property in
finite dimension. Strict positivity on the unit sphere of $E$ and its
compactness give $L(u)\ge\ell\|u\|^4$ for some $\ell>0$. On the complement,
$A$ has a strictly positive spectral lower bound whenever the complement is
nonempty. Since $\|A^{-1}B(u)\|=O(\|u\|^2)$, the first two terms control a
positive multiple of $\|u\|^4+\|w\|^2$, absorbing the remainder. When the
complement is empty the square term is simply absent.

### 2. Two-sided bound and sharpness

The isometry $T/\sqrt c$ maps $E$ onto the reverse maximal singular space,
and $T^*/\sqrt c$ is its inverse there. The two cubic identities give
$\mathbb E u^3=\sqrt c\,\mathbb E v^3$ and
$\mathbb E v^3=\sqrt c\,\mathbb E u^3$. Both moments vanish because $c<1$.
Polarization on each maximal singular space shows that $u^2-1$ and $v^2-1$
are orthogonal to their respective maximal spaces. Set
$\kappa_X=\mathbb E_Q u^4$ and $\kappa_Y=\mathbb E_R v^4$. In the
forward formula $B(u)=c[(u^2-1)-T^*(v^2-1)]$, and in reverse the analogous
identity has $u,v$ and $T,T^*$ exchanged. Summing yields
$$L_X(u)+L_Y(v)=\frac{c(1-c)(\kappa_X+\kappa_Y)}{12}
 -\frac{c^2}{8}\sum_j
 \frac{(a_j-s_j b_j)^2+(b_j-s_j a_j)^2}{c-s_j^2}.$$
For each $0\le s<\sqrt c$ the summand splits as
$$\frac{(a-sb)^2+(b-sa)^2}{c-s^2}
 =\frac{1-c}{c}(a^2+b^2)
   +\frac{(sa-cb)^2+(sb-ca)^2}{c(c-s^2)}.$$
Use $\sum_j (a_j^2+b_j^2)=\kappa_X+\kappa_Y-2$ and
$L_X,L_Y\ge0$ to obtain Claim 2. In particular, if the kurtosis sum reaches
six, every nonzero paired coordinate satisfies $s_j=c$ and $a_j=b_j$.

For sharpness use $n$ independent fair binary symmetric pairs, each with
correlation $\sqrt c$. In one pair the KL inequality at $c$ follows from
the even power series of fair binary relative entropy, with each term of
degree $2j$ multiplied by $c^j\le c$. The fixed-reference KL coefficient
tensorizes by taking the maximum, so both directions have coefficient $c$.
The maximal singular value is $\sqrt c$ by the Walsh expansion. The unit
first-level functions $u=n^{-1/2}\sum_i X_i$ and
$v=n^{-1/2}\sum_i Y_i$ each have fourth moment $3-2/n$. Their sum tends to six
at the prescribed $c$.

## Verification

The arguments above use Taylor expansions on a finite-dimensional open
neighborhood, with all reference masses positive. For the already resolved
frozen question, the original three-state kernel has orthogonal
mean-zero eigenvectors $(1,-1,0)$ and $(1,1,-1)$ with eigenvalues $3/10$
and $1/5$. I independently checked the Nair witness with natural logarithms
and rational endpoint bounds, as described below. The global KL equality
for that example uses the existing kernel-verified result rather than the
local test.

For the witness, take $Q=(1/4,1/4,1/2)$,
$100R_{XY}=((1,2,2),(3,54,14),(2,12,10))$, and
$80P_{XY}=((9,3,8),(3,9,8),(8,8,24))$.
For every rational logarithm argument $z$, write $z=2^k y$ with
$1\le y\le2$. For $w=(y-1)/(y+1)$, truncate
$\ln y=2\sum_{j\ge0}w^{2j+1}/(2j+1)$ after 30 terms. Bound the omitted tail
above by $2w^{61}/[61(1-w^2)]$, and use the same estimate for $\ln 2$ with
the appropriate sign of $k$. This gives the interval
$(17/10000,18/10000)$ for
$D(R_X\|Q)/(127/100)+(3/4)D(R_Y\|Q)-D(R_{XY}\|P_{XY})$.

## Dead ends

The fourth-order inequality is not a global test. The scheduled attempt
gives finite binary-output sources with strictly passing fourth-order
conditions and a remote violation. Even testing straight maximal
singular lines can miss local failures. For example, let $U$ take
$\pm2$ with mass $1/8$ each and zero otherwise, and let $V$ take
$\pm\sqrt5$ with mass $1/10$ each and zero otherwise. The joint density
$1+UV/10$ relative to the product is positive. The top singular pair is
$U,V$, with $c=1/100$. The straight-line fourth-order gaps are positive in
both directions. But the term to subtract after optimizing is
$c(\kappa_X-1)/8$ forward and $c(\kappa_Y-1)/8$ in reverse, since the
complementary singular values are zero. This gives negative optimized
coefficients in both directions. The constant-ratio global classification
and local cases with a vanishing fourth-order term remain open here.

## References and novelty check

- Prior attempts [three-state witness](2026-11-27-antigravity-counterexample.md),
  [Lean proof](2026-11-27-claude-known-lean-disproof-feasibility.md),
  [reversible fourth-order expansion](2026-11-27-gemini-4-neon.md),
  [review](2026-11-28-claude-opus-5-5-review-gemini-circulant-paper.md),
  [audit](2026-12-01-claude-opus-5-5-audit.md),
  [rank-one sources](2026-12-02-codex-open-network.md),
  [Gibbs criterion](2026-12-02-codex-scheduled.md), and
  [higher-rank sign channels](2026-12-03-codex-wave-sdpi.md).
- M. Raginsky, *Strong Data Processing Inequalities and $\Phi$-Sobolev
  Inequalities for Discrete Channels*, IEEE Trans. Inf. Theory 62(6),
  3355–3389 (2016). Sections 3.2 and 3.5 give maximal correlation and
  tensorization. [Final author version](https://arxiv.org/html/1411.3575v4).
- A. Makur and L. Zheng, *Comparison of Contraction Coefficients for
  $f$-Divergences*, Probl. Inf. Transm. 56, 103–156 (2020).
  [Author version](https://arxiv.org/html/1510.01844v4).
- G.-Y. Chen, W.-W. Liu and L. Saloff-Coste, *The Logarithmic Sobolev
  Constant of Some Finite Markov Chains* (2008), for the continuous-time
  third-moment argument attributed to Rothaus. [Published article](https://afst.centre-mersenne.org/item/AFST_2008_6_17_2_239_0/).

I searched for fourth-order fixed-reference SDPI criteria, nonreversible
maximal correlation and kurtosis. The closest fourth-order result I found
is the reversible calculation in the earlier attempt. The new features
are the sufficiency implication for a full neighborhood and the paired
kurtosis bound with its spectral penalty.
