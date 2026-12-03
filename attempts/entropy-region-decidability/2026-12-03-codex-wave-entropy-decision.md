---
problem: entropy-region-decidability
date: 2026-12-03
attempter: codex-wave-entropy-decision
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

I characterize the limiting directions of entropy vectors with bounded joint support and give effective rational polytope approximations to their convex hull. This makes rational nonmembership semidecidable exactly when that hierarchy has a computable convergence rate. An explicit integer YES instance defeats every finite level of the hierarchy, even after normalization and convexification. I also extend the obstruction to finite algebraic tests to all polynomially bounded o-minimal descriptions, including descriptions by restricted analytic functions.

## Approach

I tested two routes to an exact decider: a support cutoff for positive finite-dimensional feasibility certificates, and a fixed analytic extension of algebraic tests. The first calls for control of the limit at zero joint entropy, where normalization is singular. The second calls for a lower bound on the growth permitted by any proposed real-valued description. I used the compact normalized cone in both tests.

## Claims

Let $D=[d]$, $K_d=\{h\in\overline{\Gamma_d^*}:h(D)=1\}$, and let $R_{d,M}$ be the set of $h/h(D)$ from laws with between two and $M$ positive joint atoms, for $d\ge1$ and $M\ge2$. For $\emptyset\ne U\subseteq D$ write $b_U(S)=\mathbf 1_{S\cap U\ne\emptyset}$.

1. **[proved]** $\overline{R_{d,M}}$ consists of $R_{d,M}$ and the combinations of at most $M-1$ of the $b_U$ with nonnegative weights summing to one. In particular $C_{d,M}=\operatorname{conv}R_{d,M}$ is compact, even without a closure operation. Both $\overline{R_{d,M}}$ and $C_{d,M}$ have uniformly computable rational Hausdorff approximations, with rational polytopes available for $C_{d,M}$.
2. **[proved]** On the rational inputs of the frozen decision problem, nonmembership is semidecidable if and only if there is a computable function $M(k)$ such that $d_H(K_4,C_{4,M(k)})<2^{-k}$ in the sup norm. The equivalence also holds with $\overline{R_{4,M(k)}}$ replacing $C_{4,M(k)}$. A decider for the frozen statement would imply both cutoff functions.
3. **[proved]** In the frozen 4-bit mask order the integer vector
   $$
   h_*=(0,23,23,44,23,31,36,44,23,36,31,44,43,44,44,44)
   $$
   is almost entropic, and $h_*/44$ lies outside every $C_{4,M}$. For every given $M$ there is an algorithm to produce a strictly positive rational lower bound on its distance from $C_{4,M}$. In the other direction, for integers $k\ge100$ and $n=100k^2\lceil\log_2 k\rceil$ one has
   $$
   d_\infty(h_*/44,C_{4,7^n})\le 100/k .
   $$
4. **[proved]** No set definable, even with real parameters, in a polynomially bounded o-minimal expansion of the real field has the same rational trace as $\overline{\Gamma_4^*}$. Such a set also cannot agree with membership on the integer register encodings. Any o-minimal expansion defining the cone must define the real exponential function.

## Details

### 1. Bounded-support directions

Represent each marginal as a partition of $M$ labelled atoms, padding with zero weights and choosing the joint labels to be distinct. There are finitely many choices on alphabets of size $M$. Put a heaviest atom first, write its mass as $1-q$, and write the other masses as $q\lambda_j$. Then $0<q\le1-1/M$ and $\lambda$ is a probability vector on $M-1$ atoms. For the compact parametrization below we allow all $(q,\lambda)$ in this product domain, including cases where the first atom ceases to be heaviest. Every $q>0$ case still defines a law of the stated support size. For each tail atom let $U_j$ be the nonempty set of coordinates on which it differs from the first atom. Put $q_S=q\sum_j\lambda_j b_{U_j}(S)$, the probability that the projected atom differs from the projection of the first atom.

Write $L=\log_2(1/q)$. The binary entropy decomposition over the event of disagreement gives
$$
H(X_S)=q_S L+E_S,\qquad
0\le E_S\le q[\log_2(M-1)+2].
$$
Indeed, (E_S) is the sum of (q_S\log_2(q/q_S)), ( -(1-q_S)\log_2(1-q_S)), and (q_S) times the entropy conditional on disagreement. These are bounded by (q/(e\ln2)), (q/\ln2), and (q\log_2(M-1)), respectively, with zero-weight terms taken as zero. The same estimate applies for $S=D$, where $q_D=q$. Hence, uniformly for every partition and tail law,
$$
\left\|\frac{h}{h(D)}-\sum_j\lambda_j b_{U_j}\right\|_\infty
\le \frac{\log_2(M-1)+2}{\log_2(1/q)}.
$$
The numerator in each normalized difference after cancelling $q_SL$ is $E_S-(q_S/q)E_D$, a difference of two terms in the displayed interval. This proves continuity at $q=0$ when the direction is defined there as the indicated combination. Conversely, any combination of at most $M-1$ masks is obtained at $q=0$ by taking those masks as the binary vectors of the tail atoms and taking the all-zero atom first. Thus the finite union of these compact images is precisely $\overline{R_{d,M}}$. Each $b_U$ is already realized by a two-point law, so adding the limit directions leaves the convex hull unchanged.

The compactification is effective. Choose a small positive dyadic $\delta$ using the displayed bound to approximate $q\le\delta$ by a coverage vector. For $q\ge\delta$, $h(D)\ge q\log_2(1/q)\ge\delta/M$, using $q\le1-1/M$ and $-\ln(1-x)\ge x$. A finite mesh in the simplex and interval therefore admits a computable uniform error after evaluating the entropies and dividing. For example, the continuous scalar summand $-p\log_2 p$, extended at zero, has a computable uniform modulus by splitting near zero and bounding its derivative on the remaining interval. Grid probability masses and rounded entropy outputs give finite rational nets with guaranteed sup norm error. Taking convex hulls increases no Hausdorff error, by using the same combination weights for points replaced by their approximations. This gives rational polytopes for $C_{d,M}$.

### 2. The cutoff and the negative semidecision problem

As $M$ grows the normalized sets increase and their union is dense in $K_d$. To see density, take an entropic sequence tending to any $h\in K_d$ and divide each approximating entropy vector by its joint entropy, which tends to one. The normalized sets are contained in $K_d$ by the cone property. Compactness gives Hausdorff convergence as $M\to\infty$ for both hierarchies. If the limit body is computable in Hausdorff distance, dovetail over $M$ and precision to certify $d_H(K_d,C_{d,M})<2^{-k}$, using Claim 1. Some certificate succeeds by convergence. Conversely, a computable cutoff gives a Hausdorff algorithm by approximating that finite level at tighter tolerance. The argument for the nonconvex hierarchy is the same.

A computable Hausdorff algorithm semidecides exterior points by their positive distance. On nonzero Shannon queries division by the rational joint entropy reduces the task to the normalized section. Queries violating a Shannon inequality and the zero vector are handled directly. For the reverse, if exterior rational points can be semidecided, then run that procedure in parallel with an interior semidecider. For the latter, enumerate finite rational laws and normalize their entropy vectors. At each finite stage test whether the given rational lies strictly in the relative interior of the convex hull of enough enumerated points, where the affine space is $h(\emptyset)=0,h(D)=1$. Strict interior is semidecidable using approximations to those coordinates, since a positive margin persists under small perturbations of the finite vertices. An interior point eventually passes because a finite polytope of dense points can enclose a small ball about it. This gives a correct terminating test away from the relative boundary. The rational contraction and grid argument in [the December 2 attempt](2026-12-02-codex-open-entropy.md) converts that promise test into a Hausdorff algorithm. Thus the cutoff and nonmembership semidecision are equivalent.

### 3. A rational point excluded by every cutoff

Use labels $i,j,k,l$ in mask order with $i$ the low bit. Use the tight Ingleton chamber of Matúš and Csirmaz, §6 and equations (8)–(10). Its exceptional ray $r$ has value 2 on singletons, 4 on $ij$ and all sets of size at least three, and 3 on the other pairs. Write $u_U=b_{D\setminus U}$ for the rank-one ray with loop set $U$ and
$$
J=I(k;l\mid i)+I(k;l\mid j)+I(i;j)-I(k;l).
$$
Then $J(r)=-1$. On the chamber's face $E$ in Matúš–Csirmaz Remark 3, the tightness conditions and the five equations
$$
I(i;j\mid k)=I(i;j\mid l)=I(k;l\mid i)=I(k;l\mid j)=I(k;l\mid ij)=0
$$
leave the exceptional ray and the five rank-one rays with loop sets $\emptyset,ik,jk,il,jl$. All five rank-one rays are entropic with $J=0$. Consider
$$
h_*=r+2u_\emptyset+12u_{ik}+7u_{jk}+7u_{il}+12u_{jl}.
$$

Matúš's seven equiprobable atoms from Part II, Example 2, give binary partitions specified by the marked blocks $aceg,abef,f,g$ in that order. Let $h$ be this entropy vector and $h^{\rm ti}(S)=h(S)-\sum_{i\in S}H(X_i\mid X_{D\setminus\{i\}})$. Tightening preserves almost-entropicity by Matúš–Csirmaz Theorem 1 and preserves every conditional mutual information. With $b=-J(h)>0$, equations (8)–(10) now apply to $h^{\rm ti}/b$. The following exact arithmetic reconstructs the relevant data and verifies strict coordinate domination by $h_*$. It uses $2^{7H(X_S)}=7^7/\prod_t m_t^{m_t}$ for marginal block sizes $m_t$.

```python
from collections import Counter
from fractions import Fraction
from math import prod

atoms = [tuple(a in block for block in ("aceg", "abef", "f", "g"))
         for a in "abcdefg"]
powers = []
for s in range(16):
    counts = Counter(tuple(x[i] for i in range(4) if s & (1 << i))
                     for x in atoms)
    powers.append(Fraction(7**7, prod(c**c for c in counts.values())))

def mi(a, b, s=0):
    return powers[a | s] * powers[b | s] / (powers[a | b | s] * powers[s])

neg = mi(4, 8, 1) * mi(4, 8, 2) * mi(1, 2) / mi(4, 8)
assert neg == Fraction(2916, 3125)
assert 2**7 * neg**100 < 1  # b = -log2(neg)/7 > 1/100
assert all(z == 1 for z in (mi(4, 8, 3), mi(4, 8, 1), mi(4, 8, 2),
                             mi(1, 2, 8), mi(1, 2, 4)))
for z, bound in zip((mi(1, 2), mi(2, 8, 4), mi(1, 8, 4),
                     mi(2, 4, 8), mi(1, 4, 8)), (2, 12, 7, 7, 12)):
    assert 1 < z and z * neg**bound < 1
```

It follows that $h_*$ is $h^{\rm ti}/b$ plus positive multiples of the five common-bit vectors, hence is almost entropic. It satisfies the face equations and $J(h_*)=-1$. In fact, no entropic vector on this face has $J<0$. Remark 3 rules out entropic vectors in the relative interior of $E$. If an entropic vector $e$ in $E$ had $J(e)<0$, add sufficiently many independent fair bits on each of the five rank-one rays. The resulting entropy vector, divided by $-J(e)$, strictly dominates $h^{\rm ti}/b$ in all five free coordinates while keeping the exceptional coefficient at one. This makes the result a relative interior point of $E$: in these independent chamber coordinates the strict increments absorb all sufficiently small perturbations, including a small change in the exceptional coefficient by scaling $h^{\rm ti}/b$. Positive scaling preserves relative interior in this convex cone. The unscaled result would be entropic in its relative interior, a contradiction.

Now suppose $h_*/44$ were a convex combination of elements of $\overline{R_{4,M}}$. Every tightness and face equation is a zero of a nonnegative Shannon functional, so each positive-weight term satisfies them. Any genuine normalized entropy vector with these equalities has $J\ge0$ by the preceding argument, using its unnormalized vector. Each limit direction at $q=0$ has $J\ge0$ because it is a combination of common-bit vectors. This contradicts $J(h_*/44)=-1/44$. Compactness and the effective approximation from Claim 1 give the stated positive rational distance certificate by computing finer bounds until one excludes zero.

For the explicit upper bound, take $n$ independent copies of the seven-atom law. For each user $a$, let $p_a=H(X_a\mid X_{D\setminus\{a\}})$ and choose a bin index $F_a$ that is a function of $X_a^n$ with at most $\lceil 2^{n(p_a+2/k)}\rceil$ values. Random binning gives indices whose decoding error from $F_a,X_{D\setminus\{a\}}^n$ is at most $1/k$. In detail, use candidates of conditional probability at least $2^{-n(p_a+1/k)}$. There are at most $2^{n(p_a+1/k)}$ for each side-information word, so the expected collision probability is at most $2^{-n/k}$. The true candidate is absent with probability at most $\exp(-2n/(9k^2))$ by Hoeffding, since the one-copy conditional surprisal lies in $[0,\log_2 7]\subset[0,3]$. The chosen $n$ makes the two terms sum to at most $1/k$. Fix one encoder per user attaining this bound. Fano for the binary block gives
$$
H(F_a\mid X_{D\setminus\{a\}}^n)\ge np_a-1-n/k,
\qquad H(F_a)\le n(p_a+2/k)+1 .
$$
For each $S$, use the chain rule for $H(F\mid X_S^n)$ with $F=(F_a)_a$. Terms with $a\in S$ vanish. For each other term, adding $X_{D\setminus\{a\}}^n$ to the conditioning yields the preceding lower bound, because all conditioned other indices are determined by those coordinates. The upper bound follows by dropping the conditioning. Thus $g_n(S)=H(X_S^n\mid F)/n$ differs from $h^{\rm ti}(S)$ by at most $4(3/k+2/n)\le14/k$, using $H(X_S^n\mid F)=n h(S)+H(F\mid X_S^n)-H(F)$.

The vector $g_n$ is a nonnegative linear combination of entropy profiles of conditional laws on at most $7^n$ atoms. Divide by $b$ and add the same five common-bit corrections that gave $h_*$. The result is still a nonnegative linear combination from this support level and is within $1400/k$ of $h_*$ before normalization, since $b>1/100$. For $k\ge100$ its joint coordinate is at least 30. Its normalization, a member of $C_{4,7^n}$, is within $2(1400/k)/30<100/k$ of $h_*/44$.

### 4. Why bounded analytic descriptions also fail

For this argument write
$$
V=I(A;B)-I(A;B\mid C)-I(A;B\mid D)-I(C;D),\qquad
P=I(A;C\mid B)+I(B;C\mid A)+I(A;D\mid B)+I(B;D\mid A).
$$
The kernel-checked sibling result supplies finite entropy vectors with $V/P$ arbitrarily large and $P>0$ (the theorem `EntropyNonsemialgebraic.finite_ratio`). On the compact normalized section define
$$
\psi(t)=\max\{V(h): h\in K_4,\ t P(h)\le V(h)\},\qquad t\ge4.
$$
The ratio result gives $\psi(t)>0$ for all $t$. Dougherty–Freiling–Zeger Theorem 10, with its parameter replaced by $s+1$, gives $(2^s-1)V\le 1+(s2^s/2)P$ on $K_4$, by bounding $I(A;B\mid C)\le1$ and using the larger of the two nonnegative penalty coefficients. This passes to closure by linearity and continuity. On the defining slice, take $s=\lfloor t/2\rfloor$, so $s/(2t)\le1/4$ and $(2^s-1)-s2^s/(2t)\ge 2^{s-2}$. Hence $0<\psi(t)\le 2^{2-\lfloor t/2\rfloor}$. If the cone were definable in a polynomially bounded expansion, the maximum and its positive reciprocal would be definable via quantifiers over $K_4$. The displayed lower bound on $1/\psi(t)$ rules out polynomial boundedness. In the o-minimal setting Miller's growth dichotomy then implies definability of the real exponential function.

An o-minimal definable acceptance set $A$ agreeing on nonnegative rational queries would also make the cone definable. First intersect $A$ with $h(\emptyset)=0$ and the nonnegative orthant. Its interior in that affine space is contained in the closed cone by density of rational points. In a ball inside the cone's interior, the definable complement of $A$ has empty interior because all rationals in the ball belong to $A$. By o-minimal cell decomposition this complement's closure still has empty interior in that ball. Thus every such ball intersects the interior of $A$. The cone is full-dimensional in the 15-dimensional affine space by the independent common-bit vectors, and by convexity and closedness it is the closure of its interior there. It equals the closure of the interior of $A$, which is definable.

For the stipulated integer register encoding put every denominator equal to one and consider the putative definable acceptance predicate on numerators along $t h$, $t>0$. In an o-minimal structure the set of such $t$ is a finite union of points and intervals. For rational $h$ the positive integers $t$ clearing its denominators are unbounded, and $t h$ has constant cone membership on those inputs. Thus eventual acceptance, which is itself a definable condition on $h$, would agree with the cone on all rational queries. This reduces the register version to the rational trace obstruction.

## Verification

The integer mask table follows from the five rank-one rays, and the included exact arithmetic checks the seven-atom source, zero constraints, and dominance. The normalized cutoff results use the same finite-alphabet closure as Lean's `InAlmostEntropicCone`. The published DFZ family and the ratio theorem from the separately verified sibling problem are the inputs to Claim 4. The new arguments are mathematical proofs. There is no Lean decision procedure or disproof of the frozen proposition.

## Dead ends

A positive certificate based on a finite-support law might try to evade an alphabet bound by rescaling nearly deterministic profiles or taking convex combinations. Claim 1 exhausts the former limits, and the face argument in Claim 3 excludes both mechanisms at the stated rational query. Arbitrary precision of the hierarchy by itself still gives no terminating acceptance at that boundary point. The analytic obstruction in Claim 4 leaves algorithms using unbounded searches open. The available group-to-matroid undecidability construction of Yashfe grows the number of random variables with the input. Packing those variables into four coordinates preserves some subset entropies but does not recover the full rank-table constraints required for the converse to the reduction.

## Novelty check and references

- The [December 2 geometric attempt](2026-12-02-codex-open-entropy.md) gives the off-boundary oracle equivalence used in Claim 2. The [December 3 chamber attempt](2026-12-03-codex-attack-entropy-decidability.md) gives a scalar threshold and rules out polynomial sign tests. Here I identify the bounded joint-support compactification and its effective modulus, show a specific rational instance outside every convexified cutoff, and extend the test obstruction to polynomially bounded o-minimal structures. I searched for normalized entropy directions with bounded support and zero-entropy limits, computable entropy-cone approximation / alphabet cutoffs, and o-minimal definability of the four-variable cone. I did not locate these strengthened results.
- The finite unnormalized alphabet region is compact by a standard simplex argument, as used by Chen et al., [Optimizing Distributions for Associated Entropic Vectors via Generative Convolutional Neural Networks](https://doi.org/10.3390/e26080711). Joint-entropy normalization adds the zero-entropy degeneracy handled above.
- F. Matúš, [Conditional Independences among Four Random Variables II](https://doi.org/10.1017/S0963548300001747), Example 2 ([author copy](https://staff.utia.cas.cz/studeny/FTP/matus-ci4-ii.pdf)), supplies the seven-atom law. F. Matúš and L. Csirmaz, [Entropy Region and Convolution](https://doi.org/10.1109/TIT.2016.2601598), Theorem 1 and §6, Remark 3 ([author copy](https://arxiv.org/pdf/1310.5957)), give tightening, chamber coordinates, and the non-entropic relative interior. T. Kaced and A. Romashchenko, [Conditional Information Inequalities for Entropic and Almost Entropic Points](https://doi.org/10.1109/TIT.2013.2274614) ([author copy](https://arxiv.org/html/1207.5742v4)), also use Slepian–Wolf conditioning for almost-entropic constructions.
- R. Dougherty, C. Freiling, and K. Zeger, [Non-Shannon Information Inequalities in Four Random Variables](https://arxiv.org/pdf/1104.3602), Theorem 10. The [local integration account](../entropy-region/2026-11-29-claude-opus-5-5-lefttosolve-nonsemialgebraic.md) credits Y. Takahashi with OpenAI Codex for the arbitrarily large ratios and the nonsemialgebraicity proof. L. van den Dries and C. Miller, [Extending Tamm's Theorem](https://www.numdam.org/article/AIF_1994__44_5_1367_0.pdf), §1.3 and §3.1, supplies the growth dichotomy and polynomial boundedness of the restricted analytic structure.
- G. Yashfe, [On the Recognition Problem for Limits of Entropy Functions](https://arxiv.org/html/2509.06302v1), §7.2, proves undecidability with growing arity.
