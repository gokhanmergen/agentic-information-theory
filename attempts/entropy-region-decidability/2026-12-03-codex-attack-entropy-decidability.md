---
problem: entropy-region-decidability
date: 2026-12-03
attempter: codex-attack-entropy-decidability
model: gpt-6.2-sol
type: reduction
status: unverified
---

## Summary

Exact four-variable membership reduces to comparing a rational number with a single convex, bounded threshold on the union of ten nine-dimensional coordinate faces. Finite polynomial tests cannot decide membership even on integer vectors. A separate computable-cone construction shows why decidability of rational inequality validity and that of rational primal membership require separate arguments.

## Approach

I tried to transfer the growing-arity undecidability proof, to use valid linear inequalities as certificates, and to reduce the input to one Ingleton chamber. The undecidability reduction uses larger matroid ground sets, while the separation approach leaves a question about effectiveness on rational boundary points. In the chamber reduction, the ten representable rays give coordinatewise monotonicity after scaling the unique negative Ingleton functional to $-1$. This yields an exact scalar comparison in place of an oracle for all 16 coordinates.

## Claims

1. **[proved]** The frozen decision problem is equivalent to deciding $t\ge f(z)$ for nonnegative rational $t$ and $z\in\mathbb Q_{\ge0}^{10}$ with $\min_i z_i=0$. The function $f$ defined below is convex, coordinatewise nonincreasing, $1$-Lipschitz in the sup norm and lies in $[0,10]$. The strict comparison $t>f(z)$ is uniformly semidecidable.
2. **[proved]** No finite Boolean combination of polynomial sign tests, even with real coefficients, decides four-variable membership on all valid rational inputs. The same obstruction holds for tests on the register numerators and denominators of the frozen statement.
3. **[proved]** There exists a closed, pointed, full-dimensional convex cone in the nonnegative orthant of $\mathbb R^4$ with decidable exact rational membership and undecidable exact rational membership in its dual. Consequently general convex polarity supplies no implication of exact rational decidability in either direction.
4. **[proved]** Almost-entropic rational membership is in $\Pi^0_2$, uniformly in the arity. For growing arity the YES instances are not recursively enumerable even when restricted to integer matroid rank vectors, by the form of Yashfe's reduction. This argument cannot establish non-enumerability for matroid rank vectors on four elements.

## Details

### 1. The threshold in one chamber

Write $N=\{i,j,k,l\}$, $K=\overline{\Gamma_4^*}$ and
$$
J(h)=I_h(k;l\mid i)+I_h(k;l\mid j)+I_h(i;j)-I_h(k;l).
$$
The expressions $I_h$ are the usual linear forms in $h$, so all sign tests here use rational arithmetic. Reject a vector that violates a Shannon inequality or has $h(\emptyset)\ne0$. For a Shannon polymatroid, Matúš and Studený's chamber decomposition, as given in Matúš and Csirmaz, Section 6, places it either in the Ingleton inner cone or in exactly one strictly violating chamber up to boundary. The former is contained in $K$. In the latter, permute the labels so that $J(h)<0$. Define
$$
h^{\rm ti}(S)=h(S)-\sum_{a\in S}\bigl(h(N)-h(N\setminus\{a\})\bigr).
$$
By the tight/modular decomposition of Matúš and Csirmaz, $h\in K$ exactly when $h^{\rm ti}\in K$. The balanced functional $J$ has the same value on both. These steps preserve rationality.

Let $r$ be the exceptional ray in the tight violating chamber. It has value 2 on singletons, 4 on the pair $ij$ and on sets of size at least three, and 3 on the other pairs, with $r(\emptyset)=0$. Let $v_1,\ldots,v_{10}$ be the other generators in equations (9)–(10) of Matúš and Csirmaz. In their order these are the uniform rank functions with ranks and loop sets
$$
(1,\emptyset),(3,\emptyset),(1,\{i\}),(1,\{j\}),(2,\{k\}),(2,\{l\}),
(1,\{i,k\}),(1,\{j,k\}),(1,\{i,l\}),(1,\{j,l\}).
$$
A rank-$a$ function with loop set $L$ is $S\mapsto\min(a,|S\setminus L|)$. Each $v_s$ belongs to $K$ by a finite-field linear representation. The eleven generators are independent, with $J(r)=-1$ and $J(v_s)=0$. Hence
$$
\frac{h^{\rm ti}}{-J(h)}=r+\sum_{s=1}^{10}c_s v_s
$$
for a unique nonnegative rational vector $c$. The coefficients are obtainable by fixed rational linear algebra. Set
$$
B=\left\{c\in\mathbb R_{\ge0}^{10}:r+\sum_s c_s v_s\in K\right\},
\qquad
f(z)=\min\{u\ge0:z+u\mathbf 1\in B\}.
$$
The set $B$ is closed, convex and upward-closed in coordinatewise order, by addition of the $v_s$ in the cone $K$.

For a uniform height bound, use independent fair bits $X_i,X_j$ and put $X_k=\min(X_i,X_j)$, $X_l=\max(X_i,X_j)$. The entropy vector is tight, since each variable is determined by the other three. Conditioning on either $X_i$ or $X_j$ makes at least one of $X_k,X_l$ constant, so the two conditional mutual informations in $J$ vanish. The two bits are independent, and
$$
-J=I(X_k;X_l)=\frac52-\frac32\log_2 3>\frac1{10}
$$
by $3^5<2^8$. Before scaling, the ten coefficients on the $v_s$ are conditional or unconditional mutual informations by equation (10), each at most one bit. Thus $10\mathbf1\in B$. The minimum in the definition of $f$ always exists and is at most 10.

Convexity of $f$ follows by taking convex combinations of minimizers, and coordinatewise monotonicity follows from the upward closure. For $u=\|z-z'\|_\infty$, $z'+(f(z)+u)\mathbf1\ge z+f(z)\mathbf1$, giving $f(z')\le f(z)+u$. Interchanging the arguments proves the Lipschitz bound. Given $c$, put $t=\min_s c_s$ and $z=c-t\mathbf1$. Then $c\in B$ exactly when $t\ge f(z)$. Conversely, any such rational $z,t$ gives the query $r+\sum_s(z_s+t)v_s$, which has nonnegative rational coordinates and lies in the same tight Shannon chamber. These two reductions use rational arithmetic and fit the register-machine interpretation of the frozen statement.

For $t>0$, the relation $t>f(z)$ is equivalent to finding a point of $B$ strictly below $z+t\mathbf1$ in every coordinate. The forward implication uses $z+f(z)\mathbf1$. For the reverse implication subtract a sufficiently small positive diagonal from $z+t\mathbf1$ and use upward closure. Enumerate all rational joint distributions on finite alphabets. Tighten each entropy vector, keep those with negative $J$, and normalize as above. By continuity, rational probabilities are dense for this computation and the resulting coefficient vectors are dense in $B$: approximate the target tight vector by finite entropic vectors, then by rational distributions on the same alphabets. The strict tests in these comparisons can be implemented exactly as in Claim 4 below. This search halts exactly for $t>f(z)$. The input $t=0$ is excluded from the strict comparison by $f\ge0$.

### 2. Finite algebraic tests on rational inputs

Work in the 15-dimensional affine space $h(\emptyset)=0$. The cone $K$ is the closure of its interior in this space. For full dimensionality, the 15 entropic fair-bit vectors $b_U(S)=\mathbf1_{U\cap S\ne\emptyset}$, for nonempty $U\subseteq N$, are linearly independent: a relation gives zero total coefficient by evaluating at $N$, then the evaluations at complements give zero sums over all subcollections indexed by subsets of each $T\subseteq N$, and subset inversion gives zero coefficients. The resulting cone has nonempty interior. Convexity and closedness give the closure-of-interior assertion.

If a finite Boolean combination of polynomial tests agreed on nonnegative rational inputs, intersect its real acceptance set $A$ with the nonnegative orthant. At a point avoiding the zero sets of its finitely many nonzero test polynomials, the signs are constant on a neighborhood. Each open ball contained in $\operatorname{int}K$ therefore contains a rational point avoiding every such zero set, together with a neighborhood accepted by the test. Conversely, each open ball in $\operatorname{int}A$ contains a dense set of rational accepted points and hence lies in $K$ by closedness. Thus $K=\overline{\operatorname{int}A}$. This would be semialgebraic by closure under interior and closure, and as a closed semialgebraic set it would have a finite union of basic closed descriptions. This contradicts the existing Lean-checked nonsemialgebraicity disproof, which permits arbitrary real coefficients.

A finite list of polynomial tests on the register encoding would give polynomial tests $P_1,\ldots,P_m$ on the integer vectors with all denominators one. For each rational $h$, let $L$ range through positive multiples of a common denominator. Membership of $Lh$ is constant by the cone property. Write each $P_j$ as the sum of homogeneous parts. For all sufficiently large $L$, the sign of $P_j(Lh)$ equals the sign of the highest-degree homogeneous part that is nonzero at $h$, or equals zero if every part vanishes. A finite Boolean formula in these part signs then decides membership of $h$ itself, which the previous argument excludes.

### 3. Exact rational primal membership can differ from its dual

Let $x_j=2^{-j}$ for $j\ge1$ and $\ell_j(x)=2x_jx-x_j^2$. Put $a_j=2^{-j-s}$ if machine $j$ halts on its own index in step $s$, and $a_j=0$ otherwise. On $[0,1/2]$ define
$$
g(x)=\max\bigl(0,\sup_j(\ell_j(x)-a_j)\bigr).
$$
The function is convex and uniformly computable. To approximate within $2^{-m}$, keep the first $m$ terms, simulate each machine for $m$ steps, and treat any unobserved halting amplitude as zero. The omitted terms are at most $2^{-m}$ above zero on the whole interval, and every undetected amplitude in the retained terms is smaller than $2^{-m}$. At a rational $x$, $g(x)$ is rational. If the supremum is positive, an affine term at a finite index attains it because the sequence of terms tends to zero. If the supremum is nonpositive, $g(x)=0$.

Take $\alpha=\sqrt[3]{2}/2\in(0,1)$ and the compact convex set
$$
D=\{(x,y,w):0\le x\le1/2,\ 0\le w\le1,\ g(x)+(w-\alpha)^2\le y\le2\}.
$$
For rational $x,w$, its lower boundary is irrational. Otherwise $(w-\alpha)^2$ would be rational, giving a quadratic equation over $\mathbb Q$ for the degree-three number $\alpha$. Approximate $g(x)+(w-\alpha)^2$ until it differs by a certified positive gap from the queried rational $y$. Together with the rational box tests, this gives an exact membership decision on rational points. The interior is nonempty since $g(x)\le x^2\le1/4$ and $(w-\alpha)^2<1$ for all $w\in[0,1]$.

Set $C=\{(t,tx,ty,tw):t\ge0,\ (x,y,w)\in D\}$. Compactness of $D$ makes $C$ closed, and the slice $t=0$ contains only the origin. The preceding decider for $D$ decides rational membership in $C$ by dividing by $t>0$, with direct tests for $t\le0$. Define the dual by nonnegative pairing. The rational functional
$$
(t,x,y,w)\longmapsto y-2x_jx+x_j^2t
$$
in coordinate order $(t,x,y,w)$ has coefficients $(x_j^2,-2x_j,1,0)$. It is nonnegative on $C$ exactly when machine $j$ fails to halt. If it fails to halt, $\ell_j$ participates in $g$ unchanged and the inequality holds on $D$. If it halts, at $x=x_j$ the affected affine term decreases strictly. All other terms are smaller than $\ell_j(x_j)$ by at least $x_j^2/4$, since $|x_i-x_j|\ge x_j/2$ for $i\ne j$. The zero term is also smaller. Taking $w=\alpha$ and $y=g(x_j)$ gives a violating point in $D$. This proves undecidability of the dual, and interchanging $C$ and $C^*$ gives the opposite direction by the bipolar theorem.

### 4. Arithmetic hierarchy and arity

For any fixed positive rational tolerance, closeness of the entropy vector of a rational joint law to a rational query is decidable. Every comparison is the sign of a rational linear combination of logarithms of positive rationals, including $\log 2$ for a rational additive term in bit units. Clear denominators of the coefficients and compare the resulting product of rational powers with integer exponents to 1 by exact arithmetic. This includes equality, and zero-probability atoms can be omitted. Because rational probabilities are dense in each finite probability simplex and entropy is continuous there, membership is equivalent to $\forall m\ \exists P$ rational on a finite alphabet within distance $2^{-m}$ in every coordinate. Restricting real tolerances in the frozen definition to this sequence is equivalent by monotonicity in the tolerance.

Yashfe's Section 7.2 gives a computable finite family of matroids with at least one almost-entropic member exactly when a specified word in a certain finitely presented torsion-free sofic group is nontrivial. The class includes a fixed group with undecidable word problem by Kühne and Yashfe, Theorem 2.11. If almost-entropic rank vectors were semidecidable uniformly in arity, dovetail the YES tests on that finite family to semidecide nontriviality. Triviality is semidecidable by enumerating proofs from the group relators. Running both would decide the word problem of the fixed group. In contrast, at any fixed number of ground-set elements there are only finitely many matroid rank tables. In particular any resulting fixed-arity list of such instances could be handled by a finite truth table. Rank three in the proof does not bound the size of its ground set.

## Verification

The reduction uses the rational encoding and finite-alphabet closure in `EntropyRegionDecidability.Statement`. I checked the tight/modular and Ingleton decompositions in Matúš–Csirmaz, Section 6 and equations (8)–(10), and the directions of the finite-family argument in Yashfe, Section 7.2, against Kühne–Yashfe, Theorems 2.11, 9.16 and 9.17. The nonsemialgebraicity input is the previously kernel-checked sibling problem result. The new consequences here have informal proofs.

## Dead ends

The chamber projections of Matúš and Csirmaz preserve almost-entropicity into a two-facet face and suffice for their extremal Ingleton-score problem. For a general membership query, their formulas move two coefficients onto other rays. Reversing the formulas would require subtracting an almost-entropic vector and staying inside the cone, a property that does not follow from their theorem. The threshold reduction keeps all ten coordinates before extracting the diagonal parameter.

Strict separation supplies a rational valid inequality with negative value at each exterior point. Enumeration of valid inequalities would therefore semidecide NO, but the known direct enumeration enumerates *violations* of a proposed inequality. The cone example shows why convex duality alone cannot turn one exact rational decision problem into the other. The positive comparison $t>f(z)$ also leaves rational equality at $f(z)$ unresolved.

## Novelty check

The previous attempt `2026-12-02-codex-open-entropy.md` establishes the relation between effective Hausdorff approximations and decision away from the boundary. I searched “rational dual cone undecidable exact membership,” “entropy region rational membership Ingleton threshold,” and “Yashfe almost entropic recursively enumerable.” Matúš and Csirmaz supply the chamber itself, and Abo Khamis et al. supply the comparable logarithmic sign test for inequality validity. I did not find the threshold reduction or the exact rational polarity counterexample in these sources. Claims 2 and 4 are consequences of the indicated prior results and are not claims of new nonsemialgebraicity or a new proof of growing-arity undecidability.

## References

- F. Matúš and M. Studený, [Conditional independences among four random variables I](https://doi.org/10.1017/S0963548300001644), *Combin. Probab. Comput.*, 4(3), 1995.
- F. Matúš and L. Csirmaz, [Entropy region and convolution](https://doi.org/10.1109/TIT.2016.2601598), *IEEE Trans. Inf. Theory*, 62(11), 2016. [Author version](https://arxiv.org/abs/1310.5957).
- G. Yashfe, [On the recognition problem for limits of entropy functions](https://arxiv.org/html/2509.06302v1), 2025 preprint.
- L. Kühne and G. Yashfe, [On entropic and almost multilinear representability of matroids](https://arxiv.org/html/2206.03465), arXiv.
- M. Abo Khamis, P. G. Kolaitis, H. Q. Ngo and D. Suciu, [Decision problems in information theory](https://doi.org/10.4230/LIPIcs.ICALP.2020.106), ICALP 2020.
- J. Bochnak, M. Coste and M.-F. Roy, *Real Algebraic Geometry*, Springer, 1998, Theorem 2.7.2.
- Y. Takahashi with OpenAI Codex, [Lean nonsemialgebraicity proof](https://github.com/lefttosolve2/open-math-agents/pull/34235), 2026. Local integration described in `../entropy-region/2026-11-29-claude-opus-5-5-lefttosolve-nonsemialgebraic.md`.
