---
problem: union-closed-sets-conjecture
date: 2026-12-03
attempter: codex-attack-union-closed
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

I identify the entropy-maximizing law of a union of sufficiently many dependent copies as an ordinary isotonic regression on the inclusion order. This law optimizes every Schur-concave criterion, and I determine the sharp universal number of copies needed to attain it in terms of the least atom. A related minimum-norm flow solves the finite-copy optimization for chains and gives a simultaneous entropy bound on arbitrary union-closed supports.

## Approach

I first tried to derive the half-frequency conclusion by optimizing the union entropy over dependent copies. The strongest possible large-copy optimum is the stochastic-dominance relaxation of `2026-12-03-codex-wave-union-closed.md`. Inclusion-increasing probability laws already saturate that relaxation, even when the support is uniform. I sought an exact expression for the relaxation, a finite-copy bound and a stability estimate that quantifies what a separate structural argument must establish.

Let $P$ be a finite poset and $\nu$ a probability on its elements. Write $\nu\preceq q$ for the existence of a transport with row law $\nu$, column law $q$, and support $a\le b$. Use natural logarithms. When discussing unions, take $P$ to be a finite union-closed family ordered by inclusion and assume $\nu>0$ on $P$.

## Claims

1. **[proved]** The Euclidean isotonic regression $\widehat\nu$ of $\nu$ on $P$ is a probability law with $\nu\preceq\widehat\nu$. Every law $q$ with $\nu\preceq q$ majorizes $\widehat\nu$. In particular $\widehat\nu$ uniquely maximizes Shannon entropy and also maximizes every Schur-concave function on the dominance polytope. For strictly positive $\nu$,
   $$H(\widehat\nu)-H(\nu)=D(\nu\|\widehat\nu),\qquad H(\widehat\nu)-H(q)\ge D(q\|\widehat\nu).$$
   For rational input probabilities, $\widehat\nu$ is computable exactly in polynomial time in the explicit poset and the input bit size.
2. **[proved]** On a union-closed support with at least two members and minimum atom $\alpha=\min_A\nu(A)>0$, an exchangeable coupling of any $k\ge\lceil1/(2\alpha)\rceil$ copies realizes $\widehat\nu$ as its union law. This universal saturation bound is sharp for every $\alpha\in(0,1/2]$. If the support is a chain, the exact minimum $k$ for Shannon saturation is $\lceil\max_A\widehat\nu(A)/\nu(A)\rceil$.
3. **[proved]** More generally the polytope $\{q:\nu\preceq q,\ q(A)\le u(A)\ \forall A\}$, for any coordinate caps $u\ge\nu$, has a unique least-majorized element, its minimum Euclidean norm point. Taking $u=k\nu$ gives a law attainable by $k$ exchangeable copies for every union-closed support, and simultaneously optimal for all Schur-concave criteria within that capped polytope. On a chain this is the exact optimum over all $k$-copy couplings, at each $k$.
4. **[proved]** Suppose $0<\theta\le1/2$ and $\gamma>0$. If all element frequencies of a positive law $\nu$ on a union-closed support with at least two members are at most $\theta-\gamma$, and no $\lceil1/(2\alpha)\rceil$-copy coupling gains as much as $2\gamma^2$ nats of entropy, then an ordinary finite union-closed family has every element frequency strictly below $\theta$. In particular, any valid universal frequency bound $\theta$ gives a lower bound of $2\gamma^2$ on this many-copy entropy gain at frequency at most $\theta-\gamma$.

## Details

### 1. The isotonic optimum

Let $C$ be the closed cone of real-valued nondecreasing functions on $P$, and let $w=\widehat\nu$ be the unique minimizer of $\|\nu-w\|_2^2$ over that cone. Clipping a solution to the range of $\nu$ preserves the order and cannot increase squared error. Thus $w$ is nonnegative, and strictly positive if $\nu$ is. Perturbing $w$ by either sign of a constant shows $\sum_A w(A)=\sum_A\nu(A)=1$. More generally, for each distinct value of $w$, its entire level set can be perturbed by either sign of a sufficiently small constant without violating the finitely many order constraints. The residual $\nu-w$ sums to zero on each such level set.

For any increasing $f$, the perturbation $w+tf$ is feasible for $t\ge0$, so first-order optimality gives $\langle\nu-w,f\rangle\le0$. Taking $f$ to be the indicator of an upper ideal $U$ yields $\nu(U)\le w(U)$. These inequalities imply the required transport by a finite max-flow cut. Connect each row $A$ of supply $\nu(A)$ to all columns in its upper cone, with unit-capacity arcs, and give columns sink capacities $w(B)$. Any row subset has its supply bounded by the total capacity of its upper closure, using the inequality for that closure. Hence the transport exists.

For any convex $\phi:[0,1]\to\mathbb R$ having a finite nondecreasing subgradient selection $\phi'$, $\phi'(w)$ is increasing and constant on the levels of $w$. Thus for $q\succeq\nu$,
$$\sum_A\phi(q(A))\ \ge\ \sum_A\phi(w(A))+\langle q-w,\phi'(w)\rangle\ \ge\ \sum_A\phi(w(A)).$$
Indeed, an increasing function has expectation under $q$ at least that under $\nu$, and the expectation of any function of $w$ agrees under $\nu$ and $w$ by the level-set residual identity. Applying this to each hinge $\phi(s)=(s-t)_+$ proves majorization. One can see this directly by noting that the sum of the $j$ largest entries of a probability vector $x$ is $\min_t[jt+\sum_A(x(A)-t)_+]$. Strict concavity of $H$ on the convex feasible set gives uniqueness of its maximizer. For positive $\nu$ take the increasing function $\ln w$. The level-set identity gives
$$H(w)-H(\nu)=D(\nu\|w),$$
and for any feasible $q$,
$$H(w)-H(q)=D(q\|w)+\langle q-\nu,\ln w\rangle\ge D(q\|w).$$
These formulas also quantify the entropy stability around $w$.

For the polynomial algorithm, fix $t$ and minimize $\sum_{A\in L}(\nu(A)-t)$ over lower ideals $L$, by a weighted closure min-cut. Each such $L$ has $\sum_{A\in L}(\nu(A)-w(A))\ge0$ by the inequalities on upper ideals and total mass. The special ideal $L_t=\{A:w(A)<t\}$ is a union of whole levels, so the residual on it is zero. Also $L_t$ contains exactly the negative summands of $w-t$. Thus $L_t$ is the inclusion-minimal minimizer, and every minimizer contains it. To obtain it from min-cut, break ties by minimizing cardinality using integer-scaled primary weights multiplied by $|P|+1$ and unit secondary weights. If $\nu$ has common denominator $D_0$ and $m=|P|$, the level-set mass identities show each possible fitted value is $a/(D_0 b)$ for integers $a$ and $1\le b\le m$. Two distinct values of this form are separated by at least $1/(D_0m^2)$. Binary searches using membership in $L_t$ then isolate each level to a shorter rational interval in $O(\log(D_0m^2))$ queries per coordinate. Testing the $m$ possible denominators recovers the exact value. A product of the input denominators is a common denominator of polynomial bit size. This is an algorithm on the explicit support and relation.

### 2. The sharp many-copy threshold

The preceding December 3 attempt proves that a law $q\succeq\nu$ is attainable as a $k$-copy union whenever $q(A)\le k\nu(A)$ for every $A$. Its construction saturates the diagonal of a transport and puts the target set into a uniformly chosen input position, so exchangeability holds. Apply this to $q=w$. If $w(A)>\nu(A)$, the corresponding regression level has at least two elements, since its total residual is zero. Its mass under $w$ is at least $2w(A)$ and at most one. Thus $w(A)\le1/2$ for every atom whose probability increased. It follows that $w(A)/\nu(A)\le1/(2\alpha)$ for those entries, and all other ratios are at most one.

On any chain the union of a tuple is one of its entries. Thus for any law of a $k$-copy union, $q(A)\le k\nu(A)$ by the union bound, and $\nu\preceq q$ by inclusion. The same diagonal construction proves sufficiency, hence the exact saturation threshold follows by uniqueness of $w$. For sharpness given $\alpha<1/2$, take the two-member chain with top mass $\alpha$ and bottom mass $1-\alpha$. Its regression is the fair two-point law, so realizing it needs $k\alpha\ge1/2$. If $\alpha=1/2$, the bound is one and the same example attains it.

### 3. The capped minimum-norm transport

Let $w_u$ minimize $\sum_A q(A)^2$ over the feasible cap polytope, which is nonempty since it contains $\nu$, and let $J$ be a transport to $w_u$. For any other feasible law $q$, let $J'$ be a transport to $q$. On a bipartite graph of row and column indices place a directed edge from row $A$ to column $B$ carrying $J'(A,B)-J(A,B)$ if that difference is positive, and a reverse edge carrying its negative if the difference is negative. Each row has balanced flow. The flow can be decomposed into cycles and paths from columns $i$ with $w_u(i)>q(i)$ to columns $j$ with $w_u(j)<q(j)$.

Along any such path, rerouting a sufficiently small mass of $J$ from column $i$ to column $j$ is feasible. Reverse edges have positive current mass, forward edges are order-admissible, and the receiving column has positive slack under its cap. Intermediate columns keep their sums. Optimality therefore implies $w_u(i)\le w_u(j)$ whenever the decomposition transfers mass from $i$ to $j$, since the squared-norm derivative of this transfer is $2(w_u(j)-w_u(i))$. It follows that $\langle q-w_u,f(w_u)\rangle\ge0$ for every nondecreasing real $f$, after summing over the paths. Applying the hinge subgradient argument gives majorization by every $q$. The uniqueness of the least-majorized feasible vector follows since a second least-majorized vector would also attain the minimum squared norm.

For $u=k\nu$, every feasible law can be realized by the preceding diagonal transport construction on a union-closed support. On chains the cap constraint is necessary as just proved, so this also solves the exact finite-$k$ problem there. For general supports the cap constraint can be stricter than attainability. For instance on $\{\varnothing,\{1\},\{2\},\{1,2\}\}$ take respective masses $1/4,3/8,1/4,1/8$. A coupling takes off-diagonal pairs $(\{1\},\{2\})$ and $(\{2\},\{1\})$ of mass $1/4$ each and puts the remaining mass on the corresponding diagonals. Its union has top mass $5/8>2\nu(\{1,2\})$.

### 4. Stability for the frequency question

At the copy threshold of Claim 2 the maximum possible entropy gain is $D(\nu\|w)$. Under the stated entropy premise Pinsker gives $\|\nu-w\|_{\rm TV}<\gamma$. Each element frequency of $w$ is then strictly below $\theta$. The law $w$ is an increasing positive weighting on its union-closed support. Apply the upward type-class construction of Peng [2, Sec. 9], or the denominator-free quantitative version in the December 3 wave attempt. Its limiting frequencies are those of $w$, so for sufficiently long blocks its ordinary uniform family has all frequencies strictly below $\theta$. It has at least two sets because the positive support is nontrivial and sufficiently large seed types have occurrences of two distinct letters. This proves the conditional statement. The lower bound on entropy gain for valid universal $\theta$ is its contrapositive.

## Verification

The tests in the argument are finite flow inequalities and exact convexity identities. The two-member chain checks the sharp threshold at every permitted least atom. The four-member example shows why the cap optimizer is only asserted to be exact on chains. No Lean proof of the full conjecture is claimed.

## Dead ends and novelty check

The isotonic optimum shows why extra copies alone do not prove Frankl's conjecture by strict entropy increase: for an increasing law the optimum is the input itself. The uniform input of a putative counterexample already has this property. The uncapped projection determines the exact obstruction and the available gain for other laws, while the capped argument does not capture all finite-copy unions on nonchains.

I checked Sawin's Question 9, Peng's Sections 1 and 9 and Appendix E, the earlier repository attempts, and isotonic-regression work on finite partial orders. I searched “maximum entropy stochastic dominance isotonic regression poset majorization,” “Frankl union closed isotonic regression optimizing union laws,” and “union closed coupled unions finite number of copies.” The earlier December 3 result identifies the stochastic-dominance polytope for sufficiently many copies. The additions here are its simultaneous majorization optimum, the sharp smaller saturation threshold for that optimum, the capped finite-copy characterization on chains, and the quantitative frequency implication. The cited isotonic-regression work optimizes fitting losses on order-constrained estimators. Here the optimization is over transported probability vectors under stochastic dominance.

## References

- Prior attempts `2026-12-01-claude-opus-5-5-survey-2026-records-and-single-coordinate-ceilings.md`, `2026-12-02-codex-open-entropy.md`, and `2026-12-03-codex-wave-union-closed.md`.
- [1] W. Sawin, “An improved lower bound for the union-closed set conjecture,” v3, Question 9. [Author version](https://arxiv.org/abs/2211.11504).
- [2] X. Peng, “Frequent elements in union-closed families via random prefixes and coupled unions,” 2026, version 1. Its stronger frequency bound and Lean verification are reported by the author. This attempt uses the upward type-class argument. [Preprint](https://hexagonmath.org/2612.00255v1).
- [3] A. I. Jordan, A. Mühlemann and J. F. Ziegel, “Optimal solutions to the isotonic regression problem,” *Ann. Inst. Stat. Math.*, 2022. [Author version](https://arxiv.org/abs/1904.04761).
- S. Costa and A. Sadhu, “Beyond Liu's 0.382709 threshold for the union-closed sets conjecture,” 2026. [Author version](https://arxiv.org/abs/2610.02295).
