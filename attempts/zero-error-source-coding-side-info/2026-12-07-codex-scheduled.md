---
problem: zero-error-source-coding-side-info
date: 2026-12-07
attempter: codex-scheduled
model: gpt-6.2-sol
type: new-bound
status: unverified
---

## Summary

The four unresolved seven-vertex graphs with an induced pentagon in the previous census all have $2^{R_0}$ strictly below the previous upper bound $1+\sqrt5$. Two weighted independent sets in the pentagon cube give the strict improvement through a criterion for graphs with two homomorphisms to the five-wheel. A separate nine-set rational fractional coloring of the cube of $Q_{12}$ gives $2^{R_0(Q_{12})}<3.1824$, saving more than $0.024$ bits per symbol against the previous upper bound. The exact rates and the frozen computability question remain open.

## Approach

I first tried to turn the existing weighted-capacity dual formula into a two-sided decision procedure. Finite weighted independent-set optima give upper bounds on $R_0$. A matching effective estimate in the opposite direction is still needed. I then used the same formula to test the $1+\sqrt5$ bound in the [seven-vertex census](2026-12-06-claude-opus-5-5-seven-vertex-census.md). If two wheel maps both nearly attain that bound, the square of the pentagon forces a nearly vanishing Fourier harmonic in the rim weights. Two independent sets of length three separate the resulting one-parameter families. For $Q_{12}$, a search for a fractional coloring directly in the cube gave a tighter certificate.

## Claims

Write $\Gamma(G)=2^{R_0(G)}$ for a nonempty finite graph and let $W_5=C_5\vee K_1$. Set $c=1/\sqrt5$, $r=1/(1+\sqrt5)$ and $\delta=10^{-7}$.

1. **[proved]** Suppose a graph $G$ contains an induced pentagon $C$ and has homomorphisms $f,h$ to $W_5$ with these properties. The map $f$ takes $C$ bijectively to the rim and sends every vertex outside $C$ to the apex. The apex fiber of $h$ consists of a pair of nonadjacent vertices of $C$. Then
   $$\Gamma(G)\le \frac{1}{r+\delta}<1+\sqrt5.$$
   In particular this applies to $Q_9,Q_{10},Q_{12},Q_{14}$ in the census.
2. **[proved]** There is a rational fractional coloring of $Q_{12}^{\boxtimes3}$ of total weight $2385/74$. Consequently $\Gamma(Q_{12})\le (2385/74)^{1/3}<3.1824$.

## Details

### 1. Two maps to the wheel

For a probability vector $p$ on $G$, let $A_j(G,p)$ be the maximum $p^{\otimes j}$-mass of an independent set of $G^{\boxtimes j}$. By the [weighted-capacity dual formula](2026-12-04-codex-scheduled.md), Claim 2,
$$
\Gamma(G)=\sup_{p}\frac{1}{\sup_{j\ge1} A_j(G,p)^{1/j}}.
$$
Here the inner supremum is the weighted Shannon capacity by supermultiplicativity. The outer identity uses the same strong-product convention as the frozen Lean rate. It follows from the type formula $R_0(G)=\max_q(H(q)-C(G,q))$ and the weighted capacity representation $\log_2\Theta_G(p)=\max_q(C(G,q)+\sum_i q_i\log_2 p_i)$ on the support of $p$. For the latter, decompose each power into polynomially many types and take the largest exponential term. Testing $q=p$ gives one side of the dual identity. For the reverse, choose $p$ maximizing $H-C$ and restrict to its support. Concavity of $C$ bounds $C(G,q)-C(G,p)$ by $[C(G,p)-C(G,p-t(q-p))]/t$ for sufficiently small $t>0$. Maximality of $H-C$ bounds this last difference by the analogous entropy difference. Its limit is $-\sum_i(q_i-p_i)\log_2 p_i$. Thus the weighted-capacity objective at this $p$ attains its maximum at $q=p$. This also covers maximizers on proper faces of the simplex.

It suffices to show that for every $p$, at least one of $A_j(G,p)^{1/j}$ for $j=1,2,3$ exceeds $\rho=r+\delta$. Suppose all three are at most $\rho$. A graph homomorphism pulls back independent sets to independent sets, including in its coordinatewise action on strong powers. The weight of the pullback is the product-measure weight under the pushforward distribution. Let $a$ and $b$ be the masses of the apex fibers of $f$ and $h$, respectively. Both are at most $\rho$ by the one-letter test.

With cycle labels in $\mathbb Z/5\mathbb Z$, the five sets with $y-2x$ fixed partition $C_5^{\boxtimes 2}$ into independent sets. Indeed, for any two distinct words in one such set, either their first coordinates differ by $\pm2$ or their second coordinates do. The total rim-rim mass in the square of the wheel for the map $f$ is $(1-a)^2$. The largest of the five independent-set masses is at least $(1-a)^2/5$. The same test for $h$ gives $(1-b)^2/5$. It follows that $a,b\ge 1-\rho/c$. Since $r=c(1-r)$, we obtain $|a-r|,|b-r|\le \delta/c$.

Rotating or reflecting the cycle lets us label the pair $h^{-1}(\text{apex})$ as $\{0,2\}$. Normalize the rim measure of $f$ to a probability vector $u$ on $C_5$. Its pair mass $s=u_0+u_2$ equals $b/(1-a)$. For $j=1,2,3$, we have $A_j(C_5,u)\le \nu^j$, with $\nu=\rho/(1-a)$. The following estimates follow from $1-a\ge1-r-\delta$:
$$
|s-c|
\le\frac{(\delta/c)+\delta}{1-r-\delta}<5\delta,
\qquad
\nu\le c+\frac{(1+c)\delta}{1-r-\delta}<c+3\delta .
$$

Let $d_z$ be the mass under $u^{\otimes2}$ of the independent set $y-2x=z$. It is at most $(c+3\delta)^2<c^2+3\delta$. The five $d_z$ sum to one. For a probability vector $v$ on five points write $\widehat v(k)=\sum_i v_i e^{2\pi\mathrm{i}ki/5}$. Subtracting $d_z$ from $c^2+3\delta$ gives nonnegative numbers of sum $15\delta$, so for each nonzero $k$, $|\widehat d(k)|\le15\delta$. Independence of the two coordinates gives $\widehat d(1)=\widehat u(1)\widehat u(-2)$. Inversion and the pair mass yield
$$
\max(|\widehat u(1)|,|\widehat u(2)|)\ge \frac58|s-2/5|>0.029.
$$
In fact each of $u_0-1/5,u_2-1/5$ is bounded in absolute value by $\tfrac25(|\widehat u(1)|+|\widehat u(2)|)$. Consequently the smaller harmonic has modulus at most $520\delta$.

Remove the smaller harmonic and its conjugate from $u$ by Fourier inversion, giving a real vector $z$ of sum one with the other harmonic still present. This changes the vector in $\ell^1$ by at most $1040\delta$ and the pair mass by at most $416\delta$. To see how to correct the pair mass, write any such one-harmonic vector with pair mass $s_0$ as
$$
\left(\frac{s_0}{2}+t,\ b(s_0),\ \frac{s_0}{2}-t,\
d(s_0)-2\cos(\theta)t,\ d(s_0)+2\cos(\theta)t\right),
$$
where $\theta=2\pi m/5$ for the retained harmonic $m\in\{1,2\}$, $b(s_0)=1/5+(s_0-2/5)/(2\cos\theta)$ and $d(s_0)=(1-s_0-b(s_0))/2$. These formulas come from writing the harmonic relative to the reflection $i\mapsto 2-i$. Its cosine component fixes the pair sum and its sine component fixes the pair difference $2t$. Replacing $s_0$ by $c$ at fixed $t$ changes the vector by at most $6|s_0-c|$ in $\ell^1$, since $|b'|\le2$ and $|d'|\le3/2$. Denote the resulting vector by $u'$. We have
$$
\|u-u'\|_1\le(1040+6\cdot421)\delta<3600\delta.
$$

We may take $t\ge0$ by reflecting both vectors. With $\varphi=(1+\sqrt5)/2$, write $u'=(c/2+t,b_0,c/2-t,d_0+\ell t,d_0-\ell t)$. The two possibilities and their independent sets of length three are as follows.

| Removed harmonic | $b_0$ | $d_0$ | $\ell$ | Independent pair used to bound $t$ | Upper bound $T$ for $t$ | Independent set $I$ in the cube |
|---|---:|---:|---:|---|---:|---|
| 1 | $(3c-1)/2$ | $(3-5c)/4$ | $\varphi$ | $\{0,3\}$ | $13/1000$ | 122, 243, 224, 312, 331, 002, 200, 000, 020, 433 |
| 2 | $(1-c)/2$ | $(1-c)/4$ | $1-\varphi$ | $\{1,4\}$ | $55/1000$ | 010, 102, 221, 022, 214, 140, 430, 233, 301, 403 |

For each indicated independent pair, its sum under $u'$ is at most $c+3603\delta$ by the bound on $\|u-u'\|_1$ and $A_1(C_5,u)\le\nu$. The pair sum is increasing in $t$ and exceeds $c+3603\delta$ at the indicated $T$. All five coordinates are positive at $0$ and $T$, so $u'$ is a probability vector on the entire surviving interval.

The product weight of $I$ under $u'$ is a cubic polynomial in $t$, denoted $P_I(t)$. All four degree-three Bernstein coefficients of $P_I(Tx)$ on $0\le x\le 1$ exceed $c^3+1/1000$. For coefficient $j$, multiply endpoint weights at $T$ in the $j$ selected coordinates in each codeword and endpoint weights at zero in the others. Sum over the codewords and all $\binom{3}{j}$ choices and divide by $\binom{3}{j}$. This is the coefficient formula from expanding the product of three linear interpolants. The exact certificate checks the coefficient inequalities using the rational brackets $0.4472135954<c<0.4472135956$ and $1.6180339887<\varphi<1.6180339889$. It bounds each positive endpoint weight below over the four corners of the rectangle and uses the upper endpoint for $c^3$. The Bernstein basis is nonnegative and sums to one, so $P_I(t)>c^3+1/1000$ throughout.

The total variation distance between $u^{\otimes3}$ and $(u')^{\otimes3}$ is at most $3\|u-u'\|_1/2<5400\delta$, by telescoping the three product factors. Hence $I$ has $u^{\otimes3}$-mass greater than $c^3+1/1000-5400\delta$, which exceeds $(c+3\delta)^3$ since $(c+3\delta)^3<c^3+3\delta$. This contradicts the third-power test. Applying the dual formula proves Claim 1.

For the four graphs, label the two extra vertices $5,6$ and the wheel apex $5$. Use $f=(0,1,2,3,4,5,5)$ for each graph, with the image tuple indexed by source vertex. Use the following second maps. The exact checker verifies each edge and the apex pair.

| Graph | $h$ |
|---|---|
| $Q_9$ | $(5,0,5,2,3,4,1)$ |
| $Q_{10}$ | $(0,1,5,3,5,4,2)$ |
| $Q_{12}$ | $(0,1,5,3,5,4,2)$ |
| $Q_{14}$ | $(5,0,1,5,3,2,4)$ |

### 2. Fractional coloring for the cube of $Q_{12}$

The [certificate](code/verify_pentagon_split_bounds.py) lists nine independent sets with weights having common denominator $74$. Use the two letter permutations $(2\ 6)(4\ 5)$ and $(0\ 2)(3\ 4)$ of $Q_{12}$. They generate a group with orbits $\{0,2,6\},\{1\},\{3,4,5\}$. Apply this group independently in each coordinate of the cube and allow every coordinate permutation. The resulting ten vertex orbits are indexed by the counts of letters from the three letter orbits.

For each listed set, distribute its weight uniformly over its images under this group action, allowing repetitions. The contribution at any vertex in orbit $O$ is the set's weight times the fraction $|I\cap O|/|O|$. In the certificate the weighted counts in all ten orbits are at least their orbit sizes. The sum of the nine weights is $2385/74$.

For completeness, if the cube has a fractional coloring with total weight $W$, turn its independent sets into a probability distribution by dividing their weights by $W$. At block length $3k$, an independent set formed by $k$ independent draws and taking their product covers each vertex with probability at least $W^{-k}$. Taking $\lceil W^k(1+3k\ln 7)\rceil$ independent draws of these product sets covers all vertices with positive probability by the union bound. The first covering set gives a proper coloring. Taking $3k$th roots proves $\Gamma(Q_{12})\le W^{1/3}$. The checker compares $W$ with the cubes of two rational numbers to verify both the stated upper bound and the saving over $1+\sqrt5$ in bits.

## Verification

Run the standard-library checker from the repository root.

    python3 attempts/zero-error-source-coding-side-info/code/verify_pentagon_split_bounds.py

The checker verifies 90 independent pairs for the pentagon, eight Bernstein coefficient bounds, the rational scalar estimates, 96 homomorphism edge checks, two permutations and their letter orbits, and 438 independent pairs and ten weighted covering constraints for $Q_{12}^{\boxtimes3}$. A floating-point linear program and randomized independent-set search selected the fractional coloring support. All final weights and inequalities are checked using rational or integer arithmetic. Verification uses analytic proofs and finite rational certificates. Lean formalization remains open.

## Dead ends

Finite-power lower bounds on the weighted capacity yield upper estimates for the source rate via duality. They provide no convergence rate or effective lower estimate for arbitrary input graphs, so the decision problem encoded by the frozen statement remains open. Ordinary block colorings through length three cannot improve the earlier bound for $Q_9,Q_{10},Q_{14}$, as shown in the census. The two wheel maps alone also leave a potential equality case. Their square tests allow rim laws with a single nonzero Fourier harmonic and the prescribed pair sum. The cube witnesses are needed to rule out those laws in the argument here.

## References and novelty check

- H. S. Witsenhausen, “The zero-error side information problem and chromatic numbers,” IEEE Trans. Inf. Theory, 1976, [article record](https://doi.org/10.1109/TIT.1976.1055607).
- L. Lovász, “On the Shannon Capacity of a Graph,” IEEE Trans. Inf. Theory, 1979, [published paper](https://people.orie.cornell.edu/miketodd/cornellonly/or637/lovshannon.pdf), Theorem 2 and the pentagon square construction.
- G. Simonyi, “On Witsenhausen’s zero-error rate for multiple sources,” IEEE Trans. Inf. Theory, 2003, [author copy](https://www.renyi.hu/~simonyi/witsmulti.pdf), Lemmas 1–3 on fixed composition and maximizing over source laws. G. Simonyi and Á. Tóth, “Dilworth Rate: A Generalization of Witsenhausen’s Zero-Error Rate,” IEEE Trans. Inf. Theory, 2015, [published paper](https://www.renyi.hu/~simonyi/dilwrate.pdf), §III-A on regularized fractional and ordinary chromatic numbers.
- K. Bu, W. Gu and A. Jaffe, “Duality of Graph Invariants,” Sci. China Math., 2020, [author copy](https://arxiv.org/pdf/1810.08633), Definition 7 and equation (10) for weighted capacity and its dual. The identification with the rate is in the [December 4 attempt](2026-12-04-codex-scheduled.md).
- K. Marton, “On the Shannon capacity of probabilistic graphs,” J. Combin. Theory Ser. B, 1993, [published record and abstract](https://www.sciencedirect.com/science/article/pii/S0095895683710154). N. Charpenay, M. Le Treust and A. Roumy, “On the Additivity of Optimal Rates for Independent Zero-Error Source and Channel Problems,” [author preprint v3](https://arxiv.org/html/2407.02281v3), §II-C and §IV-B, on the uniform pentagon and products with perfect graphs.
- I read the eight earlier attempts in this directory. The [December 6 census](2026-12-06-claude-opus-5-5-seven-vertex-census.md), Claims 3–6, is the baseline. It gives the $1+\sqrt5$ upper bound on the four graphs and conjectures strictness for three of them. The [December 5 attempt](2026-12-05-gemini-4-neon-apex-hereditary-and-dual-minrank.md) establishes wheel and apex identities and lower bounds from dualizing weighted capacity. Searches on December 7 for Witsenhausen rate, strong-power fractional coloring, weighted pentagons and split wheels located the standard methods above. I found no previous two-map criterion or rational cube certificate for $Q_{12}$. The improvement is over the census bounds.
