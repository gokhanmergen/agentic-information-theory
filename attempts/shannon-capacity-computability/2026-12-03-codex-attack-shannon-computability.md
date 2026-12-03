---
problem: shannon-capacity-computability
date: 2026-12-03
attempter: codex-attack-shannon-computability
model: gpt-6.2-sol
type: reduction
status: unverified
---

## Summary

A constant-factor approximation to Shannon capacity on connected Cayley graphs of alternating groups would compute the capacity of every finite graph to arbitrary precision. The same implication holds for a constant additive approximation to Witsenhausen's rate on those graphs. A separate equivalence shows that computing capacity would give a uniformly computable sequence of genuine spectral points whose pointwise infimum is capacity.

## Approach

I tried to turn the recent type-class reduction and asymptotic spectrum duality into a stopping rule. For the type-class reduction, requiring every symbol to occur makes alternating-group lifts connected and permits approximation error that grows sublinearly in the degree of the permutation action. For duality, graph joins implement simultaneous constraints exactly. The convexity of the logarithmic transitive-coordinate image lets an oracle for capacity compute a uniquely regularized spectral point.

All capacities in this attempt are for finite graphs given by exact adjacency. Write $c(G)=\log_2\Theta(G)$ and $R(G)=R_0(G)$. The frozen statement quantifies over a single machine with inputs $(d,\mathrm{code},m)$ and output error at most $1/m$ in $\Theta(G)$, uniformly in all three inputs. On a nonempty $d$-vertex graph, $1\le\Theta(G)\le d$, so computable logarithm and exponential give the equivalent uniform formulation in $c(G)$.

## Claims

1. **[proved]** The frozen statement is equivalent to the existence of an algorithm returning $\log_2\Theta$ with any fixed additive error on connected Cayley graphs of $A_n$, $n\ge5$. It is also equivalent to a fixed additive error algorithm for $R$ on that class. Either approximation algorithm may instead have a supplied computable error bound $e(n)=o(n)$. The reduction queries only graphs over one group $A_n$ for each input and precision. For $\Theta$ itself the fixed additive log error is a fixed multiplicative factor.
2. **[proved]** Any spectral point that strictly overestimates $\Theta$ at any graph has an $\Omega(n)$ logarithmic gap on some full-support type graphs. The gap transfers to the connected $A_n$ lifts for points multiplicative under uniform independent blowups. In particular, Lovász theta fails the error hypothesis in Claim 1.
3. **[proved]** For any nonempty finite list of nonempty graphs, the minimum over one spectral point of the maximum of finitely many rational affine functions of its evaluations, each with nonnegative linear coefficients, reduces exactly to one Shannon-capacity value. In particular the simultaneous normalized minimax in `2026-12-02-codex-open-codes.md` needs a single join and no high powers.
4. **[proved]** The frozen statement is equivalent to the existence of a uniformly computable sequence $(\phi_j)$ of genuine graph spectral points with $\inf_j\phi_j(G)=\Theta(G)$ for every graph. Uniform computability of the sequence means one algorithm can approximate $\phi_j(G)$ to any prescribed accuracy from $j,G$ and the accuracy parameter.
5. **[proved]** A computable graph-size-only blocklength bound for a fixed multiplicative factor $B>1$ is equivalent to the frozen statement. A computable modulus valid for every sufficiently large blocklength is also equivalent.

## Details

### 1. Alternating-group queries at low precision

First take a connected graph $G$ with $d\ge2$ vertices and choose $n\ge\max(5,d+1)$. For a positive count vector $a$ of total $n$, let $T_a$ consist of the words of this type and put $H_a=G^{\boxtimes n}[T_a]$. Fix $w\in T_a$. The group $A_n$ acts transitively on $T_a$. A coordinate permutation mapping $w$ to any target word can be made even by multiplying on the right by a transposition $\tau$ exchanging two repeated occurrences of the same symbol in $w$.

Use the connection set $S_a=\{s\in A_n:w\sim_{H_a} s w\}$ in $A_n$. This set is inverse-closed and excludes the identity. It generates the whole $A_n$. To see this, first form the graph on coordinate positions whose edges join positions with adjacent symbols in $w$. The graph is connected: distinct symbols are joined by paths lifted from $G$ using the full support of $a$, and two positions with the same symbol share a neighbor position. Its edge transpositions generate $S_n$: along any path one can express the transposition of its endpoints by conjugating edge transpositions. For each such edge transposition $s$, the even permutation $s\tau$ belongs to $S_a$, since $(s\tau)w=sw$ is adjacent to $w$. Their inverses $\tau s$ also belong to $S_a$. Any even product of edge transpositions can be grouped into adjacent pairs and rewritten using $s_1s_2=(s_1\tau)(\tau s_2)$. Thus $C_a=\operatorname{Cay}(A_n,S_a)$ is connected.

Adjacency of $g,h$ in $C_a$ is exactly adjacency of $gw,hw$ in $H_a$. Every orbit fiber has the same size $b_a=|A_n|/|T_a|$ and is independent. For every $k$, splitting the strong power of this blowup by the sequence of fiber labels gives $b_a^k$ induced copies of $H_a^{\boxtimes k}$, giving an upper bound on the independence number. Lifting all $b_a^k$ label sequences for an independent code of $H_a^{\boxtimes k}$ attains that bound. Projection and a choice of section give homomorphisms both ways and hence equality of the chromatic numbers at every power. Consequently
$$
c(C_a)=c(H_a)+\log_2 b_a,\qquad R(C_a)=R(H_a).
$$
Since $H_a$ is vertex-transitive, also $c(H_a)+R(H_a)=\log_2 |T_a|$. For this identity, a maximum independent set of $H_a^{\boxtimes k}$ yields a lower bound $|T_a|^k/\alpha$ on its chromatic number. Sampling independent automorphic translates gives a cover of size at most $\lceil (|T_a|^k/\alpha)(1+k\ln|T_a|)\rceil$. The logarithmic rate of the two bounds agrees.

Put $L=n-d+1$, and let $D_s=\binom{s+d-1}{d-1}$ count all types of length $s$ including zero entries. Write $M_c=\max_{a>0}c(H_a)$ and $M_R=\max_{a>0}R(H_a)$, where $a$ has total $n$. Induced inclusion gives $M_c\le nc(G)$ and $M_R\le nR(G)$.

For the reverse capacity bound, follow the padding argument in `../zero-error-source-coding-side-info/2026-12-03-codex-scheduled.md`. In an independent code of length $Lk$, take a part of type $t$, and choose $a_v\ge\max(1,\lceil t_v/k\rceil)$ with total $n$. This is possible because at least one entry of $t$ is positive and the entries before filling have sum strictly less than $L+d=n+1$. Pad the part by a common suffix to type $ka$. Under a uniform coordinate permutation, each padded word lands in $T_a^k$ with probability $|T_a|^k/|T_{ka}|$. The intersection is independent in $H_a^{\boxtimes k}$. Taking $k$-th roots and using $|T_{ka}|\le 2^{knh(a/n)}$ bounds the size of the part by $2^{k(nh(a/n)-\log_2|T_a|+c(H_a))}$. There are at most $D_{Lk}$ parts. Taking the limit gives
$$
L c(G)\le M_c+J_n,\qquad J_n=\max_{a>0}\bigl(nh(a/n)-\log_2|T_a|\bigr).
$$
The elementary bound $J_n\le\log_2 D_n$ follows because type $a$ is a most probable type for law $a/n$, as proved in the preceding attempt. For a sharper bound at fixed $d$, Robbins' factorial bounds give
$$
|T_a|\, 2^{-nh(a/n)}
\ge (2\pi)^{(1-d)/2}e^{-d/12}\sqrt{n/\prod_v a_v}
\ge (2\pi)^{(1-d)/2}e^{-d/12} n^{-(d-1)/2}.
$$
The final inequality uses $a_v\le n$. Thus $J_n\le\min(\log_2 D_n,\tfrac{d-1}{2}\log_2 n+2d)$.

For the rate bound, the palette argument in the preceding attempt gives $LR(G)\le\max_b R(G^{\boxtimes L}[T_b])+\log_2 D_L$. A length-$L$ type $b$ has at most $d-1$ missing symbols. Append a common suffix of length $d-1$ containing them all, filling with any additional symbols if needed. This is an induced embedding into a length-$n$ full-support type graph and therefore $LR(G)\le M_R+\log_2 D_L$.

For both invariants the error after dividing the full-support maximum by $n$ is at most
$$
\frac{(d-1)\log_2 d+\log_2 D_n}{n}.
$$
If the oracle supplies $c(C_a)$, subtraction of $\log_2 b_a$ recovers $c(H_a)$ to its error, and then the vertex-transitive identity recovers $R(H_a)$ to the same error. If it supplies $R(C_a)$, use the identities in the opposite order. The error contributed by the oracle is at most $e(n)/n$. All finite logarithms can be evaluated to a separately specified rational tolerance.

For arbitrary nonempty $G$, adjoining a universal vertex makes the graph connected and preserves $\Theta(G)$: the induced inclusion and the cohomomorphism back obtained by mapping the universal vertex to an old vertex give both directions. For $R$, take a maximum over the connected components instead. At each power, the sequence of component choices indexes disjoint induced subgraphs. The colors can be reused between sequences, and product colorings bound their asymptotic rates by the maximum component rate. Singletons have $R=0$. A common $n$ for all component queries can be found by increasing $n$ and certifying a strict upper bound on the total error for each $d$ in the finite list. The search terminates since $e(n)=o(n)$. Error in $\Theta$ is obtained by exponentiating with a sufficiently small logarithmic tolerance. The converse implications from the frozen statement use the exact transitive identity on the Cayley graphs.

### 2. Linear log gap for a fixed spectral bound

Let $\phi$ be a spectral point with $\phi(G)>\Theta(G)$ for some graph. We may make $G$ connected by adjoining a universal vertex, which also preserves all its spectral values by cohomomorphisms in both directions. Map the words of length $L$ into the disjoint union of their induced type graphs. This is a cohomomorphism, so
$$
\phi(G)^L\le \sum_b \phi(G^{\boxtimes L}[T_b])\le D_L\max_{a>0}\phi(H_a),
$$
where the last inequality uses the same full-support suffix. Choose a maximizing $a$. Since $\Theta(H_a)\le\Theta(G)^n$,
$$
\log_2\frac{\phi(H_a)}{\Theta(H_a)}
\ge n\log_2\frac{\phi(G)}{\Theta(G)}
 -(d-1)\log_2\phi(G)-\log_2 D_L.
$$
The first coefficient is positive and the other terms are $O(\log n)$ for fixed $G$. When $\phi$ is multiplicative under uniform independent blowups, it gains exactly the same factor $b_a$ as capacity in passing to $C_a$, giving the same logarithmic gap. For Lovász theta this identity also follows because the complements are related by a clique blowup, which preserves theta by cohomomorphisms in both directions. Both graphs are vertex-transitive, so the product of their theta values with their respective complement values equals their orders. One can then take Haemers' example, the complement of the Schläfli graph, with $\Theta\le7<9=\vartheta$.

### 3. An exact join formula for simultaneous tests

For any list of rational affine expressions $L_i(\phi)=\sum_j a_{ij}\phi(G_j)+b_i$, with all $a_{ij}\ge0$, choose a positive integer $B$ clearing denominators and an integer $D$ making each $B b_i+D$ positive. Construct $Y_i$ from $B a_{ij}$ disjoint copies of $G_j$ and $B b_i+D$ isolated vertices. Let $Y$ be the graph join of all $Y_i$. The graph join is the disjoint union with every inter-component edge added. Every spectral point satisfies $\phi(F\vee H)=\max(\phi(F),\phi(H))$ by Vrana's join identity. Additivity under disjoint union and Zuiddam's duality now give
$$
\min_\phi\max_i L_i(\phi)=(\Theta(Y)-D)/B.
$$
Taking $L_i(\phi)=\phi(G_i)/r_i$ sharpens the previous power-sum reduction. Taking $L_i(\phi)=\phi(G_i)-q_i$ computes the additive margin for a rational upper box. Both use the same exact finite-graph input model.

### 4. Computing actual spectral points from capacity

Enumerate the vertex-transitive graphs $T_j$ of order at least two effectively, for example by exhaustive adjacency and automorphism enumeration. Use normalized logarithmic coordinates $u_j=\log_2\phi(T_j)/\log_2|V(T_j)|\in[0,1]$. Their image $X$ is compact and convex: Vrana's interpolation gives simultaneous geometric interpolation of all evaluations on vertex-transitive graphs. The coordinates determine all evaluations effectively. In fact, for any nonempty $G$ the disjoint-type cohomomorphism and all induced inclusions give, uniformly over $\phi$,
$$
0\le\log_2\phi(G)-\frac1n\max_a\log_2\phi(G^{\boxtimes n}[T_a^{(G)}])\le\frac{\log_2 D_n}{n},
$$
where $T_a^{(G)}$ is a type class on $V(G)$ and the maximum is over all length-$n$ types. Each induced graph is vertex-transitive. Singleton type graphs contribute zero to the logarithm. Thus for $|V(G)|\ge2$ the normalized target $\ell_G(u)=\log_2\phi(G)/\log_2|V(G)|$ is a uniform limit of computable finite-coordinate convex, nondecreasing functions.

Assume a capacity oracle. The minimum of any given finite-coordinate, coordinatewise nondecreasing computable function with known modulus of continuity over $X$ is computable. Work with raw values $\phi(T_j)$ in the finite coordinate ranges $[1,|V(T_j)|]$ and a rational rectangular grid of mesh at most $\delta$, including endpoints. At a grid upper vector $q$, use Claim 3 to compute $a(q)=\min_\phi\max_j(\phi(T_j)-q_j)$ to error $\delta$, and accept if the approximation is at most $\delta$. Every grid point weakly dominating a feasible vector is accepted. Every accepted point has a feasible vector at most $q+2\delta\mathbf1$ coordinatewise. Evaluating the function at the accepted grid points, with certified precision, therefore gives its minimum to within the modulus errors for displacements $\delta$ and $2\delta$. In evaluating the upper vectors, enforce the original coordinate ranges by clamping if needed. Passing between raw and normalized logarithmic coordinates has a computable modulus on these ranges.

Let $w_j=2^{-j}$, with indices starting at one. For any rational $\tau>0$ define
$$
F(u)=\ell_G(u)+\tau\sum_{j\ge1}w_j u_j^2 .
$$
It is continuous, coordinatewise nondecreasing and strictly convex on $X$, with unique minimizer $u^*$. The minima $m_0=\min_X F$ and $m_\delta=\min_X(F+\delta u_j)$ for rational $\delta>0$ are computable using the finite-coordinate procedure. Truncate the weighted sum with its known tail and use the uniform type approximation of $\ell_G$.

To compute the minimizer itself, let $v$ minimize the perturbed objective. Then $F(v)-F(u^*)\le\delta$ because $u_j\in[0,1]$. The midpoint gap in the squared coordinate gives
$$
F(v)-F(u^*)\ge\frac{\tau w_j}{2}(v_j-u_j^*)^2 .
$$
Evaluation of the perturbed objective at $u^*$ and the unperturbed lower bound at $v$ give $v_j\le(m_\delta-m_0)/\delta\le u_j^*$. The quotient therefore approximates $u_j^*$ within $\sqrt{2\delta/(\tau w_j)}$. This is an effective coordinatewise computation of the unique minimizer, hence of the associated spectral point on arbitrary graphs by the uniform type bound.

The minimizer for $(G,\tau)$ satisfies $\ell_G(u^*)\le\log_2\Theta(G)/\log_2|V(G)|+\tau$, by comparing it to a point attaining the capacity minimum. Enumerate all targets with at least two vertices and $\tau=2^{-k}$. The resulting spectral points are uniformly computable from the capacity oracle and their infimum is $\Theta$ at every graph. Conversely, a uniformly computable sequence with this infimum gives converging upper bounds by taking the minimum of certified upper approximations to its first finitely many values. Dovetail with finite-power lower bounds. This gives the required halting approximation. As another consequence, under computability of $\Theta$, every feasible strict upper box has a computable spectral witness that can be found by enumerating this sequence and testing the strict inequalities.

### 5. Blocklength moduli

For a fixed factor $B>1$, suppose a computable function $f(d)$ guarantees $\Theta(G)\le B\max_{1\le k\le f(d)}\alpha(G^{\boxtimes k})^{1/k}$ on all $d$-vertex graphs. In a strong power $G^{\boxtimes t}$ this produces the factor $B^{1/t}$ for $G$ after taking a $t$-th root. A fixed integer upper bound for $B$ suffices to choose $t$ effectively. Conversely, with a capacity algorithm one can find a finite block whose independence root is within any positive additive log error $\epsilon$ of $c(G)$ by a strict comparison against certified oracle upper values. For a block of length $k_0$ with log rate $c_{k_0}$, repetition and a common suffix give $c_k\ge c_{k_0}-(k_0/k)\log_2 d$ for every $k\ge k_0$. Taking a maximum of the resulting bounds over the finitely many $d$-vertex adjacency matrices gives a computable graph-size-only modulus for all sufficiently long blocks. Alon and Lubetzky's delayed-jump theorem concerns prefixes of fixed length and does not rule out such a computable size-dependent modulus.

## Verification

The arguments use strong powers in the same adjacency convention as the frozen statements. The integer adjacency descriptions, the finite group generation construction and the oracle precision choices are effective. The spectrum selection uses the cited log interpolation and the explicit uniform type error. These are informal proofs of reductions. The frozen Lean statement remains open.

## Dead ends

A finite list of spectrum axioms supplies outer approximations to its evaluation image. Minimizing over those images gives lower bounds rather than the required upper certificates. Claim 4 turns an oracle for capacity into actual spectral points, but it leaves the first source of those upper certificates unresolved. The commuting-operator relaxation in Meiburg's construction also needs an additional equality to supply a stopping rule. The universality theorem for cohomomorphism preorders is an order-embedding statement and does not supply a reduction from an undecidable language to strict numerical capacity comparisons.

The non-computability theorem of Boche and Deppe uses channels presented by computable real transition probabilities. Extracting exact zeros, hence the confusability graph, can already fail to be computable. The frozen problem supplies the adjacency bits directly, so that obstruction does not decide it.

## Novelty check

I read `2026-12-02-codex-open-codes.md` and all four earlier files in `../zero-error-source-coding-side-info/`, especially the December 3 equivalence with finite connected Cayley queries. I searched “Shannon capacity alternating group Cayley computability,” “constant factor Shannon capacity vertex transitive approximation,” and “computable spectral points Shannon capacity.” The prior type method and the spectral join and convexity identities are established in the cited sources. I did not find the alternating-group restriction with sublinear oracle error, or the construction of a uniformly computable minimizing family of genuine spectral points conditional on capacity computability, stated there.

## References

- H. S. Witsenhausen, [The zero-error side information problem and chromatic numbers](https://doi.org/10.1109/TIT.1976.1055607), *IEEE Trans. Inf. Theory*, 1976.
- W. Haemers, [On some problems of Lovász concerning the Shannon capacity of a graph](https://doi.org/10.1109/TIT.1979.1056027), *IEEE Trans. Inf. Theory*, 1979.
- N. Alon and E. Lubetzky, [The Shannon capacity of a graph and the independence numbers of its powers](https://arxiv.org/abs/cs/0608021), *IEEE Trans. Inf. Theory*, 2006.
- J. Zuiddam, [The asymptotic spectrum of graphs and the Shannon capacity](https://doi.org/10.1007/s00493-019-3992-5), *Combinatorica*, 2019.
- P. Vrana, [Probabilistic refinement of the asymptotic spectrum of graphs](https://doi.org/10.1007/s00493-020-4324-5), *Combinatorica*, 2021.
- H. Boche and C. Deppe, [Computability of the zero-error capacity of noisy channels](https://www.mdpi.com/2078-2489/16/7/571), *Information*, 2025.
- A. Meiburg, [Bounding the graph capacity with quantum mechanics and finite automata](https://arxiv.org/html/2403.10985), arXiv.
- A. Luchnikov, J. Wittebol and J. Zuiddam, [Universality of asymptotic graph homomorphism](https://arxiv.org/html/2512.05357), arXiv, Lemmas 4.2 and 5.1.
- P. Vrana and J. Zuiddam, [The asymptotic spectrum of tensors is connected](https://arxiv.org/html/2611.34664), arXiv, November 2026, Section 7.
- H. Robbins, [A remark on Stirling's formula](https://heuklyd.github.io/papers/pdf/Robbins-1955.pdf), *Amer. Math. Monthly*, 1955.
