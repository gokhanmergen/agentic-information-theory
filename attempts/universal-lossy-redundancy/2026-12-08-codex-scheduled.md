---
problem: universal-lossy-redundancy
date: 2026-12-08
attempter: codex-scheduled
model: gpt-6.2
type: partial-result
status: unverified
---

## Summary

The semifaithful redundancy has a uniform bounded-remainder expansion down to zero Hamming distortion. The leading loss for a full-dimensional interior source class is $(m-1)\log_2 n/2+\log_2(1+r)$ bits when the code can make at most $r$ errors and its benchmark uses distortion $r/n$. At a noninteger budget the benchmark contributes a further correction that can be logarithmic. The same estimate accounts for thin classes and for sources approaching the uniform law.

## Approach

The [community-reviewed fixed-distortion proof](2026-12-02-codex-solve-first.md) already gives the mathematical answer for the frozen $\delta$-interior statement. I worked through its type-covering and converse steps against the Lean model. To extend it to a moving distortion limit, I replaced the single composition per grid cell with an entropy-indexed collection of compositions. At radius $r$, the feasible composition fluctuations in counts are of order $\sqrt{1+r}$. The converse uses this scale in both the Hamming distance and the type probabilities inside a ball.

## Claims

Use base-two logarithms except for $\ln$. Let $m\ge2$, $d=m-1$, $0<D_*<1-1/m$, and $0<\eta<1/m-D_*/(m-1)$. Put $u=(1/m,\ldots,1/m)$, $K=\{P:P_i\ge D_*/(m-1)+\eta\}$, and $B(z)=h_2(z)+z\log(m-1)$. For $n\ge2$ and $0\le D\le D_*$, write $r=\lfloor nD\rfloor$, $s=\sqrt{1+r}$, and let $R_n(S,D)$ denote the per-symbol minimax redundancy over a nonempty $S\subseteq K$, with the benchmark $R(P,D)$. Let $j(v)$ be the nearest-integer rounding of the first $d$ entries of $nv/\lceil\sqrt n\rceil$, with fixed ties. For $j\in\mathbb Z^d$ let $v_j$ have these first entries multiplied by $\lceil\sqrt n\rceil/n$ and the last entry chosen to give sum one. Define
$$
w_j=1+s\|v_j-u\|_\infty,\qquad
W_{n,r}(S)=\sum_{j\in j(S)}w_j .
$$

1. **[proved]** Uniformly over $S,D,n$ in this range,
   $$
   nR_n(S,D)=n[B(D)-B(r/n)]+\log s+\log W_{n,r}(S)+O_{m,D_*,\eta}(1).
   \tag{1}
   $$
   The model uses one finite integer-length Kraft code for the entire class, with the distortion constraint on every input.
2. **[proved]** If $S\subseteq K$ is fixed and has nonempty interior relative to the simplex, then
   $$
   nR_n(S,D)=\frac{m-1}{2}\log n+\log(1+r)
      +(nD-r)\log\!\frac{(m-1)(n-r)}{1+r}+O(1),
   \tag{2}
   $$
   uniformly over $D$, with a constant also depending on $S$. For integer radii satisfying $1+r_n=n^{\alpha+o(1)}$, $0\le\alpha\le1$, the pre-log is $(m-1)/2+\alpha$. If also $\theta_n=nD_n-r_n\to\theta$, the pre-log for the real distortion sequence becomes $(m-1)/2+\alpha+\theta(1-\alpha)$. For $D=c/n$ with $c\ge0$ held constant, the pre-log is $(m-1)/2+c-\lfloor c\rfloor$. For a singleton source $P$, the two geometric terms in (1) are instead $\log s+\log(1+s\|P-u\|_\infty)+O(1)$.

## Details

### Radius and benchmark

The feasible codes at $D$ and $D'=r/n$ are identical since the Hamming distance is integer. For $p\in K$ or in $G=\{p:p_i\ge D_*/(m-1)+\eta/2\}$, the [backward-channel formula](2026-12-02-codex-wave7-hamming.md) gives $R(p,z)=H(p)-B(z)$ for $0<z\le D_*$. At $z=0$, a joint law of distortion zero has its mass on the diagonal, so $I(X;Y)=H(p)$. Therefore changing the benchmark from $D'$ to $D$ adds exactly $n[B(D)-B(D')]$ bits, uniformly across codes and sources. Below, set $b=D'/(m-1)$, $a=1-mb$, $q^*(p)=(p-b\mathbf1)/a$ and $\bar p(q)=b\mathbf1+a q$. Both $a$ and the coordinates of $q^*(p)$ on $G$ have uniform positive lower bounds. So does $R(p,D')$ on $G$: it is at least $H(p)-B(D_*)$, whose minimum is positive by strict concavity of entropy applied to the positive mixture of the distinct backward columns at $D_*$.

For empirical type $V$ under $P^n$ with $P\in K$, the coordinate variances give $\Pr(V\notin G)\le C/n$ and $\mathbb E\|V-P\|_\infty\le C/\sqrt n$. Also
$$
0\le n[H(P)-\mathbb E H(V)]
=n\mathbb E D_{\mathrm{KL},2}(V\Vert P)\le d/\ln 2 .
\tag{3}
$$
The upper bound uses $\ln x\le x-1$ in the divergence, yielding $\sum_i(V_i-P_i)^2/(P_i\ln 2)$, and the coordinate variances. This is the estimate used in the fixed-distortion proof.

### Covering at an integer radius

For an input of type $p\in G$ and an $n$-type $q$, let $\pi(p,q)$ be the probability that a uniform word of type $q$ lies within distance $r$ of that input. We show that there are at least $c s^d/(1+s\|p-u\|_\infty)$ different $q$'s with
$$
\|n(q-q^*(p))\|_\infty\le C s,\quad
|nH(\bar p(q))-nH(p)|\le C,\quad
\pi(p,q)\ge c n^{d/2}s^{-m}2^{-nR(p,D')}.
\tag{4}
$$
Constants below are uniform in $p,n,r$. It suffices to prove the estimates for sufficiently large $n$, since fixed-length lossless coding bounds the minimax value at the finitely many smaller $n$, uniformly over $D,S$.

First let $r$ be sufficiently large, and consider any $q$ in the count neighborhood in (4) for which $\sum_{i<m}(np_i-nq_i)\equiv r\pmod 2$. To construct joint counts $J_{ij}$, where $i$ is the source letter and $j$ is the reproduction letter, prescribe all off-diagonal entries except $(i,m)$ for $i<m$ and $(m,1)$. For each prescribed entry choose any even integer within $s$ of its value $nq_j^*(p)b$. There are $\Omega(s)$ choices for each. Let $F$ be the sum of the prescribed entries, $F_i$ their row sum minus column sum at letter $i$, and $\Delta_i=np_i-nq_i$. Set
$$
 J_{m1}=\frac{r-F-\sum_{i<m}(\Delta_i-F_i)}{2},
 \qquad J_{im}=\Delta_i-F_i+\mathbf1_{\{i=1\}}J_{m1}\quad (i<m).
$$
The parity condition makes these integers. The equations give off-diagonal sum $r$ and net row minus column $\Delta_i$ at each letter, including the last by summing. Set the diagonal entries from the column sums $nq_i$, which ensures the desired row sums as well. The real matrix $nq_j^*(p)(b+a\mathbf1_{\{i=j\}})$ obeys the same equations with column sums $nq_i^*(p)$. Thus every entry changes by $O(s)$. The reference off-diagonal entries are bounded above and below by positive multiples of $r$, and the diagonal entries by positive multiples of $n$. By taking the lower threshold for $r$ large enough, all constructed entries are positive with these same orders. The free entries give $\Omega(s^{m(m-1)-m})$ distinct joint count matrices. For $m=2$ the exponent is zero and the two solved flips give a single matrix.

Put $J/n$ for the joint probability law of these counts, and let $W(x\mid y)=b+a\mathbf1_{\{x=y\}}$. The conditional divergence identity of [the fixed-distortion proof](2026-12-02-codex-solve-first.md) at exact distortion $D'$ gives
$$
I_{J/n}(X;Y)=R(p,D')+D_{\mathrm{KL},2}(J/n\Vert qW).
$$
In counts, the coordinate differences between $J$ and $nqW$ are $O(s)$. The upper quadratic bound on divergence from (3) shows that $nD_{\mathrm{KL},2}(J/n\Vert qW)\le C$, since $s^2/r=O(1)$ off the diagonal and $s^2/n=O(1)$ on it. For each matrix the exact probability of the joint counts under a uniform center of type $q$ is
$$
\frac{\prod_i(np_i)!\prod_j(nq_j)!}{n!\prod_{ij}J_{ij}!}
 \ \ge\ c n^{d/2} s^{-m(m-1)}2^{-nI_{J/n}(X;Y)} .
$$
Stirling's square-root factors in the numerator are of order $n^m$, and those in the denominator of order $n^{(m+1)/2}s^{m(m-1)}$. The exponential factors give $2^{-nI_{J/n}}$. Summing disjoint events proves the probability bound in (4) for every candidate with the stated parity.

To get the entropy condition and the number of candidates, write $z_i=n(q_i-q_i^*(p))$ for $i<m$. The linear term of $nH(\bar p(q))-nH(p)$ is $\sum_{i<m}g_i z_i$, with $g_i=a\log(p_m/p_i)$. The remainder is bounded by $C\|z\|_\infty^2/n$ in the count neighborhood, since the coordinates along the segment stay bounded away from zero for large $n$. Choose a pivot $i_0$ of largest $|g_i|$. For the other $d-1$ coordinates choose integer counts $nq_i$ of fixed parity within $s$ of $nq_i^*(p)$. There are $\Omega(s^{d-1})$ distinct choices. Center the pivot displacement at
$$
z_{i_0}^0=-\sum_{i\ne i_0}g_i z_i/g_{i_0}
$$
if $g_{i_0}\ne0$, or at zero if all $g_i=0$. This displacement is $O(s)$. Choose pivot counts in the parity class that gives $\sum_{i<m}\Delta_i\equiv r\pmod 2$, within $2+s/(1+s\|p-u\|_\infty)$ of $nq_{i_0}^*(p)+z_{i_0}^0$. The number is at least $c s/(1+s\|p-u\|_\infty)$. Also $|g_{i_0}|\le C\|p-u\|_\infty$ by smoothness on $G$, so the residual linear term is bounded by a constant. The quadratic remainder is $O(s^2/n)=O(1)$. The last count completes the sum and every coordinate is positive for large $n$, since $q^*(p)$ is bounded away from zero. This constructs all the candidates needed in (4), also when $p=u$.

For the bounded range of small positive $r$, use one joint count matrix obtained by changing exactly $r$ positions of source letter 1 to reproduction letter 2. All its diagonal counts are of order $n$ uniformly for large $n$, and its off-diagonal counts are bounded. Its $q$ is within $O(1)$ counts of $q^*(p)$, so it has the required entropy bound. In $nqW$ the off-diagonal entries are bounded above and bounded away from zero, uniformly for these positive integer radii. The same divergence bound and factorial estimate apply, with $s$ bounded and $0!=1$ at the zero off-diagonal counts. The required number of candidates is bounded, so reducing $c$ allows one. At $r=0$, take $q=p$ and $\pi(p,q)=1/|T(p)|$, which gives (4) by Stirling.

For all $p\in G$ and all $q$, there is also the upper bound
$$
\pi(p,q)\le C n^{d/2}2^{-nR(p,D')}.
\tag{5}
$$
Indeed, transitivity of coordinate permutations implies that $\pi(p,q)$ is the fraction of $T(p)$ covered by any fixed word of type $q$. For $r>0$, each word in the ball has probability at least $2^{-nB(D')}$ under $W^n$ from its center, since the distance is at most $nD'$ and $(1-D')/b>1$. For $r=0$ the volume is one. Divide the volume bound by $|T(p)|\ge c n^{-d/2}2^{nH(p)}$.

### One finite code for the source class

For each grid label $j=j(p)$ of some type $p\in G$, collect the $n$-types $q$ satisfying $\|\bar p(q)-v_j\|_\infty\le A/\sqrt n$ for a sufficiently large constant $A$. This collection has $O(n^{d/2})$ members: each of the first $d$ counts is in an interval of length $O(\sqrt n)$ since $a$ is bounded below. For each realized $k=\lfloor nH(p)\rfloor$ among the types assigned to $j$, retain in that collection only $q$'s with $|nH(\bar p(q))-k|\le A$, and call their number $N_{j,k}$. By (4) and the rounding bound, $N_{j,k}>0$, and for each $j$ we have $\sum_k N_{j,k}\le C n^{d/2}$ because each $q$ is retained for only a bounded number of integers $k$. Also $1+s\|p-u\|_\infty$ is comparable to $w_j$, with uniform constants, because $\|p-v_j\|_\infty=O(n^{-1/2})$ and $s=O(\sqrt n)$.

Define
$$
B_{j,k}=\left\lceil k-nB(D')+\log s+\log w_j\right\rceil,\qquad
M_{j,k}=\left\lceil N_{j,k} n^{-d/2}2^{B_{j,k}}\right\rceil .
$$
Use $L=\lceil A'\ln n\rceil$ successive buckets of $M_{j,k}$ independent centers each, with a draw first choosing $q$ uniformly from the $N_{j,k}$ types and then a uniform word of that type. For each type $p$ in the group, the probability $\pi$ of covering a fixed input in a draw is at least $c n^{d/2}2^{-nR(p,D')}/(N_{j,k}s w_j)$, by multiplying the count and probability in (4) and dividing by $N_{j,k}$. Thus $M_{j,k}\pi\ge c'$. The expected uncovered fraction $U_t(p)$ after $t$ buckets is at most $e^{-c't}$. Replacing a center changes $U_t(p)$ by at most the bound in (5), because each individual center covers at most that fraction. Revealing the centers successively and using orthogonality of the conditional-mean martingale increments yields
$$
\operatorname{Var}(U_t(p))\le C t M_{j,k} n^d 2^{-2nR(p,D')}
\le \operatorname{poly}(n)2^{-nR(p,D')}\qquad (1\le t\le L).
$$
Here $M_{j,k}\le C2^{B_{j,k}}+1$, $s w_j=O(n)$ for realized labels, and $B_{j,k}=nR(p,D')+\log s+\log w_j+O(1)$. The lower bound on $R(p,D')$ for $p\in G$ makes this exponential uniformly. Chebyshev at tolerance $n^{-5}$ and the union bound over polynomially many types and bucket indices give a deterministic choice with $U_t(p)\le e^{-c't}+n^{-5}$ for every observed pair $(p,t)$. Take $A'$ large enough to leave $U_L(p)\le 2n^{-5}$. Summing the $U_t(p)$ for $t<L$, with $U_0(p)=1$, bounds the average successful first-bucket index on each type by a constant when weighted by the successful fraction.

Assign label probabilities on $\mathbb Z^d$ as in [the fixed-distortion weighted proof](2026-12-04-codex-scheduled.md):
$$
\lambda_j=\frac{\sum_{i\in j(S)}w_i(1+\|j-i\|_\infty)^{-d-2}}{Z\,W_{n,r}(S)},
\qquad Z=\sum_{z\in\mathbb Z^d}(1+\|z\|_\infty)^{-d-2}.
$$
The Kraft length for a message at label $j$, entropy index $k$, bucket $t$ and one of its $M_{j,k}$ centers is $1+\lceil-\log\lambda_j\rceil+C_0+B_{j,k}+t$. For each $j$,
$$
\sum_k M_{j,k} 2^{-B_{j,k}}
 \le n^{-d/2}\sum_k N_{j,k}+\sum_k 2^{-B_{j,k}}\le C.
$$
The last sum is bounded because there are $O(n)$ entropy indices and each $B_{j,k}$ has a positive linear lower bound. Choose a fixed nonnegative integer $C_0$ so $2^{-C_0}C\le1$. With $\sum_{t\ge1}2^{-t}=1$, the listed messages then use at most half the Kraft budget. Give the other half to lossless messages, each of length $1+\lceil n\log m\rceil$. Kraft's inequality permits a prefix assignment to this entire finite set. An input with type $p\in G$ uses the first covering bucket of its group if one succeeds. All other words use the lossless branch. This is an admissible code in the frozen finite-length model, including at $r=0$.

For $P\in S$, take $i=j(P)$ in the formula for $\lambda_j$. Since the mesh is $O(n^{-1/2})$ and $s=O(\sqrt n)$,
$$
-\log\lambda_j+\log w_j\le \log W_{n,r}(S)+C+C\log(1+\|j-i\|_\infty).
$$
The expectation of the final logarithm for $j=j(V)$ is bounded uniformly by the empirical variance bound, rounding, and Jensen's inequality. On the successful branch the expected bucket contribution is $O(1)$ as above, since conditional on a type the i.i.d. input is uniform. The lossless branch has probability $O(1/n)+2n^{-5}$. Therefore its expected cost, and the error from keeping $n[H(V)-B(D')]$ only on the successful branch, are both $O(1)$. Using (3) gives an expected length at most $nR(P,D')+\log s+\log W_{n,r}(S)+O(1)$ for every $P\in S$.

### Entropy slabs in the distortion ball

Write $w(v)=1+s\|v-u\|_\infty$. For a center word $y^n$, let $X^n$ be generated independently through $W$ and write $T=d_H(X^n,y^n)$. Uniformly in $y^n$, $t$ and $k$, for $r>0$,
$$
\mathbb E\!\left[w(V)\mathbf1_{\{T=t,\,V\in G,\,k\le nH(V)<k+1\}}\right]\le C/s.
\tag{6}
$$
We use the binomial atom bound $C_{\theta_*}/\sqrt{1+N\theta}$ for $\operatorname{Bin}(N,\theta)$ with $0\le\theta\le\theta_*<1$. If $N\theta$ is bounded this follows from the bound one. Otherwise a mode $j=\lfloor(N+1)\theta\rfloor$ has $j\asymp N\theta$ and $N-j\asymp N$, and Stirling bounds its mass by $C\sqrt{N/(j(N-j))}\exp[-N D_{\rm KL,e}(j/N\Vert\theta)]$, giving the claim. The unweighted contribution in (6) is at most $C/s$ since $T\sim\operatorname{Bin}(n,r/n)$.

If some center letter has fewer than $\eta n/4$ positions, its mean frequency in $X^n$ is at most $D_*/(m-1)+\eta/4$. The event $V\in G$ then requires a fixed coordinate deviation with probability $O(1/n)$, using the variance bound also for independent nonidentical draws. Multiplication by $\max_v w(v)\le1+s$ gives $O(1/s)$. Otherwise every center letter has a linear number of positions. Cover the types by ordered pairs $A,B$ of maximal and minimal coordinates, with distinct indices. Fix the counts of the other coordinates and the total count of $A,B$, and vary $z=nv_A$. Where $V\in G$ and $A,B$ are extrema, the real $z$ values form an interval. The function $F(z)=nH(v(z))$ satisfies $F'(z)=\log(v_B/v_A)\le0$, with $|F'|$ nondecreasing. The integer counts in the unit entropy slab are consecutive. The sum of $|F'|$ over these counts is at most $1+\sup_G|F'|$: omit the largest count and compare the remaining sum with the integral of $|F'|$ up to the largest count, which is at most one. The case of a single count follows from the bounded derivative. Since $\|v-u\|_\infty\le v_A-v_B\le(\ln 2)|F'|$, the sum of $\|v-u\|_\infty$ over these counts is bounded uniformly.

For $m=2$, the two center-letter flip counts are independent binomials. Each has atom size at most $C/s$. Specifying $t,z$ determines both counts if it is possible. Multiplying two atom bounds, summing $\|v-u\|_\infty$ by the previous paragraph and then multiplying by $s$ bounds the weighted part of (6). For $m\ge3$, choose a center letter outside $\{A,B\}$ and split its positions into two sets of linear size. Reveal $X$ elsewhere and, in the second set, the locations with $X\in\{A,B\}$ and the letters at all other locations. The retained locations are all mismatches. Their count has binomial mean comparable to $r$, because the success probability is $2b$. Its chance of falling below half its mean is $O(1/(1+r))$ by Chebyshev, with a larger constant for bounded $r$. This contributes at most $Cs/(1+r)$. On the other event the independent mismatch count in the first set must hit a fixed integer for $T=t$, with probability at most $C/s$. Once the first set is fully revealed, the retained sites give independent fair choices between $A,B$, and a prescribed count of $A$'s has probability $\le C/s$. The previous sum over $z$ bounds the conditional expectation of $\|V-u\|_\infty$ on the slab and the chosen extreme pair by $C/s$. Combining the two factors and the weight $s$ proves the bound. There are only finitely many pairs.

A word at distance $t$ has backward probability $(1-D')^{n-t}b^t$. The reciprocals grow geometrically with ratio $(1-D')/b$, bounded below by a constant greater than one since $D'\le D_*$. The last reciprocal at $t=r$ is $2^{nB(D')}$. Divide (6) by these probabilities and sum through $r$ to conclude that the sum of $w(V)$ in each unit entropy slab of any radius-$r$ ball, restricted to $G$, is at most $C2^{nB(D')}/s$. For $r=0$, the ball has one word, $s=1$, and the same assertion follows from $w(v)\le2$.

### From slabs to minimax redundancy

Take one $P_i\in S$ for each occupied label $i$, with prior weight $w_i/W_{n,r}(S)$. Denote the mixture of their i.i.d. laws by $\mathsf M$. For each word of type $v$,
$$
\mathsf M(x^n)\le C\,\frac{w(v)}{W_{n,r}(S)}2^{-nH(v)}.
\tag{7}
$$
In fact $P_i^n(x^n)=2^{-nH(v)-nD_{\mathrm{KL},2}(v\Vert P_i)}$. Quadratic convexity of $z\ln z$ on $[0,1]$ gives $D_{\mathrm{KL},2}(v\Vert P_i)\ge\|v-P_i\|_\infty^2/(2\ln 2)$. Rounding gives $nD_{\mathrm{KL},2}\ge c(\|i-j(v)\|_\infty-1)_+^2$, and $w_i\le Cw(v)(1+\|i-j(v)\|_\infty)$ by the mesh bound. Their product after exponentiating the negative divergence is summable over the whole lattice uniformly in $j(v)$, proving (7).

In any admissible code, restrict a message cell to $V\in G$, and let $u_c$ denote its mixture mass. The cell is in a single Hamming ball. The slab bound and (7) show its mass at $\lfloor nH(V)\rfloor=k$ is at most $E\,2^{-k}$, where $E=C 2^{nB(D')}/[s\,W_{n,r}(S)]$. For $u_c>0$, the conditional expectation of $k$ is at most $\log(E/u_c)+O(1)$, since the conditional point masses above that cutoff are bounded by $2^{-(k-\log(E/u_c))}$ and the expected positive overshoot is bounded by $\sum_{j\ge0}(j+1)2^{-j}$. This bounds $\log(1/u_c)$ below by the conditional expected $nH(V)$ minus $\log E$ and a bounded error. Put $h=\mathsf M(V\in G)=1-O(1/n)$. Kraft and Gibbs applied to $u_c/h$ give
$$
\mathbb E_{\mathsf M}\ell\ \ge\ \sum_{u_c>0}u_c\log(1/u_c)+h\log h
\ \ge\ \mathbb E_{\mathsf M}[nH(V)]-\log E-O(1).
$$
The $O(1)$ error uses $nH(V)=O(n)$, $|\log E|=O(n)$, and $1-h=O(1/n)$. Here $1\le W_{n,r}(S)\le Cn^{d/2}(1+s)$. Subtracting the prior mean of $nR(P_i,D')$ and applying (3) shows a worst-source redundancy of at least $\log s+\log W_{n,r}(S)-O(1)$ for every code. Feasible lossless codes make the real infimum nonempty, and the excess is bounded below by $-n\log m$. This proves Claim 1.

For Claim 2, the class has $O(n^{d/2})$ grid labels, each with weight $O(s)$. A fixed coordinate box inside $S$ and away from $u$ supplies at least $c n^{d/2}$ labels of weight at least $c' s$ for large $n$. For a singleton, its weight differs by at most a constant factor from $1+s\|P-u\|_\infty$. If $\theta=nD-r$, the benchmark correction is
$$
\int_0^\theta \log\frac{(m-1)(n-r-v)}{r+v}\,dv
=\theta\log\frac{(m-1)(n-r)}{1+r}+O_{D_*}(1).
$$
Indeed the numerator changes by a bounded logarithmic factor since $D\le D_*<1$. In the denominator $(r+1)/(r+v)\le2$ for $r\ge1$, and when $r=0$ the integral of $-\log v$ on $(0,1]$ is finite. For any fixed positive distortion within the frozen assumptions, choose $D_*=D$, $\eta=\delta$, and $S=K$. This recovers the fixed-distortion mathematical limit because $r\asymp n$ and the rounding correction is bounded.

## Verification

The expansion is an analytic proof. [IntegerRadius.lean](../../lean/InfoTheory/Solutions/UniversalLossyRedundancySupport/IntegerRadius.lean) proves equivalence of the code predicates at the real and rounded thresholds and the exact correction to the minimax benchmark, including when the rounded radius is zero. Lean 4.36.0 elaborated the module with the standard-axiom guard and passed kernel replay via `leanchecker`. The operational covering and slab bounds and the frozen limit still await Lean formalization.

Run the finite regression from the repository root.

```sh
python3 attempts/universal-lossy-redundancy/code/verify_integer_radius.py
```

The script passed 53 brute-force histogram comparisons, 3,644 weighted slab checks, 436 shell-coverage checks, and 4,320 joint-count completions. It uses exact integers and rational arithmetic, with the integer scale given by the ceiling of the square root of one plus the radius. In the finite tests the largest scaled slab weight was 3/2 and the squared normalized shell coverage was always at least 7131/10000. The tested blocklengths, radii, and entropy windows are specified in the [regression script](code/verify_integer_radius.py). The finite checks validate the two different scales in the proof and compare the shell histogram with direct word enumeration at the smallest blocklengths.

## Dead ends

The fixed-distortion method rounds each reproduction composition at a count spacing of order $\sqrt n$. If $r=o(\sqrt n)$, it may select a composition whose counts differ from the input by more than $r$, even at the level of the necessary inequality $|np_i-nq_i|\le r$. The [prior referee](2026-12-06-claude-opus-5-5-referee.md) also saw such failures at moderate $n$ with a fixed positive distortion. Using one composition per fine $\sqrt{1+r}$ cell for the source header would transmit more composition information than the source uncertainty requires. In the construction above, the encoder's label remains at scale $1/\sqrt n$ in frequency. Within that label, the number of candidate compositions in an entropy interval determines the Kraft allocation. Also, matching at distance $r-1$ to avoid a parity obstruction would cost order $\log(n/r)$ in the backward-channel comparison for small $r$. Matching exactly at $r$ with a specified parity for the pivot count avoids that loss.

## References and novelty check

- Earlier attempts reviewed were the [binary converse and initial general sketches](2026-11-26-gemini-4-neon.md), the [general-alphabet construction](2026-12-02-codex-open-quantum.md), the [fixed-interior proof](2026-12-02-codex-solve-first.md), the [Lean rate-distortion identity](2026-12-02-codex-wave7-hamming.md), the [shrinking-class estimates](2026-12-03-codex-attack-lossy-redundancy.md), the [weighted class count](2026-12-04-codex-scheduled.md), the [zero-rate boundary analysis](2026-12-05-codex-scheduled.md), and the [fixed-interior referee report](2026-12-06-claude-opus-5-5-referee.md). The weighted prior and entropy-slab principle come from these attempts. Their bounds at fixed positive distortion have constants that can depend on that distortion.
- N. Merhav's universal random ensemble measures the distortion-ball coverage of a source word using a mixture over reproduction laws. Its Theorem 1 gives a pointwise achievability excess of $(m/2+2+\varepsilon)\log n+o(\log n)$ in total bits for equal-size alphabets and positive empirical rate, with a broader distortion class. The construction here fixes Hamming distortion and uses entropy constraints on the individual compositions to get a uniform radius-dependent coefficient with matching converse. [Author version](https://www.ee.technion.ac.il/people/merhav/papers/p229.pdf)
- A. Mahmood and A. B. Wagner establish the minimax empirical-rate-distortion framework and a slower scale at the zero-rate boundary. Here the positive-rate margin is fixed and the distortion itself moves toward zero. [Author version, especially Corollary 5 and Appendix D](https://arxiv.org/pdf/2202.04481)
- S. M. Sriramu and A. B. Wagner give the fixed-distortion uniform-source half-log result in Theorem III.1. Y. Fan's Corollary 1 gives the fixed-distortion known-source coefficients $1/2$ and $1$, depending on tilted-information variance. At fixed positive Hamming distortion, the singleton case of (1) agrees with these coefficients. The bound here is uniform in the radius and in the source. [Sriramu–Wagner preprint](https://arxiv.org/html/2601.11927v1) · [Fan preprint](https://arxiv.org/html/2611.19729)

I searched for “lossy compression vanishing distortion Hamming fixed number errors logarithmic redundancy,” “near lossless Hamming distortion balls radius bounded growing minimax redundancy,” and “universal lossy compression vanishing distortion semifaithful prefix code.” I did not find a bounded-remainder expansion with the dependence on the integer radius and source class in (1).
