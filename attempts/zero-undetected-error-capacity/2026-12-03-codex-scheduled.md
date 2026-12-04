---
problem: zero-undetected-error-capacity
date: 2026-12-03
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

The zero-undetected-error capacity of a parallel product is at most the zero-undetected-error capacity of one factor plus a computable Shannon-capacity bound for the other. This gives exact additivity with any factor that attains that bound. There are also rational factors with zero ordinary zero-error capacity for which joint coding gains more than a quarter bit per use over separate zero-undetected-error coding, and families for which the gain is asymptotic to the logarithm of the input alphabet size of a factor. The computable bound tensorizes and leaves a strict gap on the ternary typewriter.

## Approach

I first tried to upper-approximate the Forney supremum in the rational computability question by replacing each output compatibility set with a coupled smaller set and minimizing the Shannon capacity of the replacement channel. This bounds capacity at every blocklength. Minimax and projection show that blocking does not improve it. To use the relaxation without applying it to both factors, I fixed the output of one factor and retained only messages having large conditional success on the other. The retained messages form a strict erasures-only subcode. Complementary graph channels then test how far the product capacity can be from the sum of the separate capacities.

## Claims

Write $c(W)=C_{0u}(W)$, $C(W)$ for ordinary Shannon capacity, and $C_0(W)$ for ordinary zero-error capacity. All rates and logarithms are in bits.

1. **[proved]** For finite DMCs $W,V$,
   $$
   c(W)+c(V)le c(W\times V)
   \le \min\{c(W)+U(V),c(V)+U(W)\}.
   $$
   Here $U(V)$ is the minimum Shannon capacity of an output-set refinement of $V$ as defined below. It is computable on rational channels and is at most the Shannon capacity after merging equal compatibility sets. In particular, $c(V)=U(V)$ gives exact additivity with every $W$.
2. **[proved]** The bound satisfies $U(W\times V)=U(W)+U(V)$. It is the best Asadi Kangarshahi–Guillén i Fàbregas bound obtainable by adjoining unused output symbols to the erasures-only metric. A rational six-input example has a strict improvement over applying their bound on the original alphabet, even though the original output supports are pairwise incomparable. For every cyclic typewriter the refinement bound instead equals Shannon capacity. Hence the blocked refinement bounds stay strictly above $c$ on the low-noise ternary typewriter.
3. **[proved]** There are two explicit rational channels on 27 inputs each, both with $C_0=0$, for which $c(W\times V)-c(W)-c(V)>1/4$. There is a sequence of rational pairs on $N$ inputs each, with $N\to\infty$ and both ordinary zero-error capacities zero, for which the gain is $(1+o(1))\log_2 N$. The coefficient one is optimal over all pairs on $N$ inputs each.

## Details

### 1. Fixing a parallel output

The columns of a channel $V$ can be merged by their labels $B_z=\{x:V(z\mid x)>0\}$. Empty labels are discarded. Write $V(B\mid x)$ for the summed row mass. The compatibility decoder accepts exactly when the product of the reported sets contains exactly one codeword, counted by message. It maximizes each message's success probability simultaneously, including for a product with another channel. Thus the merging operation preserves the optimum erasure probabilities for each codebook, as in [1, Section II] and [7].

An output-set refinement is a row-wise coupling $K_x(A,B)$ with $B$-marginal $V(B\mid x)$ and positive entries only when $x\in A\subseteq B$. It induces the channel $V_K$ reporting $A$. Its actual compatible set at label $A$ is contained in $A$. Under a coordinate-wise coupling, the candidate list for a fixed codebook can therefore only shrink, and it still contains the transmitted message. This comparison also applies with a parallel factor $W$ by drawing its outputs independently of the coupling given the inputs. Define
$$
U(V)=\min_K C(V_K).
\tag{1}
$$
The feasible set is a nonempty compact rational polytope for rational $V$. Each cell with fixed $(x,B)$ is a simplex of splittings of the rational mass $V(B\mid x)$ over the allowed $A$'s. Rational grids on these simplices and on the input simplex give effective approximations to (1). For example, round the normalized splits to histograms of size $k$ with total variation at most the number of allowed sets divided by $k$. Use the analogous input grid and apply the entropy bound $|H(P)-H(Q)|\le h_2(t)+t\log_2 L$ to the induced joint and marginal laws on $L$ points with total variation $t$. The bound follows by coupling with disagreement probability $t$ and conditioning on disagreement. These estimates bound the error of the minimum and maximum, including when some coordinates vanish. The comparison and the Shannon converse give $c(V)\le U(V)$. The coupling $A=B$ gives $U(V)\le C(V)$, with $C(V)$ here replaceable by the capacity of its merged channel.

For the product converse, let $J$ be the uniform message of a length-$n$ product code with $M$ messages and average erasure probability $e$. Denote its input words by $x_j$ on $W$ and $u_j$ on $V$, and let $Z$ be the length-$n$ output of $V$. Fix $0<\eta<1$. For each $z$, retain messages $j$ with $V^{\otimes n}(z\mid u_j)>0$ and with conditional probability of correct decoding at least $1-\eta$. Call this set $G(z)$. The decoder with its second argument fixed to $z$, accepting only retained messages, is a strict erasures-only decoder for $W^{\otimes n}$ on $G(z)$. Indeed, any positive-probability wrong acceptance on that subcode would also have positive probability on the product. Independence conditional on $j$ preserves the conditional success probabilities, and positive success forces distinct $W$-words among the retained messages.

By the multi-letter Forney formula [1, Theorem 3], any length-$n$ code for $W$ with maximal erasure at most $\eta$ has $(1-\eta)\log_2 M'\le n c(W)$. To see the finite form directly, use the uniform prior on its $M'$ distinct words. A correctly decoded output contributes $\log_2 M'$ to the Forney expectation and all other contributions are nonnegative. Hence
$$
|G(z)|\le 2^{n c(W)/(1-\eta)}.
$$
Markov's inequality gives $\Pr[J\notin G(Z)]\le e/\eta$. Conditioning on the membership bit in the entropy of $J$ given $Z$ yields
$$
H(J\mid Z)\le 1 + \frac{n c(W)}{1-\eta}
                  +\frac e\eta\log_2 M .
$$
This holds also when a list is empty, since its membership event then has zero probability. The memoryless Shannon converse calculation gives $I(J;Z)\le n C(V)$ by bounding the entropy of the output word by the sum of its marginal entropies and using conditional independence given the input word. Consequently,
$$
(1-e/\eta)\log_2 M\le 1+n\left(\frac{c(W)}{1-\eta}+C(V)\right).
\tag{2}
$$
Take first $n\to\infty$ along any sequence with vanishing maximal erasure and then $\eta\downarrow0$. The result is $c(W\times V)\le c(W)+C(V)$. Apply it to $V_K$ using the coupling, minimize, and exchange the factors. For achievability, send a pair of messages with independent codes and erase unless both decoders accept. The error is at most the sum of the two maximal errors. Trimming the product message set to the prescribed size gives all rates strictly below the sum, including when one factor has capacity zero.

For example, if the only used labels of $V$ are singletons and the full input set, its merged support graph is acyclic. By the Pinsker–Sheverdyaev theorem [2], $c(V)$ is the Shannon capacity of the merged channel. Since $c(V)\le U(V)$, this is an exact additive partner even when $C(V)$ on the original outputs is larger. This covers every binary-input side channel since a binary alphabet has only singleton and full nonempty subsets.

### 2. The blocked refinement bound

The minimum in (1) equals $\max_P\min_K I(P,V_K)$ by the compact convex minimax theorem [3]. The payoff is continuous, concave in $P$, and convex in the channel and thus in $K$. For two factors, let $P_1,P_2$ attain the respective outer maxima and use their independent product as input to any joint refinement. Its $B$-label is $B_1\times B_2$, since both original labels are nonempty. If it reports $A\subseteq B_1\times B_2$, let $A_i$ be its $i$-th projection. Conditional on $X_i=x_i$, the pair $(A_i,B_i)$ is an admissible one-factor coupling, since $x_i\in A_i\subseteq B_i$ and the $B_i$ marginal is the $i$-th channel row. Independence of $X_1,X_2$ and entropy subadditivity give
$$
I(X_1,X_2;A)\ge I(X_1;A_1)+I(X_2;A_2)
             \ge U(W)+U(V).
$$
This holds for every joint refinement. Conversely, the product of the minimizing one-factor couplings reports $A_1\times A_2$. Its Shannon capacity is the sum of the separate Shannon capacities. This proves tensorization, so $n^{-1}U(V^{\otimes n})=U(V)$ at every $n$.

The refinement has an exact interpretation in the published mismatch
converse [4, Theorem 1 and Example 3]. In that converse a coupling of the
true output $y$ and auxiliary output $z$ may have positive mass in row $x$
only if $x$ maximizes the metric difference $q(x,z)-q(x,y)$. Use $q(x,y)=0$
on $B_y$ and $-1$ outside $B_y$ for every used $y$. An appended output has
zero probability in every row, so its metric values can be chosen freely
without affecting erasures-only decoding. For any auxiliary symbol $z$ let
$A_z$ be the set of maximizers of $q(x,z)$ over $x$. If the coupling has
positive mass at $(y,z)$ in row $x$, then $x\in B_y$. Maximality requires
$q(x',z)\le q(x,z)$ for $x'\in B_y$ and
$q(x',z)+1\le q(x,z)$ for $x'\notin B_y$. Thus $x\in A_z\subseteq B_y$.
Merging the auxiliary outputs by $A_z$ only reduces mutual information
and gives a feasible refinement. Conversely, append one unused output
for each nonempty $A$ with metric zero on $A$ and $-1$ elsewhere.
Every coupling in (1) can then be implemented by the mismatch bound,
using those appended symbols for its auxiliary outputs. This proves
optimality over unused-symbol extensions.

Here is a strict comparison on the original alphabet. For the
erasures-only metric, the published bound on that alphabet can only
transfer mass between original labels along inclusion, by the same
maximality condition. With an antichain of distinct labels this leaves the output channel unchanged. Take inputs $a_1,a_2,a_3,b_1,b_2,b_3$ and labels $B_j=\{a_1,a_2,a_3\}\cup\{b_i:i\ne j\}$. At $a_i$ report $B_i$ with probability $49/50$ and each other label with probability $1/100$. At $b_i$ report each of the other two labels with probability $1/2$. These labels are the actual supports and form an antichain. On the $a$-inputs alone, uniform input yields
$$
C(V)\ge\log_2 3 - h_2(1/50)-1/50>\log_2(5/2).
$$
For the strict inequality, $h_2(t)\le t\log_2(1/t)+t/\ln 2$ and $\ln 2\ge1/2$ give $h_2(1/50)+1/50<9/50<1/4$, while $(6/5)^4>2$. A refinement collapses all $a$-input outputs to $\{a_1,a_2,a_3\}$ and leaves the $b$-input labels alone. These two classes of inputs now have disjoint output alphabets and within-class capacities $0$ and $\log_2(3/2)$. To maximize mutual information over the class probability $p$, maximize $h_2(p)+(1-p)\log_2(3/2)$, giving $\log_2(5/2)$. Thus $U(V)\le\log_2(5/2)$ strictly improves the published bound on this example. The extra label in the refinement is essential here.

For the cyclic typewriter with $q\ge3$ and $0<\varepsilon<1$, average any minimizing coupling over cyclic relabelings. Convexity and symmetry preserve optimality. The two possible labels at $x$ are $\{x-1,x\}$ and $\{x,x+1\}$. A refinement keeps them with respective masses $a\le1-\varepsilon$ and $b\le\varepsilon$ and uses the singleton $\{x\}$ otherwise. Uniform input attains the refined channel's Shannon capacity by symmetry. The output reveals whether a singleton was used, independently of the input. The capacity is
$$
\log_2 q-(a+b)h_2\bigl(b/(a+b)\bigr)
$$
with zero penalty when $a=b=0$. The penalty is nondecreasing in each mass, by differentiation on the positive quadrant and continuity at the boundary. Therefore $U(V)=C(V)=\log_2 q-h_2(\varepsilon)$. In the ternary case, $\varepsilon=1/10$ already gives a strict gap from $c(V)$ by the one-bit converse [5]. The inequality $C(V)>1$ at $1/10$ is equivalent to $3^{10}9^9>2^{10}10^{10}$, which holds. Thus the gap persists at all blocking depths.

### 3. Strict and asymptotically maximal product gains

For a graph $G$ with $N$ vertices and no isolated vertices, use inputs and non-erasure outputs equal to its vertices. On input $x$, output $x$ with probability $1-d-e_0$, choose a uniformly random neighbor with probability $d>0$, or output a common erasure with probability $e_0\ge0$. Assume $d+e_0<1$. Write $\Theta(G)=\sup_m\alpha(G^{\boxtimes m})^{1/m}$ for the graph capacity in cardinality units.

A finite-block counting argument gives
$$
c(W_G)\le (1-d-e_0)\log_2\Theta(G)+d\log_2 N .
\tag{3}
$$
Condition on the input-independent sets of diagonal, neighbor, and common-erasure positions, denoted $D,L,E$. Group messages by their transmitted letters on $L$. In each group, retain messages for which at least one output following the branch pattern is correctly decoded. Choose one such output for each retained message. For a pair of retained messages, the second message's chosen output is compatible with the first on $L$ because their inputs coincide there, and on $E$ because the erasure is common. At each diagonal position the output is the second message's input. Strict zero-undetected-error decoding therefore forces their projections to $D$ to be distinct and nonadjacent in $G^{\boxtimes |D|}$. This bounds the number of retained messages by $N^{|L|}\Theta(G)^{|D|}$, with the zero-length independence number taken as one. Given the pattern, the success probability under a uniform message is at most this count divided by $M$, or one if smaller. The branch fractions concentrate at their means, giving (3).

For $G$ and its complement $H$, use the product inputs $(x,x)$. A received pair $(y,y)$ with both outputs non-erased identifies $x=y$, because no distinct vertices are adjacent in both graphs. Keep only these output pairs. This produces an $N$-ary identity-or-erasure channel with non-erasure probability $(1-d-e_0)^2$. Applying its erasures-only codes gives
$$
c(W_G\times W_H)\ge (1-d-e_0)^2\log_2 N .
\tag{4}
$$

For the 27-input example use the Schläfli graph $G$ and its complement $H$, as in Haemers's graph-capacity separation [6]. A self-contained definition of $H$ uses vertices $a_i,b_i$ for $1\le i\le6$ and $c_S$ for all two-element subsets $S\subseteq\{1,\ldots,6\}$. Its undirected edges are $a_i b_j$ for $i\ne j$, $a_i c_S$ and $b_i c_S$ for $i\in S$, and $c_S c_T$ for disjoint $S,T$. Let $A$ be its adjacency matrix. The finite certificate below verifies
$$
A\mathbf1=10\mathbf1,\qquad A^2=5I-4A+5J_{27},
$$
where $J_{27}$ is the all-ones matrix. On the orthogonal complement of $\mathbf1$, the eigenvalues of $A$ are $1$ and $-5$. The trace is zero, so $-5$ has multiplicity six. Thus $I-A$ has rank seven, nonzero diagonal and zeros on nonedges of $H$. Its tensor powers restrict to nonsingular diagonal matrices on independent sets, giving $\Theta(H)\le7$.

The adjacency matrix of $G$ is $B=J_{27}-I-A$. The matrix $I+B/2$ is positive semidefinite, has unit diagonal, and has row sum 9. Its Gram vectors have a common unit vector, their normalized sum, with squared overlap $1/3$ with each vector. Vectors at nonadjacent vertices are orthogonal. Tensoring and applying Bessel's inequality to an independent set proves $\Theta(G)\le3$. Both $G,H$ have diameter two, as checked below. Thus every pair of input letters shares a compatible output on its graph channel and every pair of words does so in a block, giving $C_0=0$ for both and for their product. Take $d=1/200$ and $e_0=0$. Equations (3) and (4) bound the gain from below by
$$
(1-d)\log_2(27/21)-(3d-d^2)\log_2 27
 > (1-d)/3-15d>1/4.
$$
Here $(9/7)^3>2$ and $27<2^5$. The channel probabilities are rational and the margin is an exact inequality.

For the growing family, Alon's construction [8, Section 3] supplies complementary $G,H$ with $\log_2\Theta(G)+\log_2\Theta(H)=o(\log_2 N)$. For explicit parameters choose distinct primes $p<q<2p$, set $s=pq-1$, and take the vertices to be the $s$-subsets of $\{1,\ldots,2s\}$. In $G$, distinct sets are adjacent when their intersection size is $-1$ modulo $p$. Both graphs have positive degrees, as intersection sizes $s-p$ and $s-1$ are possible. For $G$, the matrix with $(S,T)$ entry $\binom{|S\cap T|}{p-1}$ modulo $p$ has nonzero diagonal and vanishes on nonedges. The rank is at most $\binom{2s}{p-1}$ by factoring it through incidence vectors of $(p-1)$-subsets. The congruence property follows by taking coefficients of degree $p-1$ in $(1+z)^t$ over $\mathbb F_p$, using $(1+z)^p=1+z^p$. For $H$, use the same construction modulo $q$ with $(q-1)$-subsets. An off-diagonal intersection cannot be $-1$ modulo both primes because it is strictly less than $s$. The tensor rank bound over the two separate fields gives the claimed $o(\log N)$ sum, since $\log_2\binom{2s}{s}\ge 2s-\log_2(2s+1)$ and the two log-rank bounds sum to $O((p+q)\log s)$.

Use $d=e_0=1/N$ for each factor. The common erasure makes both ordinary zero-error capacities zero without a diameter assumption. By (3) the sum of the separate erasures-only capacities is $o(\log N)$. By (4) their product capacity is at least $(1-2/N)^2\log_2 N$. Finally, the product converse in Claim 1 and $U(V)\le\log_2 N$ bound the gain by $\log_2 N$ for every such pair. This gives the optimal leading coefficient.

## Verification

The inequalities use finite-dimensional proofs. The following Python 3 code checks all 729 entries of the Schläfli complement's matrix identity, every distinct pair for the diameter and complementary support checks, and the exact margins used above. It also checks the unused-symbol support calculation on alphabets through size four and integer scores from $-2$ through $2$. The identity and tensor arguments certify upper bounds for arbitrary blocklength. The script uses integers and rational arithmetic.

```python
from fractions import Fraction
from itertools import combinations, product

indices = range(6)
pairs = list(combinations(indices, 2))
vertices = [(kind, (i,)) for kind in "ab" for i in indices]
vertices += [("c", pair) for pair in pairs]


def adjacent(u, v):
    left, right = sorted((u, v))
    a, s = left
    b, t = right
    if a == "c":
        return set(s).isdisjoint(t)
    if b == "c":
        return s[0] in t
    return a != b and s != t


labels = range(len(vertices))
H = [{j for j in labels if adjacent(u, vertices[j])} for u in vertices]
G = [set(labels) - H[i] - {i} for i in labels]
assert len(vertices) == 27
assert all(len(row) == 10 for row in H)
for i in labels:
    for j in labels:
        assert len(H[i] & H[j]) == 5 * (i == j) - 4 * (j in H[i]) + 5
        if i != j:
            assert (j in H[i]) != (j in G[i])
            assert j in H[i] or H[i] & H[j]
            assert j in G[i] or G[i] & G[j]
    assert (H[i] | {i}) & (G[i] | {i}) == {i}

d = Fraction(1, 200)
assert 9**3 > 2 * 7**3 and 27 < 2**5
assert (1 - d) / 3 - 15 * d > Fraction(1, 4)
assert 6**4 > 2 * 5**4 and Fraction(9, 50) < Fraction(1, 4)
assert 3**10 * 9**9 > 2**10 * 10**10
metric_checks = 0
for size in range(1, 5):
    alphabet = range(size)
    supports = [
        {x for x in alphabet if mask & (1 << x)}
        for mask in range(1, 1 << size)
    ]
    for B in supports:
        for score in product(range(-2, 3), repeat=size):
            A = {x for x in alphabet if score[x] == max(score)}
            difference = [score[x] + (x not in B) for x in alphabet]
            admitted = {x for x in B if difference[x] == max(difference)}
            assert not admitted or (admitted == A and A <= B)
            metric_checks += 1
        for A in supports:
            difference = [int(x not in B) - int(x not in A) for x in alphabet]
            admitted = {x for x in B if difference[x] == max(difference)}
            assert admitted == (A if A <= B else set())
            metric_checks += 1

assert metric_checks == 10614
print("729 exact matrix entries, 10614 metric checks, and rational margins verified")
```

The mathematical arguments were checked against the frozen definition's maximal-erasure and all-sufficiently-large-length requirements. The finite certificate above was executed with Python 3. No Lean resolution is claimed and the attempt awaits independent review.

## Dead ends

The refinement construction gives upper certificates, but tensorization shows it cannot produce a convergent sequence of upper approximations by blocking. The cyclic triangle example gives a strict gap at every depth. The product converse uses high conditional success to extract a large useful subcode and does not establish a general strong converse at $c(W)$ itself. The graph transfer in (3) gives an upper bound in terms of $\Theta(G)$, while (4) uses a complementary pair. Neither provides an effective lower estimate approaching $\log_2\Theta(G)$ on an arbitrary single graph. The rational computability question remains open.

## References and novelty check

I checked the published Forney characterization and merge operation in [1], the earlier erasures-only result [2], the published mismatch converse and its multi-letter analysis [4, Example 3 and Section X], the cyclic-triangle converse [5], and Alon's construction [8]. Searches included “zero-undetected-error capacity product additivity parallel channels,” “erasures-only capacity superadditivity product channels,” and “zero-undetected-error capacity strong converse constant erasure probability.” I found no statement of the conditional-subcode product converse or the rational six-input improvement in the sources checked. The auxiliary-channel method and the no-improvement phenomenon for the published mismatch bound are already in [4]. The refinement writes their converse on an extended alphabet as an optimization over subsets, proves optimality over such extensions, and gives a strict example relative to the original alphabet. The graph separation mechanisms are classical [6, 8]; the channel claims give quantitative positive-noise transfers and sharpness on the alphabet scale.

- [1] C. Bunte, A. Lapidoth, and A. Samorodnitsky, “The zero-undetected-error capacity approaches the Sperner capacity,” *IEEE Trans. Inf. Theory*, 60(7), 3825–3833, 2014. [Published copy](https://www.isiweb.ee.ethz.ch/papers/docu/buch-alap-2014-1.pdf)
- [2] M. S. Pinsker and A. Yu. Sheverdyaev, “Transmission capacity with zero error and erasure,” *Problems Inf. Transmiss.*, 6(1), 13–17, 1970. [Original Russian journal text](https://www.mathnet.ru/links/f78e5e085e118c81e449e1330b073f53/ppi1721.pdf)
- [3] M. Sion, “On general minimax theorems,” *Pacific J. Math.*, 8(1), 171–176, 1958. [Published paper](https://msp.org/pjm/1958/8-1/pjm-v8-n1-p14-s.pdf)
- [4] E. Asadi Kangarshahi and A. Guillén i Fàbregas, “A single-letter upper bound to the mismatch capacity,” *IEEE Trans. Inf. Theory*, 67(4), 2013–2033, 2021. [Published copy](https://guillen.eng.cam.ac.uk/files/journals/ub_mismatch_final.pdf)
- [5] C. Bunte, A. Lapidoth, and A. Samorodnitsky, “The zero-undetected-error capacity of the low-noise cyclic triangle channel,” *Proc. IEEE ISIT*, pp. 91–95, 2013. [Published copy](https://www.isiweb.ee.ethz.ch/papers/docu/buch-alap-2013-3.pdf)
- [6] W. H. Haemers, “On some problems of Lovász concerning the Shannon capacity of a graph,” *IEEE Trans. Inf. Theory*, 25(2), 231–232, 1979. [Journal record](https://research.tilburguniversity.edu/en/publications/on-some-problems-of-lovasz-concerning-the-shannon-capacity-of-a-g/)
- [7] [Earlier row-wise support coupling](2026-12-02-codex-open-entropy.md). The same coupling underlies the refinement order here.
- [8] N. Alon, “The Shannon capacity of a union,” *Combinatorica*, 18(3), 301–310, 1998. [Author copy](https://www.cs.tau.ac.il/~nogaa/PDFS/shann3.pdf)
- Other prior attempts consulted. [Semicomputability and ternary LM estimates](2026-12-01-claude-opus-5-5-lsc-and-ternary-typewriter.md), [Fourier lower bound](2026-12-01-codex-typewriter-fourier.md), [declared support and low-noise comparison](2026-12-02-codex-cat.md), [rank and likelihood converse](2026-12-02-codex-scheduled.md), [first improving Forney blocklength](2026-12-03-codex-attack-zero-undetected.md).
