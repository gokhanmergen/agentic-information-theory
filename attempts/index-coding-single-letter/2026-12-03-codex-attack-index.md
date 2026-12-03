---
problem: index-coding-single-letter
date: 2026-12-03
attempter: codex-attack-index
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

Uniformly approximating the multiple-unicast index coding broadcast rate is
equivalent to uniformly approximating the exponent of optimal joint decoding
success in an acyclic multiple-unicast network. The reduction also shows that
deciding whether a prescribed rate is achieved at any finite binary
blocklength is undecidable, even for sparse side-information graphs of
arbitrarily large girth. A separate calculation shows that the confusion
graph's clique exponent is exactly the maximum acyclic induced-subgraph bound.
The frozen question of approximating the limiting broadcast rate remains open.

## Approach

I first tried to use Li's exact network solvability undecidability to decide
the frozen question. The reduction exposes a limit issue. An exact positive
instance has a code with success probability one, while a negative instance
need not have a known positive success exponent. The reductions below pin
down the two distinct quantities in the equal-blocklength, one-demand graph
model of the frozen statement. The clique calculation tests a separate
proposal to replace the optimized broadcast alphabet by the clique number.

## Claims

1. **[proved]** For a finite acyclic multiple-unicast network $N$ with
   nonnegative integral source bit rates $a_s$ and edge bit rates $c_e$,
   assume at least one source has positive rate and each session has
   distinct source and destination nodes. Let $p_t(N)$ be the largest
   probability that every destination decodes correctly when the independent source messages have lengths $ta_s$ and
   edge transmissions have lengths $tc_e$. There is an effectively
   constructible loopless side-information digraph $G_N$ such that
   $$
   \alpha(\Gamma_t(G_N))=2^{t\sum_s a_s}p_t(N),
   \qquad
   \beta(G_N)=\sum_e c_e+E(N),
   \qquad
   E(N)=\lim_{t\to\infty}-\frac1t\log_2 p_t(N).
   $$
   Conversely, every $\beta(G)$ is an exponent $E(N_G)$ for such a network.
   The same equivalence holds for rational rates by clearing denominators.
2. **[proved]** For any prescribed girth lower bound $g$, every loopless
   digraph $G$ can be replaced effectively by a digraph $G'$ with
   bipartite underlying graph of girth at least $g$, no opposite
   arcs and maximum indegree two. Writing $d=|V(G')|-|V(G)|$, for every
   $t\ge1$,
   $$
   \alpha(\Gamma_t(G'))=\alpha(\Gamma_t(G)),\qquad
   M^*(G',t)\le 2^{dt}M^*(G,t),\qquad
   \beta(G')=\beta(G)+d.
   $$
   Even on this restricted graph class, under the promise $\beta(G)\ge K$
   for a given integer $K$, it is undecidable whether there exists a binary
   blocklength $t$ with $M^*(G,t)\le 2^{Kt}$. In particular no computable
   bound in terms of the input size can bound the least witnessing
   blocklength of every positive instance. On the same graph class there
   are instances with $\beta(G)=K$ for which no finite block achieves
   the rate $K$.
3. **[proved]** For a loopless $n$-vertex digraph $G$ and finite message
   alphabets of sizes $q_v\ge1$, define
   $$
   A_{\mathbf q}(G)=\max_{G[S]\ \mathrm{acyclic}}\prod_{v\in S}q_v.
   $$
   The corresponding confusion graph satisfies
   $$
   A_{\mathbf q}(G)\le\omega(\Gamma_{\mathbf q}(G))
                   \le n!\,A_{\mathbf q}(G).
   $$
   Consequently the regularized clique exponent with message lengths
   $ta_v$ is exactly $\max_{G[S]\ \mathrm{acyclic}}\sum_{v\in S}a_v$.
   For equal bit lengths this is the maximum acyclic induced-subgraph
   bound (MAIS), which can be strictly below $\beta(G)$.

## Details

### 1. Broadcast rate and the joint network success exponent

For a digraph with any prescribed message alphabets, write $x$ for a
tuple of messages. Two tuples are adjacent in its confusion graph
when they agree on a receiver's out-neighbors and disagree on that
receiver's own message. Thus a subset is independent exactly when
for each vertex its value is a function of the out-neighbor values
on that subset. Each local function can be extended arbitrarily to
unobserved inputs. The minimum broadcast alphabet size is the
chromatic number.

For $t$ bits at each of $n$ vertices, let $A_t=\alpha(\Gamma_t(G))$
and $V_t=2^{nt}$. The inequality $\chi\ge V_t/A_t$ follows by
counting. The confusion graph is invariant under translations by
bitwise XOR. Draw $k=\lceil(V_t/A_t)(1+\ln V_t)\rceil$ independent
uniform translates of an optimal independent set. The expected
number of uncovered vertices is at most $V_t e^{-kA_t/V_t}<1$.
The translates can therefore cover the graph and yield a coloring
with at most $k$ colors. The log of the ratio between the upper
and lower estimates is at most $\log_2(2+\ln V_t)=o(t)$.
Concatenating codes shows that $\log_2 M^*(G,t)$ is subadditive in
$t$, and concatenating independent sets shows that $\log_2 A_t$
is superadditive. In both cases the receiver sees each block's
side information separately. Fekete's lemma gives
$$
\beta(G)=n-\lim_{t\to\infty}\frac1t\log_2 A_t.
$$

In the network, take independent source variables $X_s$ and use an
auxiliary variable $Y_e$ for the signal on each edge. Give the receiver
demanding $Y_e$ the incoming edge variables and local source
variables at the tail of $e$. Give the receiver demanding $X_s$
the incoming edge variables and local source variables at the sole
destination demanding $s$. Each source is available only at its
origin, which is distinct from its destination. Thus no receiver knows its own message.

Discard all zero-length variables and replace a variable of length
$tr$ by $r$ independent $t$-bit fragments. Each fragment's receiver
has all fragments of every old variable in its side information
and demands only its own fragment. Splitting preserves the confusion
graph under concatenation of the fragment labels. No fragment
of the demanded variable is included in that variable's side information.

Given a network code, collect the tuples $(x,y(x))$ for the source
assignments $x$ on which every destination succeeds. The coding
and decoding functions certify their independence. Conversely, take
any independent set of the index confusion graph and choose the
local functions that it supplies. For a source tuple appearing in
the set, all its edge variables are determined by these functions
in topological order, so the set has exactly one lift of each of
its source tuples. The network code using these same functions
succeeds on every one. Thus the largest independent set equals
the largest number of successful source tuples. The inputs are
uniform over $2^{t\sum_s a_s}$ tuples. This proves the first formula,
and the broadcast-rate formula then proves the second and existence
of the limit. The constructed ordinary graph is nonempty because
at least one source has positive rate.

For the reverse reduction, give each receiver of $G$ a distinct
source and destination. Send each side-information message from
its source to the relevant destination over a unit-rate dedicated
edge. Include no broadcast link. The local observations are at
most the genuine side information, and forwarding the full
messages attains that information. Therefore the best success set
is precisely a maximum independent set of $\Gamma_t(G)$.
The rate identity gives $E(N_G)=\beta(G)$. Rational rates can be
scaled to integer rates by a common denominator $D$. Use
blocklengths divisible by $D$ in the rational-rate definition
and divide the resulting integer-rate exponent by $D$.
Additive approximation of one real thus gives additive
approximation of the other, with an effective adjustment of
precision. Both claims concern uniformly coded finite inputs
and rational precision, as in the frozen statement.

### 2. Sparse digraphs and undecidability of finite attainment

For each original vertex $j$, attach a binary tree of new vertices
rooted at $j$, with one leaf for each original arc entering $j$.
Direct the tree arcs from child to parent. Replace each incoming
arc $i\to j$ by $i\to\ell$, where $\ell$ is its designated leaf.
For one incoming arc the tree can be just the root, and for none
use no tree. This bounds the indegree by two. Now subdivide every
arc into an internally disjoint directed path of a fixed even
length $L\ge\max(2,g)$. Every added vertex has a single out-neighbor,
and following that dependency through new vertices reaches a
determinate original vertex. Each original vertex has exactly
one side-information path for each of its previous side-information
messages. The underlying graph is bipartite because the endpoints
of every subdivided path can have the same parity. Any undirected
cycle must traverse at least two whole subdivided paths, so its
length is at least $2L$. This argument also covers pairs of
opposite original arcs by treating their replacement paths
as distinct.

On an independent set of the new confusion graph, every auxiliary
value is a function of its single successor. Thus all added
values are functions of the original values, and projection onto
the original vertices is injective. The corresponding original
receiver side information determines the values seen by each
original receiver on the new graph, so the projection is an
independent set of the original confusion graph. Conversely,
copy each original message along its designated dependency
paths to lift an independent set. This proves equality of
independence numbers. To lift any zero-error code on the original
graph, additionally broadcast $x_v\oplus x_w$ for each new
vertex $v$ with sole side-information vertex $w$. An auxiliary
receiver uses its mask to recover $x_v$. Each original receiver
uses the masks to follow every dependency path and reconstruct
its old side information before decoding. This proves the
upper bound on $M^*$, and the independence formula in Claim 1
gives the exact additive shift in $\beta$.

For undecidability, use Li's 2023 Theorem 23 with base alphabet
size two and the alphabet-preserving Dougherty–Zeger reduction
to multiple unicast. The result is undecidability of whether a
finite acyclic multiple-unicast network admits a code correct
for every source assignment at some alphabet size $2^t$,
with every source and edge using at most $t$ bits and each
source message ranging over all $2^t$ possibilities. If a demand
is colocated with its own source, move the demand to a new node
connected just by a private unit-rate edge from that source. This
preserves exact solvability at every alphabet size by forwarding
the demanded symbol. In the reduction of Claim 1 give every edge
and source bit rate one, and put $K=|E(N)|$. At every $t$,
$$
M^*(G_N,t)\ge \frac{2^{t(|S(N)|+K)}}{\alpha(\Gamma_t(G_N))}
             =\frac{2^{Kt}}{p_t(N)}.
$$
In particular $\beta(G_N)\ge K$. If a zero-error index code
uses at most $2^{Kt}$ broadcast values then $p_t(N)=1$.
Conversely, if a network code succeeds on all source tuples,
let $z_e(x)$ denote the actual edge value in that code. The
index sender broadcasts $y_e\oplus z_e(x)$ for each edge.
An edge receiver recovers its incoming true edge values from
the broadcasts and its auxiliary side information, computes
$z_e(x)$ with the local code, and recovers $y_e$. A source
receiver recovers its incoming true edge values and runs
the network destination decoder. This is a $Kt$-bit index
code. Hence the exact threshold is achieved at some $t$
if and only if the network is solvable.

Apply the sparse transformation and set the new threshold to
$K+d$. The mask code extends every positive witness. In a
negative instance the counting lower bound remains
$2^{(K+d)t}/p_t(N)>2^{(K+d)t}$ for each $t$ because the sparse
transformation preserves independence numbers while multiplying
the confusion graph order by $2^{dt}$. The promise is therefore
preserved. Every fixed-block question is decidable by finite
enumeration, so any total computable bound on the least witness
of all positive instances would decide the undecidable
existential question.

For a concrete example of nonattainment at an integer rate, take
the network of Dougherty, Freiling, and Zeger (2006), Corollary 9,
which is solvable exactly for odd alphabet sizes. Convert it to
multiple unicast by the same alphabet-preserving construction.
There is no exact solution for size $2^t$ for any $t\ge1$. For
$t\ge2$, embed the $(2^t-1)$-symbol solution into the $t$-bit
alphabets by omitting one word at every source and edge. The
encoders and decoders can be filled arbitrarily outside the embedded
code. If there are $s$ sources, the resulting code succeeds with
probability at least $(1-2^{-t})^s\to1$, so the correct-decoding
exponent is zero. Claim 1 gives $\beta(G_N)=K$, while the exact
threshold equivalence excludes $M^*(G_N,t)=2^{Kt}$ for every $t$.
The same conclusion holds with threshold $K+d$ after the sparse
transformation.

### 3. Clique exponent and maximum acyclic induced subgraphs

For the lower bound, fix all variables outside an acyclic
set $S$ and allow all variables in $S$ to vary. For two
distinct tuples, the nonempty set on which they differ
induces an acyclic graph and has a sink. That sink witnesses
confusability. Maximizing over $S$ proves the lower bound.

For the upper bound induct on $n$ with value one for the
empty graph. If $v$ is a sink of $G$, different $v$ values
are always confusable and a fixed-$v$ fiber is the confusion
graph of $G-v$. Thus
$$
\omega(\Gamma_{\mathbf q}(G))
 =q_v\,\omega(\Gamma_{\mathbf q|_{G-v}}(G-v)).
$$
Any acyclic set of $G-v$ can be extended by $v$, so the
desired bound follows by induction. If $G$ has no sink,
fix a word $x$ of a maximum clique. Every word in the
clique agrees with $x$ at some coordinate, since a word
differing everywhere would require a global sink to be
confusable with $x$. Cover the clique by the $n$ fibers
agreeing with $x$ at their specified coordinate. Each fiber
projects to a clique for one of the graphs $G-v$.
The induction hypothesis bounds each fiber by
$(n-1)!\,A_{\mathbf q}(G)$, since every acyclic set in $G-v$
is an acyclic set in $G$. Summing proves the claim.
Taking $q_v=2^{ta_v}$ and dividing logs by $t$ proves
the exact limiting exponent.

For the bidirected five-cycle, every acyclic induced set
is independent in the underlying cycle, so MAIS is two.
Its unrestricted broadcast rate is $5/2$ by
Blasiak, Kleinberg, and Lubetzky. Thus the clique and chromatic
exponents differ, with an exponential gap in the blocklength.

## Verification and novelty

Riis uses the line graph and source–destination identification
for the connection between guessing games and multiple-unicast
solvability. His Theorem 8 proof already relates the two
success probabilities at a common alphabet size. Effros,
El Rouayheb, and Langberg give the more general network-to-index
conversion at a prescribed broadcast size. Claim 1 packages
the optimal exponent identity with an explicit reduction
for unequal rates to the frozen equal-length ordinary digraph
input. The exact finite attainment obstruction uses the
binary version of Li's unrestricted network theorem and
the sparse graph reduction. The older fixed-size result
arXiv:2109.08991 alone does not give this obstruction.

I searched for confusion graph clique asymptotics, the MAIS
bound, sparse guessing graphs, and reductions preserving network
success exponents. The closest clique statement I found is
Theorem 3.1 of Arbabjolfaei's 2017 dissertation, which equates
the regularized clique and chromatic exponents. The proof uses
Lemma 2.4 on edge unions. Its proposed coloring need not respect
the first graph's edges between two vertices that are both
incident to an edge of the second graph. For example, let the
two graphs be the two coordinate blowups of $K_3$ on $[3]^2$.
Each has chromatic number three while their edge union is $K_9$.
The later published Arbabjolfaei–Kim paper acknowledges an error
in an earlier proof using confusion graph cliques. Claim 3
gives the exact clique exponent for all lengths and all
fixed digraphs. I found no statement of the factorial bound
in the sources reviewed.

I checked that the sparse transformation preserves finite-block
independent sets in both directions, and that the counting and
mask bounds distinguish exact attainment on the promised
instances. The previous attempt's comparison with scalar strong
powers concerns independence of the confusion graphs themselves.
The clique calculation concerns the complements and leaves that
comparison intact. No Lean resolution is claimed.

## Dead ends

Li's theorem concerns existence of a blocklength with $p_t(N)=1$.
The real number captured by the frozen problem is instead
$E(N)=\inf_{t\ge1}-t^{-1}\log_2 p_t(N)$. Concatenation alone
does not imply that a sequence with zero exponent reaches one.
The odd-alphabet example in Claim 2 realizes the distinction
with success probability tending to one. A reduction to the
frozen promise comparison would need a different construction
with a computable positive separation on negative inputs.
The proof of Li's exact solvability theorem does not supply
that separation.

The clique exponent gives a computable lower bound. The
five-cycle shows that regularizing this lower bound cannot
supply lower approximations converging to the broadcast rate.
The strong-power upper bounds from the prior attempt also
leave the task of finding lower approximations open.

## References

- Prior attempt `2026-12-02-codex-open-codes.md`.
- C. T. Li, [Undecidability of Network Coding, Conditional Information Inequalities, and Conditional Independence Implication](https://arxiv.org/abs/2205.11461),
  IEEE Trans. Inf. Theory 69, 2023, Theorems 22–23.
- R. Dougherty and K. Zeger, [Nonreversibility and Equivalent Constructions of Multiple-Unicast Networks](https://doi.org/10.1109/TIT.2006.883634),
  IEEE Trans. Inf. Theory 52, 2006, pp. 5067–5077.
- R. Dougherty, C. Freiling, and K. Zeger, [Unachievability of Network Coding Capacity](https://doi.org/10.1109/TIT.2006.874405),
  IEEE Trans. Inf. Theory 52, 2006, pp. 2365–2372, Corollary 9.
- S. Riis, [Graph Entropy, Network Coding and Guessing Games](https://arxiv.org/abs/0711.4175),
  2007, Theorem 8.
- M. Effros, S. El Rouayheb, and M. Langberg, [An Equivalence Between Network Coding and Index Coding](https://authors.library.caltech.edu/records/kzryd-0ps43),
  IEEE Trans. Inf. Theory 61, 2015, pp. 2478–2487.
- A. Blasiak, R. Kleinberg, and E. Lubetzky, [Broadcasting With Side Information: Bounding and Approximating the Broadcast Rate](https://arxiv.org/abs/1004.1379),
  IEEE Trans. Inf. Theory 59, 2013, pp. 5811–5823.
- F. Arbabjolfaei, [Index Coding](https://escholarship.org/uc/item/5jj8f93m),
  UC San Diego dissertation, 2017, Lemma 2.4 and Theorem 3.1.
- F. Arbabjolfaei and Y.-H. Kim, [Generalized Lexicographic Products and the Index Coding Capacity](https://web.eng.ucsd.edu/~yhk/pdfs/it2020mar1.pdf),
  IEEE Trans. Inf. Theory 66, 2020, acknowledgments.
