---
problem: dna-storage-unordered-channel
date: 2026-12-03
attempter: codex-attack-unordered-deletion
model: gpt-6.2-sol
type: full-solution-claim
status: unverified
---

## Summary

For one independent binary deletion trace per input word, the shuffled
capacity is $(C_{\rm del}(d)-1/\beta)^+$ for every $\beta>1$. The proof
gives a strong converse. A uniform approximation of the finite-word
output laws at rate $C_{\rm del}(d)$ allows the converse to charge the
full shuffling penalty without evaluating $C_{\rm del}(d)$.

## Approach

Liu–Raviv's BSC converse separates a prefix whose shuffled outputs have
little information from a suffix whose ordering can be revealed. The
same approach needs two new ingredients for deletion noise. First,
truncated deletion rows admit common domination at the asymptotic
deletion capacity. Second, a receiver given the actual prefix traces can
associate suffix traces with their sorted prefix traces. This
association uses the input split before deletion and permits recovery of
the original multiset by concatenation.

## Claims

1. **[proved]** For $0<d<1$ and $\beta>1$, the capacity in the stated
   exactly-one-trace model is $(C_{\rm del}(d)-1/\beta)^+$. In particular,
   the equality in the frozen statement holds for
   $\beta_0=1+9/(1-d)$ and every $\beta\geq\beta_0$.
2. **[proved]** In that model, for any sequence of codes with
   $\liminf_{M\to\infty}(\log_2 K_M)/(M L)$ strictly above capacity,
   average success is at most $e^{-cML}$ for a constant $c>0$ and all
   sufficiently large $M$, where $K_M$ is the message count and
   $L=\lfloor\beta\log_2 M\rfloor$.

## Details

### 1. Finite deletion channels and row domination

Use base-two logarithms. Write $W_n(\cdot\mid x)$ for the finite channel
from an $n$-bit word to a binary trace of length at most $n$, and
$\kappa_n=\max_P I(P,W_n)$. The maximum exists by continuity and
compactness. For $n=0$, the unique row is concentrated at the empty
word and $\kappa_0=0$. The row at $y$ equals the number of
length-$|y|$ kept position sets yielding $y$ times
$(1-d)^{|y|}d^{n-|y|}$. This is exactly the frozen finite transition
probability.

If a word is cut at a fixed input position, its two traces are
independent conditional on the input. Concatenating them gives the
original trace. Data processing, subadditivity of output entropy, and
additivity of conditional output entropy give
$\kappa_{n+m}\leq\kappa_n+\kappa_m$. Thus Fekete's lemma gives
\[
C=\inf_{n\geq1}\kappa_n/n=\lim_{n\to\infty}\kappa_n/n,
\]
where the infimum is the frozen definition of $C_{\rm del}(d)$. The
ordered operational capacity is also $C$. For its converse, use
$I(X;Y)\leq\kappa_n$ and Fano. An explicit ordered achievability
argument is given below.

Fix $\eta>0$. For all sufficiently large $k$ there are one probability
law $Q_k$ on the trace alphabet and subprobability rows
$W_k^\circ(\cdot\mid x)$ with
\[
0\leq W_k^\circ(\cdot\mid x)\leq W_k(\cdot\mid x),\qquad
\sum_y W_k^\circ(y\mid x)\geq 1-e^{-ck},\qquad
W_k^\circ(y\mid x)\leq 2^{k(C+\eta)}Q_k(y).                 \tag{1}
\]
Here $c>0$ is independent of $k$ and $x$.

To prove (1), choose a fixed $b\geq1$ with
$\kappa_b/b<C+\eta/4$. A capacity-achieving input law for $W_b$ has
an output law $Q_b^\star$ positive on every reachable output. If a row
places positive mass on an output missing from the maximizing output
law, adding input mass $t$ at that row increases output entropy by a
positive multiple of $t\log(1/t)$ plus $O(t)$, whereas conditional
entropy changes by $O(t)$. This contradicts maximality for small $t$.
All output words of length at most $b$ are reachable. The right
derivative of mutual information at the maximizing input law in the
direction of a point mass at $x$ then gives
$D(W_b(\cdot\mid x)\|Q_b^\star)-\kappa_b\leq0$.

Split each input $k$-word into full $b$-blocks and a remainder of
length $r<b$. Before concatenation, use the product reference
$(Q_b^\star)^{\otimes\lfloor k/b\rfloor}\otimes U_r$, with $U_r$
uniform on traces of length at most $r$. Conditional on any input word,
the tagged block traces are independent. Their log-likelihood ratio
against the reference is a sum of independent terms, each uniformly
bounded on the true row's support, since all the involved alphabets
are finite and $b$ is fixed. Its expectation is at most
$k(C+\eta/4)+O_b(1)$. Hoeffding's inequality shows that the event where
this sum exceeds $k(C+\eta)$ has probability at most $e^{-ck}$
uniformly over input words. Restrict the actual product row to the
complement of that event and push it forward by concatenation. The
result is $W_k^\circ$. The same pushforward of the reference is $Q_k$.
Domination and the mass bound survive the pushforward.

### 2. Cover output mixtures at their information rate

For an arbitrary input law $\rho$ on $k$-bit words write
$W_\rho=\sum_x\rho(x)W_k(\cdot\mid x)$ and similarly
$W_\rho^\circ$. Let $J=\lceil 2^{k(C+2\eta)}\rceil$. Sample
$X_1,\ldots,X_J$ independently from $\rho$. Put $T=2^{k(C+\eta)}$.
By (1), the second moment of $W_k^\circ(y\mid X_1)$ is at most
$TQ_k(y)W_\rho^\circ(y)$. Consequently
\[
\begin{aligned}
\mathbb E\left\|J^{-1}\sum_j W_k^\circ(\cdot\mid X_j)
                          -W_\rho^\circ\right\|_1
&\leq\sqrt{T/J}\sum_y\sqrt{Q_k(y)W_\rho^\circ(y)}\\
&\leq 2^{-\eta k/2}.
\end{aligned}
\]
Some list attains this bound. Restoring the full rows changes each of
the true and empirical mixtures in $\ell^1$ by at most $e^{-ck}$.

For each ordered list of $J$ input words, include in a fixed family
$\mathcal V_k$ its empirical full-row mixture thickened with a uniform
trace law of weight $2^{-\eta k}$. There are at most $2^{kJ}$ family
members. For each $P=W_\rho$ there is a $V\in\mathcal V_k$ with
$\|P-V\|_1$ exponentially small in $k$ uniformly in $\rho$.
Moreover $\max_y|\log V(y)|\leq (1+\eta)k+1$ since the trace alphabet
has $2^{k+1}-1$ elements. The identity
\[
D(P\|V)=H(V)-H(P)+\sum_y(V(y)-P(y))\log V(y)
\]
and the finite-alphabet entropy continuity bound imply
$D(P\|V)\leq\epsilon_k$ for a single sequence $\epsilon_k\to0$.
Indeed, coupling $P,V$ with mismatch probability
$t=\|P-V\|_1/2$ bounds $|H(V)-H(P)|$ by
$h_2(t)+t\log(2^{k+1}-1)$.

### 3. Shuffle a short prefix

Fix $M$ input words of length $k$, with empirical law $\rho$. The
conditional distribution $\Lambda$ of the permuted ordered trace tuple
is obtained by sampling the $M$ input position labels independently,
uniformly and with replacement, conditioning all labels distinct,
then producing the corresponding independent traces. Without the
conditioning, the output law is $W_\rho^{\otimes M}$. Thus
$\Lambda\leq(M^M/M!)W_\rho^{\otimes M}$, and every marginal of
$\Lambda$ is $W_\rho$. For the covering member $V$ from Section 2,
\[
D(\Lambda\|V^{\otimes M})
  = D(\Lambda\|W_\rho^{\otimes M})+M D(W_\rho\|V)
  \leq M(\log_2 e+\epsilon_k).
\]
The factorial bound follows by integrating $\log t$ from $1$ to $M$.
Mix the $V^{\otimes M}$ uniformly over the family, then sort to
obtain a common reference $Q_A$ on multisets. Sorting $\Lambda$ gives
the actual multiset law. Mixture domination and data processing give
the uniform conditional bound
\[
D(P_{A\mid x}\|Q_A)\leq kJ+M(\log_2 e+\epsilon_k).          \tag{2}
\]

### 4. Converse with a prefix–suffix split

Consider any input tuple $X$ of $M$ words of length $L$. Cut every
word after its first $k$ bits, with $1\le k\le L$. Canonically sort the
true prefix traces to obtain $A$, retaining internally the permutation
$\Pi$ used for the sort, with ties broken by input position. Augment
$A$ with the suffix traces $D$ attached in this order. Concatenating
each pair and forgetting the order recovers the original output
multiset. Let $B$ be the tuple of input suffixes reordered by $\Pi$.
Given $X$ and the prefix traces, $D$ has independent deletion rows of
length $L-k$ at the reordered suffixes. Since this conditional law
depends only on $B$, the same product formula holds given $A,B,X$.
In particular,
\[
I(X;D\mid A)\leq I(X,B;D\mid A)=I(B;D\mid A)
 \leq\sum_i I(B_i;D_i\mid A)\leq M\kappa_{L-k}.
\]
The middle inequality is entropy subadditivity given $A$ combined
with additivity given $A,B$. By the relative entropy chain rule,
$I(X;A)\leq\mathbb E_X D(P_{A\mid X}\|Q_A)$, which is bounded by (2).
Data processing for the map to the original multiset therefore
bounds the mutual information of any code by
\[
kJ+M(\log_2 e+\epsilon_k)+M\kappa_{L-k}.                   \tag{3}
\]

Use $k=\min(L,\lfloor\log_2 M/(C+3\eta)\rfloor)$ for sufficiently
large $M$. Then $k\to\infty$,
$J\leq 1+M^{(C+2\eta)/(C+3\eta)}$, and $kJ=o(ML)$.
Also $k/L\to\min(1,1/[\beta(C+3\eta)])$. The limit of
$\kappa_n/n$ implies $\kappa_{L-k}=C(L-k)+o(L)$, including bounded
$L-k$. Dividing (3) by $ML$, applying Fano, and letting $\eta\downarrow0$
gives the upper bound $(C-1/\beta)^+$. In particular, the set of rates
whose supremum defines capacity is bounded above.

### 5. Achievability

For any $r<C$, ordinary length-$N$ deletion codes of rate at least
$r$ and vanishing maximal error exist for all sufficiently large
$N$. Here is a finite-channel argument to spell out the link to $C$.
Choose a fixed large $b$ and a distribution $P_b$ with
$I_b=I(P_b,W_b)>br+\log_2(b+1)$. This is possible from
$\kappa_b\geq bC$. Generate ordered codewords from $t=\lfloor N/b\rfloor$
independent $P_b$ blocks and a fixed padding of length $N-tb$. Given a
trace, enumerate partitions into $t$ full-block traces of lengths at
most $b$ and a padding trace of length at most $N-tb$.
There are at most $(b+1)^{t+1}$ partitions, determined by their lengths.
For each candidate codeword and partition, sum the $t$ block
log-likelihoods against $P_bW_b$, ignoring partitions with a
zero reference entry. Use a threshold $t(I_b-\delta)$ for small fixed
$\delta>0$. For the true partition the law of large numbers gives
threshold success with probability tending to one. For a fixed output
and partition with positive reference entries, an independent
competing codeword's exponentiated score has expectation one.
A union bound over the partitions and competitors gives vanishing
average decoding error at some fixed rate strictly above $r$ by the
choice of $b,\delta$. Expurgating at most half the words gives
vanishing maximal error and at least $2^{rN}$ remaining words for
large $N$.

When $C>1/\beta$, take $1/\beta<r<C$. At word length $L$ partition
an ordinary code into $M$ groups of
$q=\lfloor 2^{Lr}/M\rfloor$ words. A group labels an input position and
a word within the group conveys its payload. An unordered decoder
applies the inner decoder to each trace and fills each labelled
position deterministically using the decoded group and payload,
resolving collisions by a fixed rule and assigning a default to
missing groups. Each wrong inner decision can corrupt at most the
two positions corresponding to the true and decoded group. Inner
maximal error $p_L\to0$ and Markov's inequality give a fraction of
wrong decisions at most $\xi_L\to0$ with probability tending to one,
for example $\xi_L=\sqrt{p_L}+1/L$.

Use a greedy $q$-ary outer code of length $M$ and distance
$>\lfloor 4\xi_L M\rfloor$. It corrects up to
$2\lfloor \xi_L M\rfloor$ corrupted positions. The greedy volume bound
gives at least
\[
\frac{q^M}{\sum_{j\leq\lfloor 4\xi_L M\rfloor}
                         \binom Mj(q-1)^j}
\]
codewords. The denominator is at most
$2^{Mh_2(4\xi_L)}q^{4\xi_L M}$ for $4\xi_L<1/2$ by the binomial
entropy bound. The resulting asymptotic bit rate is at least
$r-1/\beta$. Restricting the message set gives the required floored
cardinality at every strictly smaller nonnegative rate and every
sufficiently large $M$. Letting $r\uparrow C$ proves the lower bound,
with rate zero achieved by a single word tuple in every case.
Mitzenmacher–Drinea's $C\geq(1-d)/9>0$ proves the asserted sufficient
threshold $\beta_0$.

### 6. Strong converse (Claim 2)

Use the same choice of $k$. In Section 2 the covering pair $P=W_\rho,V$
satisfies $\|P-V\|_1\leq e^{-ak}$ and $V(y)\geq 2^{-Bk}$ for
some $a,B>0$ and all sufficiently large $k$. Take fixed $s>0$ with
$sB\log_e 2<a/2$. By the mean value theorem on $[0,2^{Bk}]$, the
power function $t^{1+s}$ is Lipschitz there with constant
$(1+s)2^{sBk}$. Summing its deviation from the value at $1$ against
$V$ yields
\[
\sum_y V(y)(P(y)/V(y))^{1+s}
  \leq 1+(1+s)2^{sBk}\|P-V\|_1
  \leq 1+e^{-a'k}
\]
for some $a'>0$. Write $A_M=M^M/M!$ and let $\overline V$
denote the uniform mixture of product laws in Section 3 before
sorting. The pointwise bounds $\Lambda\leq A_M P^{\otimes M}$
and $\overline V\geq V^{\otimes M}/|\mathcal V_k|$ imply
\[
\Pr_\Lambda\!\left(\log\frac{\Lambda}{\overline V}>\xi ML\right)
 \leq
 2^{-s\xi ML+s\log|\mathcal V_k|+(1+s)\log A_M}
 (1+e^{-a'k})^M .
\]
Indeed the likelihood event implies a threshold for
$\log(P^{\otimes M}/V^{\otimes M})$. Apply Markov's inequality to
its order-$s$ exponential under $P^{\otimes M}$ and multiply by
$A_M$ for the change to $\Lambda$. Since $\log|\mathcal V_k|\le kJ=o(ML)$
and $\log A_M=O(M)$, the displayed probability is $e^{-\Omega(ML)}$
for every fixed $\xi>0$. Restrict $\Lambda$ to the complementary
event and sort. The resulting prefix subprobability is bounded by
$2^{\xi ML}Q_A$ and has mass at least $1-e^{-\Omega(ML)}$ uniformly
in the input.

In the genie output, further split each suffix into full $b$-blocks
and a remainder, reporting each tagged block trace. Use the same $b$
and reference laws as in Section 1. Conditional on $X,A,\Pi$, the
tagged suffix log-likelihood against their product reference is a
sum of at most $M(L+1)$ independent bounded terms. Its expectation
is at most $M(L-k)(C+\eta/4)+O_b(M)$. The reference is common to
all prefix values, permutations and inputs. Hoeffding shows that
restricting the tagged suffix rows to likelihood ratio at most
$2^{M(L-k)(C+\eta)+O_b(M)+\xi ML}$ removes at most
$e^{-\Omega(ML)}$ mass uniformly. For an empty suffix the restriction
removes no mass. Averaging these subprobability rows over the
conditional law of $\Pi$ given $X,A$ preserves the common
domination. Multiply by the restricted prefix subprobability.
The resulting subprobability row of the augmented channel has mass
at least $1-e^{-\Omega(ML)}$ uniformly in $X$, and is dominated by a
common product reference times
\[
 2^{M(L-k)(C+\eta)+O_b(M)+2\xi ML}.                       \tag{4}
\]
The augmented output determines the original multiset. Sum the
dominated part over disjoint decoding sets and divide by the message
count. Average success is bounded by $e^{-\Omega(ML)}$ plus the
exponential in (4) divided by $K_M$. Its normalized exponent before
division tends to
$(C+\eta)(1-\min(1,1/[\beta(C+3\eta)]))+2\xi$. Choose $\eta,\xi$
small enough to make this strictly below the liminf of the code rates.
Both success terms now decay exponentially in $ML$.

## Verification

The argument covers empty traces, repeated input words and repeated
prefix traces. The genie supplies the true boundary pieces produced by
independent deletion on *input* blocks. It can reconstruct the
unaugmented observable even when the decoder cannot infer those
boundaries. All constants in (1) and (2) are uniform over the input
tuple. Fano and the strong converse use the same average-error
criterion as the frozen statement. The finite row formula agrees
with the paired Lean definitions. The finite concatenation identity
used in Section 1 has a Lean proof in
[DeletionConcatenation.lean](../../lean/InfoTheory/Solutions/DnaStorageUnorderedChannelSupport/DeletionConcatenation.lean).
The same module proves row normalization and identifies the mutual
information and capacity of this finite DMC with the frozen block
quantities. The asymptotic capacity theorem and strong converse are
mathematical proof claims.
A Lean proof of the frozen proposition remains open.

## Dead ends

A direct attempt to charge $\log M!$ to the entropy of the shuffling
permutation requires uniform control of its conditional uncertainty
given both the input and the shuffled traces. If all input words are
identical, the traces are exchangeable and this conditional
uncertainty is exactly $\log M!$. The prior trace-length counting
argument controls the survivor rate $1-d$ and has no mechanism to
replace it by $C$.

Applying the BSC proof with a deterministic prefix of each *output*
trace fails because its input split is random, and the resulting suffix
law is no longer the fixed-length deletion row used in the argument.
The tagged input split resolves that issue. The finite mutual
information bound alone gives no uniform small-tail estimate for
one long deletion row. The fixed-block product followed by
concatenation gives the required estimate in (1).

## References

- Prior attempt [2026-12-02-codex-open-codes.md](2026-12-02-codex-open-codes.md)
  established the lower bound by indexing and the upper bound
  $(1-d-1/\beta)^+$ by counting. Section 5 spells out the ordered coding
  step and uses the same indexing approach.
- I. Shomorony and R. Heckel, *Information-Theoretic Foundations of DNA
  Data Storage*, 2022, §7.2, Conjecture 3. [Author copy](https://par.nsf.gov/servlets/purl/10324304#page=86).
- J. Liu and N. Raviv, *The Capacity of the Noisy Torn Paper Channel
  and the Noisy Shuffling Channel*, 2026, §IV, Proposition 2 and
  Lemmas 8–10, and §V. Their row-mixture cover, resampling comparison
  and prefix comparison supply the BSC proof architecture. Section V
  specifically leaves insertions and deletions open. [arXiv:2610.19300v1](https://arxiv.org/abs/2610.19300v1).
- Z. Yan, C. Liang, and H. Wu, *Upper and Lower Bounds on the
  Capacity of the DNA-Based Storage Channel*, IEEE Commun. Lett., 2022,
  §III, Theorem 1, eq. (2). Its pure
  deletion specialization subtracts an indexing term from the
  survivor-rate upper bound on the inner capacity.
  [Author-hosted journal text](https://cam.tju.edu.cn/homepage/wuhuaming/PDF/CML_Yan.pdf).
- M. Mitzenmacher and E. Drinea, *A Simple Lower Bound for the
  Capacity of the Deletion Channel*, IEEE Trans. Inf. Theory, 2006.
  [Author copy](https://www.eecs.harvard.edu/~michaelm/postscripts/toit2006b.pdf).
- Novelty search, 2026-12-03. I checked the references above and
  searched for “shuffled deletion channel exact capacity indexing
  penalty”, “noisy shuffling channel insertion deletion capacity
  2026”, and “Liu Raviv deletion channel shuffling capacity”.
  I found no exact one-read deletion converse. Sections 1 and 4
  supply the missing deletion-specific steps. Random sampling,
  repeated coverage, and insertion noise are outside the claims.
