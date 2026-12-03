---
problem: mac-deterministic-maximal-error-capacity
date: 2026-12-03
attempter: codex-attack-maximal-mac
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

Finite maximal-error codes give exhaustive, certified lower approximations
to every rational MAC ray capacity by an explicit error amplification.
The maximal-error region is also determined exactly for a noiseless
controller that selects a group quotient and a multiplicative noise law.
The data group may be any finite solvable group. This extends the earlier
field-based result to cyclic prime-power groups and nonabelian groups,
with arbitrary correlations among the noise layers. For deterministic switching, the proof also covers arbitrary subgroup cosets in solvable groups and normal subgroup cosets in all finite groups. Upper semicomputability for general rational MACs remains open.

## Approach

I tried to recover two-sided approximation from exhaustive finite codes.
Product outer codes turn a finite maximal-error code into an asymptotic
certificate, but the search supplies only lower estimates. To get an
exact formula on a broader family, I studied the regular switching
problem of Ahlswede and Cai. The earlier attempts require field components.
Here a normal series of the data group supplies field layers even when
the group has no product of elementary Sylow subgroups. Successive
decoding has to account for a conjugation by previously decoded noise.

## Claims

1. **[proved]** For any rational two-user DM-MAC the scalar capacity
   on each rational ray is lower semicomputable, uniformly in all inputs
   to the frozen statement. In particular the frozen approximation
   problem is equivalent to uniform upper semicomputability.
2. **[proved]** Let \(G\) be any finite solvable group, \(S\) a finite
   controller alphabet and \(\pi_s:G\to H_s\) surjective group
   homomorphisms. On input \((x,s)\), the output is
   \((s,\pi_s(x) N_s)\), with independent noise draws across uses and
   any prescribed law of \(N_s\) on \(H_s\). Set
   \(c_s=\log_2|H_s|-H(N_s)\). The closure of the frozen deterministic
   maximal-error region and the average-error capacity region are both
   \[
     \bigcup_Q\{(R_1,R_2)\ge0:R_1\le\textstyle\sum_s Q(s)c_s,\
                                     R_2\le H(Q)\}.
   \]
   This yields uniform ray computability in this class. For deterministic
   regular switching, it applies whenever the partitions consist of
   cosets of normal subgroups of one common finite solvable group.

3. **[proved]** In the deterministic model with output \((s,xK_s)\)
   for left cosets, the formula of Claim 2 holds with
   \(c_s=\log_2[G:K_s]\) when \(G\) is solvable and the \(K_s\)
   are arbitrary subgroups. It also holds when \(G\) is arbitrary
   finite and each \(K_s\) is normal.

## Details

### Finite rectangular certificates

Fix any length-\(t\) inner code with \(M_1,M_2\) messages and maximal
error \(e<1/4\). Repeat it over \(N\) independent channel blocks,
then decode each block to a message pair. Conditional on any two
outer codewords, the indicators of a wrong pair are independent
and each has mean at most \(e\). For a rational \(\xi>0\) with
\(2(e+\xi)<1/2\), the probability of more than \((e+\xi)N\)
wrong pairs tends to zero uniformly by Hoeffding's inequality.
Each component of the decoded word has at most this many wrong
coordinates on the complementary event.

For each user separately, use a length-\(N\) outer code over its
\(M_i\)-symbol inner alphabet of minimum distance greater than
\(2(e+\xi)N\). Greedy packing in Hamming space gives, for \(M_i\ge2\),
outer rates strictly below
\[
  L_i=\log_2 M_i-h_2(2(e+\xi))-2(e+\xi)\log_2(M_i-1)
\]
bits per outer symbol. One can use rate zero by taking a singleton
even when a displayed lower bound is negative, and a user with
\(M_i=1\) has rate zero. The finite ball bound follows from the
binary entropy estimate for the binomial sum and monotonicity of
\(\log_2(M_i-1)\) times the weight. Nearest-neighbor decoding now
recovers both outer words whenever the pair error count is small
enough. The independent encoders retain the Cartesian product of
their messages. Bounded silent padding and strict rate slack give
the all-sufficiently-large blocklength convention in the frozen
definition. Thus the corresponding rectangle, divided by \(t\),
gives asymptotic lower certificates with slack.

For a rational channel, enumerate \(t,M_1,M_2\) and all finite
encoder and decoder tables. Their maximal error is an exact
rational number. Dovetail the rectangle calculations using
certified rational bounds on the logarithms. If \(r\) is strictly
below a ray capacity, choose an achievable parameter above \(r\)
and apply the definition at small \(e\) and large \(t\). For
every positive ray coordinate the difference between
\(\log_2 M_i/t\) and the wrapper's rate is bounded by
\[
  h_2(2(e+\xi))/t+
  2(e+\xi)\log_2 M_i/t
\]
plus the arbitrarily small rate slack. Hence some enumerated
rectangle strictly dominates the query on its positive
coordinates. Zero coordinates can use singleton messages.
This gives a search that halts exactly when the capacity
is larger than \(r\), including negative \(r\) by nonnegativity.
Two-sided semidecision would bracket the finite capacity to a
prescribed width, and a certified approximation oracle
would semidecide both strict comparisons.

### Common normal series for the quotients

Choose a series \(G=G_0\supseteq G_1\supseteq\cdots
\supseteq G_\ell=\{1\}\) with every \(G_j\) normal in \(G\) and
each factor an elementary abelian group over a prime field.
One construction refines the derived series: in each abelian
factor, take its primary components and the successive powers
of each primary prime. These subgroups are characteristic in
the abelian factor, so their preimages are normal in \(G\).

For each \(s\), use the image filtration \(H_{s,j}=\pi_s(G_j)\).
Its \(j\)th successive quotient \(V_{s,j}=H_{s,j}/H_{s,j+1}\)
is an elementary abelian quotient over the same prime
\(\mathbb F_{p_j}\) as \(V_j=G_j/G_{j+1}\), possibly zero-dimensional.
The induced map \(L_{s,j}:V_j\to V_{s,j}\) is linear and
surjective. Fix one section into \(G_j\) of each \(V_j\),
and likewise one section into \(H_{s,j}\) of each \(V_{s,j}\).
Every group element has a unique ordered product of its section
representatives, by successively taking the quotient and
left-dividing out its representative. Denote the noise digits
by \(N_{s,j}\), and write \(N_{s,<j}\) for the already recovered
digits or their ordered product as appropriate.

### Successive decoding

Fix a controller type approaching \(Q\). At each layer \(j\)
send an independent field message vector \(u_j\) through
independent uniform linear generators \(B_{j,t}\) to the source
digit \(x_{j,t}=B_{j,t}u_j\in V_j\). The actual source symbol
is the ordered product of the section representatives of its
digits. The decoder knows the controller word from the output.

Under correct decoding of layers \(<j\), the decoder knows the
source prefix \(x_{<j}\) and the noise prefix \(N_{s,<j}\)
as actual products in the respective groups. On each coordinate
it forms
\[
  \pi_s(x_{<j})^{-1}\,[\pi_s(x)N_s]\,N_{s,<j}^{-1}
   =\pi_s(x_{\ge j})\,N_{s,<j}N_{s,\ge j}N_{s,<j}^{-1}.
\]
Both factors on the right lie in \(H_{s,j}\). On projecting
to \(V_{s,j}\), the result is the additive observation
\[
       L_{s,j} B_{j,t}u_j+\widetilde N_{s,j},
       \qquad
       \widetilde N_{s,j}=
           \operatorname{Ad}(N_{s,<j})(N_{s,j}).
\]
Conjugation is well-defined on the quotient because
\(H_{s,j},H_{s,j+1}\) are normal in \(H_s\).
It acts by a linear automorphism. The decoder knows the
automorphism and the conditional law of the transformed digit.
In particular
\(H(\widetilde N_{s,j}\mid N_{s,<j})=
H(N_{s,j}\mid N_{s,<j})\).
Once the data digit is decoded, the decoder subtracts it
and applies the inverse automorphism to recover the actual
noise digit for the next stage. This construction retains
the conjugation term even for noncentral factors.

For each \(j\) use rates just below the nonnegative quantity
\[
  a_j(Q)=\sum_s Q(s)
        [\log_2|V_{s,j}|-H(N_{s,j}\mid N_{s,<j})].
\]
A zero-rate layer has a single message and the decoder can
still recover its noise digit. Otherwise let the decoder
test possible messages against the conditional noise set
\[
 \left\{\tilde z^n:
 -\log_2 P(\tilde z^n\mid N_{<j}^n,s^n)
       \le \sum_t H(N_{s_t,j}\mid N_{s_t,<j})+n\eta\right\}.
\]
Given the prefixes, each candidate word in the set has
conditional probability at least two to the negative threshold,
so the set size is at most two to that threshold. For the
true noise the probability of missing this set tends to zero
uniformly over controller words of the chosen type.
In fact the information values at different times are
independent before conditioning and uniformly bounded on
their finite positive-probability support. Their mean is the
sum of the conditional entropies in the threshold.
Chebyshev's inequality proves the uniform bound.

For a nonzero difference of field messages, each image
\(L_{s_t,j} B_{j,t}(u-u')\) is uniform on its output
quotient and independent across times and of the noise.
The probability over the random generators of a competing
message in the noise set is bounded by the set size divided
by \(\prod_t|V_{s_t,j}|\). A union bound is exponentially
small with a fixed strict slack and small enough \(\eta\).
For fixed generators the event consisting of a true noise
miss or a collision from some nonzero message difference
depends only on the noise and the fixed controller word.
It is independent of every transmitted data message.

Take the union of these events across layers, defining each
event with the true earlier noise digits. The actual decoding
succeeds when none occurs, by induction. Averaging over the
generators and all controller words of the chosen type, its
probability tends to zero. Fix generators with at most that
average and discard at most half of the controller words,
retaining those whose union-event probability is at most
twice the average. The resulting deterministic rectangle
has vanishing maximal error. The type-class cardinality
gives the second rate \(H(Q)\) in closure, and chain rule
gives the first rate
\[
   \sum_j a_j(Q)=\sum_s Q(s)[\log_2|H_s|-H(N_s)] .
\]
The argument gives codes for every sufficiently large length
at strictly smaller positive rate coordinates. Restrict either
message set for exact floor sizes.

### Converse and ray formula

The ordinary average-error converse here also follows
directly from Fano's inequality. Independent uniform messages
give independent source and controller words. Given the
controller word, a data symbol contributes at most
\(\log_2|H_s|-H(N_s)\) conditional mutual information.
The controller's message is mediated by its word, whose
entropy is at most the sum of its per-coordinate entropies.
Subadditivity and concavity of entropy give the rectangle for
the average of the one-coordinate controller laws. The
union of rectangles is compact by continuity and compactness
of the simplex. It is convex by entropy concavity. Combining
with the maximal-error construction proves Claim 2.

For a rational ray \((\alpha,\beta)\ne(0,0)\), maximize
\[
  \min\bigl\{\textstyle\sum_s Q(s)c_s/\alpha,\ H(Q)/\beta\bigr\}
\]
over the finite simplex, omitting any term with zero denominator.
The ray supremum is unchanged by closing the achievable region
because every smaller point on a ray is dominated by a sufficiently
close achievable point, including when one ray coordinate is zero.
The maximum is uniformly computable using rational simplex grids
and an explicit entropy continuity bound. When a group
representation is not supplied, the class can be recognized
by enumerating multiplication tables and maps on the finite
given alphabets, after relabeling used outputs with their
observed controller and quotient indices. The rational law
of \(N_s\) is determined by the channel row at the identity.

### Deterministic cosets without the quotient hypotheses

Suppose first that \(G\) is solvable, with the elementary abelian
normal series above, and allow \(K_s\) to be nonnormal. After decoding
the source prefix \(x_{<j}\) of a coordinate, the receiver can
left-translate its known coset and intersect it with \(G_j\).
The result is
\[
  (x_{<j}^{-1}xK_s)\cap G_j=x_{\ge j}(K_s\cap G_j).
\]
Its image in the elementary abelian group \(V_j\) is the coset of
the subspace \(D_{s,j}=(K_s\cap G_j)G_{j+1}/G_{j+1}\)
specified by the current source digit. The observable label
thus supplies the linear quotient \(V_j\to V_j/D_{s,j}\)
with zero noise. The layer construction above applies, and
the output alphabet sizes telescope:
\[
 \prod_j |V_j/D_{s,j}|
 =\prod_j\frac{[G_j:G_{j+1}]}{[K_s\cap G_j:K_s\cap G_{j+1}]}
 =[G:K_s].
\]
This proves the first deterministic extension.

For arbitrary finite \(G\) and normal \(K_s\), choose a chief series
of \(G\), so that \(G_j/G_{j+1}\) has no nontrivial proper subgroup
normal in \(G/G_{j+1}\). Such a series is obtained by successively
choosing maximal proper \(G\)-normal subgroups. Each state either
reveals the entire current factor or erases it. Indeed the kernel
of the induced map on that factor is normal under the action of
\(G\), so it is trivial or the whole factor. In place of a field
structure on the factor group, fix an arbitrary bijection from its
underlying set to the product of field alphabets given by the
prime factorization of its cardinality. When the factor is revealed
the receiver can invert the quotient isomorphism and learn all these
field coordinates. In the erased positions it receives none.
Independent random linear maps over these fields therefore give the
same full-rate erasure construction at each layer. In more detail,
if \(n_j\) positions reveal the factor, a linear code of dimension
\(k<n_j\dim V\) on a field component \(V\) has a nonzero difference
in the kernel with probability at most \(p^{k-n_j\dim V}\).
With fixed strict rate slack the bound decays exponentially.
A good controller word has simultaneous injectivity on every
layer, and a single fixed data encoder works for at least half
of the controller type by the same averaging argument. The per-state
product of visible factor sizes is \([G:K_s]\), by applying the
normal series to \(G/K_s\). The converse for both extensions
uses only the number of cosets at each state and the revealed
controller, as before.

## Verification

I checked the group product and normal subgroup quantifiers,
including image layers of size one and noise laws with zeros.
The conjugated conditional noise seen at stage \(j\) depends
on the earlier actual noise, which is known whenever the
preceding stage tests all succeed. The event used for expurgation
is the same for every data message. The finite-code wrapper
accounts for both independent encoders, the floor sizes
and bounded padding in the frozen definition.
No Lean formalization is claimed.

## Dead ends

The wrapper certifies that some rate is achievable from a
finite code. It cannot certify that all longer codes lie
below a given ray threshold. Lower and upper semicomputability
remain different tasks. For general regular partitions, the normal
series still requires a common group representation. The six-symbol
example in the prior attempts has intersecting nested blocks
of sizes two and three and can have no common group
identification. Neither result settles that example or the
general approximation question.

## References and novelty check

- [Field switching MACs](2026-12-02-claude-opus-5-5-linear-switching-mac.md)
  and [independent audit](2026-12-02-gemini-audit.md).
- [Mixed fields and joint additive noise](2026-12-02-codex-open-network.md).
  Its noise-conditioning and controller-only expurgation are retained here.
- R. Ahlswede and N. Cai, “Semi-noisy deterministic multiple access
  channels,” Theorems 6.2 and 6.3 and the regular switching problem.
  [Author copy](https://www.math.uni-bielefeld.de/ahlswede/homepage/public/163.pdf)
- A. G. Sahebi and S. S. Pradhan, “Asymptotically good codes over
  non-Abelian groups.” [Author version](https://arxiv.org/abs/1202.0863)
- M. Heidari, F. Shirani Chaharsooghi, and S. S. Pradhan,
  “Beyond group capacity in multi-terminal communications,” ISIT 2015.
  [Author copy](https://homes.luddy.indiana.edu/mheidar/files/isit15.pdf)

I searched for “regular semi-noisy multiple access solvable group,”
“nonabelian group code maximal error switching MAC,” and “maximal-error
MAC finite-code computability amplification.” The group-code literature
addresses algebraic encoders and multilevel point-to-point coding.
I found no statement of the solvable-quotient deterministic
maximal-error region with the conditional conjugation step, or of
the two deterministic subgroup-coset extensions. The
finite-code wrapper combines standard concentration and greedy
Hamming packing for the precise frozen rational-ray query.
