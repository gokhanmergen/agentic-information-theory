---
problem: lossless-source-coding-two-helpers
date: 2026-12-03
attempter: codex-attack-two-helpers
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

For additive targets, the helper-only weighted optimum is attained in the
three-encoder optimization as soon as the main encoder costs at least as
much as both helpers combined. This embeds the general binary
Körner–Marton sum-rate promise problem at the fixed weights $(2,1,1)$.
There are single-letter formulas for independent and deterministically
nested helpers. For general sources, the block upper bounds converge
uniformly on fixed alphabets with bounded weights, with the convergence
rate left open.

## Approach

I first tested the general time-index converse by retaining the actual
messages and revealing past helper observations. This gives exact
regions when the resulting auxiliary laws factor in the required form.
For modulo sums, I used the main encoder's rate to cap the entropy
still missing after the two helper messages, then supplied that missing
information with two identical conditional linear syndromes. Finally, I
used a source-mixture comparison to test whether the block formula of
[the earlier attempt](2026-12-02-codex-open-quantum.md) could provide
a general halting algorithm.

Write $F(P;\alpha)$ for the operational weighted infimum, with all
entropies measured in bits. The convex upward closure of a collection of
rate vectors means their closed convex hull plus arbitrary nonnegative
rate slack.

## Claims

1. **[proved]** Suppose $X=g_1(Y_1)+g_2(Y_2)$ in a finite field. Each
   achievable $(R_0,R_1,R_2)$ gives an achievable
   $(0,R_1+R_0,R_2+R_0)$. Therefore if $\alpha_0\ge\alpha_1+\alpha_2$,
   $F(P;\alpha)$ equals the optimum with $R_0=0$. In the binary
   case this gives a computable reduction from the frozen
   Körner–Marton sum-rate promise problem to the frozen two-helper
   weighted-rate promise problem at the fixed prices $(2,1,1)$.
2. **[proved]** If $Y_1$ and $Y_2$ are independent, the region is the
   convex upward closure of
   $(H(X\mid U_1,U_2),I(Y_1;U_1),I(Y_2;U_2))$ under
   $P_{X,Y_1,Y_2}P_{U_1\mid Y_1}P_{U_2\mid Y_2}$, with
   $|\mathcal U_i|\le|\mathcal Y_i|+2$.
3. **[proved]** If $Y_2=f(Y_1)$ almost surely, the region is the convex
   upward closure of $(H(X\mid U,V),I(Y_1;V\mid U),I(Y_2;U))$
   under $P_{X,Y_1,Y_2}P_{U\mid Y_2}P_{V\mid U,Y_1}$. It suffices
   that $|\mathcal U|\le|\mathcal Y_2|+3$ and
   $|\mathcal V|\le|\mathcal Y_1|+2$. The same formulas give an
   outer bound for the stochastic Markov chain $X-Y_1-Y_2$. In that
   stochastic setting, if $\alpha_1\le\alpha_2$, the weighted
   optimum equals the one-helper Ahlswede–Körner–Wyner optimum
   with helper $Y_1$.
4. **[proved]** For any fixed alphabets, $P(z)\ge\lambda Q(z)$ at every
   cell and $0\le\lambda\le1$ imply
   $F(P;\alpha)\ge\lambda F(Q;\alpha)$. As a consequence,
   $F$ is continuous jointly in the source law and positive weights, and
   the dyadic block upper bounds converge uniformly over the whole
   source simplex and any compact set of positive weights. With the
   helper-pair marginal fixed, there is also an explicit entropy
   continuity bound.

## Details

### 1. Additive targets and a finite main price

Take an original length-$n$ code with helper messages $M_i$, main
rate close to $R_0$, and error tending to zero. By Fano's inequality,
$$H(X^n\mid M_1,M_2)\le\log|\mathcal M_0|+1+nP_e\log|\mathcal X|.$$
Fix such an $n$ and repeat its helper encoders on $k$ independent blocks
with the same law, transmitting their messages directly. The decoder
therefore knows $k$ independent repetitions of $S=(M_1,M_2)$.
The original main message is discarded.

Let $L$ be an $r$-by-$nk$ matrix of independent uniform entries of the
field $\mathbb F_q$. Each helper sends the syndrome of its own
$nk$-symbol sequence of $g_i$ values. Their sum gives $LX^{nk}$.
For any distinct vectors $x,x'$, the collision probability is
$q^{-r}$. Given the repeated side information, the conditional
typical list of length-$n$ super-symbol strings has size at most
$2^{k(H(X^n\mid S)+\eta)}$ and contains the true string with
probability tending to one. Taking
$r=\lceil k(H(X^n\mid S)+2\eta)/\log_2 q\rceil$ makes the union
bound for an incorrect colliding string at most $2^{-k\eta}$.
Some deterministic matrix achieves this average error bound
plus the atypical probability, for every sufficiently large $k$.
The added bits per source symbol at each helper approach
$H(X^n\mid S)/n$. For arbitrary lengths, each helper sends the field
values for fewer than $n$ leftover symbols directly. Given any
positive target slack, first choose $n$ with small original rate and
Fano slack, then take enough repetitions. Rates strictly below a
given slack budget fit the floored alphabet sizes used in the
operational definitions. This proves the projection.

When $\alpha_0\ge\alpha_1+\alpha_2$, projecting an arbitrary achievable
triple adds at most its original main cost to the helper cost. The
helper-only feasible set is also a subset of the original feasible set.
Hence the two infima coincide, including at equality of the prices.

More generally, write $G$ for the helper-only weighted optimum and
$a=\alpha_1+\alpha_2$. The projection gives
$aR_0+\alpha_1R_1+\alpha_2R_2\ge G$. Thus
$$G\min\{1,\alpha_0/a\}\le F(P;\alpha)
 \le\min\{G,\alpha_0 H(X)\}.$$
If $G=aH(X)$, the bounds coincide for every main price.
For example, this applies at each binary source and pair of helper
prices where the weighted Körner–Marton corner is optimal in
Nair–Wang's Proposition 2.

For the binary reduction, identify the two Boolean symbols with
$\operatorname{Fin}2$ and put the supplied integer weight $w(y_1,y_2)$
in cell $(y_1\oplus y_2,y_1,y_2)$, with all other cells zero. The
two-helper input uses lengths $(2,2,2)$, prices $(2,1,1)$, and the
original $(p,q,\mathrm{prec})$. The helper-only coding region is the
modulo-sum region. In the operational definition, a main rate of zero
can permit a subexponential main alphabet. The projection at $R_0=0$
eliminates that alphabet entirely, so this convention causes no gap.
The unary tape transformation is computable, preserves the promise
gap verbatim, and composes with a halting answer machine. This is an
implication between the mathematical decision problems encoded by the
two Lean statements.

For example, let $S$ have any law on $\mathbb F_q$, let $Y_1$ be
uniform independent of $S$, and put $Y_2=S-Y_1$, $X=S$.
Both helpers are individually independent of $X$. The two cut-set
inequalities are $R_0+R_i\ge H(S)$ for $i=1,2$. They are sufficient
because $(H(S),0,0)$ and $(0,H(S),H(S))$ are achievable, the latter
by the random linear code above without side information. Any
nonnegative point satisfying the inequalities dominates a point on
their joining segment. Thus $F(P;\alpha)=
H(S)\min\{\alpha_0,\alpha_1+\alpha_2\}$ in this family.

### 2. Independent helpers

Let $M_i$ be the actual helper messages in a length-$n$ code.
Set $U_{i,t}=(M_i,Y_i^{<t})$. Independence of the two helper streams
and memorylessness give the factorization
$$P_{X_t,Y_{1,t},Y_{2,t},U_{1,t},U_{2,t}}
 =P_{X,Y_1,Y_2}P_{U_{1,t}\mid Y_{1,t}}P_{U_{2,t}\mid Y_{2,t}}.$$
Indeed, conditional on the current helper observations, the
remaining coordinates of each stream can be sampled independently,
and $X_t$ depends only on the current observations. Determinism of
the message and the mutual information chain rule give
$$H(M_i)=I(Y_i^n;M_i)=\sum_t I(Y_{i,t};U_{i,t}).$$
By entropy chain rule,
$$
H(X^n\mid M_1,M_2)
  \ge \sum_t H(X_t\mid M_1,M_2,Y_1^{<t},Y_2^{<t}).
$$
To see the inequality, add the two helper histories to each term
$H(X_t\mid M_1,M_2,X^{<t})$. Given those histories, the main past
is independent of the present and future triples and the helper
messages. Thus removing the main past leaves the conditioned entropy
unchanged. Use Fano on the left and time sharing on the right to
obtain the converse.

For achievability, apply the Berger–Tung inner bound on the two
helper streams, with the decoder obtaining both auxiliary codewords,
and separately bin $X^n$ conditioned on those words. More explicitly,
the helpers choose joint-typical descriptions by independent random
codebooks and covering at rates above $I(Y_i;U_i)$. The two marginal
source-and-codeword sequences are independent in the code ensemble
and each is invariant under simultaneous time permutations, using
the first codeword as a fallback on failure. Conditional on their respective types,
their independent random alignments yield the product joint type
with probability tending to one. The conditional typicality lemma
then includes $X^n$, drawn memorylessly given the two helper
sequences. Main random binning at rate above $H(X\mid U_1,U_2)$
decodes $X^n$ with vanishing error by the conditional typical set
size bound. Fix the codebooks and binning by averaging. Time sharing
and rate slack give the stated closure.

For the cardinality bound, fix the other helper's kernel and express
the distribution of $Y_i$ as a mixture of its posterior laws given
$U_i$. Each atom supplies $|\mathcal Y_i|-1$ marginal coordinates
and two entropy contributions, to $H(Y_i\mid U_i)$ and
$H(X\mid U_1,U_2)$. The latter contribution averages over the
fixed other helper and its independent observation. Applying
Carathéodory preserves all three rates using at most
$|\mathcal Y_i|+2$ atoms. Repeat for the other helper.

### 3. Nested and stochastically degraded helpers

In a code for a Markov source $X-Y_1-Y_2$, set
$U_t=(M_2,Y_1^{<t})$ and $V_t=M_1$. For the helper rates,
$$
\begin{aligned}
\sum_t I(Y_{1,t};V_t\mid U_t)&=H(M_1\mid M_2),\\
\sum_t I(Y_{2,t};U_t)&\le \sum_t I(Y_{2,t};M_2,Y_2^{<t})
=H(M_2).
\end{aligned}
$$
The inequality follows by data processing because, given $Y_2^{<t}$,
the strong helper's past is independent of $(Y_{2,t},M_2)$. The
main entropy chain rule, adding $Y_1^{<t}$ to the conditioning,
gives $H(X^n\mid M_1,M_2)\ge\sum_t H(X_t\mid U_t,V_t)$.
Here $X^{<t}$ drops out given $Y_1^{<t}$ because the main past is
conditionally independent of the weak helper past and all later
triples. Use Fano and time sharing.

At time $t$, memorylessness gives
$U_t-Y_{2,t}-(X_t,Y_{1,t})$ and
$X_t-Y_{1,t}-(U_t,V_t,Y_{2,t})$. If $Y_2=f(Y_1)$ the joint law has
the asserted product of kernels. Under stochastic degradation,
replace the actual conditional law of $V_t$ by $P_{V_t\mid U_t,Y_{1,t}}$
in that product. This preserves the marginals $(Y_{2,t},U_t)$ and
$(X_t,Y_{1,t},U_t,V_t)$, which determine the three entries of the
claimed outer bound.

In the deterministic case, helper 2 chooses a jointly typical
$U^n$ word from a public random codebook of rate above $I(Y_2;U)$.
Helper 1 can compute $Y_2^n$ from its own observation and find the
same selected word. Conditional typicality gives joint typicality
with $Y_1^n$. Helper 1 then chooses a jointly typical
$V^n$ word for $(U^n,Y_1^n)$ from a conditional codebook of rate
above $I(Y_1;V\mid U)$. This codebook is generated independently
given $U^n$ with product kernel $P_{V\mid U}$. Conditional covering
gives high probability of success. Conditional typicality includes
$X^n$, since given $Y_1^n$, the codeword selections are independent
of $X^n$. The decoder reads both indices and uses a main
Slepian–Wolf bin at rate above $H(X\mid U,V)$. Standard averaging
and time sharing give achievability.

To bound the alphabets, first reduce the support of $V$ for each
value of $U$ by representing the conditional law of $Y_1$ as a
mixture of posteriors. Preserve $|\mathcal Y_1|-1$ marginal
coordinates and the entropy contributions to $H(Y_1\mid U,V)$
and $H(X\mid U,V)$, requiring at most $|\mathcal Y_1|+2$ atoms.
The same labels can be reused across different $U$ values.
Then use Carathéodory on the atoms of $U$, each carrying its
conditional kernel for $V$. In addition to the
$|\mathcal Y_2|-1$ marginal coordinates, preserve
$H(Y_2\mid U=u)$, $I(Y_1;V\mid U=u)$ and $H(X\mid V,U=u)$
in expectation. This requires at most $|\mathcal Y_2|+3$ atoms.
The source kernel of $(X,Y_1)$ given $Y_2$ fixes the joint laws
needed to reconstruct each atom.

For stochastic degradation and $\alpha_1\le\alpha_2$, helper 1
can simulate the conditional law $P_{Y_2\mid Y_1}^{\otimes n}$
and use the two existing helper encoders, sending both messages.
The joint law with $X^n,Y_1^n$ is correct by the Markov property.
Represent the simulator as a mixture of deterministic mappings and
fix one with at most its average error. The total helper rate is
at most $R_1+R_2$ plus vanishing slack, at price $\alpha_1$.
This proves the one-helper optimum in the stated price cone.
Beyond that cone, even deterministic degradation can require both
helpers for optimality. Let $A,B$ be independent fair bits,
$X=Y_1=(A,B)$, $Y_2=A$ and $\alpha=(3,2,1)$. The region
contains $(0,1,1)$, of cost 3. The cut sets
$R_0+R_1\ge1$ and $R_0+R_1+R_2\ge2$ imply cost at least
3. Removing helper 2 forces $R_0+R_1\ge2$, with minimum
cost 4. Removing helper 1 forces $R_0\ge1$ and
$R_0+R_2\ge2$, again with minimum cost 4.

The finite cardinalities in Claims 2 and 3 make the corresponding
weighted minima computable on rational inputs. Minimize over the
compact product of kernel simplices, since a linear cost takes the
same infimum over the convex upward closure. Rational meshes
approximate every kernel entry. For fixed alphabets, the resulting
joint probabilities have an explicit uniform approximation bound
by telescoping the kernel products. Applying the finite-alphabet
entropy continuity bound to each joint entropy in the rate formulas
gives a computable objective error. A rational threshold gap thus
admits a halting decision in these cases.

### 4. Domination and uniform convergence

Use the previous attempt's block formula. For $\alpha_1\le\alpha_2$
put
$$
\begin{aligned}
C_n(P;\alpha;M_1,M_2)
  &=\alpha_0 H_P(X^n\mid M_1,M_2)+\alpha_1 H_P(M_1)
                 +\alpha_2 H_P(M_2\mid M_1),\\
F_n(P;\alpha)&=\min_{M_1,M_2} C_n(P;\alpha;M_1,M_2), \qquad
F(P;\alpha)=\inf_{n\ge1} F_n(P;\alpha)/n .
\end{aligned}
$$
For reversed helper prices swap the helpers. Equivalently take the
minimum of the two Slepian–Wolf corner costs for every pair of
helper maps, which proves continuity of $F_n$ across ties. There
are finitely many pairs of partitions of the input block alphabets.

Write $P=\lambda Q+(1-\lambda)P'$ and sample the mixture
independently in every coordinate. The endpoints $\lambda=0,1$
are immediate. Condition each entropy in $C_n$ on all mixture flags
and on all the complete triples of the $P'$ coordinates.
Conditioning can only decrease each term. For a given flag pattern
and filler tuple, the remaining $k$ coordinates have law $Q^{\otimes k}$.
The helper messages restrict to deterministic functions of their
respective $Q$-blocks, and the coordinates of $X^n$ outside the
$Q$-block are fixed. Hence the conditional block objective is at
least $F_k(Q;\alpha)\ge k F(Q;\alpha)$, with zero as the bound
if $k=0$. Average over the conditioning and use $\mathbb E[k]=n\lambda$.
The answer follows uniformly over all helper maps and lengths.

For fixed $\alpha$, if $P_j\to P$, then
$\lambda_j=\min_{z:P(z)>0} P_j(z)/P(z)\to1$ and
$F(P_j;\alpha)\ge\lambda_j F(P;\alpha)$. The minimum ratio
lies in $[0,1]$ since the sum over the support of $P$ is at most one.
This gives lower semicontinuity even at source laws with zeros.
The infimum of the continuous finite-block functions gives upper
semicontinuity. Componentwise bounds
$(1-\gamma)\alpha\le\alpha'\le(1+\gamma)\alpha$ and nonnegative
rates give joint continuity for positive $\alpha$, using the bound
$F(P;\alpha)\le\alpha_0\log|\mathcal X|$.

Independent concatenation implies subadditivity of $F_n$.
Consequently $F_{2^j}/2^j$ decreases to $F$, since the full
sequence of normalized values converges to the block infimum
by subadditivity. Dini's theorem gives uniform convergence on the
product of the source simplex and a compact set of positive weights.
In particular, on alphabets and at weights fixed in advance, there
is a single finite horizon for each target error over all source laws.
By Claim 1 the binary modulo-sum minimum sum-rate is also a uniform
limit of these finite-block upper bounds under the fixed binary embedding.

For an explicit interior estimate, if all cells of both $P,Q$ are
at least $\rho>0$ and $d$ is their total variation distance, apply
the domination inequality in both directions with
$\lambda=\max(0,1-d/\rho)$. This gives
$$|F(P;\alpha)-F(Q;\alpha)|\le
 \alpha_0\log|\mathcal X|\,d/\rho.$$
If the helper-pair marginal is fixed, a bound valid also at the
boundary follows by coupling $X,\widetilde X$ optimally conditional
on those same helpers. The unconditional mismatch probability is
$d$. Under independent repetitions of the coupling, all helper
messages are identical. For any messages $M=(M_1,M_2)$,
$$
H(X^n\mid M)-H(\widetilde X^n\mid M)
 \le H(X^n\mid\widetilde X^n)\le n H(X\mid\widetilde X),
$$
and the reversed inequality uses $H(\widetilde X\mid X)$.
Each is at most $h_2(d)+d\log(|\mathcal X|-1)$ for
$|\mathcal X|\ge2$, by Fano using the other coupled symbol as
the estimate. The helper message costs agree. Minimize over block
maps and pass to the infimum to get the same bound for
$|F(P;\alpha)-F(Q;\alpha)|$ multiplied by $\alpha_0$. For
$|\mathcal X|=1$ the cost is zero.

## Verification

I matched Claim 1 to the operational slack, floored alphabet sizes,
unary source input, positive integer costs, and two-sided promise
in both frozen definitions. Claim 3's fair-bit example verifies
that a one-helper drop requires a rate or price condition.
Claim 4 includes zero cells and ties in the helper prices.
These are mathematical arguments. The Lean modules were left
untouched and the full frozen claim remains open.

I searched for “lossless source coding two helpers independent
observations,” “many help one deterministically nested helpers,”
“weighted rate finite main rate Körner Marton,” and “many help one
computability uniform convergence.” The Gel'fand–Pinsker and
Courtade–Weissman settings assume independence given the target.
Claim 2 assumes unconditional independence and permits dependence
given the target. The Körner–Marton construction and later work on
structured computation supply the linear coding mechanism in Claim 1.
The extra step here is to keep arbitrary existing helper messages
as side information for the linear decoder, to make the embedding
exact at a finite main price. The related
[modulo-sum attempt](../korner-marton-modulo-sum/2026-12-02-codex-open-network.md)
uses conditional syndromes for a different operation, transferring a
code between source laws by local simulation.
Tsujino and Watanabe's Theorem 4 and Corollary 5 characterize the
binary source laws where Slepian–Wolf is optimal for modulo-sum
computation, giving a strict hybrid gain elsewhere. Claim 1 transfers
that classification to the fixed two-helper prices $(2,1,1)$.
The previous two-helper attempt gives the block
formula without a lower source-comparison bound. I did not find
these exact operational statements in the sources reviewed. This
attempt makes no priority claim for the elementary special cases.

## Dead ends

In the general time-index converse, helper messages can remain
correlated conditional on the current observations because their
other coordinates are correlated. Giving the past helps bound the
main entropy but does not recover the independent auxiliary
factorization. In the stochastically degraded case, the strong
helper generally cannot reproduce the weak helper's selected
codeword. The nested conditional covering argument uses that
ability explicitly.

The lower semicontinuity argument compares a source law with
nearby laws using the first law's unknown optimum. The resulting
uniform convergence theorem supplies a horizon by compactness,
without an effective way to find it from a specified error.
It therefore does not turn the infimum of computable upper bounds
into a halting test for the unrestricted promise problem.

## References

- [Previous two-helper attempt](2026-12-02-codex-open-quantum.md)
  and the frozen [two-helper](../../lean/InfoTheory/Problems/LosslessSourceCodingTwoHelpers.lean)
  and [Körner–Marton](../../lean/InfoTheory/Problems/KornerMartonModuloSum.lean)
  specifications.
- J. Körner and K. Marton, “How to encode the modulo-two sum of
  binary sources,” *IEEE Trans. Inf. Theory*, 25(2), 219–221, 1979.
  [Authors' institutional record](https://iris.uniroma1.it/handle/11573/16917).
- S. I. Gel'fand and M. S. Pinsker, “Coding of sources on the basis
  of observations with incomplete information,” *Problems Inf.
  Transmission*, 15(2), 115–125, 1979.
  [Original publication](https://www.mathnet.ru/php/archive.phtml?wshow=paper&jrnid=ppi&paperid=1487&option_lang=eng).
- T. A. Courtade and T. Weissman, “Multiterminal source coding under
  logarithmic loss,” *IEEE Trans. Inf. Theory*, 60(1), 740–761, 2014,
  especially the conditionally independent CEO setting in Sec. III.
  [Author's copy of the journal article](https://people.eecs.berkeley.edu/~courtade/pdfs/CourtadeWeissman_TransITJan2014.pdf).
- A. El Gamal and Y.-H. Kim, *Lecture Notes on Network Information
  Theory*, 2011, multiple access and distributed lossless and lossy
  coding chapters. [Author version](https://arxiv.org/abs/1001.3404).
- D. Krithivasan and S. S. Pradhan, “An achievable rate region for
  distributed source coding with reconstruction of an arbitrary
  function of the sources,” *Proc. IEEE ISIT*, 2008.
  [Author-hosted paper](https://web.eecs.umich.edu/~pradhanv/paper/isit08_3.pdf).
- C. Nair and Y. N. Wang, “On optimal weighted-sum rates for the modulo
  sum problem,” *Proc. IEEE ISIT*, 2020, pp. 2416–2420.
  [Authors' presentation](https://dustin-wang.github.io/ISIT2020weightedsumrate.pdf).
- Y. Tsujino and S. Watanabe, “The condition for structured coding to
  improve random coding in the binary modulo-sum problem,” 2026.
  [arXiv:2606.25570v2](https://arxiv.org/html/2606.25570v2).
- D. Malak, “Structured codes for distributed matrix multiplication,”
  including the discussion of asymmetric modulo sums and finite-field
  coding. [Author-hosted paper](https://www.eurecom.fr/publication/8754/download/comsys-publi-8754_1.pdf).
