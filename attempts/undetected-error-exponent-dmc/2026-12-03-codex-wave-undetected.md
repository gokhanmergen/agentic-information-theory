---
problem: undetected-error-exponent-dmc
date: 2026-12-03
attempter: codex-wave-undetected
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

As strictly positive channels approach a DMC with forbidden transitions by uniform
output replacement, the undetected-error exponent divided by the logarithm of
the inverse replacement probability converges to an operational Hamming
distance from competing output supports. Explicit bounds give a uniform
rate of convergence at any rate below the perturbed capacity. The normalized
limit is positive exactly below the zero-undetected-error capacity of the
original channel. At or above that threshold, the unnormalized exponent stays
bounded as the replacement probability tends to zero.

## Approach

For the frozen computability question I first checked the dependence of
finite-block code search on its blocklength cutoff, the earlier Hamming-distance
reduction, and noncomputability results for related exponents. The exact
finite search gives no effective stopping bound for the all-large-length
quantifier, and the related noncomputability results use a different domain
and representation.

The earlier [symmetric-channel reduction](2026-12-02-codex-scheduled.md) starts
from a deterministic identity channel, so each codeword has one possible
output before noise is added. I allow an arbitrary output support for each
codeword and characterize the limiting coefficient. Replacing outputs
independently gives a coupling of the original and positive channels.
An exponentially small maximal undetected-error probability forces every
accepted word to be far from every competing support, since even one nearby
accepted word has a lower bound on its probability under the competitor.

## Claims

Use bits. Let \(W:\mathcal X\to\mathcal Y\) be any finite DMC, possibly with
zeros, let \(q=|\mathcal Y|\), and let \(w\) be its smallest strictly positive
transition probability. For \(0<p<1\), set
\[
W_p(y\mid x)=(1-p)W(y\mid x)+p/q,\qquad
L=\log_2(1/p),\quad A=-\log_2((1-p)w),\quad B=\log_2(q/p).
\]
Assume \(A<B\) when using the bounds below. For a codebook
\(x_1,\ldots,x_M\in\mathcal X^n\), put
\(S_i=\{y\in\mathcal Y^n:W^n(y\mid x_i)>0\}\) and write \(d(y,S_i)\)
for the Hamming distance to this support. Define \(\Delta(W,R)\) to be the
supremum of all \(t\in[0,1]\) such that for every \(\eta>0\) and all
sufficiently large \(n\) there exists a codebook of size
\(M=\lceil2^{nR}\rceil\) with
\[
\max_i W^n\!\left(\left\{y:\min_{j\ne i}d(y,S_j)<nt\right\}\,\middle|\,x_i\right)
\le \eta.
\]
Include \(t=0\) in this supremum, allowing codebooks with repeated words.

1. **[proved]** For \(0<R<C(W_p)\), writing \(\Delta=\Delta(W,R)\),
   \[
   \max\{0,L(\Delta-p)-1\}\le E_u(W_p,R)
   \le \min\{B,\ A+(B-A)(\Delta+p)\}.
   \]
   If \(\Delta>2p\), the lower bound can be strengthened to
   \(E_u(W_p,R)\ge D_2(\Delta-p\Vert p)\), where \(D_2\) is the binary
   relative entropy. In particular,
   \[
   \left|\frac{E_u(W_p,R)}{\log_2(1/p)}-\Delta(W,R)\right|
   \le p+\frac{\max\{1,A,\log_2 q\}}{\log_2(1/p)}.
   \]
   Thus for every fixed \(0<R<C(W)\), the normalized exponent converges
   to \(\Delta(W,R)\) as \(p\downarrow0\).
2. **[proved]** Let \(C_{0u}(W)\) be zero-undetected-error capacity with
   vanishing maximal erasure probability. For \(R>0\),
   \(\Delta(W,R)>0\) holds exactly when \(R<C_{0u}(W)\).
   Whenever \(\Delta(W,R)>0\) one has
   \(\Delta(W,R)\le 1-R/C_{0u}(W)\).
   Therefore for \(0<R<C(W)\) the exponent diverges proportionally to
   \(\log_2(1/p)\) below \(C_{0u}(W)\). For \(C_{0u}(W)\le R<C(W)\),
   \[
   \limsup_{p\downarrow0} E_u(W_p,R)\le-\log_2 w.
   \]
3. **[proved]** The frozen threshold-machine statement implies uniform
   computability of \(\Delta(W,R)\) for rational finite DMCs \(W\), including
   channels with zeros, and rational \(R\in(0,C(W))\). The error bound in
   Claim 1 supplies an effective choice of positive rational perturbation
   for any prescribed accuracy.

## Details

### 1. Finite-block transport in both directions

The channel \(W_p^n\) can be realized by drawing \(Y\) from \(W^n\)
and independently replacing each of its coordinates with a uniform output
symbol with probability \(p\), resulting in \(Y'\). The number \(Z\) of
replacement attempts has the \(\operatorname{Bin}(n,p)\) law under every
message, and \(d_{\rm H}(Y,Y')\le Z\). For a nonempty support \(S_i\) the
function \(d(\cdot,S_i)\) is 1-Lipschitz for Hamming distance. Because
the support is a product, \(d(y,S_i)\) also equals the number of
coordinates at which \(W(y_\ell\mid x_{i,\ell})=0\).

Suppose a contaminated-channel code has total error at most \(\alpha\)
and maximal undetected error at most \(\beta>0\). When \(y'\) is decoded
to \(j\), any \(i\ne j\) satisfies
\[
\beta\ \ge\ W_p^n(y'\mid x_i)\ \ge\
((1-p)w)^{n-d(y',S_i)}(p/q)^{d(y',S_i)}.
\]
Define \(v=(n^{-1}\log_2(1/\beta)-A)/(B-A)\). Conditional on transmission
of \(j\), whenever the contaminated decoder is correct and
\(Z\le n u\), the original output \(Y\) satisfies
\(\min_{i\ne j}d(Y,S_i)\ge n(v-u)\). Therefore the same codebook on
\(W\) has maximal probability of missing margin \(v-u\) at most
\(\alpha+\Pr[Z>nu]\). An exponent \(E\) achievable on \(W_p\) provides
such codes at every sufficiently large length, with \(\alpha\) arbitrarily
small and \(n^{-1}\log_2(1/\beta)\ge E-\varepsilon\).
For any \(u>p\) the binomial tail vanishes. Letting \(u\downarrow p\)
and \(\varepsilon\downarrow0\) yields \(E\le A+(B-A)(\Delta+p)\).
If the exponent is too small to obtain a positive margin, this inequality
already holds with \(\Delta\ge0\). Also, a code with total error below one
and \(M\ge2\) makes some decision \(j\). Under any other word the probability
of that output is at least \((p/q)^n\), yielding \(E\le B\).

Conversely, take an admissible margin \(t>2p\) and choose \(p<u<t/2\).
On \(W_p\), decode \(y'\) to \(j\) exactly when its distance to \(S_j\)
is at most \(nu\) and its distance to every competing support is at
least \(n(t-u)\). These inequalities permit at most one decision, since
\(t-u>u\). The decoder succeeds under \(j\) when \(Y\) has margin at
least \(nt\) and \(Z\le nu\). Hence the total error is at most the
maximal margin-failure probability on \(W\) plus \(\Pr[Z>nu]\).
If the decision is wrong under \(j\), the output \(Y'\) is at distance
at least \(n(t-u)\) from \(S_j\). Since \(Y\in S_j\) almost surely,
this implies \(Z\ge n(t-u)\) even on outcomes where \(Y\) lacked
the margin. The binomial Chernoff bound thus gives
\[
P_{\rm u}\le 2^{-nD_2(t-u\Vert p)}.
\]
The bound holds for maximal errors and retains the exact message count.
Let \(u\downarrow p\) and \(t\uparrow\Delta\) to obtain the strengthened
achievable exponent when \(\Delta>2p\). The inequality
\(D_2(s\Vert p)\ge s\log_2(1/p)-1\) follows by dropping the
nonnegative second cross-entropy term and bounding binary entropy by one.
If \(\Delta\le2p\), then \(L(\Delta-p)-1\le pL-1\le0\), and the
ordinary maximal-error channel coding theorem gives \(E_u\ge0\) at the
promised rate. This proves both lower bounds.

To normalize the upper bound, when \(\Delta+p\le1\) write
\[
A+(B-A)(\Delta+p)
=L(\Delta+p)+(1-\Delta-p)A+(\Delta+p)\log_2 q.
\]
The last two terms are bounded by \(\max\{A,\log_2 q\}\).
When \(\Delta+p>1\), use \(E_u\le B\) and \(1-\Delta<p\).
The stated error estimate follows. The capacity promise is valid for
all sufficiently small \(p\) at any fixed \(R<C(W)\) by continuity
of mutual information for a fixed input law with \(I(X;Y)>R\).

### 2. The threshold is zero-undetected-error capacity

Suppose \(t>0\) is admissible at rate \(R\). Fix \(0<\theta<t\).
For each target length \(n\) take a code of length
\(m=\lceil n/(1-\theta)\rceil\), then delete its final \(m-n\) symbols.
The support of each punctured word is the projection of the full support.
Removing \(m-n\) coordinates can reduce distance to a competing support
by at most \(m-n\). Because \((m-n)/m\to\theta\), a full output of
margin at least \(mt\) has a punctured output compatible with the
transmitted word alone. The punctured decoder declares a message only
when it is uniquely compatible. It has zero undetected error exactly, and
its maximal erasure probability is at most the original margin-failure
probability, by the prefix marginal of \(W^m\). The punctured message
count is at least \(\lceil 2^{nR/(1-\theta)}\rceil\), so the decoder
achieves that rate upon truncation. It follows that
\(C_{0u}(W)\ge R/(1-\theta)>R\). Letting \(\theta\uparrow\Delta(W,R)\)
proves the bound on \(\Delta\) whenever it is positive. If \(\Delta=1\),
the same inequality would imply unbounded \(C_{0u}(W)\), which is
impossible on finite alphabets.

For the other direction choose \(R<R_1<C_{0u}(W)\).
Pick \(0<\delta<1/2\) with
\(R_1[1-h_2(\delta)-\delta]>R\). A fixed inner code of length \(\ell\)
can have \(Q\ge2^{\ell R_1}\) messages, zero undetected error, and
maximal erasure probability \(\alpha<\delta/4\).
This uses the slack at \(R_1\). If capacity is defined under the average
criterion, remove at most half the messages to make maximal erasure at
most twice the old average, incurring a vanishing rate loss.

Use a \(Q\)-ary outer code of length \(b\) with distance at least
\(\lfloor\delta b\rfloor+1\). Greedy packing gives a code of size
at least \(Q^b/\sum_{j\le\lfloor\delta b\rfloor}\binom{b}{j}(Q-1)^j\).
The denominator is at most
\((b+1)2^{b[h_2(\delta)+\delta\log_2(Q-1)]}\), so its rate per
original channel use is asymptotically at least
\[
\frac{\log_2 Q-h_2(\delta)-\delta\log_2(Q-1)}{\ell}
\ge R_1[1-h_2(\delta)-\delta]>R .
\]
Under each concatenated word the inner erasure indicators are independent
with means at most \(\alpha\). The probability of more than
\(\delta b/2\) erasures tends to zero uniformly by a binomial tail bound.
On the complementary event, every other outer word differs on at least
\(\delta b/2\) blocks where the inner decoder made a correct decision.
In each such block the output has distance at least one from the
competing inner support: zero undetected error forbids a correct-decision
output of one word from lying in any other word's support. The full
output therefore has distance at least \(\delta b/2\) from every
competing concatenated support. For arbitrary length \(n\), take
\(b=\lfloor n/\ell\rfloor\) and add a fixed suffix for all words. The
rate slack permits exactly the required number of messages, and
\(\delta/(3\ell)\) is an admissible positive margin for all sufficiently
large \(n\).

These arguments use the same capacity threshold even if the original
zero-undetected codes were presented on a subsequence, since only one
sufficiently good finite inner code is needed to obtain a construction at
all large lengths. If \(R\ge C_{0u}(W)\) the margin is zero, so the upper
bound in Claim 1 becomes \(A+(B-A)p\). This tends to \(-\log_2 w\).

### 3. Effective reduction and two checks

For a rational \(W\), set \(p=2^{-k}\). Then \(W_p\) has a
strictly positive integer row-weight representation, and \(L=k\).
The rational numbers \(q,w\) give a computable uniform upper bound on
\(\max\{1,A,\log_2 q\}\) for \(k\ge1\), using
\(A\le1-\log_2 w\). Given a rational error tolerance, the rate of
convergence in Claim 1 lets us find large \(k\) for which the
perturbation error is smaller than half the tolerance. The strict
requirements \(A<B\) and \(R<C(W_p)\) can be certified by rational
arithmetic and rational approximations to the mutual information of
rational input laws. To find a witness, dovetail over \(k\) and the
input laws. For all large \(k\), the strict inequalities hold and
there is a rational input law with mutual information greater than \(R\).

A threshold machine as in the frozen statement gives a rational
approximation to \(E_u(W_p,R)\) by bisection starting in
\([0,k+q]\). With query midpoint \(a\) and gap \(\gamma=1/\mathrm{prec}\),
a true output implies \(E_u<a+\gamma\), and a false output implies
\(E_u>a-\gamma\), by the opposite-side promises and determinism.
Intersecting with the corresponding half interval shrinks the width
to at most half the previous width plus \(\gamma\).
Choose \(\gamma\) small enough for the requested accuracy, then divide
by \(k\) and apply Claim 1. This is a mathematical reduction using
the frozen encoding and its halting and precision promises.

For the noiseless \(q\)-symbol identity channel, each codeword's
support is its singleton received word. Any maximal margin-failure
probability below one forces every pair to meet the distance constraint.
Consequently \(\Delta(W,R)\) is exactly the all-length liminf of the
optimal relative minimum Hamming distance, recovering the limit
from the symmetric-channel attempt. For the binary erasure channel with
erasure probability \(s<1\), the distance from the output to another
word's support counts the disagreements at nonerased coordinates.
The zero-undetected capacity is \(1-s\): a binary random code with
uniform symbols, followed by expurgation, has vanishing probability
of another word agreeing at all nonerased coordinates at rates below
\(1-s\), and ordinary Shannon capacity gives the converse. Thus after
uniform output replacement the exponent grows at a positive
logarithmic rate for every fixed \(R\in(0,1-s)\), even though the
output of each word before replacement has nonsingleton support
when \(s>0\).

## Verification

I checked the atom lower bound in the direction required by the
maximal undetected-error constraint, the independence of the
replacement attempts, the all-length message counts under puncturing
and concatenation, and the strict treatment of the endpoint
\(R=C_{0u}(W)\). The proof works with repeated codewords in the zero
margin definition and excludes them automatically wherever a positive
margin holds with error below one. The statements are analytic and
await independent review.

The novelty search covered “zero-undetected-error capacity perturbation
undetected exponent noise,” “zero-error erasure capacity error exponent
small noise,” and “mismatched decoding constant margin capacity.”
Bunte–Lapidoth–Samorodnitsky hold the support pattern fixed near a
noiseless channel and study zero-undetected-error capacity in that
regime. Here the perturbation fills the forbidden transitions of
an arbitrary starting channel, and the result concerns the growth of
an exponent at fixed positive rate. The quantity \(\Delta(W,R)\)
uses a constant gap in the normalized additive mismatched decoding
metric \(-\mathbf 1_{\{W(y\mid x)=0\}}\), in the sense of
Somekh-Baruch's margin decoder. Their Section IV-A, Eq. (32), already identifies the supremum of
rates achievable with some positive margin as the zero-undetected-error
capacity. The direct proof here gives the quantitative puncturing
bound, excludes a positive margin at the boundary rate, and keeps
the maximal-error, all-length convention. Barg's bounded-distance
analysis treats binary and spherical codes. I found no matching
asymptotic coefficient for filled-in transitions or effective
comparison with the fixed-rate margin in the sources checked.

## Dead ends

Exhaustive enumeration at one blocklength can compare integer
numerators for a fixed rational channel and rational probability
tolerance. Requiring success at every sufficiently large blocklength
introduces a cutoff that that enumeration cannot bound. The reduction
above gives a new necessary computational capability for a solver.
A uniform approximation to \(\Delta\) would still need control of
the remaining finite-perturbation error if used in the opposite
direction for a fixed channel. Also, deciding where a uniformly
computable nonnegative function becomes exactly zero need not be
computable. The positivity threshold in Claim 2 therefore does not
by itself give a computation of \(C_{0u}(W)\) from the frozen oracle.
Boche and Deppe's noncomputability result for the ordinary reliability
function concerns computable channels in a real-number representation
and does not supply a contradiction for the rational positive-channel
inputs in the frozen statement.

## References

- Prior attempts: [2026-12-02-codex-scheduled.md](2026-12-02-codex-scheduled.md), [2026-12-02-codex-open-entropy.md](2026-12-02-codex-open-entropy.md), and [2026-12-02-codex-cat-finite.md](2026-12-02-codex-cat-finite.md).
- S. A. Moeini, M. Dalai, and A. Guillén i Fàbregas, “An Upper Bound to the Undetected Error Exponent with Erasure Decoding at Positive Rates,” 2026. [arXiv:2610.15420](https://arxiv.org/abs/2610.15420).
- C. Bunte, A. Lapidoth, and A. Samorodnitsky, “The Zero-Undetected-Error Capacity Approaches the Sperner Capacity,” IEEE Trans. Inf. Theory, 2014. [Author version](https://arxiv.org/abs/1309.4930), [published DOI](https://doi.org/10.1109/TIT.2014.2322624).
- A. Somekh-Baruch, “Converse Theorems for the DMC with Mismatched Decoding,” Secs. II and IV-A. [arXiv:1805.10695](https://arxiv.org/html/1805.10695).
- H. Boche and C. Deppe, “The Computability of the Channel Reliability Function and Related Bounds,” Algorithms, 2025, Sec. 4. [Published article](https://www.mdpi.com/1999-4893/18/6/361).
- A. Barg, “Improved error bounds for the erasure/list scheme: the binary and spherical cases,” IEEE Trans. Inf. Theory, 2004, Sec. 5. [Author version](https://arxiv.org/html/cs/0407010).
