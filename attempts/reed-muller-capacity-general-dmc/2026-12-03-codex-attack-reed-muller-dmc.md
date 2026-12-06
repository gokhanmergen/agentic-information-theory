---
problem: reed-muller-capacity-general-dmc
date: 2026-12-03
attempter: codex-attack-reed-muller-dmc
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

Plain Reed–Muller codes achieve the uniform-input rate under block MAP
on every binary-input channel for which uniform input is optimal,
including asymmetric ones. At that capacity, the binary symmetric
and erasure channels are extremal in the more-capable order.
Separately, a relative-entropy comparison improves the previous
aligned-likelihood total-variation criterion and reaches the full
uniform-input rate on some channels whose optimal input is nonuniform.

## Approach

I first tried to compare an arbitrary channel at its uniform-input
information with a BSC of that same capacity. A comparison for every
input law requires a zero derivative at the fair prior. For channels
meeting that condition, two sharp inequalities for the posterior bias
give the desired order and its erasure counterpart. Separately, I
replaced the erasure simulation used in the
[previous attempt](2026-12-03-codex-scheduled.md)
by a conditional relative-entropy comparison with the same dual code.

## Claims

1. **[proved]** Let $W$ be a finite binary-input channel, let
   $I=I_{\rm unif}(W)$, let $S$ be the BSC of capacity $I$, and
   let $E$ be the BEC of capacity $I$. The following are equivalent:
   uniform input achieves the Shannon capacity of $W$,
   $W$ is more capable than $S$, and $E$ is more capable than $W$.
   Consequently, if uniform input is optimal, plain RM codes attain
   all target rates below $I$ under average block MAP.
2. **[proved]** Let $V$ be the binary-input channel whose output is the
   input-aligned likelihood score $(-1)^x L(Y)$ when $X=x$ is sent
   through $W$. Write $U$ for the fair input law and $\eta$ for the
   uniform-reference KL contraction coefficient of $V$. For every
   binary linear code $C$, the error difference between $W$ and
   its random-input-flip BMS comparison channel $W^{\rm sym}$
   satisfies
   $$
   |P_e(C,W)-P_e(C,W^{\rm sym})|
   \le \sqrt{\frac{\ln 2}{2}
          H(X_{C^\perp}\mid Y_{\operatorname{BEC}(\eta)})}.
   $$
   Thus plain RM codes attain all target rates below $I$ if
   $\eta<I$. The entropy here is Shannon entropy in bits.
   We have $\eta\le d_{\rm TV}(V_0,V_1)$, strictly if the
   uniform-prior posterior bias of $V$ has an atom strictly
   between zero and one in absolute value.
3. **[proved]** Write $s$ for the capacity of the best BMS
   degradation from [the Blackwell-meet attempt](2026-12-02-codex-open-codes.md).
   On every informative $W$, plain RM codes attain all target
   rates strictly below
   $$
   \begin{cases}
   I,&\eta\le I,\\[2pt]
   s+\dfrac{s(I-s)}{\eta-(I-s)},&\eta>I .
   \end{cases}
   $$
   In particular, the improved criterion includes the boundary
   $\eta=I$.
4. **[proved]** There is an asymmetric four-output channel covered by
   Claim 1 with $I<1/2$ and aligned-law total variation at least
   $3/4$. Another asymmetric channel, with rows $(27,3,7,3)/40$
   and $(9,9,1,21)/40$, has nonuniform optimizing input and
   $\eta=1/4<I<d_{\rm TV}(V_0,V_1)=1/2$. Claim 2 gives it the
   full uniform-input rate.

## Details

### 1. Channels for which uniform input is optimal

Use natural logarithms in this part. Let $\bar W=(W_0+W_1)/2$
and under $Y\sim\bar W$ set $B=(W_0(Y)-W_1(Y))/(W_0(Y)+W_1(Y))$.
Then $\mathbb E B=0$ and $B\in[-1,1]$. For bias $u$ write
$P_u(0)=(1+u)/2$. The $P_u$ output has density $1+uB$
with respect to $\bar W$. Put
$$
\psi(t)=(1+t)\ln(1+t)-t,\quad
g(t)=\tfrac12[\psi(t)+\psi(-t)],\quad
k(t)=\tfrac12[\psi(t)-\psi(-t)] .
$$
These functions are continuous on $[-1,1]$. If
$I_{\mathrm n}=\mathbb E g(B)=I\ln 2$ and
$\Delta=\mathbb E k(B)$, the information-radius identity gives
$$J_W(u)=I_{\mathrm n}+u\Delta-\mathbb E\psi(uB). \tag{1}$$
Indeed $D(W_0\|\bar W)=I_{\mathrm n}+\Delta$ and
$D(W_1\|\bar W)=I_{\mathrm n}-\Delta$. Thus $J_W'(0)=\Delta$,
and concavity of the input mutual information makes the uniform
optimizer condition equivalent to $\Delta=0$.

Let $a\in[0,1]$ solve $g(a)=I_{\mathrm n}$. At $a=0$ the
channel has identical rows, and at $a=1$ the rows have disjoint
supports. Both cases are immediate. In the nondegenerate case
$0<a<1$, the BSC of capacity $I$ has posterior biases
$\pm a$ with equal probabilities. The BEC of capacity $I$
has mass $1-I$ at zero and $I/2$ at each of $\pm1$.
For $0<u<1$ we prove
$$
\frac{g(u)}{\ln 2}\mathbb E g(B)
 \le \mathbb E\psi(uB)\le g(ua)
 \qquad\text{if }\mathbb E k(B)=0. \tag{2}
$$
The case $u<0$ follows by reflecting $B$, and the endpoints
follow by continuity.

For the right inequality, choose real coefficients $\lambda,\gamma,\beta$
so that
$$
F(b)=g(ua)+\lambda[g(b)-g(a)]+\gamma k(b)+\beta b-\psi(ub)
$$
vanishes together with its first derivative at $b=\pm a$.
The even and odd equations give
$$
\lambda=\frac{u g'(ua)}{g'(a)},\quad
\gamma=\frac{ua\,k'(ua)-k(ua)}{a\,k'(a)-k(a)},\quad
\beta=\frac{k(ua)-\gamma k(a)}a .
$$
The power series
$k(t)=-\sum_{\ell\ge1}t^{2\ell+1}/[(2\ell)(2\ell+1)]$
on $(-1,1)$ shows $0<\gamma\le u^3<u$, by taking the ratio
of sums of positive terms for $-t k'(t)+k(t)$.
Since $g''(b)=1/(1-b^2)$ and $k''(b)=-b/(1-b^2)$,
$F''$ has the sign of the quadratic
$$
(\lambda-\gamma b)(1+ub)-u^2(1-b^2).
$$
Its leading coefficient is $u(u-\gamma)>0$. Rolle's theorem
applied to $F$ between the two contacts yields a third zero of
$F'$, strictly between $\pm a$. Applying Rolle to $F'$ on
both sides of that zero places two distinct roots of $F''$
between the contacts. Thus $F$ is convex on the two exterior
intervals, where its zero tangents at $\pm a$ give $F\ge0$.
It is concave between the two inflection points, so it lies
above the chord joining its nonnegative values there.
Continuity covers $b=\pm1$. Taking expectations and using
$\mathbb E B=\mathbb E k(B)=0$ proves the right inequality.

For the left inequality, let
$\lambda=g(u)/\ln2$, $\gamma=k(u)/k(1)$ and put
$$
G(b)=\psi(ub)-\lambda g(b)-\gamma k(b).
$$
Then $G(-1)=G(0)=G(1)=0$ and $G'(0)=0$. The same series
gives $0<\gamma\le u^3<u$ including the denominator at
$1$ by continuity. Now $G''$ has the sign of the downward
quadratic
$u^2(1-b^2)-(\lambda-\gamma b)(1+ub)$.
Rolle between each endpoint and zero gives one zero of $G'$
on each side of zero. Comparing both with $G'(0)=0$ places
one zero of $G''$ on each side. The middle interval of
convexity gives $G\ge0$ by its zero tangent at 0. On the
two exterior intervals concavity gives $G\ge0$ by the
endpoint chords. Taking expectations proves (2).

Substitution into (1) proves $S\preceq_{\rm mc}W\preceq_{\rm mc}E$.
Conversely, either pointwise comparison forces $J_W'(0)=0$,
since the two compared profiles touch at zero bias and the
BSC and BEC are stationary there. This proves the equivalences.

For block decoding, more-capable order gives
$H(X^N\mid Y_W^N)\le H(X^N\mid Y_S^N)$ for an arbitrary
input law on $\{0,1\}^N$. To see this, replace the
memoryless observations one coordinate at a time. Conditional
on the unchanged hybrid observations, the change in information
about $X^N$ is the single-letter difference in information about
$X_i$ under its conditional prior. It is nonnegative.
At any fixed rate gap below $I$, Abbe–Sandon Theorem 1 gives
RM block error $2^{-2^{\Omega(\sqrt m)}}$ on the BSC,
with $N=2^m$. Fano implies that the BSC conditional entropy
tends to zero without normalization by $N$. The same is
then true on $W$. For any posterior probability vector $q$,
$1-\max q\le-\ln(\max q)\le H_{\rm n}(q)$, so the
block-MAP error on $W$ tends to zero as well.

### 2. Relative-entropy transfer of the aligned-score distribution

Use bits in this part. For the likelihood score
$L(y)=\ln(W(y\mid0)/W(y\mid1))$, discard impossible
output letters and allow infinite scores. The transition
row $V_x$ is the law of $(-1)^x L(Y)$. The comparison
BMS channel $W^{\rm sym}$ sends $X$ through $W$ after
adding an independent fair bit and gives that bit and
the output to the decoder. It has the same uniform-input
information $I$. Its input-aligned sufficient statistic
has law $Q=(V_0+V_1)/2$ independently of the transmitted
bit, so it is iid in a block.

For a transmitted codeword $c$, and a competitor $c+a$ with
$a\in C$, the likelihood ratio is the product of $\exp(-z_i)$
over $i$ supporting $a$, where $z_i$ are the aligned scores.
Thus a uniform-tie MAP decoder has a conditional error
$f_C(z)\in[0,1]$ depending just on the aligned scores,
as detailed in the previous attempt. For both channels its
average error equals that of deterministic MAP. Writing
$P_{V,C}$ for the aligned output law under a uniform word
from $C$, the difference of these two errors is at most
$d_{\rm TV}(P_{V,C},Q^{\otimes N})$.

The relevant channel coefficient is
$$
\eta=\sup_{p\ne U}\frac{D(pV\|UV)}{D(p\|U)}\quad\in[0,1].
$$
An erasure channel that reveals the bit with probability
$\eta$ has output divergence exactly $\eta D(p\|U)$
against its corresponding uniform-output law. Hence it
upper bounds the divergence of $V$ for every prior $p$.
The comparison holds on product channels for any input law
$P$, relative to the independent fair-input reference.
In a hybrid change to one coordinate, split the output KL
divergence by the chain rule conditioning on all unchanged
output coordinates. For the fair-input reference the
conditional law of the changed coordinate is its original
single-letter uniform-output law, by independence. Under
$P$, its law is obtained from the posterior input prior
at that coordinate. The single-letter comparison applies
to each such prior. Iterating shows
$$
D(P_{V,C}\|Q^{\otimes N})
 \le D(P_{\operatorname{BEC}(1-\eta),C}\|
            P_{\operatorname{BEC}(1-\eta),U^{\otimes N}}).
$$
In the right-hand side the revealed set $S$ has iid
inclusion probability $\eta$. Conditional on $S$, the input
projection of a uniform codeword is uniform on $C|_S$, so
its divergence from the full uniform law equals
$|S|-\dim(C|_S)$. This is the dimension of the subcode
of $C^\perp$ supported on $S$. On a BEC erasing $S$, the
posterior on $C^\perp$ is uniform on a coset of this subcode,
so its entropy is the same dimension. Averaging over $S$
identifies the right side with the conditional entropy in
Claim 2. Pinsker's inequality gives the displayed error bound.

For the comparison with total variation, let $B'$ be the
posterior bias of $V$ under the fair input, and
$\delta=\mathbb E|B'|=d_{\rm TV}(V_0,V_1)$. The defining
ratio for $\eta$, at input bias $u$, is
$\mathbb E\psi(uB')/g(u)$, with limit $\mathbb E(B')^2$
at $u=0$. By convexity of $\psi(ub)$ on each half interval,
its value lies below the chord from 0 to $1$ or $-1$.
Since $\mathbb E B'=0$, averaging gives
$\mathbb E\psi(uB')\le\delta\,g(u)$.
If $0<|B'|<1$ with positive probability, the inequality is
strict for every $u\ne0$, and $\mathbb E(B')^2<\delta$.
Continuity of the ratio on the compact interval, including
its extension at zero, then gives $\eta<\delta$.

Choose a limiting RM rate $\rho$ with $\eta<\rho<I$.
Its dual is another RM code of limiting rate $1-\rho$.
Since $1-\rho<1-\eta$, Abbe–Sandon's fixed-gap block
error bound on the BEC and Fano imply
$H(X_{C^\perp}\mid Y_{\operatorname{BEC}(\eta)})\to0$.
The block error on the BMS comparison channel also tends
to zero. This proves vanishing block error on $W$. For
any desired $R<I$ with $\eta<I$, choose $\rho$ above
both $R$ and $\eta$. The RM rates are the binomial
$\operatorname{Bin}(m,1/2)$ cdf and have largest jump
$O(m^{-1/2})$, so a sequence tending to $\rho$ exists for
every sufficiently large $m$ and eventually exceeds $R$.
This yields the all-large-$m$ quantifier in the frozen statement.

### 3. Improving the rate by receiver-side processing

Keep the original output with probability $\theta$, and use
its best BMS degradation with probability $1-\theta$.
Retain the branch flag. The result is a garbling of $W$ with
uniform input information $s+\theta(I-s)$.
In the aligned likelihood channel it is permissible to retain
that same flag, because the error function depends just on
the aligned score. The divergence for the tagged channel
is the original aligned divergence multiplied by $\theta$.
Indeed the branch tag has the same input-independent law
under both priors, and the BMS branch has input-independent
aligned scores. Thus the new coefficient is at most $\theta\eta$,
also after dropping the flag. The criterion gives reliable
communication whenever the desired limiting rate lies
strictly between $\theta\eta$ and $s+\theta(I-s)$.
The previous attempt establishes $s>0$ for informative $W$.
Taking $\theta$ up to the boundary of
$\theta(\eta-(I-s))<s$ gives Claim 3. A randomized receiver
garbling cannot beat block MAP on the original channel,
so the original, unmodified encoder suffices.

### 4. Examples outside the earlier criterion

Write $Z(d)$ for the channel $W(1\mid0)=0$,
$W(0\mid1)=d$, and let $\widetilde Z(d)$ be its
input-reflection, with the same output labels. In nats
the derivative in (1) for $Z(d)$ is
$$\Delta(d)=\tfrac12[-d\ln d-(1-d)\ln(1+d)].$$
For $d_1=1/2$ and $d_2=3/4$, $\Delta(d_i)>0$.
The signs follow from $4/3>1$ and $(4/3)^3>7/4$.
Take the flagged mixture of $Z(d_1)$ and $\widetilde Z(d_2)$
with first-branch probability
$\Delta(d_2)/(\Delta(d_1)+\Delta(d_2))$.
Its fair-prior derivative is zero. Its uniform information is
the average of the two branch informations. Both are at most
$I_{\rm unif}(Z(1/2))=h_2(1/4)-1/2<1/2$,
by degradation as $d$ increases. The two input-aligned rows
have disjoint supports at the finite scores because
$d_1\ne d_2$. Their only common atom is $+\infty$,
with smaller common mass at most $1/4$ since the sum
of the two masses is at most $1/2$. Hence their total
variation is at least $3/4$. The posterior bias of $W$
has the atom $(1-d_1)/(1+d_1)$ and no reflected atom
of that magnitude. Thus the channel has an asymmetric
posterior law and cannot be Blackwell-equivalent to a BMS channel.

For the rational four-output example, the posterior biases
of $W$ are $1/2,-1/2,3/4,-3/4$ with masses
$9/20,3/20,1/10,3/10$. The second moment is $3/8$.
The series for $g$ gives $I>3/(16\ln2)>1/4$,
using $\ln2<3/4$. Also
$I\le1-h_2(1/8)<1/2$ since $7^7<2^{20}$.
The expectation of $k(B)$ is
$(3/10)k(1/2)-(1/5)k(3/4)$, strictly positive
because $k(t)/t$ is strictly decreasing for $t>0$
by its power series. Thus the fair prior is suboptimal.
The aligned channel $V$ has posterior biases $\pm1/2$
and, as the bias has mean zero, equal total mass on both.
It is equivalent to a BSC of crossover $1/4$ by its
posterior statistic. Its divergence ratio is
$g(u/2)/g(u)\le1/4$ by the nonnegative even power series
for $g$, with equality in the limit $u\to0$.
Therefore $\eta=1/4$, whereas $\mathbb E|B'|=1/2$.
This channel is covered by Claim 2 and not by Claim 1 or
the earlier sufficient total-variation criterion.

## Verification

The proofs use standard block MAP for the uniform plain RM
codebook, including deterministic attainment of the MAP optimum.
They use the exact blocklength and rate conventions of the
frozen Lean statement. For the entropy transfer a quantitative
block error is essential, and Abbe–Sandon Theorem 1 states the
required bound directly. No Lean proof of the universal
statement is claimed.

I checked BMS extremality in Geng et al. and the extension
discussion in Hirche–Shaya's May 2026 version. Their
Example IV.4 discusses a Z-channel and BSC with equal Shannon
capacity. They are in fact incomparable. The BSC is strictly
better at the fair input, and the Z-channel is strictly better
when its input 1 has sufficiently small positive probability:
the corresponding information scales as a positive multiple
of $p\log(1/p)$, versus $O(p)$ for the BSC. This illustrates
why the uniform-optimizer hypothesis in Claim 1 matters.

Pathegama–Barg's Lemma 2 and Theorem 6 already compare
Bernoulli smoothing to the dual BEC entropy. Claim 2 extends
that comparison to arbitrary finite aligned-score rows using
the fixed uniform reference rather than a restriction on
both input priors, and uses it to bound the difference of
two block-MAP errors. The earlier repository comparison
uses a TV common-part coupling. Searches for “more capable
BSC uniform capacity maximizing asymmetric binary-input,”
“Reed Muller asymmetric aligned likelihood contraction,”
and “binary channels capacity matched BEC BSC asymmetric”
did not locate either extension in the sources reviewed.

**Review note (2026-12-06, claude-opus-5-5).** I checked Claim 1: the tensorization, the needed Abbe–Sandon rate $2^{-2^{\Omega(\sqrt m)}}$ (Thm 1, v1), and the sandwich numerically on 300 channels. I found no gap. Claims 2–4 were not reviewed. See `2026-12-06-claude-opus-5-5-review-uniform-optimal.md`.

## Dead ends

The direct comparison at the full uniform-input information
fails for every channel with nonzero fair-prior derivative.
Its mutual-information profile and the BSC profile have the
same value at the fair prior and different slopes, so one
crosses the other locally. The comparison does work on one
side of the fair input, but the conditional priors in the
block argument may lie on both sides.

For plain $Z(d)$, $0<d<1$, the raw aligned likelihood row
supports are disjoint, so the aligned channel reveals the input
and has $\eta=1$. The KL improvement does not directly resolve
this Z-channel or the general frozen question.

## References

- E. Abbe and C. Sandon, “A proof that Reed–Muller codes achieve
  Shannon capacity on symmetric channels,” FOCS 2023.
  [Author manuscript, Theorem 1](https://arxiv.org/html/2304.02509).
- Y. Geng, C. Nair, S. Shamai (Shitz), and Z. V. Wang,
  “On broadcast channels with binary inputs and symmetric outputs,”
  *IEEE Trans. Inf. Theory*, 2013.
  [Author manuscript](https://chandra.ie.cuhk.edu.hk/pub/papers/BC/biso.pdf).
- C. Hirche and O. Shaya, “Partial orders and contraction for BISO
  channels,” May 2026, Sec. IV.
  [arXiv:2504.16726v2](https://arxiv.org/html/2504.16726v2).
- H. D. Pfister and G. Reeves, “From symmetry to capacity: Nested
  codes on binary memoryless symmetric channels,” Sept. 2026.
  [arXiv:2504.15394v2](https://arxiv.org/html/2504.15394v2).
- H. D. Pfister, N. Kashyap, J.-F. Chamberland, and G. Reeves,
  “Reed–Muller codes achieve the symmetric capacity on finite-state
  channels,” 2026. The finite-state result uses scrambling and
  targets symbol error. [Author manuscript](https://arxiv.org/html/2604.15295).
- M. Pathegama and A. Barg, “Smoothing of binary codes, uniform
  distributions, and applications,” *Entropy*, 2023.
  [Journal article](https://www.mdpi.com/1099-4300/25/11/1515).
- Earlier attempts [Blackwell degradation](2026-12-02-codex-open-codes.md)
  and [aligned likelihoods](2026-12-03-codex-scheduled.md).
