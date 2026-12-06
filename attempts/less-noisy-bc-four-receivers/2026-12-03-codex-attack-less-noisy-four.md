---
problem: less-noisy-bc-four-receivers
date: 2026-12-03
attempter: codex-attack-less-noisy-four
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

Four-level superposition achieves the private-message capacity region
if either the two strongest or the two weakest receivers have
proportional mutual-information profiles. In particular, this settles
the entire less-noisy BEC/BEC/BSC/BSC family, including chains A′ and B,
which the [earlier exact certificates](2026-12-01-claude-opus-5-5-bec-bsc-interleavability.md)
showed fall outside Nair–Wang interleavability. A weighted converse
also bounds the gap for general less-noisy chains.

## Approach

I used a single receiver's history in all the converse auxiliaries.
In the four-receiver chain, using the history of receiver 3 leaves a
weighted term coupling the two strongest layers, and using that of
receiver 2 leaves one coupling the two weakest. The terms share the
same conditional input prior. Expanding the current mutual
information at that prior gives a difference of posterior
expectations. This allows a cancellation for proportional
current channels without comparing scaled information on the
full block outputs.

For a marginal channel $W_j$ with output $Y_j$, let
$J_j(p)=I_p(X;Y_j)$ on the input simplex. Write $J_D$ for
the profile of any finite channel $D$ on the same input alphabet.
For a real function $f$ on that simplex, set
$\operatorname{osc}(f)=\sup f-\inf f$.
Let $\mathcal C$ be capacity, $\mathcal S$ the standard superposition
region, and $h_{\mathcal A}(\lambda)=\sup_{r\in\mathcal A}\lambda\cdot r$.

## Claims

1. **[proved]** For all four-receiver less-noisy chains,
   $\lambda\ge0$, finite channels $D_+,D_-$, and $c_+,c_-\ge0$,
   $$
   \begin{aligned}
   0\le h_{\mathcal C}(\lambda)-h_{\mathcal S}(\lambda)
      \le \min\{&
        \operatorname{osc}(\lambda_1J_1-\lambda_2J_2-c_+J_{D_+}),\\
        &\operatorname{osc}(\lambda_4J_4-\lambda_3J_3-c_-J_{D_-})\}.
   \end{aligned}
   $$
   Thus either exact channel-profile representation of the corresponding
   signed difference certifies capacity in that weight direction.
2. **[proved]** For a $K$-receiver less-noisy chain, fix $1<m<K$.
   Suppose the receivers strictly stronger than $m$ have profiles
   $q_jJ_{D_+}$, and the receivers strictly weaker than $m$ have
   profiles $q_jJ_{D_-}$, for arbitrary positive $q_j$ and possibly
   different channels $D_+,D_-$. Then $K$-level superposition is
   capacity achieving. In particular, for four receivers this holds
   when either end pair has proportional profiles. Two receivers
   formed by flagged erasure of a common channel, with flags
   independent of the input, have this property.
3. **[proved]** If $J_1=q_1J_D$ and $J_2=q_2J_D$ in the
   four-receiver chain, its capacity region is given by
   $$
   \begin{aligned}
   R_4 &\le I(U_4;Y_4\mid Q),\\
   R_3 &\le I(U_3;Y_3\mid Q,U_4),\\
   R_1/q_1+R_2/q_2 &\le I(X;D\mid Q,U_4,U_3)
   \end{aligned}
   $$
   with nonnegative rates and closure as in the original region.
   Consequently the BEC/BEC/BSC/BSC family is solved for every
   less-noisy parameter tuple, including the two certified
   non-interleavable instances.
4. **[proved]** If $\operatorname{osc}(J_2-qJ_1)\le\eta$
   for $q>0$, the capacity support excess over superposition is
   at most $\lambda_2\eta$ when $\lambda_1\ge q\lambda_2$, and at
   most $2\lambda_2\eta$ for any $\lambda\ge0$. If
   $\operatorname{osc}(J_4-qJ_3)\le\eta$, the corresponding bounds
   are $\lambda_4\eta$ when $q\lambda_4\ge\lambda_3$, and
   $2\lambda_3\eta/q$ when $q\lambda_4<\lambda_3$.

## Details

### The common history in the weighted converse

Take a length-$n$ deterministic no-feedback code with independent
messages, and put $B_j=(M_j,\ldots,M_K)$ and $B_{K+1}$ constant.
Fix time $i$, a receiver index $m$, and set $T=Y_m^{<i}$.
Use $U_j=(B_j,T)$ for $2\le j\le K$, $U_1=X_i$, and
$U_{K+1}$ constant. These auxiliaries are nested as required in
the superposition formula. For each $j$ and any conditioning
variable $B$ used below, write
$$
\Delta_j(B)=I(Y_j^{<i};Y_{j,i}\mid B)-I(T;Y_{j,i}\mid B).
$$

The history comparison used here is Nair–Wang's Lemma 1 with
an arbitrary current output in place of one of the two compared
outputs. For any $a\le b$, and any current observation $L_i$
from an arbitrary channel on $X_i$,
$$
I(Y_a^{<i};L_i\mid B)\ \ge\
I(Y_b^{<i};L_i\mid B).
\tag{1}
$$
To verify the extension, couple $L_i$ by a fresh channel draw
given $X_i$ when necessary. Replace weak history coordinates by
strong ones, one at a time. For a past coordinate $r<i$, and
$G=(B,\text{other chosen history coordinates})$, the change is
$I(Y_{a,r};L_i\mid G)-I(Y_{b,r};L_i\mid G)$.
The memoryless no-feedback law gives
$(L_i,G)-X_r-(Y_{a,r},Y_{b,r})$ whenever $B$ consists of
messages. Conditional less noisiness gives the sign. This applies
to correlated inputs across time, and $L_i$ can be $Y_{j,i}$
or an added channel output. In particular,
$\Delta_j(B)\ge0$ for $j\le m$, and $\Delta_j(B)\le0$ for
$j\ge m$.

Fano with the weaker messages revealed bounds $nR_j$ by
$I(M_j;Y_j^n\mid B_{j+1})+o(n)$. The logarithm of the
floored alphabet size differs from $nR_j$ by at most one bit.
The chain rule for the time-$i$ term at an interior receiver gives
$$
\begin{aligned}
I(M_j;Y_{j,i}\mid B_{j+1},Y_j^{<i})
&= I(U_j;Y_{j,i}\mid U_{j+1})
   +\Delta_j(B_j)-\Delta_j(B_{j+1}),
\quad 2\le j<K.
\end{aligned}
$$
At $j=1$, data processing and memorylessness give the bound
$I(X_i;Y_{1,i}\mid U_2)-\Delta_1(B_2)$.
At $j=K$, the same expansion gives
$I(U_K;Y_{K,i})+\Delta_K(B_K)-I(Y_K^{<i};Y_{K,i})$.
Thus, after multiplication by the weights, the contribution at
time $i$ is at most the single-letter superposition support plus
$$
\sum_{j=1}^{K-1}
  [\lambda_{j+1}\Delta_{j+1}(B_{j+1})-
        \lambda_j\Delta_j(B_{j+1})]
   -\lambda_K I(Y_K^{<i};Y_{K,i}).
\tag{2}
$$
The last term is nonpositive. The two terms adjacent to index
$m$, namely $j=m-1,m$ in the sum, are nonpositive by (1).

### Bounding each remaining term

In the following calculations take $B=B_{j+1}$ and let
$p_A$ denote the random conditional law of $X_i$ given $(A,B)$,
for any history $A$. For the finite channel $D$,
$$
I(A;D_i\mid B)
  =\mathbb E[J_D(P_{X_i\mid B})]-\mathbb E[J_D(p_A)] .
\tag{3}
$$
This is the mutual-information chain rule under $(A,B)-X_i-D_i$.

If $j\le m-2$, put $A=Y_{j+1}^{<i}$ and
$f=\lambda_j J_j-\lambda_{j+1}J_{j+1}$. In the subtracted term
$\lambda_j\Delta_j(B)$ of (2), replace $Y_j^{<i}$ by $A$
using (1). This bounds the $j$th term above by
$\mathbb E[f(p_A)-f(p_T)]$, by (3).
Since $Y_{j+1}\succeq Y_m$, (1) and (3) show
$\mathbb E[J_D(p_A)-J_D(p_T)]\le0$ for every $D$. The
$j$th term is thus at most $\operatorname{osc}(f-cJ_D)$
for every $c\ge0$.

If $j\ge m+1$, take $A=Y_j^{<i}$ and
$f=\lambda_{j+1}J_{j+1}-\lambda_jJ_j$. Use (1) to
replace $Y_{j+1}^{<i}$ by $A$ in the added term of (2).
Now the upper bound is $\mathbb E[f(p_T)-f(p_A)]$.
Since $Y_m\succeq Y_j$, the contribution of $cJ_D$ is again
nonpositive. This proves the same oscillation bound. Sum the
bounds over time and apply Fano. For four receivers, $m=3$
leaves just the top pair and $m=2$ leaves just the bottom pair.
Taking the better of the two proves the upper bound in Claim 1.

The usual chain superposition scheme achieves $\mathcal S$.
Each stronger receiver can decode the weaker layers in turn
because conditional less noisiness gives it at least the mutual
information at the intended receiver. This also works for
arbitrary couplings of the current outputs since each decoder
uses only its own marginal. The capacity region is convex and
downward closed by time sharing and restriction of message sets,
as is $\mathcal S$. Equality of their supports on nonnegative
weights suffices for equality of the regions.

### Proportional groups

For a given weight vector $\lambda$, define the strongest group's
modified weights by
$$
\lambda_j'=\frac{\max_{\ell<m}\lambda_\ell q_\ell}{q_j}
 \quad (j<m),
$$
and use $\max_{\ell>m}\lambda_\ell q_\ell$ in the numerator
for the weakest group. Keep $\lambda_m'=\lambda_m$. All
modified weights dominate their original values. Inside each
group the weighted profile differences in (2) vanish, so
$h_{\mathcal C}(\lambda')=h_{\mathcal S}(\lambda')$.

The single-letter support is unchanged by this modification.
In a given proportional group occupying indices $a,\ldots,b$,
(3) and proportionality identify every layer mutual information
at receiver $j$ with $q_j I(U_j;D\mid U_{j+1},Q)$
for the group's channel $D$. At the modified weights the
contributions telescope to
$$
\big(\max_{a\le j\le b}\lambda_jq_j\big)
  I(U_a;D\mid U_{b+1},Q).
$$
Choose an index $j_*$ attaining that maximum under the original
weights. Give that index the entire combined layer. This is
implemented by retaining $U_a$ at indices through $j_*$ and
$U_{b+1}$ at indices after $j_*$ within the group. The
auxiliaries at the group's two boundaries stay the same in the
mutual information terms outside the group. Applying this
operation to both groups yields
$h_{\mathcal S}(\lambda')=h_{\mathcal S}(\lambda)$.
Hence $h_{\mathcal S}(\lambda)\le h_{\mathcal C}(\lambda)
\le h_{\mathcal C}(\lambda')=h_{\mathcal S}(\lambda)$.
An uninformative tail has rate zero by Fano and may be deleted.

For a channel that outputs $D$ with independent probability $q_j$
and otherwise an erasure symbol, conditioning on the flag gives
$J_j=q_j J_D$. Proportionality at the profile level suffices
for the proof without any requirement on how the actual receivers
are coupled in one channel use.

### Explicit rate region and examples

For the strongest pair, divide the two separate superposition
bounds by $q_1,q_2$ and add them. The result is the merged
constraint in Claim 3. Conversely, for fixed $Q,U_4,U_3,X$
and $t\in[0,1]$, let $U_2$ reveal $X$ with probability $t$
and signal erasure otherwise, using a flag independent of all
other variables. Then the two available unscaled rates are
$(1-t)I(X;D\mid Q,U_4,U_3)$ and $tI(X;D\mid Q,U_4,U_3)$.
Some $t$ realizes any pair satisfying the merged constraint,
with the zero-information case automatic. This proves the
full region in Claim 3.

For $Y_1=\operatorname{BEC}(e_1)$ and
$Y_2=\operatorname{BEC}(e_2)$ use $D=X$ and $q_j=1-e_j$.
Consequently the merged constraint is
$R_1/(1-e_1)+R_2/(1-e_2)\le H(X\mid Q,U_4,U_3)$.
For $Y_3=\operatorname{BSC}(p_3)$ and
$Y_4=\operatorname{BSC}(p_4)$ the less-noisy conditions are
$e_1\le e_2\le 4p_3(1-p_3)$ and $0\le p_3\le p_4\le 1/2$.
If $e_2=1$, the latter three channels are uninformative in a
less-noisy chain, leaving just the first receiver.
The two prior exact non-interleavability examples are

| Chain | $e_1$ | $e_2$ | $p_3$ | $p_4$ |
|---|---:|---:|---:|---:|
| A′ | $3/10$ | $17/50$ | $1/10$ | $21/200$ |
| B | $33/100$ | $7/20$ | $1/10$ | $21/200$ |

Each meets the less-noisy inequalities strictly. The earlier
rational certificates for these chains, together with Claim 2,
give instances where superposition is optimal outside the
interleavable class.

### Stability for near-proportional profiles

At the top write $r=J_2-qJ_1$ and suppose first
$\lambda_1\ge q\lambda_2$. Use $D_+=Y_1$ and
$c_+=\lambda_1-q\lambda_2$ in Claim 1. Otherwise replace
$\lambda_1$ by $q\lambda_2$ and use monotonicity of the capacity
support. At this increased weight, merge the first two layers
into receiver 2 by setting $U_2=X$. The pre-merge single-letter
value exceeds the resulting value by at most
$\lambda_2\sup|r|\le\lambda_2\operatorname{osc}(r)$.
Indeed the difference equals $-\lambda_2\mathbb E[r(P_{X\mid Q,U_4,U_3,U_2})]$,
and $r$ vanishes at the simplex vertices. Since the merged point
has $R_1=0$, this bounds the single-letter support change by
$\lambda_2\eta$. Adding the weighted converse error proves
the top assertion of Claim 4.

At the bottom write $r=J_4-qJ_3$. If $q\lambda_4\ge\lambda_3$,
subtract $(q\lambda_4-\lambda_3)J_3$ in the bottom oscillation
bound. Otherwise increase $\lambda_4$ to $\lambda_3/q$ and
merge the bottom layers into receiver 3 by absorbing the old
$U_4$ into $U_3$ and setting the new $U_4$ constant given $Q$.
At the increased weights the value removed by that merge is
$\lambda_4' I_r(U_4\mid Q)$, where
$I_r(U_4\mid Q)=\mathbb E[r(P_{X\mid Q})]-
\mathbb E[r(P_{X\mid Q,U_4})]$ by (3).
Its absolute value is bounded by $\lambda_4'\eta$.
The merged point has $R_4=0$. This proves the bottom assertion.

## Verification

**Review note (2026-12-06, claude-opus-5-5).** I re-checked the weighted converse (history swap (1), identity (3), the oscillation step and the weight-modification telescoping) and found no gap. For BMS end pairs, the zero-oscillation certificate exists exactly under measure domination; see `2026-12-06-claude-opus-5-5-bms-certificate-limits.md`.


The converse uses the same channel memorylessness, independent
private messages, finite output alphabets, and no feedback as
the frozen Lean proposition. It treats the error of the
operational code and leaves the frozen definitions untouched.
The claims are mathematical and there is no full Lean proof.

For A′ and B, the exact rational checker is
[certify_chains.py](code/bec-bsc-interleave/certify_chains.py).
The relevant call is `certify_not_interleavable` on the
rational rows of the table. It checks positivity of the two
polynomial pieces and obtains positive separation margins
of approximately $0.003627$ and $0.029910$ respectively.

## Dead ends

The unrestricted converse would follow from (2) if one could
make every weighted term nonpositive, or show their sum is
nonpositive after a different choice of histories. For an arbitrary
chain the remaining signed profile need not be a nonnegative
multiple of a channel profile. The less-noisy comparisons in
(1) then do not order its posterior expectations.

Trying to merge the layers directly in the multi-letter region
would require the profile proportionality to persist across all
input correlations on the product channel. Even two binary
erasure channels lack this property. For a fair bit repeated
twice and survival probability $q$, the information about that
bit is $2q-q^2$ for two uses, whereas the single-use information
is $q$. The present proof instead uses proportionality only
for the current output. The question for general nonproportional
chains remains open.

## References and novelty check

- C. Nair and Z. V. Wang, “The capacity region of the three receiver
  less noisy broadcast channel,” *IEEE Trans. Inf. Theory*, 57(7),
  4058–4062, 2011, especially Lemma 1 and the interleavability result.
  [Author-hosted journal article](https://chandra.ie.cuhk.edu.hk/pub/papers/BC/IT-lessnoisy.pdf).
- C. Nair, “Capacity regions of two new classes of two-receiver
  broadcast channels,” *IEEE Trans. Inf. Theory*, 56(9), 2010.
  [Author version](https://arxiv.org/abs/0901.0595).
- A. Gohari, Y. Liu, and C. Nair, “The capacity region for classes
  of sum-broadcast channels,” 2026. Its sum-channel class combines
  two-receiver components and uses an auxiliary-receiver outer bound.
  [Author version](https://arxiv.org/pdf/2606.12839).
- Earlier attempts
  [reductions and two-letter test](2026-12-01-claude-opus-5-5-reductions-and-two-letter-test.md),
  [BEC–BSC interleavability](2026-12-01-claude-opus-5-5-bec-bsc-interleavability.md),
  and [finite recognition of interleavability](2026-12-02-codex-open-network.md).

I searched for “four receiver less noisy erasure broadcast
superposition,” “less noisy proportional mutual information
broadcast capacity,” and “less noisy four-receiver private messages
interleaving.” The earlier attempts resolve weight descents,
virtual receiver sufficiency, and the indicated threshold for
interleavability. The present argument uses weighted cancellation
of two adjacent terms to prove optimality on some channels for
which such virtual receivers cannot exist. I found no
proportional-profile converse or oscillation estimate in the
sources reviewed.
