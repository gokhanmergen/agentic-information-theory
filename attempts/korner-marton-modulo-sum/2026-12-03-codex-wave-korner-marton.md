---
problem: korner-marton-modulo-sum
date: 2026-12-03
attempter: codex-wave-korner-marton
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

The one-sided Ahlswede–Han optimization tensorizes for every weighted
rate objective. Its unweighted sum cannot beat the better of
Slepian–Wolf and Körner–Marton, even if the one auxiliary is
stochastic and spans arbitrarily many source symbols. A separate
source replacement bound proves continuity of the operational
sum-rate, including changes in support, and gives a sharper
form of the computability reduction.

## Approach

I first tried to supply the missing effective lower approximation
in the earlier finite-block formula. Couplings realizable at the
two encoders give pointwise lower bounds from nearby source laws.
Allowing a shared replacement schedule gives such comparisons
even when the support changes. The argument still needs a
convergent family of certified lower values.

On the coding side, I examined the earlier rare-event revelation
experiment. With one auxiliary, all weighted costs reduce to a
single-letter entropy envelope. A split according to the two
conditional XOR probabilities resolves the unweighted comparison
for the whole one-sided family.

## Claims

Write $Z=X\oplus Y$, with all entropies in bits, and let $F(P)$ be
the operational minimum sum-rate of the frozen problem.

1. **[proved]** For every $\lambda\ge0$ and blocklength $m\ge1$,
   $$
   B_m^X(\lambda):=\frac1m\inf_{U-X^m-Z^m}
        [I(U;X^m)+\lambda H(Z^m|U)]
       = B_1^X(\lambda).
   $$
   If $p=P(X=1)$, $a_x=P(Z=1|X=x)$, and
   $g(q)=\lambda h_2((1-q)a_0+qa_1)-h_2(q)$, then
   $B_1^X(\lambda)=h_2(p)+\operatorname{conv}g(p)$,
   where $\operatorname{conv}g$ is the lower convex envelope.
   Two auxiliary values suffice. The statement also holds with
   the encoders exchanged.
2. **[proved]** For every $m$ the one-sided Ahlswede–Han sum-rate
   is at least $\min\{H(X,Y),2H(Z)\}$. When both $a_x$ are on
   the same side of $1/2$, define
   $\theta_X=\min\{\max_x a_x,\max_x(1-a_x)\}$.
   The one-sided sum is at least
   $2H(Z)+(1-2\theta_X)I(U;X^m)/m$. In particular, the
   positive rare-event threshold proposed in the earlier attempt
   implies $H(X,Y)\le 2H(Z)$.
3. **[proved]** Define the finite minimum
   $$
   a_m(P)=\frac1m\min_{f,g}\big[
       H(f(X^m),g(Y^m))+2H(Z^m|f(X^m),g(Y^m))\big].
   $$
   If $Q=(1-t)P+tR$ for $0\le t\le1$, then for every $m$,
   $a_m(P)\le a_m(Q)+2tH_P(Z)$ and
   $F(P)\le F(Q)+2tH_P(Z)$. Consequently $F$ is continuous
   on the closed binary source simplex and $a_{j!}$ converges to
   $F$ uniformly there. The frozen rational-input computability
   question is equivalent to the existence of an effective
   modulus for this uniform convergence.

## Details

### 1. The one-sided weighted objective

For a block auxiliary $U$ in Claim 1 put $T_i=(U,X^{i-1})$.
Independence of the source letters gives
$I(U;X^m)=\sum_i I(T_i;X_i)$. The past channel outputs $Z^{i-1}$
are conditionally independent of $(U,Z_i)$ given $X^{i-1}$.
Consequently
$$
H(Z^m|U)=\sum_i H(Z_i|U,Z^{i-1})
        \ge\sum_i H(Z_i|T_i).
$$
Each $T_i-X_i-Z_i$ is a Markov chain, with the original
single-letter law of $(X_i,Z_i)$. This bounds the block objective
from below by $B_1^X(\lambda)$, and independent copies of a
single-letter auxiliary give the reverse inequality.

Each auxiliary state specifies a posterior probability
$q=P(X=1|U=u)$, and those probabilities average to $p$.
Conversely every finite mixture of posteriors with mean $p$
defines a joint law of $U,X$ and hence a usable test channel.
Thus the objective is $h_2(p)+\mathbb E g(q)$ and its minimum
is the lower convex envelope at $p$. The compact graph of $g$
has a supporting segment or point on its lower convex hull
at $p$, giving a mixture of at most two posteriors.
Arbitrary conditional rows at zero-probability inputs do not
affect the objective. They can be taken equal to the row at the
observed input.

With the other auxiliary constant, Ahlswede–Han [1, Thm. 10]
offers the rate pair
$$
\left(\frac{I(U;X^m)+H(Z^m|U)}m,\,
      \frac{H(Z^m|U)}m\right).
$$
In this pair a nonnegative linear weighting with positive
weight $w_1$ on the first coordinate gives Claim 1 with
$\lambda=1+w_2/w_1$, times $w_1$. For $w_1=0$, full revelation
$U=X^m$ minimizes the second coordinate by conditional entropy
data processing. Hence the single-letter optimization covers
every nonnegative weight for this one-sided family.

### 2. The one-sided sum and the need for two descriptions

First suppose both conditional XOR probabilities are at most
$1/2$. The channel $X\mapsto Z$ factors through an erasure
channel retaining its input with probability $\theta_X=\max_x a_x$.
On an erased symbol output zero. On a retained input $x$ output
one with probability $a_x/\theta_X$, with a constant channel
when $\theta_X=0$. If both conditional probabilities are at
least $1/2$, apply the same argument to $1-Z$.

For a length-$m$ auxiliary the decoder of the erasure channel
sees a random index set $J$ and $X_J$, with $J$ independent of
$(U,X^m)$. For a fixed $J$, independence of the input letters
and conditioning give
$$
I(U;X_J)=\sum_{i\in J}
[H(X_i)-H(X_i|U,X_{J\cap[1:i-1]})]
\le\sum_{i\in J}I(U;X_i|X^{i-1}).
$$
Averaging and then applying data processing gives
$I(U;Z^m)\le\theta_X I(U;X^m)$. The one-sided sum equals
$2H(Z)+[I(U;X^m)-2I(U;Z^m)]/m$, proving the claimed
quantitative bound.

Now suppose the conditional XOR probabilities straddle $1/2$.
Relabel $X$ if necessary so $a_0\le1/2\le a_1$,
and use the estimate $\widehat X=Z$. For any input probability
$q=P(X=1)$, let $e=P(X\ne Z)$ and $v=P(Z=1)$.
Directly,
$$
v-e=q(2a_1-1)\ge0,\qquad
1-v-e=(1-q)(1-2a_0)\ge0.
$$
It follows that $H(X|Z)\le h_2(e)\le h_2(v)=H(Z)$ for
every input probability. Relabeling has preserved the entropies
of interest. Conditioning on any single-letter $U-X-Z$ and
averaging gives $H(X,Z|U)\le2H(Z|U)$. Thus
$$
I(U;X)+2H(Z|U)\ge H(X,Z)=H(X,Y).
$$
By Claim 1 the same lower bound holds for the normalized
block objective. These two cases prove the universal
comparison. The argument includes equality in the
conditional probability thresholds.

For the rare-event criterion in the earlier attempt, consider
$\gamma_X(x)=2D(P_{Z|X=x}\|P_Z)-\log_2(1/P_X(x))$ for
$P_X(x)>0$. In the same-side case the erasure factorization
also contracts divergence by at most $\theta_X$. Before the
final output processing the divergence of two erasure-channel
output laws is exactly $\theta_X$ times their input divergence.
Applying this to the point mass at $x$ and $P_X$ proves
$$
\gamma_X(x)\le (2\theta_X-1)\log_2(1/P_X(x))\le0.
$$
In the straddling case the preceding entropy comparison gives
$H(X,Y)\le2H(Z)$ independently of $\gamma_X$. Exchanging
encoders proves the same statement for $\gamma_Y$.

There is also a quantitative condition on a genuine two-sided
improvement. Outside the Slepian–Wolf-optimal region, both
conditional channels must have their rows strictly on one
side of $1/2$. Indeed a straddle implies $H(Y)\le H(Z)$
by the same inequalities for $e$ and $v$, and Csiszár–Körner's
sufficient condition then gives Slepian–Wolf optimality [3].
For block test channels $P_{U|X^m}P_{V|Y^m}$, the change
in the unnormalized Ahlswede–Han sum from $2mH(Z)$ is
$$
[I(U;X^m)-2I(U;Z^m)]
+[I(V;Y^m)-2I(V;Z^m)]
+ I(U;V)-2I(U;V|Z^m).
$$
This follows by the chain rule and conditional independence
of $U,V$ given the source pair. Thus any strict improvement
over Körner–Marton there requires
$$
2I(U;V|Z^m)-I(U;V)>
 (1-2\theta_X)I(U;X^m)+(1-2\theta_Y)I(V;Y^m).
$$

### 3. Replacement comparisons and the computability reduction

First, the finite minimum from the earlier attempt satisfies
$F(P)=\inf_m a_m(P)$. For the converse, use the encoders of a
length-$m$ operational code as $f,g$. Their joint entropy
is no greater than the sum of the log message sizes.
Fano gives $H(Z^m|f,g)\le1+m\varepsilon$ for block error
at most $\varepsilon$. Taking the rate slack and error
to zero bounds $\limsup_m a_m(P)$ by $F(P)$.

For achievability fix $m,f,g$ and apply them independently
on $k$ successive blocks. Send their image sequences by
Slepian–Wolf at total rate per block approaching $H(f,g)$.
Independently, each encoder sends a common random binary
linear hash of its original $km$ source bits. The decoder adds
the hashes to get a hash of the XOR sequence. Given the two
image sequences, it decodes using the conditionally typical
list of XOR strings. For any fixed tolerance the list size
is at most $2^{k(H(Z^m|f,g)+\xi)}$ on the typical event,
with $\xi$ tending to zero with the tolerance. A hash of
length $k(H(Z^m|f,g)+2\xi)$ has collision probability
$2^{-k(H(Z^m|f,g)+2\xi)}$ for each distinct pair.
Averaging fixes a deterministic hash with vanishing error.
For source lengths not divisible by $m$, send the fewer
than $m$ remaining bits at each encoder. Arbitrarily small
rate slack absorbs those bits and the rounding in the
frozen rate definition. This proves $F(P)\le a_m(P)$
for every $m$. Concatenating independent blocks shows
subadditivity of $m a_m(P)$.

To compare laws, take source words of law $P$ and a shared
random seed $B$ independent of those words. At each coordinate
the seed independently flags replacement with probability $t$,
and supplies a fresh pair of law $R$ at flagged positions.
Both encoders use the same flags and their own coordinate of
each replacement. The simulated words $(X'^m,Y'^m)$ have
law $Q^m$. For any mappings $f,g$ for $Q$, put
$A=(f(X'^m),g(Y'^m))$ and $Z'^m=X'^m\oplus Y'^m$.
For fixed $B$ these are deterministic encoders for $P$ and
the original source law is unchanged. Moreover,
$$
H(A|B)\le H(A),\qquad
H(Z^m|A,B)\le H(Z'^m|A)+H(Z^m|Z'^m,B)
              =H(Z'^m|A)+mtH_P(Z).
$$
Given the seed, the real XOR letters at replaced positions
are independent of their virtual counterparts and of the
unreplaced letters. On the other positions the real and
virtual XORs agree. This proves the last entropy equality.
The average over the seed of the joint entropy and twice
the conditional entropy is therefore no greater than the
stated bound. Fix a seed attaining at most that average.
Minimizing over $f,g$ and then over $m$ gives Claim 3.
Unlike the earlier product-kernel transfer, the seed can
supply correlated virtual symbols because both encoders
fix it in advance. No observations move between encoders.

For continuity, each $a_m$ is a finite minimum of
continuous functions, so $F$ is upper semicontinuous.
For a fixed law $P$ let $p_*=\min_{z:P(z)>0}P(z)$, where
here $z$ ranges over the four joint source cells. If
$\|P-Q\|_{\rm TV}\le d<p_*$, then $Q\ge(1-d/p_*)P$
pointwise. The replacement inequality therefore gives
$F(Q)\ge F(P)-2d/p_*$. This proves lower semicontinuity
even at a face of the simplex. Subadditivity makes $a_{j!}$
nonincreasing. For each $\varepsilon>0$, the open sets
$\{P:a_{j!}(P)-F(P)<\varepsilon\}$ increase to the whole
compact simplex. A finite subcover proves uniform convergence.

An effective uniform modulus would compute $F$ on rational
inputs by evaluating one finite optimization to sufficient
precision and applying the certified modulus. Conversely,
suppose the frozen rational query algorithm exists.
On rational inputs it yields two-sided approximations to $F$
by scanning a rational threshold grid with its promise gap.
For a given $m$, the function $a_m$ has an effective
uniform modulus from finite-alphabet entropy continuity and
$\|P^m-Q^m\|_{\rm TV}\le m\|P-Q\|_{\rm TV}$.
The entropy alphabets here have sizes at most $8^m$ and
the modulus is shared by every map pair.

For any integer $D>4$ and any $P$, round each cell probability
down to a multiple of $1/D$, obtaining a subprobability
$P_0$ with mass $s\ge1-4/D$. Let $Q=P_0/s$. Its possible
values form a finite rational net that can be enumerated
from $D$. We have $P=sQ+(1-s)R$ and
$\|P-Q\|_{\rm TV}\le1-s$. By replacement,
$F(P)\ge F(Q)-8/D$. For each tested $m=j!$, choose $D$
large enough that the known modulus of $a_m$ and $8/D$
sum to less than half the desired error. Evaluate
$a_m(Q)-F(Q)$ on that net to certified precision. If all
gaps are below half the desired error, this certifies the
full-simplex bound. The uniform convergence already proved
ensures an index passes even with a fixed strict numerical
margin. The search gives an effective modulus, using the
assumed algorithm at the rational net points.

## Verification

I checked the one-sided specialization against the original
Ahlswede–Han Theorem 10 [1], the weighted supporting bounds
of Nair–Wang [2], and Tsujino–Watanabe's discussion of the
Slepian–Wolf boundary and two-sided multi-letter gains [3].
Searches included “Ahlswede Han modulo sum one auxiliary
tensorization,” “Körner Marton one-sided auxiliary sum rate,”
and “distributed function computation continuity source law.”
I found no statement of the one-sided all-block comparison
or the replacement modulus in those sources. The Ahlswede–Han
functional and its multi-letter operational limit are prior
work. The achievability proof above completes the bookkeeping
left as a sketch in the earlier attempt.

## Dead ends

Compactness gives a uniform blocklength for each target error,
but the proof of that fact uses the unknown gaps at every law.
The net algorithm obtains those gaps from an assumed capacity
algorithm. Both auxiliaries can also have conditional mutual
information given the XOR, so the one-sided erasure argument
leaves a term with the opposite sign in the two-sided objective.
The unrestricted rate region and the frozen computability
statement remain open.

## References

- [2026-12-01-claude-opus-5-5-gap-map-and-multiletter.md](2026-12-01-claude-opus-5-5-gap-map-and-multiletter.md)
  and [2026-12-02-codex-open-network.md](2026-12-02-codex-open-network.md).
- [1] R. Ahlswede and T. S. Han, “On source coding with side
  information via a multiple-access channel and related problems
  in multi-user information theory,” *IEEE Trans. Inf. Theory*,
  29(3), 396–412, 1983. [Published text](https://noah.nrw/ubbihs/download/pdf/5110200).
- [2] C. Nair and Y. N. Wang, “On optimal weighted-sum rates for
  the modulo sum problem,” *Proc. IEEE ISIT*, 2416–2420, 2020.
  [Author copy](https://dustin-wang.github.io/On-optimal-weighted-sum-rates-for-the-modulo-sum-problem.pdf).
- [3] Y. Tsujino and S. Watanabe, “The condition for structured
  coding to improve random coding in the binary modulo-sum
  problem,” 2026. [arXiv:2606.25570v2](https://arxiv.org/html/2606.25570v2).
