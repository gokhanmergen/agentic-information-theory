---
problem: dmbc-with-feedback
date: 2026-12-03
attempter: codex-wave-dmbc-feedback
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

A causal simulation gives a finite-block converse for any two-receiver
discrete memoryless broadcast channel with feedback. It turns a code with
joint success probability $2^{-n\alpha}$ into a point within
$O(\sqrt{\alpha}\log(1/\alpha))$ of the feedback capacity region, with an
explicit modulus depending only on the receiver alphabets. The same
simulation gives an effective continuity bound under channel perturbations.
I also obtain a uniform finite approximation of each block optimization
from the earlier multi-letter characterization. Together these results
identify effective uniform convergence as the remaining computability
obstruction.

## Approach

The frozen question asks for a uniform algorithm on rational channel laws.
I tried to obtain an effective stopping criterion for the lower sequence in
[the earlier attempt](2026-12-02-claude-opus-5-5-left-ce-and-bsc-window.md).
To quantify the relation between one-block performance and capacity, I
condition on success, then generate the resulting tilted output law at
the encoder by editing real outputs causally. Marton coding on the
resulting block channel turns this construction into a rate bound, even
though conditioning has correlated the original messages. A separate
sampling argument quantifies the auxiliary sizes required to approximate
one block objective. Neither argument supplies a stopping criterion
across blocklengths.

## Claims

Write $d_i=|\mathcal Y_i|$. For $d\ge2$ and $t\ge0$ set
$$
\psi_d(t)=h_2(s)+s\log_2(d-1),
\qquad
s=\min\{t,1-1/d\}.
$$
Set $\psi_1=0$ and $\Psi(t)=\psi_{d_1}(t)+\psi_{d_2}(t)$.
All information quantities below use base two.

1. **[proved]** For any deterministic $n$-use feedback code with
   independent uniform messages of sizes $M_i$ and joint success
   probability $p>0$, put $r_i=\log_2(M_i)/n$,
   $\alpha=\log_2(1/p)/n$, and $\delta=\sqrt{(\ln 2)\alpha/2}$.
   Then $\big((r_i-\alpha-\psi_{d_i}(\delta))^+\big)_{i=1,2}$
   belongs to $\mathcal C_{\rm FB}(W)$ and
   $r_1+r_2\le C_{\rm FB,sum}(W)+\alpha+\Psi(\delta)$.
2. **[proved]** For any two channel laws $W,W'$ on the same alphabets,
   let $\eta=\max_x\|W(\cdot|x)-W'(\cdot|x)\|_{\rm TV}$.
   If $(R_1,R_2)\in\mathcal C_{\rm FB}(W)$, then
   $\big((R_i-\psi_{d_i}(\eta))^+\big)_{i=1,2}$
   belongs to $\mathcal C_{\rm FB}(W')$. In particular,
   $|C_{\rm FB,sum}(W)-C_{\rm FB,sum}(W')|\le\Psi(\eta)$.
   The same sum modulus holds for each normalized block optimum
   $S_n/n$ in the earlier attempt.
3. **[proved]** For each $n$ and $L\ge1$, restrict the independent
   auxiliaries in $S_n$ to independent uniform variables on $[L]$.
   The resulting finite maximum is within
   $2\log_2(e)(d_1^n+d_2^n-2)/L$ of $S_n$, uniformly in the channel.
   For each fixed choice of alphabets the sequence
   $S_{j!}/j!$ converges uniformly to $C_{\rm FB,sum}$. The frozen
   computability statement is equivalent to the existence of an
   effective modulus of this convergence, uniform in the alphabet
   sizes.

## Details

### Causal output simulation

Let $A=(A_1,A_2)$ be any finite auxiliary pair and
$X_t=f_t(A,Z^{t-1})$ a strategy that uses virtual joint outputs.
Suppose the desired law generates $Z_t$ from a kernel
$Q_t(\cdot|A,Z^{t-1})$. Use the actual channel $W'$ to generate
$Y_t$. For each positive-probability $(a,z^{t-1})$, take a coupling
of the desired kernel and $W'(\cdot|f_t(a,z^{t-1}))$. Once $Y_t$
arrives, sample $Z_t$ conditionally from this coupling. Choices on
null histories are arbitrary. Induction gives the desired virtual
law. The transmitter samples only from the current real output and
its own information, so it implements a causal strategy. Receivers
still see only their real outputs.

If $e_{i,t}=\Pr[Z_{i,t}\ne Y_{i,t}]$, the chain rule, conditioning,
and Fano's inequality for the estimate $Y_{i,t}$ give
$$
H(Z_i^n|Y_i^n)
\le \sum_t H(Z_{i,t}|Y_{i,t})
\le n\psi_{d_i}\!\left(\frac1n\sum_t e_{i,t}\right).
$$
Here $\psi_d$ is concave, nondecreasing, and dominates the usual
Fano function on $[0,1]$. Consequently,
$$
I(A_i;Y_i^n)\ge I(A_i;Z_i^n)-
n\psi_{d_i}\!\left(\frac1n\sum_t e_{i,t}\right).
$$
This follows by expanding $I(A_i;Y_i^n,Z_i^n)$ in its two orders.
The construction also works with any prescribed couplings, using
their separate component error probabilities.

Restart this strategy independently on successive $n$-use blocks.
It defines a finite memoryless broadcast channel from $A$ to
$(Y_1^n,Y_2^n)$. Apply the private-auxiliary specialization of
Marton's bound [1] with the two auxiliary coordinates $A_i$, and
divide the rates by $n$. The internal simulation can use private
randomness because a realization of all encoder coins can be fixed
after averaging the joint error of the complete concatenated code.
All blocklengths are obtained by padding the last incomplete block
and restricting to smaller Cartesian message sets by averaging, as
in the proof of Claim 1 of the earlier attempt. Closure includes
the boundary rates, and a zero message rate can be obtained by
using the other receiver's marginal strategy channel alone.

### 1. Condition on decoding success

Let $P$ be the code's original law and $Q=P(\cdot\mid\text{both
decoders correct})$. With $A$ the message pair, set
$\beta=D(Q_A\|P_A)/n$. Since $D(Q\|P)=n\alpha$, the chain rule gives
$$
\frac1n\sum_{t=1}^n
\mathbb E_Q D\!\left(
  Q(Z_t|A,Z^{t-1})\,\big\|\,W(\cdot|f_t(A,Z^{t-1}))
\right)=\alpha-\beta .
$$
Use the construction with $W'=W$, initial messages distributed as
$Q_A$, and maximal couplings at each history. Pinsker's inequality
and Jensen give
$$
\frac1n\sum_t\Pr[Z_t\ne Y_t]
\le \sqrt{(\ln 2)(\alpha-\beta)/2}=:\delta_\beta .
$$
This also bounds the mismatch average for each component. Under
the virtual law each $A_i$ is a function of $Z_i^n$. Write
$u_i=I(A_i;Y_i^n)/n$. The simulation inequality shows
$$
u_i\ge H_Q(A_i)/n-\psi_{d_i}(\delta_\beta),\qquad
u_1+u_2-I_Q(A_1;A_2)/n
\ge H_Q(A)/n-\Psi(\delta_\beta).
$$
Because $P_A$ is uniform on the Cartesian message set,
$H_Q(A)/n=r_1+r_2-\beta$. Marginalization of divergence likewise
gives $H_Q(A_i)/n\ge r_i-\beta$.

Marton's region contains the nonnegative rate pairs bounded
individually by $u_i$ and in sum by $u_1+u_2-I_Q(A_1;A_2)/n$.
When both target coordinates $(r_i-\beta-\psi_{d_i}(\delta_\beta))^+$
are positive, they satisfy these constraints. When one coordinate
vanishes, the other is achievable on its marginal strategy channel.
The sum-capacity is at least the Marton sum constraint even if that
constraint is negative, since the zero pair is always achievable.
For a nonnegative constraint, it can be attained in the rectangle
with upper limits $u_1,u_2$, whose combined limit is at least the
constraint. This proves the stronger code-dependent bounds with
$\beta,\delta_\beta$ in place of $\alpha,\delta$. Finally
$0\le\beta\le\alpha$ and $\delta_\beta\le\delta$.

In particular, for a sum-rate excess $g>0$, any $\alpha_0>0$
satisfying $\alpha_0+\Psi(\sqrt{(\ln2)\alpha_0/2})<g$ implies
$p<2^{-n\alpha_0}$ for every such code. This gives an explicit
success exponent in terms of $g$ and the two output alphabets, with
no minimum positive channel transition required.

### 2. Perturb the channel law

Take a block strategy for $W$, and in the simulation set
$Q_t=W(\cdot|f_t(A,Z^{t-1}))$. With maximal couplings, each
per-stage joint mismatch probability is at most $\eta$.
For independent $A_i$, Marton's two-auxiliary region contains
the rectangle with the resulting marginal mutual informations
as upper limits. Apply the region formula from the earlier attempt
and closure to transfer every feedback rate pair. This proves the
asserted one-way inclusion, and reversal of the channels gives
the absolute sum bound.

For the fixed-block assertion, view the simulation as a mixture of
deterministic strategies by sampling a seed $B$ independent of
$A$ before the block. A finite seed suffices because there are
finitely many histories and possible randomized decisions. For
each $i$, $I(A_i;Y_i^n|B)\ge I(A_i;Y_i^n)$ by independence.
Thus one deterministic seed achieves at least the randomized
sum of mutual informations. The same blocklength bound follows
by taking the supremum of the original strategy values.

### 3. Approximate the block optimizations

Fix one strategy and independently sample $L$ copies of each original
auxiliary. Form a new deterministic strategy on a uniform pair of
indices in $[L]^2$ by using the strategy of the corresponding
sampled auxiliary values. Consider one output alphabet for a whole
block, of size $D=d_i^n$. Write its original law as $p$ and its
empirical law as $\widehat p$. A coordinate $\widehat p(y)$ is
the average over the $L^2$ pairs of
$K_y(A_{1,a},A_{2,b})$, where $0\le K_y\le1$ is the fixed
strategy-channel transition. It is unbiased.

Condition on the second sample list. The conditional variance
of that coordinate is the variance of the mean of $L$ independent
row averages, and the conditional mean is the mean of $L$
independent column means. The law of total variance gives
$\operatorname{Var}(\widehat p(y))\le 2p(y)(1-p(y))/L$.
Indeed, each average summand lies in $[0,1]$, so its variance
is at most its mean times one minus its mean. Applying this
first conditionally and then averaging uses concavity of
$x(1-x)$. Applying it to the column means gives the second term.

The entropy loss of the empirical marginal is bounded by
$$
H(p)-\mathbb E H(\widehat p)
=\mathbb E D(\widehat p\|p)
\le \log_2(e)\sum_{y:p(y)>0}
  \frac{\operatorname{Var}(\widehat p(y))}{p(y)}
\le \frac{2\log_2(e)(D-1)}{L}.
$$
The divergence inequality uses $\ln x\le x-1$.
The expected empirical conditional entropy at receiver $i$
is at most $H(Y_i^n|A_i)$ by concavity, conditioning on one
sampled value of $A_i$ and averaging over the independent
list for the other auxiliary. Thus the expected sampled sum
of mutual informations is at least the original sum minus
the two displayed entropy losses. Some lists attain at least
this value. Taking the supremum of the original strategies
gives the stated finite approximation, using the reverse
inequality by restriction.

For rational channels, choose $L$ with an error bound smaller
than the requested tolerance, enumerate the finite strategy
tables, and evaluate their mutual informations with certified
precision. The sample argument supplies a deterministic
two-sided approximation guarantee for this enumeration.

Now put $T_j=S_{j!}/j!$. The earlier attempt gives pointwise
monotone convergence of $T_j$ to the capacity. Claim 2 gives
one explicit continuity modulus $\Psi$ for all $T_j$ and
the limit. For any $\varepsilon>0$, take a finite rational
channel net of radius $\eta$ with $2\Psi(\eta)<\varepsilon/2$.
Pointwise convergence supplies one index after which the
gap at each of these finitely many net points is below
$\varepsilon/2$. The two continuity bounds then give a gap
below $\varepsilon$ throughout the channel space.

If the frozen algorithm exists, its rational gap queries
give arbitrarily accurate upper and lower estimates of
capacity at the net points. The upper estimate $u_k$ in
Claim 4 of the earlier attempt has error at most $3/k$,
so $u_k-3/k$ is a corresponding lower estimate.
We can search evaluations of $T_j$ until all net
gaps are certified smaller than $\varepsilon/2$, making
the preceding argument effective. A net is computed by a
rational grid in the row probability simplices. In the
other direction, an effective modulus and the finite
optimization bound above give arbitrary rational
approximations at the input channel. Comparing to the
threshold with approximation error less than half the
specified gap implements the promised decision.

## Verification

The finite-block proof checks zero-probability output histories,
constant receiver alphabets, and rate pairs on either axis.
Conditioning on success changes both the input-message distribution
and the channel kernels. The chain rule separates these two costs,
and the Marton penalty accounts for the resulting input correlation.

I checked Marton's journal theorem [1], Kosut and Kliewer's journal
Theorem 10 and Section VII-C [2], Tyagi and Watanabe's change-of-measure
argument [3], and the feedback inner bounds of Shayevitz–Wigger and
Venkataramanan–Pradhan [4, 5]. I searched for “broadcast feedback
capacity continuity total variation,” “broadcast strong converse
change of measure feedback Marton,” and “broadcast feedback
multi-letter finite auxiliary approximation.” The qualitative
exponential converse already follows from [2] by modeling the
transmitter as receiving a copy of the output pair. The distinction
here is an explicit finite-block bound from conditional mutual
information and Marton coding, plus the channel-law and finite
optimization moduli. I found no matching general quantitative
statement in those sources.

## Dead ends

A strong converse converts a given block code's success into a
capacity lower bound. It does not bound the blocklength needed to
approach capacity. Compactness and the perturbation modulus give a
uniform convergence statement, but testing the variation of
successive lower bounds cannot certify that the remaining gap is
small. The effective net argument requires an independent capacity
upper approximation at rational net points. The frozen question
remains open.

## References

- [2026-12-02-claude-opus-5-5-left-ce-and-bsc-window.md](2026-12-02-claude-opus-5-5-left-ce-and-bsc-window.md)
  and [2026-12-02-codex-open-network.md](2026-12-02-codex-open-network.md).
- [1] K. Marton, “A coding theorem for the discrete memoryless
  broadcast channel,” *IEEE Trans. Inf. Theory*, 25(3), 306–311,
  1979. [Journal text](https://www.seas.ucla.edu/csl/files/temp/DBCAchievability.pdf).
- [2] O. Kosut and J. Kliewer, “Strong converses are just edge
  removal properties,” *IEEE Trans. Inf. Theory*, 65(6), 3315–3339,
  2019. [Journal text](https://web.njit.edu/~jkliewer/wp/paper/KK_TransIT0619.pdf).
- [3] H. Tyagi and S. Watanabe, “Strong converse using change of
  measure arguments,” *IEEE Trans. Inf. Theory*, 66(2), 689–703,
  2020. [Author version](https://ece.iisc.ac.in/~htyagi/papers/ht-sw18ii.pdf).
- [4] O. Shayevitz and M. Wigger, “On the capacity of the discrete
  memoryless broadcast channel with feedback,” *IEEE Trans. Inf.
  Theory*, 59(3), 1329–1345, 2013. [Author version](https://arxiv.org/abs/1012.6012).
- [5] R. Venkataramanan and S. S. Pradhan, “An achievable rate
  region for the broadcast channel with feedback,” *IEEE Trans.
  Inf. Theory*, 59(10), 6175–6191, 2013. [Author version](https://arxiv.org/abs/1105.2311).
