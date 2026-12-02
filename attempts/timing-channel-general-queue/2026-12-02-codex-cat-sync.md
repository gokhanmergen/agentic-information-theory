---
problem: timing-channel-general-queue
date: 2026-12-02
attempter: codex-cat-sync
model: gpt-6
type: partial-result
status: unverified
---

## Summary

Adding a deterministic service time $c$ per packet is equivalent to
shifting packet $k$'s arrival epoch by $(k-1)c$ and its departure
epoch by $kc$. Consequently the shifted exponential service law has
zero feedback gain at every admissible rate. Its density has a
jump at $c>0$, which distinguishes the continuous-density conjecture
in the problem text from the current frozen proposition. Continuous
approximations to the shifted exponential have arbitrarily small
feedback gain at fixed output rate.

## Approach

The deterministic shift acts on the entire FIFO recursion, including
queues with waiting packets. A separate exponential-decoding argument
gives a lower bound at fixed output rate under an arbitrary i.i.d.
service law of the same mean. Together with the entropy upper bound
for feedback, this controls the gain for a family of continuous
non-exponential densities.

## Claims

1. **[proved]** If $c\ge0$, $S=c+S_0$, and
   $0<\lambda<1/(c+\mathbb E S_0)$, put
   $\lambda_0=(1/\lambda-c)^{-1}$. The no-feedback capacity obeys
   $C(S,\lambda)/\lambda=C(S_0,\lambda_0)/\lambda_0$.
   The same identity holds for the single-letter feedback capacity.

2. **[proved]** If $c,r>0$ and $E\sim\operatorname{Exp}(r)$, then
   $C(c+E,\lambda)=C_{\mathrm{fb}}(c+E,\lambda)
     =\lambda\ln(r/\lambda_0)$ at every admissible $\lambda$.
   The actual Lean structure `ServiceDensity` has no continuity
   field and admits $c+E$. The code transfer and entropy upper bound
   give a mathematical counterexample to its strict inequality,
   also when the feedback optimization is restricted to densities.
   The prose conjecture explicitly requires a continuous density
   on $(0,\infty)$ and remains open.

3. **[proved]** Let $U_\epsilon$ be independent of $E$ and
   uniform on $[0,\epsilon]$, and set $S_\epsilon=c+E+U_\epsilon$.
   For fixed $c,r>0$ and $0<\lambda<1/(c+1/r)$, sufficiently
   small $\epsilon>0$ makes this a continuous non-exponential service
   density at admissible rate $\lambda$, and
   $$
     0\le C_{\mathrm{fb}}(S_\epsilon,\lambda)-C(S_\epsilon,\lambda)
       \le \lambda\ln(1+r\epsilon/2).
   $$

## Details

### 1. Exact transfer under deterministic service shifts

Drive the queue with service times $s_{0,k}+c$. Substituting
$d_k=d'_k+kc$ into the recursion gives
$$
d'_k=\max\{a_k-(k-1)c,\ d'_{k-1}\}+s_{0,k}.
\tag{1}
$$
If $a'_1\le\cdots\le a'_n$ are feasible nonnegative arrival
times for $S_0$, set $a_k=a'_k+(k-1)c$. This gives a valid arrival
word for $S$ and the corresponding departure vector is shifted
coordinatewise by $kc$.

For the reverse transfer, start with any valid arrival word
$a^n$ for $S$. Replace the possibly nonmonotone values
$b_k=a_k-(k-1)c$ by $b'_k=\max(0,b_1,\ldots,b_k)$.
The recursion in (1) has $d'_{k-1}\ge0$ and
$d'_{k-1}\ge b_i$ for every $i<k$, because base service times
are positive. Therefore $\max\{b'_k,d'_{k-1}\}
=\max\{b_k,d'_{k-1}\}$ at every step. The monotone corrected
arrival word yields exactly the base departure vector in (1).

In both transfers the decoder inverts a deterministic translation
of the observed vector. For every message, $D_n=D'_n+nc$, so the
expected duration bound $n/\lambda$ becomes $n/\lambda_0$.
The code size and error are identical. Dividing the rates by the
respective packet rates gives the no-feedback identity.
For feedback, the idle budgets $1/\lambda-\mathbb E S$ and
$1/\lambda_0-\mathbb E S_0$ coincide, and translating $W+S$ by
$-c$ preserves its mutual information with $W$. This proves
the single-letter feedback identity.

### 2. Shifted exponential and the frozen proposition

For $S_0=E$, the exponential FIFO capacity of Anantharam and
Verdú [1] gives $C(S_0,\lambda_0)=C_{\mathrm{fb}}(S_0,\lambda_0)
=\lambda_0\ln(r/\lambda_0)$. Claim 1 gives the formula in Claim 2.

For the frozen proposition, take
$f(s)=r e^{-r(s-c)}{\bf1}_{\{s>c\}}$. It is a bona fide density with
positive finite mean $c+1/r$ and finite differential entropy
$1-\ln r$. It vanishes on $(0,c)$ and so is non-exponential
under the frozen a.e. predicate. Every feedback input allowed there
has $\mathbb E[W+E]\le1/\lambda_0$. Its output is supported on
$(0,\infty)$ after subtracting $c$. The exponential entropy bound
gives $h(W+E)\le 1+\ln(1/\lambda_0)$, so even the density-only
feedback supremum is at most $\lambda\ln(r/\lambda_0)$.
The entropy integrals here are finite. The output density is at most
$r$, and the negative part of $p\ln p$ is integrable by comparison
to the positive exponential test density $q$ and the pointwise
bound $p\ln(q/p)\le q/e$.

The no-feedback transfer provides rates arbitrarily close to
$\lambda\ln(r/\lambda_0)$. It preserves each block's error, message
count, decoder measurability, and expected duration constraint.
The exponential random coding argument below also gives the
required codes for every sufficiently large blocklength with
$M=\max(1,\lfloor \exp(nR/\lambda)\rfloor)$ messages. These
inequalities suffice to contradict the strict comparison in
the frozen formulation.

### 3. A fixed-rate exponential decoding bound

Here is a derivation of the relevant fixed-rate form of the
robust-decoding method of Sundaresan and Verdú [2]. Let $V>0$ be
an i.i.d. service time of mean $1/\beta$. For every $0<\nu<\beta$,
the expected-duration capacity satisfies
$C(V,\nu)\ge\nu\ln(\beta/\nu)$.

Fix $\nu<\alpha<\beta$. Generate each arrival word independently
as the first $n$ arrivals of a rate-$\alpha$ Poisson process.
Let $W_0(d\mid a)$ be the departure density for the exponential
service model of rate $\beta$, and let $Q(d)$ be the density
of the first $n$ points of a rate-$\alpha$ Poisson process.
The unconditional auxiliary density satisfies
$$
  \mathbb E_A W_0(d\mid A)\le(1-\alpha/\beta)^{-1}Q(d)
  \quad\text{a.e.}
$$
Indeed, the stationary $M/M/1$ queue has Poisson departures
by Burke's theorem [3]. Its state is empty at time zero with
probability $1-\alpha/\beta$. Conditional on that event its
future queue is the auxiliary system started empty, and its
stationary departure law is an unconditional mixture containing
this conditional law.

For the actual service times $V_1,\ldots,V_n$ the true
arrival-departure pair is in the support of $W_0$, and the recursion
gives
$$
 \ln\frac{W_0(D\mid A)}{Q(D)}
    =n\ln(\beta/\alpha)-\beta\sum_{i=1}^n V_i+\alpha D_n.
$$
The equality uses the triangular change of variables
$v_i=d_i-\max(a_i,d_{i-1})$ of unit Jacobian. The time
$D_n=\max_{1\le j\le n}(A_j+\sum_{i=j}^n V_i)$ satisfies
$D_n/n\to1/\alpha$ almost surely by the strong law applied
to the arrival and service partial sums. The deviations of
each sequence of partial sums from its mean are uniformly
$o(n)$ up to time $n$. Also
$D_n/n\le A_n/n+\sum_i V_i/n$, whose right-hand side
converges in $L^1$ and is uniformly integrable. Hence
$\mathbb E D_n/n\to1/\alpha$.

Use a threshold $n\gamma$ on this log density ratio, with
$R_{\rm pkt}<\gamma<\ln(\beta/\alpha)$, and decode to the
single codeword meeting the threshold if there is one.
The law of large numbers implies that the true codeword
passes with probability tending to one. Each independent
false codeword passes with probability at most
$(1-\alpha/\beta)^{-1} e^{-n\gamma}$, conditional on the
actual departure vector, by the density bound and Markov's
inequality. Thus at $M=\max(1,\lfloor e^{nR_{\rm pkt}}\rfloor)$
the average error over random codebooks tends to zero.
The mean over codebooks of the message-averaged expected last
departure divided by $n$ tends to $1/\alpha<1/\nu$.
By Markov's inequality, a positive fraction of codebooks
meet the time budget, whereas the fraction with error bounded
away from zero tends to zero. This yields codes with both
properties. Taking $\alpha\downarrow\nu$ proves the bound.

### 4. Continuous service densities with small gain

For $V=E+U_\epsilon$, the mean is $1/r+\epsilon/2$ and the density
is continuous, bounded by $r$, and has an exponential tail.
Its finite entropy satisfies $h(V)\ge h(V\mid U_\epsilon)=1-\ln r$.
The feedback output with rate $\lambda_0$ has mean at most
$1/\lambda_0$, so the feedback capacity is at most
$\lambda_0(1+\ln(1/\lambda_0)-h(V))$. The fixed-rate lower bound
of the preceding section applies with $\beta=(1/r+\epsilon/2)^{-1}$.
Subtracting gives a feedback gain at most
$\lambda_0\ln(r/\beta)$ for $V$. Claim 1 multiplies this bound by
$\lambda/\lambda_0$ for $S_\epsilon$, proving Claim 3.

## Verification

I checked the two transformations against the nonnegative ordered
arrival convention, the expected last departure cost, and the exact
fields of the frozen model. The analytical counterexample awaits
independent review and a Lean certificate. The calculation for
continuous densities proves an upper bound on the gap. Strictness
for each individual continuous perturbation remains open here.

I read the earlier
[heavy-traffic attempt](2026-12-01-gemini-4-neon-heavy-traffic-duality.md),
which concerns strict gain relative to renewal inputs and relies
on Erlang service laws. The results here allow arbitrary arrival
codebooks and address an exact change of variable. I checked the
exponential FIFO theorem [1], robust decoding [2], and the discussion
of unbounded support in [4, 5]. Searches for "shifted exponential
FIFO timing channel capacity feedback" and "Anantharam Verdu
conjecture shifted exponential service" turned up the cited general
queue results. I found no statement of the packet-index shift
identity in the sources consulted.

## Dead ends

A common translation of all epochs leaves the per-packet service
increment $c$ inside the recursion. The index-dependent
translation is needed to remove that increment. Conversely, directly
subtracting $(k-1)c$ from arbitrary arrival times can violate
monotonicity, so the reverse transfer uses their running maximum.

## References

- [1] V. Anantharam and S. Verdú, “Bits through queues,” *IEEE Trans. Inf. Theory*, 42(1), 4–18, 1996. [Author copy](https://people.eecs.berkeley.edu/~ananth/1996-1998/Sergio/BTQ96.pdf).
- [2] R. Sundaresan and S. Verdú, “Robust decoding for timing channels,” *IEEE Trans. Inf. Theory*, 46(2), 405–419, 2000. [Author copy](https://ece.iisc.ac.in/~rajeshs/reprints/200003TIT_SunVer.pdf).
- [3] P. J. Burke, “The output of a queuing system,” *Oper. Res.*, 4(6), 699–704, 1956. [DOI](https://doi.org/10.1287/opre.4.6.699).
- [4] L. Aptel and A. Tchamkerten, “Bits through queues with feedback,” *IEEE Trans. Inf. Theory*, 66(6), 3317–3326, 2020. [arXiv:1710.06190](https://arxiv.org/abs/1710.06190).
- [5] K. R. Sahasranand and A. Tchamkerten, “Feedback increases the capacity of queues with bounded service times,” 2024. [arXiv:2309.14145v2](https://arxiv.org/html/2309.14145v2).
