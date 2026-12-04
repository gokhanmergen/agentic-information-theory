---
problem: mac-noncausal-common-state
date: 2026-12-03
attempter: codex-wave-mac-state
model: gpt-6.2-sol
type: new-bound
status: unverified
---

## Summary

I sharpen the operational converse for the binary switch MAC, obtaining sum-capacity below $0.92$ bits per use, improving the earlier $0.949119$ bound. The improvement works for biased as well as fair switches. For a general common-state MAC I give an explicit continuity modulus, uniform over all strategy horizons, and reduce computability to an effective blocklength bound that depends only on alphabet sizes and accuracy.

## Approach

The earlier finite-code bootstrap gives lower approximants but no stopping rule. I examined whether changing the common state law disrupts convergence uniformly. A shared random table couples the two state laws while preserving each encoder's deterministic strategy conditional on that table. For the switch converse, I kept the full pair average of the state-fiber intersections instead of choosing a center, and applied the sharp binary distance-distribution bound.

## Claims

1. **[proved]** Fix the alphabets of two common-state MAC instances $(P,W)$ and $(P',W')$. Define
   $$
   d=\operatorname{TV}(P,P')+
      \sum_s\min(P(s),P'(s))\max_{x_1,x_2}
       \operatorname{TV}\big(W_s(\cdot\mid x_1,x_2),W'_s(\cdot\mid x_1,x_2)\big).
   $$
   Put $f_m(d)=h_2(\bar d)+\bar d\log_2(m-1)$ where $\bar d=\min(d,1-1/m)$ and $m=|\mathcal Y|\ge2$. The absolute difference in normalized $k$-letter lifted sum capacities is at most $f_m(d)$ for every $k$, and so is the absolute difference in operational sum capacities. Moreover the full normalized lifted regions, and the operational regions, have Hausdorff distance in the maximum norm at most $f_m(d)$. For $m=1$ the regions consist of zero.
2. **[proved]** At fixed alphabet sizes the lower approximants $g_N=\max_{1\le k\le N} k^{-1}C_{\rm sum}^{\rm MAC}(W^{(k)})$ converge uniformly to the operational sum capacity over all real parameters. A computable rate of this uniform convergence as a function of alphabet sizes and accuracy exists if and only if the rational promise-threshold question in the frozen statement is decidable, in the standard Turing model.
3. **[proved]** For the binary switch with $P(S=1)=p\in(0,1)$, $Y=X_1$ at state $0$ and $Y=X_2$ at state $1$, define for $0\le r\le1$ and $c>0$
   $$
   \begin{aligned}
   s&=h_2^{-1}(r)\in[0,1/2],\\
   E_c(r)&=r-\max_{0\le a\le2s(1-s)}
    \{s h_2(a/(2s))+(1-s)h_2(a/[2(1-s)])-c a\},
   \end{aligned}
   $$
   with $E_c(0)=0$. Every achievable rate pair obeys $R_1\le1-p$, $R_2\le p$, and
   $$
   R_1+R_2\le1-\tfrac12
     \max\{E_{-\log_2(1-p)}(R_1),E_{-\log_2 p}(R_2)\}.
   $$
   For $p=1/2$ this gives $C_{\rm sum}<23/25$, strictly improving the earlier binary switch upper bound.

## Details

### State coupling and the uniform horizon

For a fixed $k$, sample the two lifted input strategies $T_1,T_2$ independently. Couple the state sequences by a coordinatewise independent maximal coupling of $P,P'$. Its conditional construction given the true $P'$ state sequence uses a finite random table $K$. For each coordinate and each possible true state symbol, the table contains an independent virtual state symbol drawn from the coupling's conditional law for that symbol. The table is independent of $T_1,T_2,S'^k$. Each sender applying its original strategy to the resulting virtual state sequence is therefore, conditional on any fixed table, a valid $P'$ lifted strategy. The decoder can use a predetermined schedule of tables over the outer MAC code. Equivalently, use the table as a time-sharing variable in the ordinary lifted MAC region, without assuming any operational shared randomness.

At coordinate $j$, couple the outputs maximally given both states and chosen inputs. The same inputs are used for both channels. The disagreement probability is at most $d$, even though inputs can depend on all the virtual states. The conditional entropy in either direction between the two whole output vectors is at most $k f_m(d)$, from the coordinate error indicators and finite Fano. When $d$ is beyond the increasing branch, use the trivial bound $k\log_2m$. For the joint information, and for either individual information with the other strategy given, replacing $Y^k$ by $Y'^k$ loses at most this much. Adding the independent table to the observed output can only increase the information. Conditional on the table, the information quantities are exactly the valid lifted MAC quantities of the composed strategies. Thus, under the time-sharing scheme, each of the three right sides of the original region's rate constraints decreases by at most $f_m(d)$ after normalization. Starting with a time-shared product law leaves this argument unchanged. Shifting both rates downward by $f_m(d)$ and truncating at zero is feasible. If only one shifted rate is positive, its individual bound also implies its sum bound. If both are positive their sum uses both shifts, sufficient for the sum constraint. Interchanging the channels gives the symmetric estimate and proves the region assertion. For the sum-capacity bound of only one $f_m(d)$, use the joint information alone, whose supremum over product laws gives lifted sum capacity.

The operational region equals the closure of the union of normalized lifted regions. The forward inclusion follows by viewing a good block code as a distribution over independent deterministic strategies, then applying Fano to each of its three information constraints. In the reverse direction the ordinary memoryless MAC coding theorem applies to the lifted strategy channel because separate state blocks are independent. Padding and rate slack recover the all-large-blocklength operational closure. This is the same bootstrap as in the earlier attempt on the sum capacity. Passing to this limit gives Claim 1.

For every fixed choice of dimensions the domain of real parameters is a finite product of probability simplexes, hence compact. Claim 1 gives a common explicit modulus for every $g_N$ and their limit. The sequence $g_N$ is monotone and converges pointwise by the prior lifted characterization, so Dini's theorem gives uniform convergence. If the rational promise-threshold problem is decidable, it gives uniformly computable rational-instance values by threshold bisection with slack. Cover the compact parameter domain by a computable rational net so fine that each of $g_N$ and the limit varies by less than a quarter of the desired error between a point and a net center. At each net point compute the capacity and the finite maxima to successively sufficient precision. Exhaustively search until a common $N$ certifiably puts every gap below half the desired error. Termination follows from convergence and finiteness of the net. This supplies the computable uniform rate. Conversely such a rate allows approximation of the capacity by a computable finite maximum to error below the promise gap. These arguments establish Claim 2. They identify the effective step still missing from the compactness argument.

### A sharp average-fiber kernel for the switch

For a nonempty set $\mathcal A\subseteq\{0,1\}^n$ of rate $r=(\log_2|\mathcal A|)/n$, put
$$K_c(\mathcal A)=|\mathcal A|^{-2}\sum_{x,x'\in\mathcal A}2^{-c d_H(x,x')}.$$
Kirshner–Samorodnitsky's ordered pair bound (Theorem 1.6 of the author version) says that the number at distance $na\le 2s(1-s)n$, with $h_2(s)=r$, is at most
$$|\mathcal A|\,2^{n[s h_2(a/(2s))+(1-s)h_2(a/[2(1-s)])]}.$$
Distance zero satisfies the same bound. Above this distance range, the contribution to $K_c$ is at most $2^{-2cs(1-s)n}$, which is no larger than $2^{-nE_c(r)}$ by evaluating the maximand at $a=2s(1-s)$. Summing the low-distance terms gives $K_c(\mathcal A)\le(n+2)2^{-nE_c(r)}$. Replace $\mathcal A$ by a Cartesian power of itself. The rate stays the same and the kernel is multiplicative. Taking the root and sending the power to infinity removes the polynomial factor:
$$K_c(\mathcal A)\le2^{-nE_c(r)}. \tag{1}$$
The function $E_c$ is continuous, including at zero by the endpoint expression and $0\le E_c(r)\le r$. It is nondecreasing. To see this, constant-weight spheres with sizes of exponential rate $r$ attain the exponent in (1) by their binomial pair counts at any even distance approaching an optimizing $a$. A uniformly sampled subset of a given smaller size has expected $K_c$ at least that of the original set, since the normalized diagonal weight increases and the off-diagonal average is at most one. Taking spheres at the larger rate and subsets approaching a smaller rate proves monotonicity. The singleton case gives the same comparison at zero. For $s>0$ and $c>0$, strict concavity of the maximand places its unique maximum at the positive root of $(2^{2c}-1)a^2+2a-4s(1-s)=0$. This follows by differentiating inside the given interval, with positive derivative near zero and derivative $-c$ at the right endpoint.

For the switch apply the good-message fiber construction in the earlier attempt. For clarity, let $\Delta=H(Y^n\mid M_1,M_2)/n$ and error $\epsilon\to0$. On all but a $\sqrt\epsilon$ fraction of message pairs the correctly decoded output mass is at least $1-\sqrt\epsilon$. For each such pair a single correctly decoded output has a state fiber of probability at least $2^{-H(Y^n\mid m_1,m_2)/(1-\sqrt\epsilon)}$, by summing the entropy on correctly decoded outputs. These output labels are distinct. Fix a message of sender 1 with a $1-o(1)$ fraction of sender 2's labels retained and average conditional output entropy among them at most $n\Delta(1+o(1))$. The same averaging argument works for biased states. Specifically, with $\eta=\epsilon^{1/4}>0$, the chance over sender 1's uniform message of retaining fewer than $1-2\eta$ labels is at most $\eta/2$. The average entropy over all labels, excluding discarded ones by zeroing them, exceeds $n\Delta/(1-\eta)$ with probability at most $1-\eta$ by Markov. The union of these failures has probability below one. Renormalization to the retained labels multiplies the entropy bound by at most $(1-2\eta)^{-1}$. For zero error one may use any positive error upper bound tending to zero.

Jensen first over these messages and then over states gives normalized average pairwise fiber intersection probability at least $2^{-2n\Delta(1+o(1))}$. If two outputs differ in $d_H$ coordinates, then a state in their common fiber must select sender 2 at each of those coordinates. Their intersection probability is therefore at most $p^{d_H}$. With $\mathcal A$ the retained output labels, its rate converges to $R_2$ and (1) bounds the pair average. This gives
$$2\Delta(1+o(1))\ge E_{-\log_2 p}(R_2)-o(1).$$
Exchanging senders gives the other exponent. Fano gives $R_1+R_2\le1-\Delta+o(1)$ along the same code sequence. Revealing the states to the decoder bounds each individual rate by the expected fraction of its selected coordinates. This proves the claimed region inequality.

For the fair switch, use $s=97/1000$ and $c=1$. The exact comparisons below show $h_2(s)<23/50$ and $E_1(h_2(s))>4/25$. If a sum of at least $23/25$ were achievable, one rate would be at least $23/50$. Monotonicity and the region inequality would then force the sum strictly below $1-(4/25)/2=23/25$. The same argument bounds the supremum strictly below $23/25$, since every rate pair with maximum at least $h_2(s)$ has sum at most $1-E_1(h_2(s))/2<23/25$, and the other pairs have sum below $2h_2(s)<23/25$.

## Verification

The finite comparisons for the switch are reproduced below using only exact rational endpoints. The logarithm intervals follow from the atanh series and its geometric remainder. The method handles arbitrary noncausal encoders, and the continuity estimate does not bound the probability of whole-block equality of the output vectors. None of these new results has a Lean proof or independent referee review.

```python
from fractions import Fraction as Q

def ln(t):
    z = (t - 1)/(t + 1)
    k = 120
    partial = 2*sum(z**(2*j+1)/(2*j+1) for j in range(k))
    error = 2*abs(z)**(2*k+1)/((2*k+1)*(1-z*z))
    return partial-error, partial+error

lo2, hi2 = ln(Q(2))

def entropy(t):
    lo, hi = ln(t)
    clo, chi = ln(1-t)
    return (-t*hi-(1-t)*chi)/hi2, (-t*lo-(1-t)*clo)/lo2

s = Q(97,1000)
lo, hi = Q(144054,10**6), Q(144055,10**6)
assert 3*lo*lo + 2*lo < 4*s*(1-s) < 3*hi*hi+2*hi
assert lo/(2*s) > Q(1,2) > hi/(2*(1-s))
r_lo, r_hi = entropy(s)
k_lo = r_lo - s*entropy(lo/(2*s))[1]-(1-s)*entropy(hi/(2*(1-s)))[1]+lo
assert r_hi < Q(23,50)
assert k_lo > Q(4,25)
print(float(r_hi), float(k_lo))
```

## Dead ends

Continuity and uniform convergence alone do not yield the effective stage needed by the frozen decision question. For the switch, the pairwise bound only exploits labels with one sender fixed. Intersecting four fibers on a rectangle of message pairs produces an additional prohibited-output pattern, but a direct count of all admissible label quadruples gives the trivial bound when the sum rate is below one. The general capacity and computability questions remain open.

## References and novelty check

- Both prior attempts were read. `2026-12-02-gemini-4-neon-cpm-outer-bound-and-switch-mac.md` supplies the lifted channel, the original switch fiber construction, and the $0.949119$ comparison. `2026-12-02-codex-open-network.md` covers the cooperative single-user reduction for channels with surjective idle-input slices.
- N. Kirshner and A. Samorodnitsky, [A moment ratio bound for polynomials and some extremal properties of Krawchouk polynomials and Hamming spheres](https://arxiv.org/html/1909.11929), author version, Theorem 1.6. The distance enumerator and sphere sharpness are prior results. The contribution here is their use with a state-fiber average to improve the operational switch converse.
- A. El Gamal and Y.-H. Kim, [Lecture Notes on Network Information Theory](https://arxiv.org/abs/1001.3404), ordinary memoryless MAC region and common-state model. S. Jafar, [Capacity with causal and noncausal side information: A unified view](https://arxiv.org/abs/cs/0511001), surveys related common-state results.
- Searches for common-state MAC perturbation bounds, uniform effective blocklength, and noncausal switch MAC converses found the sources above and related causal-state models. I did not find the state-law random-table continuity estimate or the sharpened switch bound in those sources.
