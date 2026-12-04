---
problem: mac-with-feedback
date: 2026-12-03
attempter: codex-attack-mac-feedback
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

No finite strategy horizon works uniformly over rational multiple-access channels, even with binary inputs, three output symbols, and strictly positive transition probabilities. The construction independently erases most outputs of a fixed binary MAC. Its feedback capacity region scales exactly by the retention probability, while any bounded strategy horizon has too few retained uses to exploit a known two-letter gain. I also give a criterion on the unthinned channel that would make a single thinned channel disprove the frozen statement.

## Approach

The direct problem asks whether each channel has a finite stabilization horizon. An initial-use cut penalty in the earlier December 3 wave only proves strictness when the operational region attains the associated cut. I instead separated the time horizon from the number of informative uses by flagging independent erasures. Given the entire flag sequence, every strategy is an ordinary shorter strategy on the base channel. This yields both a direct lower bound on the required horizon and a criterion for strictness at every horizon.

Let $W$ be a finite MAC with nonempty alphabets. For $0<\varepsilon<1$, the thinned channel $W_\varepsilon$ returns a fresh erasure symbol with probability $1-\varepsilon$ and otherwise gives the output of $W$. The output and feedback both include the erasure. Write $\mathcal R_k(W)$ for the frozen Cover–Leung strategy region, $C(W)$ for the operational feedback region, and $s_k(W),s(W)$ for their maximum sums. Rates and entropies are in bits.

## Claims

1. **[proved]** $C(W_\varepsilon)=\varepsilon C(W)$. For fixed positive integer $k$ and $L=\log_2|\mathcal Y|$, with $b=(1-\varepsilon)^{k-1}$,
   $$s_k(W_\varepsilon)\le\varepsilon\bigl[b s_1(W)+2(1-b)L\bigr].$$
   More generally, shifting each coordinate of $\mathcal R_k(W_\varepsilon)$ down by $\varepsilon(1-b)L$ and truncating at zero gives a subset of $\varepsilon b\mathcal R_1(W)$. For any $m\le k$ there is a lower inclusion
   $$\frac{m}{k}\Pr[\operatorname{Bin}(k,\varepsilon)\ge m],\mathcal R_m(W)\subseteq\mathcal R_k(W_\varepsilon).$$
2. **[proved]** There is a fixed positive rational binary-input, binary-output base MAC $V$ such that all rational $0<\varepsilon<1$ give a positive rational channel $V_\varepsilon$ with two binary inputs and a ternary output. For every positive integer $k\le1/(400\varepsilon)$, $\mathcal R_k(V_\varepsilon)$ is a strict subset of $C(V_\varepsilon)$. In particular there is no bound on an exact stabilization horizon that depends only on these alphabet sizes.
3. **[proved]** Write $g_m(\lambda)$ for the maximum of $(1-\lambda)(a_1+a_2)+\lambda d$ over normalized information triples of horizon $m$ on $W$, where $a_i$ is the corresponding individual right side and $d$ the sum right side. There exists $\lambda_*\in[0,1]$ such that $\sup_m g_m(\lambda_*)=s(W)$. For every $k$,
   $$\frac{s_k(W_\varepsilon)}{\varepsilon}\le
      \mathbb E\,g_{1+\operatorname{Bin}(k-1,\varepsilon)}(\lambda_*).$$
   Hence any base channel with $g_1(\lambda_*)<s(W)$ at a minimizing $\lambda_*$ yields a counterexample to finite stabilization at every $0<\varepsilon<1$. Establishing that premise for a particular finite channel remains open in this attempt.

## Details

### 1. Operational scaling and finite horizons

For achievability run a base feedback code at an erasure-dependent clock. At each use repeat the input the base code would use next until a nonerasure arrives. At that time update its two encoders and decoder for the next step. For every sufficiently large physical blocklength $n$, a base code of length $\lfloor(\varepsilon-\zeta)n\rfloor$, with $0<\zeta<\varepsilon$, finishes except on the binomial lower-tail event. The retained outputs have exactly the required base law. The error is at most the base error plus that tail probability. Take $\zeta\downarrow0$ and use closure.

For the converse condition a thinned feedback code on a particular complete erasure mask. The mask is independent of the messages. At nonerased times, insert the known erasure symbols before evaluating the original feedback strategies. This gives a valid deterministic base feedback code of length equal to the number of retained times, with the same conditional error and original independent uniform messages. To ensure the all-large-blocklength interpretation, fix $\zeta>0$ and, for each large target length $m$, choose a thinned blocklength $n=\lfloor m/(\varepsilon+\zeta)\rfloor$. With probability tending to one the number of retained times is at most $m$, and by Markov's inequality the conditional error is small with probability tending to one. Choose a mask with both properties and pad the extracted code to $m$. The resulting rate region contains the thinned rate region divided by $\varepsilon+\zeta$, using vanishing rate slack or Cartesian message-set restrictions. Taking $\zeta\downarrow0$ yields the converse. This proof applies to the operational average-error definition.

Now fix strategy laws and an auxiliary at horizon $k$. Write all three information quantities by conditioning on the erasure mask. Its independence of $(U,S_1,S_2)$ gives an exact average for each. For a mask with $m>0$ retained entries, the compressed strategies are deterministic functions of the original strategies, and remain conditionally independent given $U$. The output law is the $m$-step base channel applied to those compressed strategies. Each information quantity is unchanged on replacing the original strategies by the compressed strategies. For example, the law of the retained output given $(S_2,U)$ depends on $S_2$ through its compressed strategy, since the conditional law of $S_1$ only depends on $U$. Given both strategies the output depends only on their two compressed strategies. These facts give equality of the two entropies in the individual information difference, and the same argument covers the other quantities. For an all-erased mask the contribution is zero.

The single-retention masks contribute $k\varepsilon b$ times an average of one-use information triples. Use the position index as part of $U$ to realize the two average private terms exactly, and concavity of the unconditional mutual information in the joint input law to achieve a sum term at least the average. Each other mask has every information term at most $mL$, and the total expected number of retained uses on masks with at least two is $k\varepsilon(1-b)$. Normalizing by $k$ and subtracting the resulting shift from each coordinate gives all three one-use bounds when both shifted coordinates are positive. If only one is positive, its one-use individual bound implies its sum bound, since $I(X_i;Y\mid X_{3-i},U)\le I(X_1,X_2;Y)$ for fixed auxiliaries. If both vanish the origin is feasible. This proves the upper inclusion including its boundary. The sum bound follows.

For the lower inclusion take any base strategy law of length $m$ and run it on the first $m$ nonerasures, with fixed inputs after completion. For each mask with at least $m$ retained times, the three original information quantities are exactly those of that base law. Other masks contribute nonnegative quantities, proving the lower inclusion. Taking $m=1$ in a repeat-at-every-time construction actually gives $\varepsilon\mathcal R_1(W)\subseteq\mathcal R_k(W_\varepsilon)$ for every $k$, by running independent one-use strategy pairs across all physical uses with a composite auxiliary. Thus if $k\varepsilon\to0$, the normalized finite regions converge to $\mathcal R_1(W)$. If $k\varepsilon\to\infty$, they converge to $C(W)$. For the latter, fix a base horizon $m_0$, take a multiple $m$ of $m_0$ just below $(1-\zeta)k\varepsilon$, and apply the lower inclusion and divisibility nesting. The binomial probability tends to one. Then let $\zeta\downarrow0$ and use the density of the base hierarchy. Compactness of $C(W)$ upgrades pointwise lower approximation to Hausdorff convergence by a finite net.

### 2. A fixed alphabet positive rational family

Use as base $W$ the binary random-selector MAC, which outputs one of its two input bits chosen uniformly without revealing which user was selected. I reran the existing interval certificates from the December 1 attempt and its December 2 audit. They establish
$$s_1(W)<0.577,\qquad s_2(W)>0.58442.$$
The upper certificate is global over all auxiliary cardinalities and product laws. The lower certificate evaluates a specific exactly normalized law of two-use strategies. The positive rational base $V$ mixes each row of $W$ with the uniform binary distribution at fraction $10^{-7}$.

For horizon $m=1,2$, under any fixed strategy distribution, conditional output laws of length $m$ change in total variation by at most $m\cdot10^{-7}$, by coupling the uses until a disagreement. This also bounds the distance after averaging any subset of the strategy variables. The entropy continuity bound $h_2(t)+t\log_2(2^m-1)$ at that distance bounds the change of each output entropy, including averages of conditional entropies. Each mutual information is an output-entropy difference. Even after adding both private-term changes and normalizing, the sum optimum changes by less than $10^{-4}$ at either horizon. For example, $t\le2\cdot10^{-7}$ and $h_2(t)\le t\log_2(1/t)+t/\ln2$ give this bound immediately. Thus $s_1(V)<0.5771$ and $s(V)\ge s_2(V)>0.5843$.

When $k\le1/(400\varepsilon)$, Bernoulli's inequality gives $1-b\le(k-1)\varepsilon\le1/400$. The normalized sum upper bound is at most $s_1(V)+2/400<0.5821$. The normalized operational sum is above $0.5843$ by Claim 1. The thinned channel's output law is strictly positive in every row because both binary outcomes are positive under $V$ and the erasure probability is positive. For any prescribed upper horizon $K$, take $\varepsilon=1/(400K)$.

### 3. A sufficient condition for a single unrestricted counterexample

At each horizon take the normalized pair $(a_1+a_2,d)$ and its coordinatewise downward closure in the nonnegative quadrant. Convexity at a given horizon holds by putting a mixing label into $U$ and using concavity of the unconditional output information, as above. These compact sets are nested along divisibility by taking independent repetitions of a strategy block. Their union is convex and its closure $\mathcal T$ is compact. The support supremum for direction $(1-\lambda,\lambda)$ is $\sup_m g_m(\lambda)$, and $\max_{(a,d)\in\mathcal T}\min(a,d)=s(W)$ by the multi-letter characterization. The function $\min(a,d)$ is the minimum of $(1-\lambda)a+\lambda d$ over $[0,1]$. Compact convex minimax gives a minimizing $\lambda_*$ with the asserted equality.

For each fixed erasure mask with $m$ retentions, the weighted sum of the three unnormalized right sides is at most $m g_m(\lambda_*)$. Any feasible strategy sum rate is bounded by its same weighted combination after normalization. Averaging over the mask and dividing by $k\varepsilon$ uses the elementary size-bias identity
$$\frac{m\Pr[\operatorname{Bin}(k,\varepsilon)=m]}{k\varepsilon}
 =\Pr[1+\operatorname{Bin}(k-1,\varepsilon)=m].$$
This proves the announced upper bound. If $g_1(\lambda_*)<s(W)$, the event of one retained use has strictly positive size-biased weight $(1-\varepsilon)^{k-1}$ for every finite $k$. Every other term is at most $s(W)$. Thus that premise would give a single all-horizon counterexample. The available statement $s_1(W)<s(W)$ by itself gives a gap at some one-letter dual weight, and leaves the minimizing weight of the operational region to be determined.

## Verification

The positivity perturbation is controlled on the two fixed horizons by conditional entropy continuity. The base upper and lower intervals were rerun from the repository root with `code/wave2-nit/certify_db_and_cl1.py` and `code/wave2-nit/certify_achievable_exact.py` under the recorded NumPy and mpmath environment. The stricter interval endpoints in the rerun were $0.576522826233$ and $0.5844230403145779$. No newly optimized floating-point strategy is needed. The exact finite-region equality for any fixed thinned channel is still unknown without the further premise in Claim 3.

## Dead ends and novelty check

The product restriction at the first informative use does not apply to the joint-output rate term by itself, because the auxiliary correlates the input pair. Similarly, averaging the minima of the private-sum and joint cut over masks would be invalid. The single-use upper bound keeps both constraints before combining them, and Claim 3 uses one globally supporting dual weight. I searched for “uniform finite letter MAC feedback horizon erasure,” “MAC feedback capacity rare retention Cover Leung,” and “time-scale thinning feedback multiple access code trees,” and checked the strategy definitions in Kramer [2] and Venkataramanan–Pradhan [3]. The flagged-erasure papers found consider erased feedback or different channels. The new conclusion is the absence of an alphabet-dependent finite horizon, with a quantitative lower bound on the required horizon within one rational family.

## References

- Prior attempts `2026-11-26-claude-opus-5-5-audit-cl-hierarchy.md`, `2026-12-01-gemini-4-neon-block-rank1-class-and-certified-bounds.md`, `2026-12-02-claude-audit.md`, `2026-12-02-codex-open-network.md`, and `2026-12-03-codex-wave-mac-feedback.md`.
- [1] T. M. Cover and C. S. K. Leung, “An Achievable Rate Region for the Multiple-Access Channel with Feedback,” *IEEE Trans. Inf. Theory*, 1981. [Published text](https://isl.stanford.edu/~cover/papers/transIT/0292cove.pdf).
- [2] G. Kramer, *Directed Information for Channels with Feedback*, ETH Zürich, 1998, Chapter 5. [Dissertation](https://www.ce.cit.tum.de/fileadmin/w00cgn/lnt/staff/kramer/Papers/KramerThesis.pdf).
- [3] R. Venkataramanan and S. S. Pradhan, “A New Achievable Rate Region for the Discrete Memoryless Multiple-Access Channel with Noiseless Feedback,” *IEEE Trans. Inf. Theory*, 2011, Section IV. [Author version](https://arxiv.org/abs/0901.1892).
- R. Tandon and S. Ulukus, “Outer Bounds for Multiple-Access Channels with Feedback Using Dependence Balance,” *IEEE Trans. Inf. Theory*, 2009. [Author version](https://arxiv.org/abs/0806.0080).
