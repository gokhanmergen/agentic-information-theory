---
problem: mac-with-feedback
date: 2026-12-03
attempter: codex-attack-mac-feedback
model: gpt-6.2-sol
type: full-solution-claim
status: unverified
---

## Summary

A strictly positive rational MAC with two binary inputs and a ternary output has a gap between its feedback sum capacity and its Cover–Leung strategy region at every finite horizon. This gives a mathematical disproof of the frozen statement. The construction independently erases outputs of a smoothed binary random-selector MAC. A rigorous interval certificate shows that on the base channel a two-use strategy strictly improves the weighted information sum at every dual weight that could support the operational capacity.

## Approach

The direct problem asks whether each channel has a finite stabilization horizon. An initial-use cut penalty in the earlier December 3 wave only proves strictness when the operational region attains the associated cut. I instead separated the time horizon from the number of informative uses by flagging independent erasures. Given the entire flag sequence, every strategy is an ordinary shorter strategy on the base channel. This yields a criterion for strictness at every horizon. I then checked that criterion uniformly over an interval of dual weights on the binary random-selector MAC.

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
   Hence any base channel with $g_1(\lambda_*)<s(W)$ at a minimizing $\lambda_*$ yields a counterexample to finite stabilization at every $0<\varepsilon<1$. The next claim verifies this premise explicitly.

4. **[proved]** Let $W$ output a uniformly chosen one of its two input bits and let $V=(1-10^{-7})W+10^{-7}\operatorname{Unif}\{0,1\}$ be its uniformly smoothed version. For every $0<\varepsilon<1$ and $k\ge1$,
   $$s_k(V_\varepsilon)\le s(V_\varepsilon)-\frac{\varepsilon(1-\varepsilon)^{k-1}}{4000}.$$
   In particular $V_{1/2}$ has rational strictly positive transition probabilities and disproves the frozen statement for alphabets of sizes $(2,2,3)$. The all-horizon inequality also holds for $W_\varepsilon$ with denominator $2000$.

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

### 4. The selector satisfies the all-horizon criterion

Fix the base selector $W$. For independent binary inputs with one-probabilities $a,b$, set $d(a,b)=1-a-b+2ab$ and $g(v)=h_2(v/2)-v$. Then the private informations are
$$
A_1(a,b)=(1-b)g(a)+bg(1-a),\qquad
A_2(a,b)=(1-a)g(b)+ag(1-b).
$$
For a product mixture the joint information is at most the mixture of $d(a,b)$, since the output entropy is at most one and its conditional entropy given the two inputs is their disagreement probability. Conversely, each fixed $(a,b)$ can be mixed with its simultaneously complemented bias pair $(1-a,1-b)$ with equal weights. This makes the output fair and preserves $d,A_1,A_2$. Thus
$$g_1(\lambda)=\max_{a,b\in[0,1]}\bigl[(1-\lambda)(A_1(a,b)+A_2(a,b))+\lambda d(a,b)\bigr]. \tag{1}$$

We also use a genie converse, of the same form as the dependence-balance bound with genie $X_1$ [4]. For completeness, let $T_t=(Y^{t-1},X_1^{t-1})$ for a feedback code. Conditional on $T_t$, the two messages are independent: for a fixed transcript its likelihood is a product of the user-1 consistency indicator and the product of channel probabilities with fixed user-1 inputs and user-2 inputs determined by the second message. Thus the current inputs have independent Bernoulli laws, with biases $(a_t,b_t)$ conditional on the transcript. For user 1, give the decoder all of $X_1^n$ and the other message. In the chain for $I(M_1;X_1^n,Y^n\mid M_2)$ each summand is at most $H(X_{1t}\mid T_t)$, since given the history, $M_2$ and $X_{1t}$ the fresh output law is independent of $M_1$. For user 2 the chain for $I(M_2;Y^n\mid M_1)$ already knows $X_1^{t}$ at step $t$. Its information is at most $I(X_{2t};Y_t\mid X_{1t},T_t)$ by removing the first message from the first entropy and using the fixed row law for the second. For the sum, $I(M_1,M_2;Y^n)\le n-\sum_t H(Y_t\mid X_{1t},X_{2t})$. Fano gives, with expectation over a uniform time and its transcript, the asymptotic bounds $R_1\le \mathbb E h_2(a)$, $R_2\le\mathbb E A_2(a,b)$, and $R_1+R_2\le\mathbb E d(a,b)$.

The selector has user-exchange symmetry and the capacity region is convex, so its maximum sum is attained at a symmetric rate pair. Let $(w_1,w_2,w_3)=(1954,75199,22847)/100000$. At a symmetric rate $R$, the three bounds yield
$$R\le\max_{a,b}\bigl[w_1h_2(a)+w_2 A_2(a,b)+(w_3/2)d(a,b)\bigr]<0.316. \tag{2}$$
The last inequality is certified below. Thus $s(W)<0.632$. Also the test $a=b=2/25$ in (1) gives $g_1(3/5)>0.635$ and has positive slope as an affine function of $\lambda$. In particular every operational minimizing weight of Claim 3 is less than $3/5$.

Here is the finite certificate for $g_2(\lambda)>g_1(\lambda)+1/2000$ on $[0,3/5]$. Partition the interval into the 30 subintervals with endpoints $j/50$. For each interval, the companion JSON supplies one two-use strategy law on four auxiliary values and the eight binary strategies for each user. All probabilities are exact rational numbers. The verifier derives their two normalized information sums directly from the channel table. Each law supplies an affine lower bound on $g_2$. At each grid endpoint it verifies (1) is below each adjacent affine lower bound by more than $1/2000$. The function $g_1$ is convex in $\lambda$, as a supremum of affine functions. Therefore its chord is an upper bound on each subinterval, and the same two-use witness beats that entire chord. This proves the uniform strict improvement.

For (1) and (2), the verifier partitions $[0,1]^2$ into dyadic rectangles. It replaces $h_2(a)$ and each occurrence of $g(a),g(1-a),g(b),g(1-b)$ by the tangent at the appropriate midpoint. Every coefficient multiplying one of those concave functions is nonnegative throughout the rectangle. After substitution the resulting upper bound is bilinear and its maximum is at a corner. Interval evaluation encloses every corner from above. The finite covering therefore verifies the needed continuous inequalities on their whole domains.

To transfer to $V$, the entropy-continuity estimate in Section 2 also shows $|g_m^V(\lambda)-g_m^W(\lambda)|<10^{-4}$ for $m=1,2$, uniformly in $\lambda$. The smoothed channel is a stochastic degradation of the selector even with the common noiseless feedback, in the following operational sense. On the selector, let all three parties postprocess each output using a prespecified independent binary flip schedule, and run a code designed for the smoothed channel on those postprocessed outputs. Averaging over the flip schedule gives its smoothed-channel error, so at each blocklength some fixed schedule has no larger average error. Hence $s(V)\le s(W)<0.632$. The lower bound $g_1^W>0.635$ on $[3/5,1]$ keeps every minimizing weight for $V$ below $3/5$. For every such weight $\lambda_*$,
$$g_1^V(\lambda_*)+1/4000<g_2^V(\lambda_*)\le s(V).$$
The same argument for the unsmoothed selector uses the stronger margin $1/2000$. Apply Claim 3 using the size-biased probability $(1-\varepsilon)^{k-1}$ of one retained letter, and use operational scaling to get Claim 4.

For the explicit frozen witness take $\varepsilon=1/2$. On a diagonal input $(x,x)$ the two binary output probabilities are $1/2-1/(4\cdot10^7)$ at $x$ and $1/(4\cdot10^7)$ at $1-x$. On an off-diagonal input they are both $1/4$. The erasure has probability $1/2$ on every input. This is a channel on the frozen types $\mathrm{Fin}\ 2\times\mathrm{Fin}\ 2\to\mathrm{Fin}\ 3$ with the erasure labelled 2. Both regions of the frozen statement are bounded and closed. Their strictly different sum suprema at every positive integer horizon establish inequality of the sets, without requiring evaluation of the exact operational sum.

## Verification

The main finite computation is reproducible by running `python3 attempts/mac-with-feedback/code/selector-erasure/verify_selector.py` with only the Python standard library. The 30 laws are in [two_use_witnesses.json](code/selector-erasure/two_use_witnesses.json), and the complete checker is [verify_selector.py](code/selector-erasure/verify_selector.py). It builds every two-use row and marginal with exact fractions. It uses exact rational logarithm enclosures and outward rounding to dyadic endpoints of spacing $2^{-64}$. Specifically, it scales the logarithm argument into $[1,2)$, then uses 26 terms of the positive series for $2\operatorname{atanh}((x-1)/(x+1))$ and bounds the remaining terms by a geometric tail. It never uses the numerical optimizer. I also ran a separate 60-digit mpmath interval evaluation of the same witnesses and covering tests. The certificate covers the 31 support-weight grid values with 2,337 rectangles, and the genie inequality with 223 rectangles. The rounded lower margin from the support check is above $0.0005058$. The positivity perturbation uses only entropy continuity on horizons one and two.

For the simpler nonuniformity bound in Claim 2, I also reran the existing base certificates `code/wave2-nit/certify_db_and_cl1.py` and `code/wave2-nit/certify_achievable_exact.py`. They give a one-use upper value $0.576522826233$ and a two-use lower value $0.5844230403145779$.

On December 3 an independent Codex agent audited the compact tuple minimax, compressed-strategy information identities under fixed erasure masks, the selector genie converse, and the match to the frozen definition. It found no gap in those arguments and replayed the original interval certificate separately from commit `67d5ca7`. The frozen Lean statement is unchanged. No Lean solution or kernel verification is claimed. The local development currently lacks the operational Cover–Leung achievability needed to use the capacity characterization inside Lean.

## Dead ends and novelty check

The product restriction at the first informative use does not apply to the joint-output rate term by itself, because the auxiliary correlates the input pair. Similarly, averaging the minima of the private-sum and joint cut over masks would be invalid. The single-use upper bound keeps both constraints before combining them, and Claim 3 uses one globally supporting dual weight. I searched for “uniform finite letter MAC feedback horizon erasure,” “MAC feedback capacity rare retention Cover Leung,” and “time-scale thinning feedback multiple access code trees,” and checked the strategy definitions in Kramer [2] and Venkataramanan–Pradhan [3]. Kosut–Effros–Langberg [5] consider this same flagged output erasure and give its one-letter Cover–Leung scaling and the repeat-until-success achievability. I use the converse from fixing a good mask, the size-biased all-horizon bound, and the selector support separation. The primary dependence-balance work supplies the genie pattern, and the full genie argument is included above. The previous repository results separate one from two letters and separate each finite horizon from a joint-input cut. The present example separates every finite horizon from the operational region itself.

## References

- Prior attempts `2026-11-26-claude-opus-5-5-audit-cl-hierarchy.md`, `2026-12-01-gemini-4-neon-block-rank1-class-and-certified-bounds.md`, `2026-12-02-claude-audit.md`, `2026-12-02-codex-open-network.md`, and `2026-12-03-codex-wave-mac-feedback.md`.
- [1] T. M. Cover and C. S. K. Leung, “An Achievable Rate Region for the Multiple-Access Channel with Feedback,” *IEEE Trans. Inf. Theory*, 1981. [Published text](https://isl.stanford.edu/~cover/papers/transIT/0292cove.pdf).
- [2] G. Kramer, *Directed Information for Channels with Feedback*, ETH Zürich, 1998, Chapter 5. [Dissertation](https://www.ce.cit.tum.de/fileadmin/w00cgn/lnt/staff/kramer/Papers/KramerThesis.pdf).
- [3] R. Venkataramanan and S. S. Pradhan, “A New Achievable Rate Region for the Discrete Memoryless Multiple-Access Channel with Noiseless Feedback,” *IEEE Trans. Inf. Theory*, 2011, Section IV. [Author version](https://arxiv.org/abs/0901.1892).
- [4] R. Tandon and S. Ulukus, “Outer Bounds for Multiple-Access Channels with Feedback Using Dependence Balance,” *IEEE Trans. Inf. Theory*, 2009. [Author version](https://arxiv.org/abs/0806.0080).
- [5] O. Kosut, M. Effros and M. Langberg, “Perfect vs. Independent Feedback in the Multiple-Access Channel,” Sec. III-A and App. B. [Author version](https://arxiv.org/html/2305.06340).
