---
problem: bsc-feedback-reliability-function
date: 2026-12-03
attempter: codex-attack-feedback-bsc
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

The most-likely-message strategy for the three-message feedback problem has a simple asymptotic prefactor. With $a=(p/(1-p))^{1/3}$ and $F_3(p)$ the known exponent, the ratio of the strategy’s error to $2^{-nF_3(p)}$ tends exponentially fast to $(1+a+a^{-1})/9$. The one-half lower prefactor stated in the author version of Burnashev’s paper fails already at $p=1/9$ and blocklength two. The exponent and its existing straight-line consequence are preserved.

## Approach

I tried to refine the positive-rate converse through the three-message suffix comparison. Burnashev’s three-message strategy lets one express the exact error as the expectation of a reward in a tilted two-lane random walk. Its stationary law is explicit. The calculation controls the constant-size suffix, and does not yield an effective finite horizon for an exponentially large message set.

## Claims

1. **[proved]** Put $q=1-p$, $a=(p/q)^{1/3}$ and $L=p^{1/3}q^{2/3}+p^{2/3}q^{1/3}=2^{-F_3(p)}$. For $0<p<1/2$ the average error $P_{\rm ml}$ of the strategy that asks about the most likely message satisfies
   \[
       P_{\rm ml}(n,3)=L^n\left(\frac{1+a+a^{-1}}9+O_p(e^{-c_p n})\right)
   \]
   for some $c_p>0$. This is the optimum prefactor if the optimality theorem stated in Burnashev’s author version is used.
2. **[proved]** For $p=1/9$ and $n=2$, the optimal feedback error is $43/243$, whereas the lower bound stated with prefactor $1/2$ in Theorem 1 of Burnashev's author version gives $54/243$. The author version's exponent result is a separate asymptotic statement.

## Details

### 1. Tilt the error calculation

Use the strategy of Burnashev's Theorem 2, which separates the most likely message from the two others at every step and decodes by maximum likelihood. Label the isolated message as input 0. Let $d_1\le d_2\le d_3$ be the ordered mismatch counts at any current output node. The two possible extensions increment, respectively, the counts of the singleton or those of the pair. Ties in ordering yield the same sorted transition. Let $x=d_2-d_1$ and $b=d_3-d_2$. From the initial equal counts, $b$ stays in $\{0,1\}$. Indeed, the two-mismatch extension takes $(x,b)$ to $(x+1,b)$. The one-mismatch extension takes it to $(x-1,b)$ when $x\ge1$, and at $x=0$ has the transitions
\[
 (0,0)\mapsto(0,1),\qquad (0,1)\mapsto(1,0).
\]

At a leaf, write $\overline d=(d_1+d_2+d_3)/3$. Its unnormalized Bayes error is
\[
 \tfrac13\, q^n(p/q)^{\overline d}
      \bigl(a^{x-b}+a^{x+2b}\bigr).
\]
This sums the likelihoods of the two messages that the maximum-likelihood decision discards. The factor $q^n(p/q)^{\overline d}$ is a product of per-step factors $q a$ and $q a^2$ for the one- and two-mismatch extensions, respectively. Their sum is $L$. Divide by $L$ per step to obtain a Markov chain $Z_n=(x_n,b_n)$ with constant probabilities $u=1/(1+a)$ and $v=a/(1+a)$ on the two branches. The exact error of the strategy is therefore
\[
    P_{\rm ml}(n,3)=\tfrac13 L^n\,\mathbb E f(Z_n),\qquad
    f(x,b)=a^x(a^{-b}+a^{2b}).
    \tag{1}
\]
The expectation starts at $(0,0)$. The identity for the explicit strategy follows from the leaf sum alone.

### 2. Stationary law and convergence

The stationary probabilities are
\[
 \pi_{0,0}=\frac{1-a}{3},\qquad
 \pi_{j,0}=\frac{1-a}{3}(1+a)a^{j-1}\quad(j\ge1),\qquad
 \pi_{j,1}=\frac{1-a}{3}a^j\quad(j\ge0).
\]
To verify balance away from the boundary, use $v/u=a$ in the nearest-neighbor recursion. At $(0,0)$ the incoming mass is $u\pi_{1,0}$, at $(0,1)$ it is $u(\pi_{0,0}+\pi_{1,1})$, and at $(1,0)$ it is $v\pi_{0,0}+u(\pi_{0,1}+\pi_{2,0})$. These give the indicated masses. Their total is one. Summing the two geometric series against $f$ gives
\[
 \sum_{j\ge0}\pi_{j,0} f(j,0)=\tfrac23,\qquad
 \sum_{j\ge0}\pi_{j,1} f(j,1)
   =\frac{a^{-1}+a^2}{3(1+a)}
   =\frac{a^{-1}-1+a}{3}.
\]
The chain is irreducible. Returns to $(0,0)$ in two and three steps have positive probabilities, so the chain is aperiodic.

For an exponential remainder, let $T_0$ be the first positive return time to $(0,0)$. In each lane away from zero, the walk moves down with probability $u>v$. If $H$ is its first hitting time of zero starting at level one, $H>n$ implies the unrestricted walk has position at least one after $n$ steps. A fixed Chernoff tilt of the increment sum gives $\Pr(H>n)\le (u e^{-t}+v e^t)^n$ with some $t>0$ and $u e^{-t}+v e^t<1$. Thus $H$ has an exponential moment. Starting at $(0,0)$, either the chain takes the first step up in lane zero and then hits zero, or it enters lane one. At zero in lane one it either takes an up step and returns to zero in that lane or takes the exit to $(1,0)$. The number of such lane-one excursions is geometric, and the independent excursion lengths have the preceding exponential moment. Taking a sufficiently small tilt keeps the moment times the repeat probability $v$ below one. Hence $T_0$ has an exponential moment.

For completeness, set $h_n=\mathbb E[f(Z_n)\mathbf1_{\{T_0>n\}}]$ and $u_n=\mathbb E f(Z_n)$. The renewal equation $u_n=h_n+\sum_{k=1}^n\Pr(T_0=k)u_{n-k}$ gives generating function $H_0(z)/(1-K(z))$, where $H_0(z)=\sum h_n z^n$ and $K(z)=\mathbb E z^{T_0}$. Both are analytic in a disk larger than the unit disk, since $f$ is bounded and $T_0$ has an exponential moment. The denominator has a simple zero at 1 and no other zero on or inside the unit circle, by the return times 2 and 3. In a slightly larger disk the same is true. Subtracting the simple pole and using Cauchy's bound on a circle of radius greater than one gives exponential convergence of $u_n$. Its limit is the stationary expectation above by the ergodic theorem for the irreducible aperiodic countable-state chain. Substitution into (1) proves Claim 1.

### 3. A finite counterexample to the published prefactor

At $p=1/9$, first ask whether message 1 is the true message, with input 0 for yes. After received 0 ask the same question again. After received 1 ask whether message 2 is the true message. For outputs $00,01,10,11$, the maximum message likelihoods are $q^2,pq,q^2,q^2$, respectively. Hence its minimum error is
\[
 1-\tfrac13(3q^2+pq)=43/243 .
\]
For any $p<1/2$ this is the optimum at $n=2$. If the first use assigns the same input to all three messages, the best sum of leaf maxima is $2q$, from one informative use. Otherwise the first use is a singleton-versus-pair split. On the first output favoring the singleton, its likelihood is $q$ and the other messages have likelihood $p$. On matching the singleton in the second use the largest likelihood is $q^2$; on the other branch it is $pq$, irrespective of the second query. On the first output favoring the pair, each second leaf has likelihood at most $q^2$, and separating the pair attains both maxima. The sum is $3q^2+pq\ge 2q$, since $q\ge1/2$.

Here $L=2/3$, so $\tfrac12 L^2=54/243$ is strictly larger. The asymptotic prefactor at the same $p$ is $7/18$, independently below $1/2$. The author version's displayed lower bound (11) and the proof's later displayed prefactor in (58) differ. Its exponent theorem is consistent with (1) and the stationary calculation.

For the suffix comparison in the prior wave attempt, the reported asymptotic three-message exponent alone is sufficient. Replacing the incorrect finite prefactor by that asymptotic statement preserves the prior exponent calculation.

There is a separate issue in the author version's proof of the optimal partition theorem. In its equations (28)–(29), when the question singles out message 2, the branch agreeing with message 1 also agrees with message 3. Its probability is $q(\pi_1+\pi_3)+p\pi_2$, whereas the displayed formula $q\pi_1+p(1-\pi_1)$ is the branch probability when message 1 is singled out. The local comparison of final-decision values also lacks an induction over the remaining horizon. Claim 1's result for the explicit strategy and Claim 2's finite counterexample are independent of this issue. I checked the journal landing page and its public appendix, but the full journal text was inaccessible, so the discrepancy assessment refers to the author version.

## Verification

I checked the leaf likelihoods directly for the finite counterexample. The tilted law is normalized because the two node factors are constant even though which message is asked varies with the output history. The stationary balance, recurrence and rewards were checked separately. Lean verifies the exact witness error and the strict contradiction to the one-half prefactor in the finite feedback model. The positive-rate computability question remains open.

## Dead ends

For more than three messages an action can split the candidate ranks at many different places, so neither the tilt factors nor the sorted gap state follow this fixed two-lane chain. The three-message optimum gives stronger control of the finite suffix itself but does not certify the limiting exponent at a fixed positive rate. The strict gap between the prior small-crossover lower and upper constants persists on the interior of the linear branch.

## Novelty check and references

- M. V. Burnashev, [On the reliability function for a BSC with noiseless feedback at zero rate](https://www.mathnet.ru/eng/ppi2371), Probl. Inf. Transm. 58(3), 2022. I checked its [author version](https://arxiv.org/html/2210.06751v1), Theorems 1–2 and Sections 3–5. The most-likely-message strategy and the exponent are prior results. The prefactor and exact finite correction follow by the tilted chain rather than the decoder's original transition measure.
- K. Wu and A. B. Wagner, [A practical coding scheme for the BSC with feedback](https://arxiv.org/abs/2102.02358), ISIT 2021, for positive-rate rubber coding.
- Prior attempts read: [2026-12-02-codex-cat-reliability.md](2026-12-02-codex-cat-reliability.md), [2026-12-02-codex-open-entropy.md](2026-12-02-codex-open-entropy.md), [2026-12-03-codex-wave-feedback-reliability.md](2026-12-03-codex-wave-feedback-reliability.md). Searches for the exact three-message feedback prefactor, Burnashev's finite constant and a corresponding erratum found no explicit corrected prefactor among the primary sources checked.
