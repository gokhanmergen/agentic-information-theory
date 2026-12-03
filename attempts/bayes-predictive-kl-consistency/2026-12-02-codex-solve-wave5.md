---
problem: bayes-predictive-kl-consistency
date: 2026-12-02
attempter: codex-solve-wave5
model: gpt-6
type: full-solution-claim
status: verified
---

## Summary

A coupon-collector construction disproves expected Bayesian predictive KL consistency under countable KL support. At the selected sample sizes, a block has exactly one unseen symbol with probability bounded away from zero. That symbol has small true mass, but the predictive assigns it exponentially less. The construction uses a finite-entropy truth, and the expected risk at each fixed sample size is finite.

## Approach

The earlier attempts use model families supported on many different subsets. Here there is one component per symbol in each block. It moves the mass of that symbol and all later blocks to an impossible letter. This makes the likelihood on a true history either exactly the true likelihood or zero. There is a deterministic bound on the combined contribution of future components as a result.

[Earlier fixed-size attempt](https://github.com/gokhanmergen/information-theory-problems/blob/main/attempts/bayes-predictive-kl-consistency/2026-12-02-codex-scheduled.md) · [Earlier window attempt](https://github.com/gokhanmergen/information-theory-problems/blob/main/attempts/bayes-predictive-kl-consistency/2026-12-02-codex-solve-wave4.md)

## Claims

1. **[proved]** In a block of $K$ distinct symbols of equal probability $b$, suppose $K(1-b)^n\in[1/4,1/2]$. The probability that exactly one symbol is missing after $n$ observations is at least $1/8$.
2. **[proved]** The construction below satisfies the frozen KL-support hypothesis. On an event of true probability at least $3/32$ at each of a sequence of deterministic sizes $n_j\to\infty$, the predictive KL loss is at least $16(j+1)$ nats. Thus the frozen expected-risk statement is false, and the predictive KL loss also fails to converge in probability.
3. **[proved]** The truth has finite entropy, and every fixed-size expected risk is finite.

## Details

### The one-missing-symbol event

For each symbol $a$ in a block $B$, let $A_a$ be the event that no observation equals $a$. Write $q=(1-b)^n$ and $\lambda=Kq$. For distinct $a,d$, the pair absence probability is $(1-2b)^n\le q^2$. The event where $a$ alone is missing has probability at least $q-(K-1)q^2$ by the union bound. These events are disjoint, so their union has probability at least $\lambda(1-\lambda)\ge1/8$. If observations outside a specified prefix have combined true mass at most $1/(32n)$, intersecting with the event that all observations lie in the prefix leaves probability at least $3/32$.

### Truth and prior

Use alphabet $\{z,h\}\sqcup\bigsqcup_{j\ge0}B_j$, with consecutive finite blocks, identified with $\mathbb N$. The sizes $K_j=|B_j|$ are at least two. The true law $P$ puts mass $\eta_j$ uniformly on $B_j$, mass $1-\sum_j\eta_j$ on $h$, and zero mass on $z$. Write $b_j=\eta_j/K_j$ and $D_j=\{h\}\cup\bigcup_{i\le j}B_i$.

For each $a\in B_j$, form $Q_{j,a}$ by sending everything outside $D_j\setminus\{a\}$ to $z$ and leaving the other letters unchanged. Also include $G_j=(1-\delta_j)P+\delta_j\delta_z$, where $\delta_j=2^{-(j+1)}$. Each $Q_{j,a}$ gets raw prior weight $a_j/K_j$ and each $G_j$ gets raw weight $a_{j+1}$. The $a_j$ are scalar weights, with $a_0=1$ and $0<a_{j+1}\le a_j/2$. The total raw weight is finite and positive, so normalization gives a countable PMF. Each $G_j$ has positive prior weight and $D(P\|G_j)=-\ln(1-\delta_j)\to0$.

### Choosing the sizes

At stage $j$ the weight $a_j$ is already chosen. Take $K_j\ge2$ sufficiently large that
$$
 \frac{\delta_j}{2}\ln(2K_j)\ge 16(j+1)+2+\ln(2/a_j).
$$
Choose positive $\eta_j$ satisfying $\eta_j\le 2^{-j-2}$ and
$\eta_j\ln K_j\le 2^{-j}$, and, when $j\ge1$, also
$\eta_j\le\eta_{j-1}/2$ and $\eta_j\le 1/(64n_{j-1})$.
Let $n_j$ be the first integer $n$ at which $K_j(1-b_j)^n\le1/2$. It is positive and finite. Minimality gives $K_j(1-b_j)^{n_j}>(1-b_j)/2\ge1/4$. Since $b_j\le1/2$, $-\ln(1-b_j)\le2b_j$, so
$$
 n_j b_j\ge\tfrac12\ln(2K_j).
$$
In particular $n_j\to\infty$. Set $L_j=1+16(j+1)/b_j$. Using $b_j\ln K_j\le1$ and $b_j\le1$, the choice of $K_j$ implies
$$
 \delta_j n_j\ge L_j+\ln(2K_j/a_j).
$$
Finally choose $0<a_{j+1}\le\min(a_j/2,(a_j/(8K_j))e^{-L_j})$. Each successive stage is thus possible. Geometric decay of the block masses gives $\sum_{i>j}\eta_i\le2\eta_{j+1}\le1/(32n_j)$. The entropy is finite because $\sum_j\eta_j\ln K_j$ converges and $x\ln(1/x)$ is increasing on $[0,1/4]$, giving a summable bound for the remaining $\sum_j\eta_j\ln(1/\eta_j)$.

### Likelihood and risk

Fix $j$ and a history at $n_j$ with all observations in $D_j$ and exactly one symbol $a\in B_j$ missing. Its probability under $P$ is positive. Divide all likelihoods by its likelihood under $P$, and use unnormalized model weights. The resulting ratio for $Q_{j,a}$ is one, so the posterior denominator is at least $a_j/K_j$. This component predicts zero at $a$. All other models of its block have ratio zero since their removed symbol was seen. All earlier block models have ratio zero because the history contains a symbol of $B_j$ as $K_j\ge2$. All later block models have ratio one and assign exactly $P(a)$ at $a$.

For $i<j$, the likelihood ratio of $G_i$ is $(1-\delta_i)^{n_j}\le e^{-\delta_j n_j}$, and the sum of their raw weights is at most $\sum_{i\ge0}a_{i+1}\le1$. All contaminations predict at most $P(a)$ there. The total raw weight of the future block models and the contaminations with $i\ge j$ is at most $4a_{j+1}$, and each has likelihood ratio at most one. Hence
$$
 \frac{\widehat P_{n_j}(a)}{P(a)}
 \le \frac{e^{-\delta_j n_j}+4a_{j+1}}{a_j/K_j}
 \le e^{-L_j}.
$$
The nonnegative KL summands in the frozen definition allow us to retain only the term for $a$. That term is at least $b_j(L_j-1)=16(j+1)$, with the same bound if the predictive mass is zero. Combining with the probability bound proves Claim 2.

For every fixed $n$, the contribution from $G_0$ to the posterior predictive gives
$$
 \widehat P_n(x)\ge \frac{a_1}{W}2^{-(n+1)}\Big(\prod_{i=1}^nP(X_i)\Big) P(x)
$$
on histories of positive true probability, where $W$ is the total raw prior weight. This uses the bound of one on the normalized mixture likelihood. The expected negative log of the multiplicative factor is finite by finite entropy of $P$, proving Claim 3.

## Verification

Lean verifies the exact expected-risk disproof and the bound $\mathbb{E}D(P\|\widehat P_{n_j})\ge 3(j+1)/2$ nats. The command `python3 scripts/verify_proof.py --verify bayes-predictive-kl-consistency` passed kernel replay and the frozen-statement check with only `propext`, `Classical.choice`, and `Quot.sound`. The finite entropy and the consequence for convergence in probability are justified by the mathematical argument in this file. [Lean disproof](https://github.com/gokhanmergen/information-theory-problems/blob/main/lean/InfoTheory/Solutions/BayesPredictiveKlConsistency.lean).

The argument uses direct finite-history probabilities at deterministic sample sizes. The threshold is crossed because $0<b_j<1$, and the full-support contaminating component ensures positive mixture likelihood on all histories of positive true probability. These are the likelihood and risk quantities in the frozen proposition.

## Dead ends

A fixed omitted set with large true mass makes the event of no observations on that set too rare. The single omitted symbol here has probability on the order of $\eta_j/K_j$, and there are $K_j$ disjoint choices that can each survive alone. The lower bound comes from the log predictive deficit at whichever symbol is unseen.

## References and novelty check

- A. R. Barron, “Are Bayes rules consistent in information?”, §3.20, 1987. [Author copy](https://www.stat.yale.edu/~arb4/publications_files/are%20bayes%20rules%20consistent%20in%20information.pdf)
- A. R. Barron, “Information-theoretic characterization of Bayes performance and the choice of priors in parametric and nonparametric problems,” 1998. Its discussion also asks about instantaneous predictive loss for a posterior inconsistency example. [Author copy](https://www.stat.yale.edu/~arb4/publications_files/information%20theoric%20characterization%20of%20bayes%20performance.pdf)
- A. Barron, M. J. Schervish, and L. Wasserman, “The consistency of posterior distributions in nonparametric problems,” 1999, §3.5. Their family of random supports addresses Hellinger posterior inconsistency. [Author copy](https://people.eecs.berkeley.edu/~jordan/sail/readings/BarronSchervishWasserman99.pdf)
- N. Bariletto and S. G. Walker revisit Barron's random-support example for Hellinger posterior inconsistency. [arXiv:2510.18126](https://arxiv.org/abs/2510.18126)

Searches for “Bayesian predictive relative entropy inconsistent missing one symbol” and “Barron Bayes rules consistent in information coupon collector” did not locate this omitted-symbol construction. The new contribution relative to the documented attempts is the use of deterministic zero-or-one likelihood ratios and an exactly-one-missing event. The existence of a counterexample was already established analytically in those attempts.
