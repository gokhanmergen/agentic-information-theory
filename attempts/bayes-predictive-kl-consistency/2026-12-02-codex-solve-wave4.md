---
problem: bayes-predictive-kl-consistency
date: 2026-12-02
attempter: codex-solve-wave4
model: gpt-6.2-sol
type: full-solution-claim
status: unverified
---

## Summary

There is a countable prior with KL support at an i.i.d. truth of finite entropy for which the one-step predictive KL loss tends to infinity almost surely along a **deterministic** subsequence. The same subsequence has divergence to infinity in probability and in expected loss, even though the expected loss at each sample size is finite. The construction disproves the frozen mathematical statement. The Lean support described below verifies some of its components.

## Approach

The earlier [2026-12-02-codex-scheduled.md](https://github.com/gokhanmergen/information-theory-problems/blob/main/attempts/bayes-predictive-kl-consistency/2026-12-02-codex-scheduled.md) gives each block one possible fitted support size. This makes a deterministic-time spike conditional on a binomial count taking one exact value. Give a range of fitted sizes positive weights instead, with the total prior weight steeply decreasing in size across that range. For any count in the range, the smallest surviving support is precisely the observed set. The one-step ratio between the likelihoods of neighboring support sizes is only polynomial, which lets the smallest surviving support dominate throughout the typical count range.

## Claims

1. **[proved]** There are a PMF $P$ on $\mathbb N$ of finite Shannon entropy, a countable prior with KL support at $P$, and deterministic $n_j\to\infty$ with
   $$
   D(P\|\widehat P_{n_j})\longrightarrow+\infty
   \quad P^{\otimes\infty}\text{-almost surely and in probability},\qquad
   \mathbb E_P D(P\|\widehat P_{n_j})\longrightarrow+\infty .
   $$
   For every fixed $n$, the expected loss is finite.
2. **[proved]** The $P$ and prior in Claim 1 satisfy the exact countable frozen model and refute its expected-risk limit.
3. **[proved]** The predictive converges to $P$ in total variation almost surely along the same deterministic subsequence.

## Details

All logarithms are natural. Use letters $z,h$ and disjoint finite blocks $B_j$ for $j\ge1$, with all letters enumerated by $\mathbb N$. Put
$$
 \eta_j=4^{-j},\quad s_j=2^{3^j},\quad n_j=s_j/\eta_j,\quad
 K_j=|B_j|=2^{j+2}s_j^2 .
$$
Let $P(z)=0$, $P(h)=2/3$, and $P(x)=\eta_j/K_j$ for $x\in B_j$. The probabilities sum to one. The entropy contribution of block $j$ is $\eta_j\ln(K_j/\eta_j)=(4^{-j})(3j+2+2\cdot3^j)\ln2$, so the entropy is finite.

Let
$$
 r_j=\min(\lfloor s_j/2\rfloor,\lceil j\sqrt{s_j}\rceil),
 \qquad k_j^-=s_j-r_j,\quad k_j^+=s_j+r_j ,
$$
which keeps the lower endpoint positive for every $j$. Eventually $r_j=\lceil j\sqrt{s_j}\rceil$. For each $j$ and $k_j^-\le k\le k_j^+$, introduce all $Q_{j,S}$ indexed by $k$-subsets $S$ of $B_j$. Such a law equals $P$ outside $B_j$ and replaces the entire block mass by the uniform distribution on $S$. Also include the contamination $G_j=(1-2\eta_j)P+2\eta_j\delta_z$.

Choose $a_1=1$, $a_{j+1}=a_j2^{-16s_j}$. Write $L_j=16^j$ and $\lambda_j=L_j+\ln(2s_j+1)$. Give the whole $k$-subset group in block $j$ raw weight
$$
 a_j \exp[-\lambda_j(k-k_j^-)]
$$
split equally between its $\binom{K_j}{k}$ members, and give $G_j$ raw weight $a_{j+1}$. The subset group mass in block $j$, summed over all its sizes, is at most $2a_j$ by a geometric series. Also $a_{j+1}\le a_j/2$. Their sum $W$ over all components is therefore finite and positive. Normalize the raw weights by $W$. Each $G_j$ has positive weight, and $D(P\|G_j)=-\ln(1-2\eta_j)\to0$, proving KL support. No component equals the truth.

### The likelihood ratio between fitted sizes

Consider data at deterministic time $n_j$. Write $d$ for the number of draws in $B_j$, and suppose that they are all distinct and $k_j^-\le d\le k_j^+$. Let $T$ be the observed set. For every $k\ge d$, the fraction of $k$-subsets containing $T$ is $\binom{K_j-d}{k-d}/\binom{K_j}{k}$. For any such subset the relative likelihood on the block is $(K_j/k)^d$, and it is zero for all other subsets. Outside the block the individual likelihood ratios are one. Thus the mean likelihood ratio under the uniform distribution on $k$-subsets is
$$
 A(k,d)=\frac{\binom{K_j-d}{k-d}}{\binom{K_j}{k}}\Big(\frac{K_j}{k}\Big)^d
        =\prod_{i=0}^{d-1}\frac{1-i/k}{1-i/K_j}.
$$
Groups with $k<d$ vanish. At $k=d$, only $Q_{j,T}$ survives. Its group's mean factor is at least $d!/d^d\ge e^{-d}$ using $\sum_{i=1}^d\ln i\ge\int_1^d\ln t\,dt$. For $d\le k<k_j^+$,
$$
 \frac{A(k+1,d)}{A(k,d)}
     =\frac{k+1}{k+1-d}\left(\frac{k}{k+1}\right)^d
     \le 2s_j+1.
$$
Multiplying this bound by the ratio $e^{-\lambda_j}$ between group weights gives $e^{-L_j}$. Let $T_j$ be the raw likelihood contribution of the size-$d$ group. Its lower bound is
$$
 T_j\ge a_j e^{-2r_j\lambda_j-d}\ge a_j e^{-2s_j}
$$
for all sufficiently large $j$. Indeed $2r_j\lambda_j=o(s_j)$ and $d\le s_j+o(s_j)$. All larger sizes in block $j$ together contribute at most $2T_j e^{-L_j}$.

### Control of all remaining blocks

Use relative likelihoods $U_n(Q)=\prod_{i=1}^n Q(X_i)/P(X_i)$ on samples supported by $P$. If every atom in the earlier blocks has been observed by $n_j$, all earlier subset components have likelihood zero. The failure probability is at most
$$
 j K_{j-1}\exp[-2^{-j}s_{j-1}]\qquad (j\ge2).
$$
Indeed, the atom probabilities decrease with the block index. The least earlier atom probability is $\eta_{j-1}/K_{j-1}$, and $n_j\eta_{j-1}/K_{j-1}=2^{1-j}s_{j-1}$ because $s_j=s_{j-1}^3$. A union bound over all earlier atoms gives the displayed bound. It is summable since the logarithm of the prefactor is $O(j+\ln s_{j-1})=o(2^{-j}s_{j-1})$.

On $P$-supported samples, $U_{n_j}(G_i)=(1-2\eta_i)^{n_j}\le e^{-8s_j}$ for $i<j$, because $\eta_{j-1}=4\eta_j$. The total prior raw weight of those contaminations is at most $\sum_{i\ge1}a_{i+1}\le1$. Their likelihood contribution relative to $T_j$ is at most $a_j^{-1}e^{-6s_j}\le e^{-5s_j}$ eventually, because $-\ln a_j=16\ln 2\sum_{i<j}s_i=o(s_j)$.

Call the sum of raw weighted likelihoods of all blocks $i>j$ and contaminations $G_i$ for $i\ge j$ the future contribution $F_j$. For every component $Q$, $\mathbb E_P U_{n_j}(Q)=Q(\operatorname{supp}P)^{n_j}\le1$. Hence by nonnegativity $\mathbb E F_j$ is at most the corresponding raw prior weight. It is at most $6a_{j+1}$, using $a_{u+1}\le a_u/2$ and the bound $2a_u$ on subset mass at block $u$. Markov's inequality gives
$$
 \Pr\{F_j>a_j e^{-4s_j}\}\le6e^{-(16\ln2-4)s_j},
$$
which is summable. Outside this exceptional event the future contribution relative to $T_j$ is at most $e^{-2s_j}$.

### One-step loss and deterministic-time events

On the preceding favorable events, put $A=B_j\setminus T$. Its true mass is at least $\eta_j/2$ because $d\le 2s_j$ and $K_j\ge4s_j$. The size-$d$ component gives zero mass to every $x\in A$, and the smaller sizes have vanished. The ratio $Q_{j,S}(x)/P(x)$ for any larger size is at most $K_j$. Every other subset component equals $P$ on $A$, and each contamination has density ratio at most one there. Dividing the numerator of the predictive by a denominator at least $T_j$ gives
$$
 \frac{\widehat P_{n_j}(x)}{P(x)}
 \le 2K_j e^{-L_j}+e^{-5s_j}+e^{-2s_j}\le e^{-L_j/2}
 \qquad (x\in A)
$$
eventually. The last inequality holds since $\ln K_j=O(3^j)=o(L_j)$ and $s_j/L_j\to\infty$. The KL integrand on each such $x$ is at least $P(x)(L_j/2-1)$ even if its predictive probability is zero. The integrands off $A$ are nonnegative. Hence every favorable history obeys
$$
 D(P\|\widehat P_{n_j})\ge \frac{\eta_j}{2}(L_j/2-1)\longrightarrow+\infty .
$$

The block count $d$ has mean $s_j$ and variance at most $s_j$. The probability of falling outside the size window is at most $1/j^2$ for all large $j$ by Chebyshev. Conditionally on a count $d$ in the window, the labels of those $d$ draws are independent uniform samples in $B_j$. The collision probability is at most $\binom{2s_j}{2}/K_j\le2^{-j-1}$. Adding the two other exceptional probabilities from above gives a summable total. The first Borel–Cantelli lemma implies all favorable conditions eventually along the deterministic times, proving almost-sure divergence there. The same estimates give divergence in probability, and multiplying the lower bound by the probability of the favorable event gives divergence of the expected loss.

The prior atom $G_1$ also controls finiteness at each fixed $n$. The ordinary mixture likelihood is at most one, and the normalized weight of $G_1$ is $a_2/W>0$. Therefore the predictive on any $P$-supported sample dominates $c(X^n)P$, where $c(X^n)=(a_2/W)(1-2\eta_1)^{n+1}\prod_{i=1}^n P(X_i)>0$. The KL loss is at most $\ln(1/c(X^n))$, by the pointwise log bound and cancellation of the linear terms in the frozen integrand. Its expectation is finite since the entropy of $P$ is finite.

For Claim 3, on the same favorable events the posterior puts mass at least $1/(1+2e^{-L_j}+e^{-5s_j}+e^{-2s_j})$ on $Q_{j,T}$. By convexity and the bound of one on total variation between probability laws,
$$
 \|\widehat P_{n_j}-P\|_{\mathrm{TV}}
 \le \|Q_{j,T}-P\|_{\mathrm{TV}}+2e^{-L_j}+e^{-5s_j}+e^{-2s_j}.
$$
The first term is precisely $P(B_j\setminus T)\le\eta_j$. This proves total-variation convergence on the same probability-one event.

All chosen alphabets and prior component families are countable. Each sample of positive true probability has positive mixture likelihood by $G_1$. Thus its predictive is exactly the frozen posterior mean. The lower bound directly uses the nonnegative frozen KL summands, and the expected-risk sum is the same expectation because the data have mass $\prod_i P(X_i)$. This proves both claims in ordinary mathematics. It remains consistent with the Cesàro result, since $n_j$ is sparse.

## Verification

The predecessor's deterministic-time rare event is handled correctly in its expected-risk proof and its stopping-time calculation separately proves almost-sure spikes. The new likelihood-ratio estimate at neighboring support sizes permits a single deterministic time to work for both conclusions and adds failure of convergence in probability. All other-component estimates are unconditional, so they can be intersected with the count and collision conditions without an independence assumption. Although the loss diverges, the true mass of the unseen set witnessing it tends to zero. This is possible because the logarithmic predictive deficit grows faster than the reciprocal of that mass.

The [supporting Lean file](https://github.com/gokhanmergen/information-theory-problems/blob/main/lean/InfoTheory/Solutions/BayesPredictiveKlConsistencySupport/Components.lean) formalizes the finite-block replacement PMF and the contaminated PMFs, including the exact KL formula and their support property. It verifies the finite subset-count identity for the mean likelihood, its neighboring-size bound, and the exact product likelihood of an individual replacement component on distinct observed block letters. A second Lean module proves the predictive numerator bound, the KL lower bound from finite suppressed sets, and the conversion of a sequence of expected-risk spikes into failure of convergence. [Spike criterion](https://github.com/gokhanmergen/information-theory-problems/blob/main/lean/InfoTheory/Solutions/BayesPredictiveKlConsistencySupport/SpikeCriterion.lean). Both modules passed `leanchecker` replay, and all 13 public theorems use only the standard axioms. The remaining exact formal proof needs the joint prior indexed by a single natural, the aggregation of the individual product identity over the prior, and the probability estimates for the sequence of i.i.d. histories. No Lean disproof declaration is claimed.

## Dead ends

With only a single supported size $k=s_j$, the deterministic-time binomial event has shrinking probability. Giving several sizes comparable weights leaves substantial predictive mass on unobserved atoms even after a size-$d$ component survives. On the other hand, using the coarse bound $A(k,d)/A(d,d)\le e^d$ for all $k>d$ would suggest a per-size weight penalty of order $s_j$. Its accumulation across the typical window would overwhelm the intended winner at the larger typical counts. Controlling the *neighboring* likelihood ratios keeps the weight spread below the scale on which the earlier contaminants decay.

## References and novelty check

- [2026-12-02-codex-scheduled.md](https://github.com/gokhanmergen/information-theory-problems/blob/main/attempts/bayes-predictive-kl-consistency/2026-12-02-codex-scheduled.md) is the precursor on the random-subset block construction. [2026-12-02-codex-open-entropy.md](https://github.com/gokhanmergen/information-theory-problems/blob/main/attempts/bayes-predictive-kl-consistency/2026-12-02-codex-open-entropy.md) studies the contrasting finite-support regime.
- Barron separates the expected and almost-sure predictive questions in his 1987 chapter. His 1998 examples show increases in instantaneous risk at some sample sizes. [1987 chapter](https://doi.org/10.1007/978-1-4612-4808-8_22) · [1998 author copy](https://www.stat.yale.edu/~arb4/publications_files/information%20theoric%20characterization%20of%20bayes%20performance.pdf)
- Barron, Schervish and Wasserman use related random supports for posterior Hellinger inconsistency. Bariletto and Walker revisit the posterior example and explicitly distinguish its behavior from that of the predictive. [Barron, Schervish and Wasserman, 1999](https://www.stat.yale.edu/~arb4/publications_files/TheConsistencyOfPosteriorDistributionsInNonparametricProblems.pdf) · [Bariletto and Walker, 2025](https://arxiv.org/abs/2510.18126)
- Grünwald and Kotłowski study instantaneous risk rates from cumulative regret. Their atom-at-truth regime avoids this phenomenon. Feder et al.'s 2026 work examines growing finite alphabets and cumulative regret, and Dreassi et al.'s example concerns weak convergence for differently specified predictive sequences. [Grünwald and Kotłowski, COLT 2011](https://proceedings.mlr.press/v19/grunwald11b.html) · [Feder et al., 2026](https://arxiv.org/abs/2608.19908) · [Dreassi et al., 2026](https://arxiv.org/abs/2607.19206)

I searched for “Barron Bayesian predictive KL inconsistency convergence in probability,” “instantaneous predictive relative entropy counterexample,” and newer predictive inconsistency results through 2026. I found no earlier example of convergence to infinite loss along deterministic times under KL support, or this use of neighboring support-size weights to obtain it.
