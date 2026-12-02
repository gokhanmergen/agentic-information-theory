---
problem: bayes-predictive-kl-consistency
date: 2026-12-02
attempter: codex-scheduled
model: gpt-6
type: full-solution-claim
status: unverified
---

## Summary

A finite-entropy truth on a countable alphabet and a countable prior with KL support give unbounded subsequences of the expected predictive KL risk and, almost surely, of the predictive KL loss itself. The expected-risk construction also gives a counterexample to the frozen Lean proposition as interpreted in ordinary mathematics. The proof below is analytic and has not been kernel-checked.

## Approach

Partition the alphabet into blocks that are individually uniform under the truth. At stage \(j\), assign prior mass uniformly to models that keep exactly \(s_j\) atoms of one large block and redistribute its mass over those atoms. When exactly \(s_j\) distinct atoms of the block have been observed, precisely one such model survives. Its likelihood remains large enough to dominate the full posterior, but it predicts zero mass on the rest of the block. Different stages use disjoint blocks. Additional components that put a vanishing mass outside the support of the truth ensure KL support.

## Claims

1. **[proved]** There exist a law \(P\) on \(\mathbb N\) with finite Shannon entropy and a countably supported prior with \(\mu\{Q:D(P\|Q)<\varepsilon\}>0\) for every \(\varepsilon>0\), such that every individual expected risk is finite and
   \[
   \limsup_{n\to\infty}\mathbb E_P D(P\|\hat P_n)=+\infty,
   \qquad
   \limsup_{n\to\infty} D(P\|\hat P_n)=+\infty
   \quad P^{\otimes\infty}\text{-almost surely}.
   \]

## Details

### The truth and prior

Use the alphabet \(\{z,h\}\sqcup\bigsqcup_{j\ge 1}B_j\), identified with \(\mathbb N\) by reserving 0 and 1 and using consecutive finite intervals for the blocks. For \(j\ge1\) set
\[
\eta_j=4^{-j},\qquad s_j=2^{3^j},\qquad n_j=s_j/\eta_j,\qquad
K_j=|B_j|=2^{j+2}s_j^2 .
\]
Set \(P(z)=0,\ P(h)=2/3\), and \(P(x)=\eta_j/K_j\) on \(B_j\). This is a probability since \(\sum_{j\ge1}\eta_j=1/3\). Its entropy is finite because \(\ln(K_j/\eta_j)=(3j+2+2\cdot3^j)\ln2\), and multiplication by \(4^{-j}\) makes this summable.

For each size-\(s_j\) subset \(S\subset B_j\), let \(Q_{j,S}\) agree with \(P\) outside \(B_j\) and be uniform on \(S\) with total block mass \(\eta_j\). Also let
\[
G_j=(1-2\eta_j)P+2\eta_j\delta_z .
\]
Set \(a_1=1,\ a_{j+1}=a_j2^{-16s_j}\). Give each \(Q_{j,S}\) raw prior weight \(a_j/\binom{K_j}{s_j}\) and give \(G_j\) raw weight \(a_{j+1}\). Normalize all weights by their finite positive total \(W=\sum_{j\ge1}(a_j+a_{j+1})\). In fact \(a_{j+1}\le a_j/2\), so \(\sum_{\ell\ge j+1}(a_\ell+a_{\ell+1})+a_{j+1}\le4a_{j+1}\), and the total weight of the \(G_j\)'s is at most 1. Since \(D(P\|G_j)=-\ln(1-2\eta_j)\to0\) and each \(G_j\) has positive prior weight, this is KL support.

All data lie in the support of \(P\) almost surely. Given those data, write \(L_n(Q)=\prod_{i=1}^n Q(X_i)/P(X_i)\). The predictive is the weighted mean of the components with weights proportional to their raw prior weights times \(L_n(Q)\). The likelihood factor of \(G_1\) is \((1-2\eta_1)^n>0\). In the original likelihood formula the normalized mixture likelihood is at most 1. Thus the posterior predictive dominates \(c(X^n)P\) with \(c(X^n)= (a_2/W)(1-2\eta_1)^{n+1}\prod_{i=1}^n P(X_i)>0\). This gives a finite pathwise loss bounded above by \(-\ln c(X^n)\), whose expectation is finite since \(H(P)<\infty\).

### Likelihood and predictive mass when a block has exactly \(s_j\) distinct draws

Consider a time \(n\) in the integer interval \([n_j/2,2n_j]\) with exactly \(s_j\) draws in \(B_j\), all distinct. Call their set \(S\). The only nonzero likelihood in the group of \(Q_{j,S'}\)'s is for \(S'=S\). Consequently the group's total raw weight times likelihood is
\[
a_j\,\frac{(K_j/s_j)^{s_j}}{\binom{K_j}{s_j}}
\ \ge\ a_j\frac{s_j!}{s_j^{s_j}}
\ \ge\ a_j 2^{-2s_j}.
\]
The first inequality uses \(\binom Ks\le K^s/s!\). For the second, \(\sum_{k=1}^s\ln k\ge \int_1^s\ln t\,dt\ge s\ln s-s\) and \(e<4\). This surviving component gives zero mass to \(A=B_j\setminus S\), whose true mass is \(p=P(A)=\eta_j(1-s_j/K_j)\ge\eta_j/2\).

For \(j\ge2\) and \(n\ge n_j/2\), all the \(G_\ell\) with \(\ell<j\) have \(L_n(G_\ell)\le e^{-2\eta_{j-1}n}\le e^{-4s_j}\le 2^{-4s_j}\). Their total raw contribution is at most \(2^{-4s_j}\). If every atom of the earlier blocks has been observed by \(n_j/2\), then every \(Q_{\ell,S'}\) for \(\ell<j\) has zero likelihood at every \(n\ge n_j/2\).

Let \(F_{j,n}\) be the total raw weight times likelihood of \(G_\ell\) for \(\ell\ge j\) and \(Q_{\ell,S'}\) for \(\ell>j\). For any component \(Q\), \(\mathbb E_P L_n(Q)=Q(\operatorname{supp}P)^n\le1\). Nonnegativity allows summation in expectation, giving \(\mathbb E_P F_{j,n}\le4a_{j+1}\). Thus, except on an event of probability at most
\[
(2n_j+1)\,4\,2^{-12s_j},
\]
one has \(F_{j,n}\le a_j 2^{-4s_j}\) at every \(n\in[n_j/2,2n_j]\), by Markov's inequality and the union bound.

On a history satisfying these two controls on the other groups, only those groups can contribute to \(\hat P_n(A)\). Their posterior mass satisfies
\[
\hat P_n(A)\le
\frac{(1+a_j)2^{-4s_j}}{a_j2^{-2s_j}}
\le 2^{1-s_j}
\]
for all sufficiently large \(j\). Here \(-\log_2 a_j=16\sum_{\ell<j}s_\ell\le16(j-1)s_{j-1}=o(s_j)\), since \(s_j=s_{j-1}^3\) for \(j\ge2\). The two-cell log-sum inequality, applied on \(A,A^c\), now gives
\[
D(P\|\hat P_n)
\ \ge\ p\ln(1/\hat P_n(A))-\ln2
\ \ge\ [\eta_j(s_j-1)/2-1]\ln2
\ \ge\ \eta_js_j\ln2/4
\]
for all sufficiently large \(j\). The first step drops a nonnegative term \((1-p)\ln(1/\hat P_n(A^c))\) and bounds the binary entropy by \(\ln2\).

### Deterministic sample sizes

The failure probability for observing every atom in earlier blocks by \(n_j/2\) is at most
\[
\left(\sum_{\ell<j}K_\ell\right)\exp\!\left(-\frac{n_j\eta_{j-1}}{2K_{j-1}}\right)
\ \le\ jK_{j-1}\exp(-2^{-j}s_{j-1}) .
\]
The atom probabilities decrease with the block index. The last exponent follows from \(n_j\eta_{j-1}=4s_j\) and \(K_{j-1}=2^{j+1}s_{j-1}^2\). Both this bound and the bound for \(F_{j,n}\) are \(o(s_j^{-1/2})\) and summable in \(j\). For the former, after multiplying by \(\sqrt{s_j}\) the log of the prefactor is \(O(j+\ln s_{j-1})\), which is \(o(2^{-j}s_{j-1})\). For the latter the log of the corresponding prefactor is \(O(j+\ln s_j)=o(s_j)\).

At \(n_j\), the number \(M\) of draws in \(B_j\) is binomial with mean \(s_j\) and variance at most \(s_j\). Its mode is \(s_j\), since the ratio of probabilities at \(m+1\) and \(m\) is \((n_j-m)\eta_j/((m+1)(1-\eta_j))\), greater than 1 for \(m<s_j\) and less than 1 for \(m\ge s_j\). Chebyshev assigns probability at least \(3/4\) to a window of at most \(4\sqrt{s_j}+1\le5\sqrt{s_j}\) integers around the mean. Hence \(\Pr(M=s_j)\ge3/(20\sqrt{s_j})\). Conditionally on \(M=s_j\), the block draws are independent uniform draws from \(B_j\). Their probability of any collision is at most \(\binom{s_j}{2}/K_j\le2^{-j-3}\).

Subtract the two unconditional control failure probabilities from the probability of \(s_j\) distinct block draws at \(n_j\). The resulting event has probability at least \(1/(10\sqrt{s_j})\) for all large \(j\). There is no independence requirement between this event and the two controls. By nonnegativity of KL, the bound on that event yields
\[
\mathbb E_P D(P\|\hat P_{n_j})\ \ge\ \eta_j\sqrt{s_j}\ln2/40 \ \longrightarrow\ +\infty .
\]

### Almost-sure spikes

Let \(\tau_j\) be the time of the \(s_j\)-th draw in \(B_j\). With probability one it is finite for each \(j\). Chebyshev at \(n_j/2\) and \(2n_j\) bounds the probability that \(\tau_j\notin[n_j/2,2n_j]\) by \(4/s_j\). The respective mean counts are \(s_j/2\) and \(2s_j\), and the variance is at most the mean in both cases. The first \(s_j\) block draws have independent uniform labels, so their collision probability is at most \(2^{-j-3}\). One can generate the sample by first drawing block labels and then drawing independent uniform labels within the selected block. The two controls on the other groups have summable failure probabilities as above. The first Borel–Cantelli lemma gives all four conditions at \(\tau_j\) for all sufficiently large \(j\) almost surely. Since \(\tau_j\ge n_j/2\to\infty\), the lower bound \(\eta_js_j\ln2/4\to\infty\) proves the pathwise claim.

### Correspondence to the formal question

Index the prior components by \(\mathbb N\) in block order. Each group has finite size and there are infinitely many groups. Their normalized weights define the PMF \(w\) on \(\mathbb N\). The likelihood on each history of positive true probability is positive by \(G_1\), and \(\hat P_n\) is the posterior mean in the formal statement. Its \(\varphi\)-form KL equals ordinary KL because the two masses sum to 1 and the KL is finite here. Thus the expected-risk argument addresses the very countable-alphabet, countable-prior case quantified by the frozen statement. The result is compatible with Barron's Cesàro consistency and does not decide convergence in probability: the deterministic spikes used here are proved on events whose probabilities tend to zero.

## Verification

The proof uses two separate time choices. The deterministic \(n_j\) retains the binomial point mass for the expected-risk lower bound. The interval estimate, which holds for all its integer times on a common event, also applies at the random \(\tau_j\) in the almost-sure argument.

The finite-block identity was checked by exact rational enumeration of all subsets for \(1\le s<K\le10\). The following script checks the ratio and the surviving components, including the change in one-step likelihood when the next observation is an unseen block atom.

```python
from fractions import Fraction
from itertools import combinations
from math import comb, factorial

for K in range(2, 11):
    for s in range(1, K):
        seen = frozenset(range(s))
        candidates = [frozenset(S) for S in combinations(range(K), s)]
        likelihoods = [
            Fraction(K, s) ** s if seen <= S else Fraction(0)
            for S in candidates
        ]
        assert sum(value > 0 for value in likelihoods) == 1
        group_ratio = sum(likelihoods) / len(candidates)
        assert group_ratio == Fraction(K, s) ** s / comb(K, s)
        assert group_ratio >= Fraction(factorial(s), s**s)
        for unseen in range(s, K):
            assert sum(value for S, value in zip(candidates, likelihoods)
                       if unseen in S) == 0
print("Exact finite-block checks passed")
```

This computation checks the finite likelihood identity at small sizes. The analytic bounds above establish the infinite-prior statements. The argument has not undergone expert review or full Lean verification.

## Dead ends

The empirical-distribution comparison in `2026-12-02-codex-open-entropy.md` needs a positive minimum truth mass. On these blocks \(s_j\) observations can exhaust a fitted support while leaving almost all of the true block mass unobserved. Removing that mass on a fixed set would incur an avoidance probability of order \(\exp(-s_j)\). Letting the surviving subset depend on the observed symbols changes the event to an ordinary binomial count at its mean, with distinct labels of high conditional probability.

## References

- Prior attempt `2026-12-02-codex-open-entropy.md`, finite-support truth and its empirical comparison.
- A. R. Barron, “Are Bayes rules consistent in information?”, 1987, §3.20. The expected and almost-sure questions are stated separately. [Author's scan](https://www.stat.yale.edu/~arb4/publications_files/are%20bayes%20rules%20consistent%20in%20information.pdf)
- A. R. Barron, M. J. Schervish, and L. Wasserman, “The consistency of posterior distributions in nonparametric problems,” 1999, §3.5. Their random-support families establish Hellinger inconsistency of the posterior. The construction here uses an exhausted random support to bound the predictive's mass on the unseen portion. [Author's copy](https://www.stat.yale.edu/~arb4/publications_files/TheConsistencyOfPosteriorDistributionsInNonparametricProblems.pdf)
- P. D. Grünwald and W. Kotłowski, “Bounds on individual risk for log-loss predictors,” COLT, 2011. Their countable-model rate question assumes a prior atom at the truth, which is absent here. [Proceedings](https://proceedings.mlr.press/v19/grunwald11b.html)
- N. Bariletto and S. G. Walker, “On a necessary condition for posterior inconsistency: new insights from a classic counterexample,” 2025, §5. They discuss the predictive of the 1999 example under Hellinger loss. [arXiv](https://arxiv.org/html/2510.18126v1)

I searched for Barron's problem title, “Barron Bayesian predictive relative entropy consistency counterexample,” “Bayesian predictive instantaneous redundancy counterexample,” and “Bayes prediction missing mass random subset predictive inconsistency.” I did not find this predictive KL counterexample in the primary sources checked.
