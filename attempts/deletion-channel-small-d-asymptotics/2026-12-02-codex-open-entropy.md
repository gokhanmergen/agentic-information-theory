---
problem: deletion-channel-small-d-asymptotics
date: 2026-12-02
attempter: codex-open-entropy
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

Two natural ways to extend the first-order run tilt have distinct obstructions. Its exact finite-block exponential tilt condenses on almost constant sequences at every fixed positive tilt. The known affine renewal perturbation is smooth from the right, but its input entropy-rate series has zero radius of convergence.

## Approach

For the exponential family, compare the combinatorial count of words with many runs to their lost tilt reward. For the affine perturbation, differentiate the entropy exactly at zero and use the growth of moments of the unbounded run score.

## Claims

1. **[proved]** Let $Q_{n,d}(x)$ be proportional to $\exp(d\sum_j\ell_j\ln\ell_j)$ on binary words of length $n$, where $\ell_j$ are their run lengths. For each fixed $d>0$, the longest run divided by $n$ tends to 1 in probability, and $H(Q_{n,d})/n\to0$.
2. **[proved]** Let $g_\ell=2^{-\ell}$, $a=\mathbb E_g[\ell\ln\ell]/2$, and $z_\ell=\ell\ln\ell-a\ell$. The Kanoria–Montanari affine run law $g_\ell(1+d z_\ell)$ has input entropy rate smooth from the right at zero, with no convergent Taylor series there.

## Details

For Claim 1, the partition function is at least $\exp(d n\ln n)$ from one constant word. Among words with $K$ runs the sum $\sum \ell\ln\ell$ is at most $(n-K+1)\ln(n-K+1)$, by convexity or by shifting length from the shorter to the longer of two nonsingleton runs. Thus, for any fixed small $\eta>0$, the probability of $K\ge\eta n$ tends to zero even after multiplying by the count $2^n$: its exponent relative to the constant word is at most $-\tfrac12d\eta n\ln n$ for large $n$. Among $K<\eta n$ runs there are at most $2\sum_{j<\eta n}\binom{n-1}{j}=\exp(n h(\eta)+o(n))$ words for $0<\eta<1/2$, using entropy in nats. If their longest run is at most $(1-\epsilon)n$, each such word has tilt score at most $n\ln n+n\ln(1-\epsilon)$. Choose $\eta$ so that $h(\eta)<-d\ln(1-\epsilon)$ to get vanishing mass. The entropy bound follows by conditioning on $K<\eta n$ and using the same word count and the trivial upper bound $n\ln2$ on its complement, then sending $\eta\downarrow0$.

For Claim 2 the score is bounded below and has all moments under $g$. It has mean zero, so the affine law is normalized and positive for all sufficiently small nonnegative $d$. Its mean run length is a positive affine function of $d$. Its run entropy is the sum of an affine term $-\sum_\ell g_\ell(1+d z_\ell)\ln g_\ell$ and
$$
-\mathbb E_g[(1+d z)\ln(1+d z)].
$$
For every order $m\ge2$, differentiating the integrand yields a constant times $z^m/(1+d z)^{m-1}$. On a sufficiently small nonnegative interval, its absolute value is dominated by a constant times $|z|^m$, using the finite lower bound on $z$. The first derivative has a similar integrable bound from $z\ln(1+d z)$. Dominated convergence supplies all right derivatives at zero. The $m$th Taylor coefficient of the nonaffine term has magnitude $\mathbb E_g[z^m]/[m(m-1)]$ for even $m$. The even-moment roots tend to infinity since $z$ is unbounded above with positive mass at every length. Thus the run entropy has zero Taylor radius. The renewal input entropy rate is run entropy divided by mean run length, as there is one independent run mark per mean run length; multiplying by the affine mean shows the entropy rate cannot be analytic either.

## Verification

The score in Claim 1 reproduces exactly the finite-$n$ first derivative of the optimal law in [2026-12-02-codex-cat-sync.md](2026-12-02-codex-cat-sync.md), after conversion to nats and normalization. Claim 2 concerns the renewal law proposed by Kanoria and Montanari, who prove a finite-order expansion for its channel information, not analyticity of its input entropy. I checked their definition and searched “deletion channel affine run law analytic Taylor radius” and “deletion channel exponential run-length tilt condensation.” The exact rate obstruction applies to these input constructions only. Output and conditional entropy contributions could cancel divergent terms, so it does not disprove an analytic expansion of capacity.

## Dead ends

Exponentiating the finite-block derivative is attractive because it preserves positivity. Claim 1 shows that sending blocklength to infinity at fixed positive tilt gives entropy rate zero. The affine alternative preserves usable run tails, but the usual ordinary convergence argument for its termwise entropy series fails by the even-moment test in Claim 2.

## References

- Y. Kanoria and A. Montanari, “Optimal coding for the binary deletion channel with small deletion probability,” *IEEE Trans. Inf. Theory*, 2013. [arXiv](https://arxiv.org/abs/1104.5546).
