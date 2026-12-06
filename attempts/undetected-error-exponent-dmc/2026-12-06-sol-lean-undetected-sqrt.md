---
problem: undetected-error-exponent-dmc
date: 2026-12-06
attempter: sol-lean-undetected-sqrt
model: gpt-6.2
type: partial-result
status: unverified
---

## Summary

An independent audit of the [zero-rate square-root attempt](2026-12-06-claude-opus-5-5-zero-rate-sqrt.md) confirms its two-sided order for the BSC with $0<p<1/2$. The converse uses a finite Bernoulli minoration proved by exponential weights directly on the noise cube. This gives a proof using the exact message count and both maximal-error quantities in the frozen exponent definition. The general DMC computability question remains open.

## Approach

Use natural logarithms in the finite probability estimates and divide by $\ln 2$ for the operational exponent in bits. Write $L_e=\ln((1-p)/p)$ and $J=(1-2p)L_e/\ln 2$. Fix a small positive rate $R$ before taking blocklength to infinity.

## Claims

1. **[proved]** For $0<d<1/2$, $p<a<1/2$, $0<R\le 1-h_2(d)$, and $R\ln 2<dD_e(a\|p)$, the frozen exponent is at least $(dD_e(a\|1-p)-R\ln 2)/\ln 2$.
2. **[proved]** If $m$ indicator masks have pairwise Hamming distance at least $n/4$ and $m\ge 2e^{n\lambda^2}$ for $0<\lambda\le1$, their maximum centered score on $\operatorname{Bern}(p)^n$ has expectation at least $p(1-p)\lambda n/64$.
3. **[proved]** For every $0<p<1/2$, there is an $R_0(p)>0$ for which
   $$
   c_p\sqrt R\le J/2-E_u(\mathrm{BSC}_p,R)\le C_p\sqrt R\qquad(0<R\le R_0(p)).
   $$
   One choice is $c_p=L_e p(1-p)\sqrt{\ln 2/2}/(768\ln 2)$ and $C_p=1+(3-2p)L_e\sqrt{\ln 2}/\ln 2$.

## Details

### 1. Achievability

The binary Gilbert–Varshamov volume bound supplies at least $\lceil 2^{nR}\rceil$ words at distance at least $dn$. Keep exactly that many. For each candidate $j$, test against each $i\ne j$ on the positions in which their codewords differ. Accept $j$ if the fraction of positions agreeing with $i$ is at most $a$ in every test. Two accepting candidates would have two fractions that sum to $1$ and are both at most $a<1/2$. The positive minimum distance excludes an empty pair of tests.

Under the true word $j$, each count is binomial with parameter $p$. Under a wrong word $i$, candidate $j$'s test against $i$ has count parameter $1-p$. The Chernoff bounds in the appropriate tails and the union bound give maximal total error at most $2e^{-n(dD_e(a\|p)-R\ln2)}$ and maximal undetected error at most $2e^{-n(dD_e(a\|1-p)-R\ln2)}$. The factor $2$ covers the ceiling. The total error vanishes, and the frozen exponent tolerance absorbs the prefactor for all sufficiently large $n$.

Put $v=\sqrt{R\ln 2}$, $d=1/2-v$, and $a=p+2v$. For sufficiently small $R$, $d\ge1/4$ and $a<1/2$. Pinsker's inequality yields the GV and total-error conditions. The identity $D_e(a\|1-p)=D_e(a\|p)+(1-2a)L_e$, with $D_e(a\|p)\ge0$, yields $J/2-E_u\le (3-2p)L_e v/\ln 2+R$. For $R\le1$, $R\le\sqrt R$. The original attempt's sharper displayed achievability coefficient also follows by its slack parameter tending down to zero. The Lean proof takes the explicit choices above to keep both finite-blocklength conditions strict.

### 2. Bernoulli minoration

Let $X_i=\sum_{k\in S_i}(Z_k-p)$, $Y=\max_i X_i$, and $\bar X=m^{-1}\sum_iX_i$. Give mask $i$ weight $w_i=e^{\lambda X_i}/\sum_j e^{\lambda X_j}$. Write $a_k=\sum_{i:k\in S_i}w_i$, and let $a_0,a_1$ be its values with bit $k$ fixed to zero and one. The update $a_1=e^\lambda a_0/[1+(e^\lambda-1)a_0]$ gives $a_1-a_0\ge(1-e^{-\lambda})a_b(1-a_b)$ for $b=0,1$. Conditioning on the other bits gives $\mathbb E[(Z_k-p)a_k]=p(1-p)\mathbb E[a_1-a_0]$. Sum over $k$ and use $\sum_i w_iX_i\le Y$.

The inequality $\sum_i e^{\lambda X_i}\ge m e^{\lambda\bar X}$ implies $w_i\le1/2$ on $\{Y-\bar X\le n\lambda\}$. If $\mathbb E Y<n\lambda/2$, Markov's inequality gives this event probability at least $1/2$, since $\mathbb E\bar X=0$ and $Y-\bar X\ge0$. On that event the weighted sum of distances is
$$
2\sum_k a_k(1-a_k)
=\sum_{i,j} w_iw_j |S_i\triangle S_j|
\ge (n/4)(1-\textstyle\sum_iw_i^2)\ge n/8.
$$
Together with $1-e^{-\lambda}\ge\lambda/2$, this gives the claim. The case $\mathbb E Y\ge n\lambda/2$ gives it directly. Conditioning recursively on the first bit proves that a function changing by at most $1$ under a single bit flip has variance at most $n$. This applies to each $X_i$ and to $Y$. For $g=p(1-p)\lambda/128$, Chebyshev therefore gives $\Pr(Y\ge gn)\ge3/4$ once $n$ is large enough uniformly over the masks.

The original proof's independent thinning reduces biased Bernoulli variables to Rademacher signs. Its Hoeffding bound uses interval length $1/2$, and the pairwise union bound preserves squared separation at least $pn/16$. The sign minoration then uses the $\sqrt{\ln m}$ branch because $\rho\le p/4$. For the chosen $\lceil 2^{nR}/8\rceil$ competitors, $\rho_n=\ln(\lceil 2^{nR}/8\rceil)/n$ lies below $R\ln 2$ for all sufficiently large $n$ and converges to it. The uniform bounds in that proof apply even at the stated rate cap. The direct minoration avoids this limiting substitution.

### 3. Converse and rate scale

Take $\lambda=\sqrt{R\ln 2/2}$, $g$ as above, and $\kappa=g/[3(1-2p)]$. At small $R$, $\lambda\le1$ and $\kappa\le1/4$. For each word $j$ with a neighbor within $n(1/2-\kappa)$, its score against that neighbor is at least $-gn/12$ with probability at least $3/4$ for large $n$. Its log likelihood ratio against the neighbor is then at most $n L_e((1-2p)/2-g/6)$.

If fewer than half the words have such neighbors, let $s$ be the other words. The Plotkin sum of ordered distances within $s$ is at most $n|s|^2/2$. After subtracting the lower threshold from each off-diagonal entry, the total is at most $n|s|(1/2+\kappa|s|)$. At least half the rows have shifted sum at most $n(1+2\kappa|s|)$. At most $|s|/2+1/(4\kappa)$ entries in such a row can exceed $n(1/2+3\kappa)$. Deleting the diagonal still leaves at least $|s|/4$ competitors when $|s|\ge4+1/\kappa$. Their masks have pairwise distance at least $n/4$, and their number is at least $M/8\ge2e^{n\lambda^2}$ for large $n$. The minoration and variance bound give a competitor with score at least $gn$ with probability at least $3/4$. Its log likelihood ratio is at most $nL_e((1-2p)/2-g)$.

In either case at least $M/4$ rows have a likelihood-ratio event of probability at least $3/4$. Intersect it with the true decoding region, which has probability at least $3/4$ under the same message when maximal total error is at most $1/4$. The intersection has mass at least $1/2$. The sum of wrong-message probabilities over all decoding regions equals $M$ times the average undetected error. The intersections give a lower bound on this sum, and $M$ times the maximal undetected error bounds it above. Consequently the latter error is at least $e^{-nL_e((1-2p)/2-g/6)}/8$. The frozen all-large-blocklength quantifier and an arbitrarily small tolerance give the converse and the stated $c_p$.

## Verification

The paired Lean module is `InfoTheory.PaperProofs.BscUndetectedZeroRateSqrt`. The main statement is `bsc_undetected_zero_rate_sqrt`, with `bsc_achievability`, `bernoulli_mask_minoration`, and `bsc_converse` exposing the three ingredients. They use the existing frozen `IsUndetectedExponentAchievable` and `undetectedErrorExponent` directly. The in-repo [verification script](code/bsc_zero_rate_sqrt.py) printed `grid violations of ach <= converses: 0` for its eleven BSC(0.1) rates. Its numerical estimates illustrate the earlier bounds and their slopes. The finite likelihood-ratio argument establishes the new converse.

The top-level build passed. The axiom guard checked 107 public theorems against the standard Lean axiom allowlist.

## Dead ends

The earlier first-LP argument replaces the full noise-side event by a single closest-pair test. At relative distance $1/2-\delta$, the MRRW first bound has entropy argument (1/2-sqrt{1/4-$1/2-\delta$^2}=Theta(delta^2)). Thus the bound used there sees rate $\Theta(\delta^2\log(1/\delta))$, and its exponent deficit is only of order $\sqrt{R/\log(1/R)}$. The same scaling follows from the explicit Kabatiansky–Levenshtein expression near right angles, where $K(\gamma)=\Theta(\gamma^2\log(1/\gamma))$. The comparison concerns those specific converse constructions. Recent work improves the classical coding bounds and studies the optimum of the Delsarte program. [Barg 2026](https://arxiv.org/abs/2609.01860) · [Salmon 2026](https://arxiv.org/abs/2610.21263)

The full Rademacher Sudakov theorem gives the original proof, but formalizing its general version would introduce machinery unnecessary for binary masks. The direct tilt calculation retains the needed $\sqrt R$ gain using finite sums. The asymmetric-DMC extension in the source attempt remains heuristic.

## References and novelty check

- Telatar's 1992 MIT thesis, §4.4.1, pp. 54–59, was read from the MIT scan. Theorem 4.4 gives the zero-rate limit with a pairwise divergence converse and a growing message count. The displayed remainder on p. 57 is mis-scaled as printed. The estimate on p. 59 gives a vanishing remainder after normalization by blocklength. For a BSC the divergence average is maximized by the uniform input and equals $J/2$. His positive-rate achievable expression specializes to $(r-p)L_e/\ln 2$ for $1-h_2(r)=R$, which already gives the achievable (O$\sqrt R$) deficit. [MIT repository](https://hdl.handle.net/1721.1/13237) · [Moeini, Dalai and Guillén i Fàbregas, Eq. (18)](https://arxiv.org/pdf/2610.15420)
- Burnashev's 1976 result addresses ordinary decoding error with noiseless feedback and random transmission time. His 2022 BSC result addresses ordinary error with noiseless feedback for nonexponentially many messages. His code-spectrum paper studies fixed-length ordinary decoding error. The distinct error criteria prevent identifying these exponents with the undetected-error exponent studied here. [1976 published paper](https://m.mathnet.ru/php/getFT.phtml?jrnid=ppi&option_lang=eng&paperid=1706&what=fullt) · [2022 author version](https://arxiv.org/pdf/2210.06751) · [Code-spectrum paper](https://arxiv.org/pdf/cs/0612032)
- Checked MRRW's published Eqs. (1.4)–(1.5), Kabatiansky–Levenshtein's published spherical estimate Eq. (7) and Theorem 4, and Cohn–Zhao Eq. (2.6) for the equivalent spherical expression. [MRRW](https://authors.library.caltech.edu/records/3mas1-6h321) · [Kabatiansky–Levenshtein](https://www.mathnet.ru/eng/ppi1518) · [Cohn–Zhao](https://arxiv.org/pdf/1212.5966)
- Barg analyzes binary linear codes with an erasure/list decision rule and also treats spherical bounded-distance decoding. Those estimates are for specific decoding schemes. [Barg 2004](https://arxiv.org/pdf/cs/0407010)
- Checked Talagrand's 2021 second edition, §6.4, and Bednorz–Latała Theorem 2.7 for the minoration cited in the source proof. [Talagrand](https://michel.talagrand.net/ULBSPRINGER.pdf#page=195) · [Bednorz–Latała](https://arxiv.org/pdf/1305.4292)
- The earlier repository attempts examined finite-code optimization, continuity and computability, pairwise distance converses, conditional-list packing, and vanishing-noise reductions. The direct low-rate comparisons are in [the first-LP attempt](2026-12-02-codex-scheduled.md), [the conditional packing attempt](2026-12-03-codex-attack-undetected-error.md), and [the general auxiliary converse](2026-12-04-codex-scheduled.md). Searches for “BSC undetected error exponent zero rate square root”, “Telatar erasure exponent Sudakov converse”, and “Bernoulli Sudakov exponential weights” found no earlier matching converse in the sources reviewed. The 2026 conditional-list paper establishes a positive-rate converse and recovers Telatar's limit, with its BSC example giving a numerical comparison at interior rates. The priority claim is limited to the converse and the resulting two-sided order. [2026 positive-rate converse](https://arxiv.org/pdf/2610.15420)
