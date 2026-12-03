---
problem: trace-reconstruction-average-case
date: 2026-12-02
attempter: codex-scheduled
model: gpt-6
type: full-solution-claim
status: unverified
---

## Summary

At deletion probability $1/2$, average-case binary trace reconstruction requires more than every fixed power of $\log N$. The September 2026 worst-case lower bound, combined with a product bound for segmented traces, also gives a quantitative strong converse for uniformly random words. The worst-case result has an upstream Lean formalization. The disproof of the full average-case statement here is analytic.

## Approach

Split a uniformly random source into independent blocks. Give the decoder each block's trace separately so that the optimum probability of recovering the entire source is bounded by a product of block success probabilities. A worst-case lower bound for **every** block decoder then yields a lower bound on the uniform error even when the hard input depends on the decoder.

## Claims

1. **[proved]** Let $A_N(T,q)$ be the maximum exact recovery probability for a uniform binary word of length $N$ from $T$ independent traces at deletion probability $q$. Write $W_m(q,s)$ for the worst-case sample complexity at per-word success $s$, allowing randomized decoders. For integers $1\le m\le N$, $s\in(0,1]$ and $T<W_m(q,s)$,
   $$
   A_N(T,q) \le \exp\!\left(-\frac{(1-s)\lfloor N/m\rfloor}{2^m}\right).
   $$
   In particular, if $\lfloor N/m\rfloor\ge 2^{m+1}$, every budget with $A_N(T,q)\ge 2/3$ has $T\ge W_m(q,2/3)$.
2. **[proved]** Fix any $0<c<1/(4\ln 2)$ and $0<\varepsilon<1$. Along any sequence $N\to\infty$ and $q=q_N\in(0,1)$ with $q^3\ln\ln N\to\infty$, eventually every integer budget
   $$
   T\le (\ln N)^{c\ln(q^3\ln\ln N)}
   $$
   has $A_N(T,q)\le\exp(-N^{1-\varepsilon})$. In particular $T_{\mathrm{avg}}(N,1/2)$ grows faster than every fixed power of $\ln N$, answering the catalog's yes-or-no question in the negative.

## Details

**Claim 1.** Write $N=km+r$ with $0\le r<m$. Reveal the trace segment of each full block in each trace and reveal both the trailing $r$ source bits and their trace segments. Concatenation recovers the original observations, so any original decoder can run in the richer experiment. The trailing data are independent of the full source blocks and their segments. The $k$ full blocks, paired with their respective tuples of traces, form independent copies of one length-$m$ experiment.

For block input $x\in\{0,1\}^m$ and trace tuple $z$, let $J(x,z)=2^{-m}\Pr[Z=z\mid X=x]$. The best block success is $a=\sum_z\max_x J(x,z)$, attained by choosing a maximizing $x$ for each $z$. For an observed tuple $(z_1,\ldots,z_k)$ the largest joint mass is $\max_{x_1,\ldots,x_k}\prod_i J(x_i,z_i)=\prod_i\max_x J(x,z_i)$. Summing over observations gives exactly $a^k$ for the richer experiment. This argument also covers zero-probability observations. A randomized decision can only average the same masses and cannot increase their maximum.

Since $T<W_m(q,s)$, this block decoder has conditional error $>1-s$ on some $x$. The uniform average block error is therefore at least $(1-s)2^{-m}$. Use $A_N(T,q)\le a^k$ and $1-u\le e^{-u}$. For $s=2/3$ and $k\ge 2^{m+1}$ the upper bound is $e^{-2/3}<2/3$, proving the budget comparison.

**Claim 2.** Use Theorem 1.1 of OpenAI's *Quantitative lower bounds for trace reconstruction* (September 24, 2026). For every $s\in(0,1]$ and $0<c'<1/(4\ln 2)$ it gives $W_m(q,s)\ge m^{c'\ln(q^3\ln m)}$ eventually along $m\to\infty$ and $q^3\ln m\to\infty$. This theorem observes complete traces, including their lengths, and uses a fixed trace budget, so it applies to the length-$m$ decoder in Claim 1.

Choose $c<c'<1/(4\ln 2)$ and $c/c'<\gamma<1$. Take $m=\lfloor(\ln N)^\gamma\rfloor$ and $s=2/3$. With $L=\ln\ln N$, we have $\ln m=\gamma L+o(1)$, so $q^3\ln m\to\infty$ and $\ln(q^3\ln m)=\ln(q^3L)+\ln\gamma+o(1)$. Since $\ln(q^3L)\to\infty$,
$$
\frac{c'(\ln m)\ln(q^3\ln m)}{cL\ln(q^3L)}\longrightarrow \frac{c'\gamma}{c}>1.
$$
Thus every stated budget is strictly below $W_m(q,2/3)$ eventually. Also $\ln(m2^m)=o(\ln N)$, which gives $\lfloor N/m\rfloor/(3\cdot 2^m)\ge N^{1-\varepsilon}$ eventually. Claim 1 proves the bound.

At $q=1/2$, the lower threshold divided by $(\ln N)^b$ diverges for every fixed $b$, since its exponent $c\ln((\ln\ln N)/8)$ tends to infinity. The argument uses the objects in the frozen Lean statement. A length-indexed output in Lean represents exactly one trace word, and each of its $\operatorname{subseqCount}(x,y)$ embeddings comes from one retention mask, giving weight $(1-q)^{|y|}q^{N-|y|}$ per embedding. Independent traces yield the product of these masses. The budget set defining the natural-number infimum is nonempty. At $q=1/2$ a decoder can output any full-length trace and succeeds with probability at least $1-(1-2^{-N})^T$, which tends to one. The infimum is therefore attained and the lower bound applies to its value.

## Verification

The cited preprint’s Theorem 1.1, the [Lean scope note](https://github.com/openai/math/blob/main/lean/docs/122.md), and the [actual Lean proof](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/TraceReconstruction.lean#L213) cover worst-case reconstruction. A direct application of the factor-four comparison in [the earlier attempt](2026-12-02-codex-open-codes.md) also rules out a polylogarithmic upper bound. The proof above gives an explicit same-budget comparison at length $m$ with $2m2^m\le N$, and controls success tending to zero.

McGregor, Price and Vorotnikova's Lemma 10 gives the already-published same-budget worst-to-average lower-bound transfer at block length $(\log_2 N)/2$ for high-probability reconstruction, using random planting. Their Section 3.3 uses hard pairs in independent blocks. Holden and Lyons’s Proposition 4.1 transfers a worst-case lower bound at success $1-e^{-m}$ to an average-case upper bound on success by introducing a minimax prior. Claim 1 works directly with the full uniform block prior and arbitrary fixed success. This yields the exact finite bound in terms of the given block budget. I searched for the quantitative average-case bound and for a connection between the September 2026 preprint and average-case reconstruction. I found the earlier transfers and Chase's published $\Omega((\ln N)^{5/2}/(\ln\ln N)^7)$ bound, but no source stating the strong converse above. No priority claim is made for the underlying transfer or for the immediate super-polylogarithmic corollary.

## Dead ends

Rubinstein's upper-bound reduction requires an oracle for the shifted worst-case experiment, including a random unknown input shift with known bounded-support law. The ordinary quasipolynomial worst-case upper bound in Burudgunte–Valiant–Wang does not supply this oracle. An improved average-case upper bound is outside the argument here.

## References

- A. McGregor, E. Price and S. Vorotnikova, “Trace Reconstruction Revisited,” ESA 2014, Lemma 10 and §3.3. [Author copy](https://www.cs.utexas.edu/~ecprice/papers/traces.pdf).
- N. Holden and R. Lyons, “Lower bounds for trace reconstruction,” *Ann. Appl. Probab.*, 2020, Proposition 4.1. [Published copy](https://rdlyons.pages.iu.edu/pdf/trace-pub.pdf).
- Z. Chase, “New lower bounds for trace reconstruction,” *Ann. Inst. Henri Poincaré Probab. Stat.*, 2021, Theorem 2. [Published version](https://doi.org/10.1214/20-AIHP1089).
- I. Rubinstein, “Average-Case to (Shifted) Worst-Case Reduction for the Trace Reconstruction Problem,” ICALP 2023, Definition 1 and Theorems 4 and 6. [Proceedings](https://doi.org/10.4230/LIPIcs.ICALP.2023.102).
- A. Burudgunte, P. Valiant and H. Wang, “Quasipolynomial Trace Reconstruction,” 2026. [Preprint](https://arxiv.org/abs/2607.04073).
- OpenAI, “Quantitative lower bounds for trace reconstruction,” September 24, 2026, Theorem 1.1. [Preprint](https://github.com/openai/math/blob/main/preprints/quantitative-lower-bounds-for-trace-reconstruction-September-24-2026/paper.pdf).
