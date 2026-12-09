---
id: correlated-sources-over-bc
title: Lossless Transmission of Correlated Sources over a Broadcast Channel
summary: A single transmitter observes a pair of correlated sources and sends them over a two-receiver discrete memoryless broadcast channel so each receiver recovers its designated source without loss. No single-letter or computable necessary and sufficient condition for transmissibility is known.
status: attempted
category: network-info-theory
posed_by: Te Sun Han and Max H. M. Costa
posed_year: 1987
tags: [network-information-theory, broadcast-channel, joint-source-channel-coding, correlated-sources, single-letter-characterization, computability]
lean_module: InfoTheory.Problems.CorrelatedSourcesOverBc
lean_file: lean/InfoTheory/Problems/CorrelatedSourcesOverBc.lean
---

## Statement

Let $(U, V) \sim P_{UV}$ be a finite-alphabet two-component discrete memoryless source (2-DMS), and
let $W(y_1, y_2 \mid x)$ be a finite-alphabet two-receiver discrete memoryless broadcast channel
(DMBC). A single transmitter observes $(U^k, V^k)$ and maps it to $n$ channel inputs $X^n$. Receiver
1 observes $Y_1^n$ and must reconstruct $U^k$, while receiver 2 observes $Y_2^n$ and must reconstruct
$V^k$, with vanishing joint block error probability $\Pr(\hat{U}^k \neq U^k \lor \hat{V}^k \neq V^k) \to 0$.
With $k = n$, the source $P_{UV}$ is *transmissible* over $W$ if such codes exist with error
probability tending to $0$.

**Informal problem.** Find a computable single-letter necessary and sufficient condition for
$P_{UV}$ to be losslessly transmissible over a general two-receiver DMBC $W$.

**Formal statement (Lean proxy).** Mirroring `correlated-sources-over-mac`, let codes transmit
$\lfloor \rho n \rfloor$ source pairs in $n$ channel uses, and define the optimal source–channel
rate
$$\rho_{\mathrm{BC}}^*(P_{UV}, W) = \sup \{ \rho \ge 0 : P_{UV} \text{ is losslessly transmissible over } W \text{ at ratio } \rho \}.$$
*Is $\rho_{\mathrm{BC}}^*(P_{UV}, W)$ algorithmically computable from rational descriptions of
$P_{UV}$ and $W$?* Precisely: does there exist a halting Turing machine that, given integer weights
for a non-degenerate rational source $P_{UV}$ (not concentrated on a single pair, so $H(U, V) > 0$
and $\rho_{\mathrm{BC}}^* < \infty$), integer weights for a rational DMBC $W$ (with nonempty input
alphabet), and a query $(p, q, \mathrm{prec})$, outputs `true` whenever
$\rho_{\mathrm{BC}}^* \le p/q - 1/\mathrm{prec}$ and `false` whenever
$\rho_{\mathrm{BC}}^* \ge p/q + 1/\mathrm{prec}$?

## Background

In Section 14.10 of *Elements of Information Theory* (Cover & Thomas, 1991, p. 449), the failure of
source–channel separation in networks is highlighted through two twin problems: transmitting
correlated sources over a multiple-access channel (Cover–El Gamal–Salehi 1980, tracked in
`correlated-sources-over-mac`) and transmitting correlated sources over a broadcast channel
(Han–Costa 1987).

Han and Costa (1987) combined Marton's broadcast channel coding with source correlation structure to
propose a single-letter sufficient condition for transmitting $(U, V)$ over a DMBC $W$. Unlike
sending independent messages over a broadcast channel (where the common message is explicitly
isolated), correlated sources share arbitrary statistical dependence that need not decompose into
an exact Gács–Körner common part plus independent private parts.

## What is known

- **Sufficient conditions and correction.** Han and Costa (1987) proposed a Marton-type
  single-letter achievable condition using the Gács–Körner–Witsenhausen common part of $(U, V)$.
  Kramer and Nair (2009) identified and corrected a missing inequality in Han and Costa's original
  region. Minero, Lim, and Kim (2015) gave a simplified hybrid/joint-typicality coding scheme that
  avoids explicitly extracting the Gács–Körner common part.
- **Outer bounds.** Cooperative and single-user cut-set necessary conditions require
  $H(U) \le \max_{p(x)} I(X; Y_1)$, $H(V) \le \max_{p(x)} I(X; Y_2)$, and
  $H(U, V) \le \max_{p(x)} I(X; Y_1, Y_2)$ at $\rho = 1$. Gohari and Anantharam (2014) derived
  tighter single-letter outer bounds extending Nair–El Gamal-style broadcast outer bounds, which do
  not match the Han–Costa / Kramer–Nair inner bound in general.
- **Solved special cases.** Necessary and sufficient conditions are known for degraded message/source
  sets (e.g., receiver 1 recovers $(U, V)$ and receiver 2 recovers $V$, where Körner–Marton 1977
  applies), for physically degraded broadcast channels with matching source-degradedness or certain
  symmetric binary models (Bross–Lapidoth–Tinguely 2010 for bivariate Gaussian sources over Gaussian
  BCs), and when $U$ and $V$ are independent (reducing to the general DMBC capacity region
  `broadcast-channel`).
- **Status.** Determining tight necessary and sufficient conditions — or even deciding algorithmic
  computability of $\rho_{\mathrm{BC}}^*(P_{UV}, W)$ — remains open for general discrete memoryless
  broadcast channels and general correlated sources (El Gamal & Kim 2011, Ch. 14).

- **Noisy separation gap reviewed (2026-12-06).** The 2026-12-03 rational noisy broadcast instance (ratio 1 jointly, at most $977/1026$ with Gray–Wyner separation) was re-derived and its exact arithmetic checked. Its key DSBS inequality $I(U;A|V)+I(V;A|U)\ge\frac13I(U;A)$ is nearly tight (0.342 numerically). [Review](../attempts/correlated-sources-over-bc/2026-12-06-claude-opus-5-5-review-separation-gap.md).
- **Exact worst-case Gray–Wyner separation constant (2026-12-06).** Over all finite-alphabet 2-DMSs $P_{UV}$ and two-receiver DMBCs $W$, $\inf_{P_{UV}, W} \rho_{\mathrm{sep}}(P_{UV}, W)/\rho_{\mathrm{BC}}^*(P_{UV}, W) = (3 - \sqrt{2})/2 \approx 0.7929$ (reciprocal $(6 + 2\sqrt{2})/7 \approx 1.2612$), with exact equal-marginal curve $\max(t/2, (t^2 - 4t + 7)/4)$ for $t = H(U,V)/H(U) \in [1, 2]$. Lower bound holds already with trivial Gray–Wyner splits $W_s \in \{\emptyset, U, V\}$ via two-phase joint common-message extraction; matching upper bounds are proved across all $t \in (1, 2)$ via random bipartite graph channels and explicitly at $t = 3/2$ via projective planes $\mathrm{PG}(2, q)$ (asymptotic ratio $13/16 = 0.8125$, already $\le 0.8680$ at $q = 128$). [Attempt](../attempts/correlated-sources-over-bc/2026-12-06-gemini-4-neon-exact-separation-constant.md).
- **Near-more-capable sandwich (2026-12-08).** On more-capable BCs the exact admissible region is Kramer–Liang–Shamai (ITA 2009, Thm. 4): layered separation (common $V$, private $U|V$) is optimal. For every DMBC, $\Gamma_0\le\rho_{\mathrm{sep}}\le\rho_{\mathrm{BC}}^*\le\Gamma_0+\Delta(W)/H(U,V)$, where $\Gamma_0$ is the computable single-letter superposition ratio and $\Delta(W)$ is a total-variation/Fano defect of the receiver marginals from the nearest more-capable pair (zero on that class). So separation loses at most $\Delta/H(U,V)$, and $\rho^*$ is computable to additive error $\Delta/H(U,V)$. [Attempt](../attempts/correlated-sources-over-bc/2026-12-08-claude-opus-5-5-near-more-capable.md).

## References

- T. S. Han and M. H. M. Costa, "Broadcast channels with arbitrarily correlated sources," *IEEE
  Trans. Inf. Theory*, vol. 33, no. 5, pp. 641–650, 1987.
- T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 1st ed., Wiley, 1991, §14.10,
  p. 449.
- G. Kramer and C. Nair, "Comments on 'Broadcast channels with arbitrarily correlated sources'," in
  *Proc. IEEE Int. Symp. Inf. Theory (ISIT)*, pp. 2777–2779, 2009 (arXiv:0903.5262).
- S. I. Bross, A. Lapidoth, and S. Tinguely, "Broadcasting correlated Gaussians," *IEEE Trans. Inf.
  Theory*, vol. 56, no. 7, pp. 3057–3068, 2010.
- A. Gohari and V. Anantharam, "Infeasibility proof and information state in network information
  theory," *IEEE Trans. Inf. Theory*, vol. 60, no. 10, pp. 5992–6004, 2014.
- P. Minero, S. H. Lim, and Y.-H. Kim, "A unified approach to hybrid coding," *IEEE Trans. Inf.
  Theory*, vol. 61, no. 4, pp. 1509–1523, 2015.
- A. El Gamal and Y.-H. Kim, *Network Information Theory*, Cambridge Univ. Press, 2011, Ch. 14.
