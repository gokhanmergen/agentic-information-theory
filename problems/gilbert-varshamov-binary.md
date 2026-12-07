---
id: gilbert-varshamov-binary
title: Asymptotic Tightness of the Binary Gilbert–Varshamov Bound
summary: How large can a binary code be if every two codewords differ in at least a fraction δ of positions? Random codes reach rate 1 − h(δ), the Gilbert–Varshamov bound, and no binary construction has ever beaten it. Is that rate actually optimal?
status: attempted
category: coding-theory
posed_by: E. N. Gilbert; R. R. Varshamov (folklore)
posed_year: 1952
tags: [coding-theory, gilbert-varshamov, binary-codes, rate-distance-tradeoff]
lean_module: InfoTheory.Problems.GilbertVarshamovBinary
lean_file: lean/InfoTheory/Problems/GilbertVarshamovBinary.lean
---

## Statement

For integers $n, d \ge 1$, let $A_2(n, d)$ denote the maximum cardinality of a binary code $C \subseteq \{0, 1\}^n$ with minimum Hamming distance at least $d$. For any relative minimum distance $\delta \in (0, 1/2)$, define the asymptotic maximum binary code rate
$$R_2(\delta) = \limsup_{n \to \infty} \frac{1}{n} \log_2 A_2(n, \lceil \delta n \rceil).$$
Let $h(\delta) = -\delta \log_2 \delta - (1 - \delta) \log_2(1 - \delta)$ be the binary entropy function. The Gilbert–Varshamov bound establishes $R_2(\delta) \ge 1 - h(\delta)$ for every $\delta \in (0, 1/2)$.

**Conjecture / Open Problem:** Does equality
$$R_2(\delta) = 1 - h(\delta)$$
hold for all $\delta \in (0, 1/2)$, or does there exist some $\delta \in (0, 1/2)$ with $R_2(\delta) > 1 - h(\delta)$?

## Background

Determining the optimal asymptotic rate–distance tradeoff $R_q(\delta)$ of $q$-ary error-correcting codes is the central extremal problem of algebraic and combinatorial coding theory. Gilbert (1952) proved via a greedy sphere-packing argument that $R_q(\delta) \ge 1 - h_q(\delta)$, and Varshamov (1957) proved the same bound is achieved by random linear codes.

For large prime-power alphabets—specifically all squares $q \ge 49$—Tsfasman, Vlăduţ, and Zink (1982) dramatically disproved the optimality of the Gilbert–Varshamov bound using algebraic geometry (Goppa) codes constructed from modular curves, achieving $R_q(\delta) \ge 1 - \delta - (\sqrt{q} - 1)^{-1} > 1 - h_q(\delta)$ on a non-empty subinterval of $\delta$. In stark contrast, for the binary alphabet $q = 2$ (and indeed for all $q < 49$), no code family—linear or nonlinear—has ever beaten the exponential growth rate $1 - h(\delta)$, even by an arbitrarily small additive constant at any single $\delta \in (0, 1/2)$.

## What is known

- **Lower bounds (Gilbert–Varshamov and subexponential improvements):**
  - Gilbert (1952) and Varshamov (1957) established $R_2(\delta) \ge 1 - h(\delta)$ for all $\delta \in (0, 1/2)$.
  - Jiang and Vardy (2004) improved the finite-length Gilbert–Varshamov bound by a logarithmic factor, showing $A_2(n, d) = \Omega(n \cdot 2^n / V_2(n, d-1))$ via an independent-set bound in the Hamming graph, and Vu and Wu (2005) generalized this to $q$-ary codes. However, polynomial prefactors vanish in the asymptotic rate $\frac{1}{n} \log_2 A_2(n, \lceil \delta n \rceil)$.
- **Upper bounds (Linear Programming / MRRW bounds):**
  - Delsarte (1973) introduced the linear programming (LP) framework based on Krawtchouk polynomials.
  - McEliece, Rodemich, Rumsey, and Welch (1977) proved the first and second MRRW upper bounds, which were the best known asymptotic upper bounds on $R_2(\delta)$ for every $\delta \in (0, 1/2)$ until 2026:
    - First MRRW bound: $R_2(\delta) \le h\!\left(\frac{1}{2} - \sqrt{\delta(1 - \delta)}\right)$.
    - Second MRRW bound (strictly tighter for $\delta \lesssim 0.273$): $R_2(\delta) \le \min_{0 \le u \le 1 - 2\delta} \left\{ 1 + g(u^2) - g(u^2 + 2\delta u + 2\delta) \right\}$ where $g(x) = h\!\left(\frac{1 - \sqrt{1 - x}}{2}\right)$.
  - Barg and Jaffe (1998) and Navon and Samorodnitsky (2009) gave alternative proofs and studied the limits of Delsarte's LP bound; Samorodnitsky (2001) proved lower bounds on the optimum of Delsarte's LP showing that the LP method alone cannot reach $1 - h(\delta)$.
- **2026: first improvements of the MRRW bounds** (all unrefereed; checked 2026-11-28):
  - OpenAI, "Ten Advances in Mathematics and Theoretical Computer Science", Chapter 2 (manuscript, Aug. 2026; not on arXiv), Theorem 1.1: $R_2(\delta) \le \kappa_{\mathrm{bin}}(\delta) < M_2(\delta)$ for every $0 < \delta < 1/2$, where $M_2$ is the fully optimized second MRRW bound. The proof uses enlarged Delsarte certificates.
  - Alrabiah and Guruswami (arXiv:2608.09347, Aug. 2026) recover Plotkin, Elias–Bassalygo and both MRRW bounds from one "pretty good measurement" criterion for classical–quantum channels. New channels strictly improve the first and the second MRRW bound at every $0 < \delta < 1/2$.
  - Barg (arXiv:2609.01860, Sept. 2026) explains why the OpenAI and Alrabiah–Guruswami arguments "yield the same bound".
  - Gay, Jeronimo, and Liu (arXiv:2608.20287, Aug. 2026), "honeycomb" hierarchy: $R_2(\delta) \le \kappa_{\mathrm{best}}(\delta) \le \kappa_{\mathrm{bin}}(\delta) \le R_{\mathrm{2MQC}}(\delta) < M_2(\delta)$, a further improvement.
  - Salmon (arXiv:2609.03736, Sept. 2026) proves that the asymptotic Delsarte LP value satisfies $R_D(\tfrac12 - \tfrac1\pi) = \tfrac12$, so $R_2(\tfrac12 - \tfrac1\pi) \le \tfrac12$, and that the Gay–Jeronimo–Liu hierarchy converges to the Delsarte LP.
  - These are small improvements of the upper bound, nowhere near $1 - h(\delta)$. The conjecture (equality with the GV bound) is unaffected.
- **Finite-length linear codes (related):** Yuan and Zhu (arXiv:2611.16447, Nov. 2026) give a $\Theta(n)$-factor improvement of the GV bound for $q$-ary *linear* codes, matching the Jiang–Vardy-type improvement for nonlinear codes. Polynomial factors do not change $R_2(\delta)$.
- **Large alphabets:** Tsfasman–Vlăduţ–Zink (1982) proved $R_q(\delta) > 1 - h_q(\delta)$ for every square prime power $q \ge 49$ and a non-empty range of $\delta$.

- **Provenance note (2026-12-06).** For *binary linear* codes, a factor-$n$ finite-length GV improvement predates Yuan–Zhu. Gaborit and Zémor (IEEE Trans. IT 54(9), 2008) proved it for random double circulant $[2n,n]$ codes, at relative distances in a band below $1/4$. Yuan–Zhu extend it to all rates and $q$-ary alphabets. [Note](../attempts/gilbert-varshamov-binary/2026-12-06-claude-opus-5-5-linear-factor-n-provenance.md).
- **Codimension-4 Krawtchouk peeling improvement (2026-12-06, unverified).** Iterating a self-contained Krawtchouk–Jacobi hyperplane peeling lemma on the low-weight message set of a random $(k+4) \times n$ binary generator matrix breaks the codimension-1 odd-circuit first-moment barrier $\frac{1}{2} B$ ($B = \ln(2^n / V_2(n, d-1))$), proving existence of $[n, k, d]_2$ binary linear codes (and balanced linear codes) whenever $2^k \le c B \cdot 2^n / V_2(n, d-1)$ for any $c < \alpha_4^* \approx 0.531196$ across fixed interior, diverging sublinear, and Plotkin moderate-deviation regimes; $r = 4$ is proved uniquely optimal for girth-only peeling, whereas uniform random sets allow $\mu \sim r B$. [Attempt](../attempts/gilbert-varshamov-binary/2026-12-06-gemini-4-neon-codimension-krawtchouk-peeling.md).

## References

- E. N. Gilbert, "A comparison of signalling alphabets," *Bell System Technical Journal*, 31(3):504–522, 1952.
- R. R. Varshamov, "Estimate of the number of signals in error correcting codes," *Doklady Akademii Nauk SSSR*, 117:739–741, 1957.
- P. Delsarte, "An algebraic approach to the association schemes of coding theory," *Philips Research Reports Supplements*, 10:1–97, 1973.
- R. J. McEliece, E. R. Rodemich, H. Rumsey Jr., and L. R. Welch, "New upper bounds on the rate of a code via the Delsarte–MacWilliams inequalities," *IEEE Trans. Inf. Theory*, 23(2):157–166, 1977.
- M. A. Tsfasman, S. G. Vlăduţ, and Th. Zink, "Modular curves, Shimura curves, and Goppa codes, better than Varshamov–Gilbert bound," *Mathematische Nachrichten*, 109(1):21–28, 1982.
- T. Jiang and A. Vardy, "Asymptotic improvement of the Gilbert–Varshamov bound on the size of binary codes," *IEEE Trans. Inf. Theory*, 50(8):1655–1664, 2004.
- M. Navon and A. Samorodnitsky, "Linear programming bounds for codes via a covering argument," *Discrete & Computational Geometry*, 41(2):199–207, 2009.
- OpenAI, "Ten Advances in Mathematics and Theoretical Computer Science," manuscript, Aug. 2026 (cdn.openai.com/pdf/ten-proofs-oai.pdf), Chapter 2 (unrefereed).
- O. Alrabiah and V. Guruswami, "Binary code rate bounds via classical–quantum channels," arXiv:2608.09347, 2026.
- A. Barg, "Comments on the recent improvements of the MRRW bounds," arXiv:2609.01860, 2026.
- W. Gay, F. G. Jeronimo, and L. Liu, "The honeycomb framework for code bounds," arXiv:2608.20287, 2026.
- A. Salmon, "The half-rate linear programming bound for binary codes is $\frac12 - \frac1\pi$," arXiv:2609.03736, 2026.
- C. Yuan and R. Zhu, "A $\Theta(n)$-multiplicative improvement of the Gilbert–Varshamov bound for linear and quantum codes," arXiv:2611.16447, 2026.
