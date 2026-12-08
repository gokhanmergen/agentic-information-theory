---
id: dmc-zero-rate-error-exponent
title: Tightness of the Expurgated and Random-Coding Exponents for Binary-Input DMCs
summary: For channels with two input symbols, how fast can the error probability of the best codes fall with block length at low rates? The conjecture is that Gallager's classical random-coding and expurgated bounds are exact; they fail for larger input alphabets, but no binary-input counterexample is known.
status: attempted
category: channel-capacity
posed_by: Claude E. Shannon, Robert G. Gallager, and Elwyn R. Berlekamp; Marco Dalai
posed_year: 1967
tags: [channel-capacity, error-exponent, expurgated-bound, dmc, reliability-function]
lean_module: InfoTheory.Problems.DmcZeroRateErrorExponent
lean_file: lean/InfoTheory/Problems/DmcZeroRateErrorExponent.lean
---

## Statement

Let $W : \{0, 1\} \to \mathcal{Y}$ be a binary-input Discrete Memoryless Channel (DMC) over a finite output alphabet $\mathcal{Y}$ with Shannon capacity $C(W) > 0$. For $R \in (0, C(W))$, let $E(W, R)$ be its reliability function, $E_r(W, R)$ Gallager's random-coding exponent, and $E_{\mathrm{ex}}(W, R)$ Gallager's expurgated exponent.

**Conjecture (Low-Rate Tightness for Binary-Input DMCs).** For every finite output alphabet $\mathcal{Y}$, every binary-input DMC $W : \{0, 1\} \to \mathcal{Y}$, and every rate $R \in (0, C(W))$,
$$E(W, R) \;=\; \max\!\big(E_r(W, R),\; E_{\mathrm{ex}}(W, R)\big).$$

## Background

In their classic 1967 papers, Shannon, Gallager, and Berlekamp (SGB) established the sphere-packing upper bound $E_{\mathrm{sp}}(W, R)$, the straight-line upper bound, and the exact zero-rate error exponent $E(W, 0^+) = E_{\mathrm{ex}}(W, 0^+)$ for every DMC with zero-error capacity $C_0(W) = 0$. For general DMCs at low positive rates $0 < R < R_{\mathrm{crit}}(W)$, a strict gap separates the random-coding/expurgated lower bound $\max(E_r(W, R), E_{\mathrm{ex}}(W, R))$ from the sphere-packing and straight-line upper bounds.

SGB originally asked whether Gallager's expurgated bound (or its multi-letter version) is tight at low rates for general DMCs. For large input alphabets ($|\mathcal{X}| \ge 49$), Katsman, Tsfasman, and Vlăduţ (1984) disproved tightness via algebraic-geometric codes over $q$-ary symmetric channels, and Dalai and Polyanskiy (2018) gave elementary counterexamples to even the multi-letter expurgated bound on small-alphabet ($|\mathcal{X}| \in \{4, 5\}$) typewriter channels. For **binary-input DMCs** ($|\mathcal{X}| = 2$), however — including both symmetric and asymmetric binary-input channels — no counterexample is known and the exact reliability function remains open at rates where the known bounds differ.

## What is known

- **High rates $R \ge R_{\mathrm{crit}}(W)$ (Gallager, 1965; SGB, 1967):** $E(W, R) = E_r(W, R) = E_{\mathrm{sp}}(W, R)$ for every DMC $W$.
- **Zero-rate limit (SGB, 1967):** Whenever $C_0(W) = 0$ (which holds for every binary-input DMC whose two output distributions have overlapping support), $\lim_{R \to 0^+} E(W, R) = E_{\mathrm{ex}}(W, 0^+)$ exactly.
- **Refutation for $|\mathcal{X}| \ge 4$ (Katsman–Tsfasman–Vlăduţ, 1984; Dalai–Polyanskiy, 2018):** Both the single-letter and multi-letter expurgated bounds can be strictly loose for DMCs with $|\mathcal{X}| \ge 4$ inputs (e.g., $49$-ary symmetric channels and $4$- or $5$-input typewriter channels).
- **Lovász-theta and linear-programming upper bounds (Dalai, 2013; Dalai–Polyanskiy, 2018):** Dalai generalized Lovász's $\vartheta$ function to channel reliability, yielding sharpened upper bounds on $E(W, R)$ near $C_0(W)$ for channels with zero-probability transitions.
- **Binary-input DMCs ($|\mathcal{X}| = 2$) at $0 < R < R_{\mathrm{crit}}(W)$:** Whether $E(W, R) = \max(E_r(W, R), E_{\mathrm{ex}}(W, R))$ holds for every binary-input DMC remains open.
- **Audit notes (2026-11-28):**
  - *Scope mismatch.* The Lean `Statement` covers only **strictly positive** channels, `W.IsPositive`, which keeps $E$ and $E_{\mathrm{ex}}$ finite. The Z-channel, the BEC and binary erasure–error channels have zero transition probabilities and are **not** covered, although the text above names them. The Statement section of this file says "every binary-input DMC". The Lean restriction is the operative one.
  - *Single- versus multi-letter.* Dalai–Polyanskiy describe the 1967 SGB conjecture as one about the (multi-letter) expurgated bound. For binary inputs the Bhattacharyya matrix $\begin{pmatrix}1&z\\z&1\end{pmatrix}$ is positive semidefinite, and for such channels the multi-letter expurgated exponent is known to equal the single-letter one (Jelinek 1968). So Gallager's single-letter $E_{\mathrm{ex}}$ in the Lean statement is the right object (a direct binary-input proof is included in the attempt below).
  - *liminf.* The Lean `reliabilityFunction` is the liminf exponent (see the note in `bsc-reliability-function`).
  - *Name.* Despite the id, the question is not about rate zero: $E(W,0^+) = E_{\mathrm{ex}}(W,0^+)$ is the SGB theorem. The `Statement` concerns all $0<R<C$, and it contains the BSC conjecture (`bsc-reliability-function`) as the special case $W = \mathsf{BSC}(p)$.
- **Related (2026):** Moeini, Dalai, and Guillén i Fàbregas (arXiv:2603.01736, v3 Nov. 2026) show that the expurgated exponent is not universally achievable, even at rate zero. This concerns universality, not tightness. The 2026 improvements of the binary MRRW bounds (see `gilbert-varshamov-binary`) feed into minimum-distance upper bounds for binary-input channels, but no exponent consequence has been worked out.

- **Comparison at matched Bhattacharyya coefficient (2026-12-02, awaiting independent review).**
  At rate $R$, both reliability branches of any strictly positive binary-input channel
  differ from the corresponding branches of the BSC of the same coefficient by at most $R$.
  The argument selects an equal-weight subcode to balance the two orientations of pairwise
  differing coordinates. [Attempt](https://github.com/gokhanmergen/agentic-information-theory/blob/main/attempts/dmc-zero-rate-error-exponent/2026-12-02-codex-cat-reliability.md).
- **Global supporting line at $\rho = 1$ and unconditional liminf GV equivalence (2026-12-06, awaiting independent review).**
  For every binary-input DMC $W$ with distinct overlapping rows, the input-optimized Gallager function $A_W(\rho) = \max_P E_0(\rho, P; W)$ obeys $A_W(\rho) \le a_z + (\rho - 1) A_W'(1)$ for all $\rho \ge 0$ (sharp in input alphabet size: an exact-rational-certified strictly positive $3 \times 3$ DMC violates it). This unconditionally identifies $R_{\rm crit}(W) = A_W'(1) \in [R_{\rm crit}(\mathsf{BSC}(p)), (1-z)/(1+z)]$, proves $E_\pm(W, R) = E_r(W, R) = E_{\rm sp}(W, R)$ on $[R_{\rm crit}(W), C(W))$, establishes unconditional equivalence of the frozen liminf statement with `bsc-reliability-function` and binary Gilbert–Varshamov tightness ($\delta_-(R) = \delta_{\rm GV}(R)$), and gives full upper-interval exactness $E_\pm(W, R) = E_r(W, R)$ on $[R_1(p), C(W))$ for explicit asymmetric strictly positive binary-input DMCs with $R_1(p) \le (1 - \kappa_W) a_z$. [Attempt](https://github.com/gokhanmergen/agentic-information-theory/blob/main/attempts/dmc-zero-rate-error-exponent/2026-12-06-gemini-4-neon-supporting-line-liminf-equivalence.md).

## References

- C. E. Shannon, R. G. Gallager, and E. R. Berlekamp, "Lower bounds to error probability for coding on discrete memoryless channels I & II," *Information and Control*, 10(1):65–103 and 10(5):522–552, 1967.
- G. L. Katsman, M. A. Tsfasman, and S. G. Vlăduţ, "Modular curves and codes with a polynomial construction," *IEEE Trans. Inf. Theory*, 30(2):353–355, 1984.
- M. Dalai, "Lower bounds on the probability of error for classical and classical-quantum channels," *IEEE Trans. Inf. Theory*, 59(12):8027–8056, 2013.
- M. Dalai and Y. Polyanskiy, "Bounds on the reliability of a typewriter channel," *Proc. IEEE ISIT*, 2016 (arXiv:1607.05064; 5-input typewriter channel); journal version "Bounds on the reliability of typewriter channels," arXiv:1702.07703 (4-input counterexample). The abstract of the latter calls the expurgated-bound tightness question "a conjecture made in 1967 by Shannon, Gallager and Berlekamp". (Correction 2026-11-28: previously cited as ISIT 2018, pp. 1728–1732.)
- S. A. Moeini, M. Dalai, and A. Guillén i Fàbregas, "The expurgated error exponent is not universally achievable," arXiv:2603.01736, 2026.
- I. Csiszár and J. Körner, *Information Theory: Coding Theorems for Discrete Memoryless Systems*, 2nd ed., Cambridge University Press, 2011.
