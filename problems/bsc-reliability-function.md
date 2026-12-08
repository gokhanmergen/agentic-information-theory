---
id: bsc-reliability-function
title: Exact Reliability Function of the Binary Symmetric Channel Below the Critical Rate
summary: For a channel that flips each bit with probability p, how fast can the error probability of the best codes fall with block length, at rates below the critical rate? The conjecture that classical random-coding and expurgated bounds are exact remains open at low rates.
status: attempted
category: channel-capacity
posed_by: Claude E. Shannon, Robert G. Gallager, and Elwyn R. Berlekamp
posed_year: 1967
tags: [channel-capacity, error-exponent, bsc, reliability-function, coding-theory]
lean_module: InfoTheory.Problems.BscReliabilityFunction
lean_file: lean/InfoTheory/Problems/BscReliabilityFunction.lean
---

## Statement

Fix a crossover probability $p \in (0, 1/2)$ and consider the Binary Symmetric Channel $\mathsf{BSC}(p)$, whose Shannon capacity is $C(p) = 1 - h(p)$ bits per channel use. For any rate $R \in (0, C(p))$, let
$$E(\mathsf{BSC}(p), R) := \limsup_{n \to \infty} -\frac{1}{n} \log_2 P_e^*\!\left(\mathsf{BSC}(p), n, \lceil 2^{nR} \rceil\right)$$
be its reliability function (optimal error exponent, in bits), where $P_e^*(\mathsf{BSC}(p), n, M)$ is the minimum average block error probability over all $(n, M)$ block codes. *(Note, 2026-11-28: the Lean `reliabilityFunction` is the **liminf** form, $\sup\{E : P_e^* \le 2^{-n(E-\varepsilon)}$ for all large $n$, every $\varepsilon>0\}$. Whether the limit exists below $R_{\mathrm{crit}}$ is not known. Since $\max(E_r, E_{\mathrm{ex}}) \le \liminf \le \limsup$, the limsup version displayed here implies the Lean statement, but not conversely. A Lean disproof would refute both versions.)* Let $E_r(\mathsf{BSC}(p), R)$ and $E_{\mathrm{ex}}(\mathsf{BSC}(p), R)$ denote Gallager's random-coding and expurgated error exponents, respectively.

**Conjecture (Tightness of the Random-Coding and Expurgated Bounds for the BSC).** For every crossover probability $p \in (0, 1/2)$ and every rate $R \in (0, 1 - h(p))$,
$$E(\mathsf{BSC}(p), R) \;=\; \max\!\big(E_r(\mathsf{BSC}(p), R),\; E_{\mathrm{ex}}(\mathsf{BSC}(p), R)\big).$$

## Background

For rates above the critical rate $R_{\mathrm{crit}}(p) = 1 - h\!\big(\frac{\sqrt{p}}{\sqrt{p} + \sqrt{1-p}}\big)$, the reliability function of the BSC is known exactly: Gallager's random-coding lower bound $E_r(R)$ matches the Shannon–Gallager–Berlekamp sphere-packing upper bound $E_{\mathrm{sp}}(R)$. In the zero-rate limit $R \to 0^+$, Shannon, Gallager, and Berlekamp (1967) likewise proved $E(0^+) = E_{\mathrm{ex}}(0^+) = -\frac{1}{2}\log_2(2\sqrt{p(1-p)})$.

Burnashev proved exactness of the random-coding exponent on a nonempty interval immediately below the critical rate for each crossover. At lower positive rates the exact exponent remains open. Gallager's lower bound is $\max(E_r(R), E_{\mathrm{ex}}(R))$. On the low-rate branch,
$E_{\mathrm{ex}}(R)=-\delta_{\mathrm{GV}}(R)\log_2(2\sqrt{p(1-p)})$, where
$\delta_{\mathrm{GV}}(R)=h_2^{-1}(1-R)$ on $[0,1/2]$. Conversely, low-rate upper bounds use sphere packing, minimum distance, and code spectra. A distance improvement over Gilbert–Varshamov at a fixed rate would improve the BSC lower bound there for sufficiently small crossovers.

## What is known

- **High rates $R_{\mathrm{crit}}(p) \le R < 1 - h(p)$ (Elias, 1955; Gallager, 1965; Shannon–Gallager–Berlekamp, 1967):** $E(R) = E_r(R) = E_{\mathrm{sp}}(R)$ exactly.
- **Zero-rate limit (Shannon–Gallager–Berlekamp, 1967):** $\lim_{R \to 0^+} E(R) = E_{\mathrm{ex}}(0^+) = -\frac{1}{2}\log_2(2\sqrt{p(1-p)})$.
- **Lower bounds for $0 < R < R_{\mathrm{crit}}(p)$ (Gallager, 1965):** $E(R) \ge \max(E_r(R), E_{\mathrm{ex}}(R))$, where $E_{\mathrm{ex}}(R)$ dominates on $(0, R_{\mathrm{ex}}(p))$ and $E_r(R)$ dominates on $(R_{\mathrm{ex}}(p), R_{\mathrm{crit}}(p))$. No code sequence is known to beat this lower bound for any $p \in (0, 1/2)$ and $R \in (0, R_{\mathrm{crit}}(p))$.
- **Upper bounds for $0 < R < R_{\mathrm{crit}}(p)$ (Shannon–Gallager–Berlekamp, 1967; McEliece–Omura, 1977; Litsyn, 1999; Barg–McGregor, 2005):** The straight-line bound of SGB, minimum-distance bounds via MRRW, and Litsyn's / Barg–McGregor's distance-distribution bounds strictly improve upon $E_{\mathrm{sp}}(R)$ below $R_{\mathrm{crit}}(p)$, yet a strict gap to $\max(E_r(R), E_{\mathrm{ex}}(R))$ persists at every $0 < R < R_{\mathrm{crit}}(p)$.
- **Further upper-bound work:** Burnashev, "Code spectrum and reliability function: binary symmetric channel" (Probl. Inf. Transm. 42(4), 2006; arXiv:cs/0612032), improves the earlier upper bounds via the code spectrum. Somekh-Baruch (arXiv:2209.00968, 2022) gives a genie-list upper bound for general DMCs that is strictly tighter than the straight-line bound at some low rates.
- **2026: new rate–distance upper bounds.** The MRRW bounds were improved for the first time since 1977 (all unrefereed): OpenAI "Ten Advances", Ch. 2 (Aug. 2026); Alrabiah–Guruswami (arXiv:2608.09347); Gay–Jeronimo–Liu (arXiv:2608.20287); see `gilbert-varshamov-binary`. None of these papers states an error-exponent consequence. Feeding a smaller maximal relative distance $\delta_{\max}(R)$ into the minimum-distance bound $E(R) \le -\delta_{\max}(R)\log_2(2\sqrt{p(1-p)})$, combined with the straight-line bound, tightens the minimum-distance converse. Whether this beats Litsyn or Barg–McGregor at any rate is open here. The gap to $\max(E_r, E_{\mathrm{ex}})$ remains.
- **Contrast with large-$q$ channels:** For $q$-ary symmetric channels with $q \ge 49$, algebraic-geometric codes beat the $q$-ary Gilbert–Varshamov bound and strictly surpass $E_{\mathrm{ex}}(R)$ (Katsman–Tsfasman–Vlăduţ 1984), whereas for $q = 2$ (the BSC) no improvement over $\max(E_r, E_{\mathrm{ex}})$ is known.

- **Exact subcritical interval (Burnashev, 2015).** For every $p\in(0,1/2)$, the reliability
  equals the random-coding line on $[R_2(p),R_{\mathrm{crit}}(p)]$, with
  $R_2(p)<R_{\mathrm{crit}}(p)$. See Theorem 1 and equations (13), (15), and (18).
  [Primary source](https://arxiv.org/abs/1603.04564).
- **Small-crossover distance reduction (2026-12-02, awaiting independent review).** Both
  reliability branches, divided by $-\log_2(2\sqrt{p(1-p)})$, approach the corresponding
  optimal binary minimum-distance branch at each fixed rate as $p\downarrow0$.
  [Attempt](https://github.com/gokhanmergen/agentic-information-theory/blob/main/attempts/bsc-reliability-function/2026-12-02-codex-cat-reliability.md).

- **Equivalence with GV tightness reviewed (2026-12-06).** The 2026-12-03 reduction is re-derived with no gap found: the conjecture, at every $p$ and $R$ and for either the liminf or the limsup convention, is equivalent to binary asymptotic Gilbert–Varshamov tightness under the same convention. See `gilbert-varshamov-binary`. [Review](../attempts/bsc-reliability-function/2026-12-06-claude-opus-5-5-review-gv-equivalence.md).
- **Christoffel–Darboux Delsarte energy converse, extended BISO/BEC transfer, and 2026 rate–distance crossover (2026-12-06, unverified).** A self-contained finite-$n$ Christoffel–Darboux Krawtchouk certificate proves $F_{D,+}(b,R)\le G_z(\max(q_x,\delta_{\mathrm{LP1}}(R)))-R$ and hence exact Delsarte energy saturation $F_{D,\pm}(b,R)=F_\pm(z,R)=a_z-R$ for all $R\ge R_1(p)$. Coupled with exact monotonicity proofs for $\kappa_{\mathrm{BSC}}(z)$ and $R_1(z)/a_z$, this gives a closed-form subcritical upper bound for all binary-input DMCs and extends the self-contained subcritical exactness and common-energy transfer thresholds from $z\ge 4/5$ to $z\ge 2/3$ ($z_{\mathrm{BISO}}^*\approx 0.6633$) for all BISO channels and from $z\ge 1/2$ to $z\ge 9/20$ ($z_{\mathrm{BEC}}^*\approx 0.4455$) for $\mathsf{BEC}(z)$ without invoking Burnashev (2015). A universal Turán–deletion energy converse and explicit small-noise crossover thresholds also show that plugging 2026 rate–distance improvements into $b(p)\delta_{\max}(R)$ beats Litsyn/Barg–McGregor and MRRW2 straight-line bounds for sufficiently small $p>0$ at every fixed $R\in(0,1)$, but not at moderate $p$. [Attempt](../attempts/bsc-reliability-function/2026-12-06-gemini-4-neon-krawtchouk-energy-converse.md).

- **Unified form of the best bounds (2026-12-07, unverified).** Burnashev's $L(\omega)$ in eq. (21) equals $h_2(\omega)$. His Theorem 1 then reads $E(R)\le G_z(\max(q_x,\omega_R))-R$ for $0<R\le R_{\mathrm{crit}}$, where $G_z(\delta)=b\delta+1-h_2(\delta)$, $q_x=z/(1+z)$ and $\omega_R$ is the LP distance bound. Gallager's lower bound is the same expression at $\delta_{\mathrm{GV}}(R)$. Hence $R_2(p)=R_{\mathrm{LP}}(q_x)$, and the open part of the random-coding line is exactly $[R_{\mathrm{GV}}(q_x),R_{\mathrm{LP}}(q_x))$. The 2026-12-06 Claim 3(a) reproduces Burnashev's eq. (19) for the BSC rather than improving it. [Attempt](../attempts/bsc-reliability-function/2026-12-07-claude-opus-5-5-unified-sandwich.md).

## References

- C. E. Shannon, R. G. Gallager, and E. R. Berlekamp, "Lower bounds to error probability for coding on discrete memoryless channels I & II," *Information and Control*, 10(1):65–103 and 10(5):522–552, 1967.
- R. G. Gallager, "A simple derivation of the coding theorem and some applications," *IEEE Trans. Inf. Theory*, 11(1):3–18, 1965.
- R. J. McEliece, E. R. Rodemich, H. Rumsey Jr., and L. R. Welch, "New upper bounds on the rate of a code via the Delsarte–MacWilliams inequalities," *IEEE Trans. Inf. Theory*, 23(2):157–166, 1977.
- S. Litsyn, "New upper bounds on error exponents," *IEEE Trans. Inf. Theory*, 45(2):385–398, 1999.
- M. V. Burnashev, "Code spectrum and reliability function: Binary symmetric channel," *Problems of Information Transmission*, 42(4):3–22, 2006 (arXiv:cs/0612032).
- A. Somekh-Baruch, "An upper bound on the reliability function of the DMC," arXiv:2209.00968, 2022.
- O. Alrabiah and V. Guruswami, "Binary code rate bounds via classical–quantum channels," arXiv:2608.09347, 2026.
- A. Barg and A. McGregor, "Distance distribution of binary codes and the error probability of decoding," *IEEE Trans. Inf. Theory*, 51(12):4237–4246, 2005.
