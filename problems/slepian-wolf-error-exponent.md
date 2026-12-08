---
id: slepian-wolf-error-exponent
title: Error Exponent of Slepian–Wolf Distributed Source Coding
summary: Two encoders separately compress correlated memoryless sources for a joint decoder. While the Slepian-Wolf achievable rate region is completely known, determining the optimal exponential decay rate of the decoding error probability across all rate pairs below the alphabet logarithms remains open.
status: attempted
category: source-coding
posed_by: Robert G. Gallager; Imre Csiszár, János Körner, and Katalin Marton
posed_year: 1976
tags: [source-coding, slepian-wolf, distributed-source-coding, error-exponent, reliability-function, computability]
lean_module: InfoTheory.Problems.SlepianWolfErrorExponent
lean_file: lean/InfoTheory/Problems/SlepianWolfErrorExponent.lean
---

## Statement

Let $P$ be a discrete memoryless correlated source on a finite product alphabet
$\mathcal{X} \times \mathcal{Y}$ with strictly positive joint distribution $P(x, y) > 0$ for all
$(x, y) \in \mathcal{X} \times \mathcal{Y}$ and $|\mathcal{X}|, |\mathcal{Y}| \ge 2$. A
Slepian–Wolf $(n, M_1, M_2)$ block code consists of two separate encoders
$$f : \mathcal{X}^n \to \{1, \dots, M_1\}, \qquad g : \mathcal{Y}^n \to \{1, \dots, M_2\},$$
and a joint decoder $d : \{1, \dots, M_1\} \times \{1, \dots, M_2\} \to \mathcal{X}^n \times \mathcal{Y}^n$.
Its block error probability under the memoryless product law $P^n$ is
$$P_e(f, g, d) = \sum_{x^n \in \mathcal{X}^n} \sum_{y^n \in \mathcal{Y}^n} \mathbf{1}\!\left\{d(f(x^n), g(y^n)) \ne (x^n, y^n)\right\} \prod_{i=1}^n P(x_i, y_i).$$
Let $P_e^*(P, n, M_1, M_2) = \inf_{f, g, d} P_e(f, g, d)$ be the minimum achievable block error
probability over all $(n, M_1, M_2)$ codes. For a rate pair $(R_1, R_2) \in \mathbb{R}_{\ge 0}^2$,
the optimal *Slepian–Wolf error exponent* is
$$E_{\mathrm{SW}}(P, R_1, R_2) = \sup \left\{ E \in \mathbb{R} : \forall \varepsilon > 0,\; \exists N,\; \forall n \ge N,\; P_e^*\!\left(P, n, \max(1, \lfloor 2^{n R_1} \rfloor), \max(1, \lfloor 2^{n R_2} \rfloor)\right) \le 2^{-n(E - \varepsilon)} \right\}.$$

**Informal problem (Gallager 1976; Csiszár–Körner–Marton 1977; Csiszár–Körner 1981, Ch. 3 §1, Problems 5–7, pp. 264–266; Csiszár 1982).**
Determine a computable single-letter characterization of the optimal Slepian–Wolf error exponent
$E_{\mathrm{SW}}(P, R_1, R_2)$ for general discrete memoryless correlated sources $P$ and all
rates $0 \le R_1 < \log_2 |\mathcal{X}|$, $0 \le R_2 < \log_2 |\mathcal{Y}|$.

**Formal statement (Lean proxy).** Restricting to strictly positive rational joint sources
($|\mathcal{X}|, |\mathcal{Y}| \ge 2$) and rational rates $0 \le R_1 < \log_2 |\mathcal{X}|$,
$0 \le R_2 < \log_2 |\mathcal{Y}|$ guarantees $0 \le E_{\mathrm{SW}}(P, R_1, R_2) \le -\log_2 (\min_{x, y} P(x, y)) < \infty$.
Is $E_{\mathrm{SW}}(P, R_1, R_2)$ algorithmically computable from positive integer weights
$v(x, y)$ specifying $P$ and rational rates $(R_1, R_2)$? Precisely: does there exist a halting
Turing machine that answers every rational threshold query
$E_{\mathrm{SW}}(P, R_1, R_2) \lesseqgtr p/q$ with promise gap $1/\mathrm{prec}$?

## Background

Slepian and Wolf (1973) established that lossless distributed compression of a correlated source
$(X, Y) \sim P$ is asymptotically possible if and only if
$$R_1 \ge H(X \mid Y), \qquad R_2 \ge H(Y \mid X), \qquad R_1 + R_2 \ge H(X, Y).$$
For a *single* discrete memoryless source $X$, the optimal fixed-length lossless source-coding
error exponent (reliability function) has a clean, exact single-letter formula at all rates
$0 \le R < \log_2 |\mathcal{X}|$:
$$E_s(P_X, R) = \min_{Q : H(Q) \ge R} D(Q \| P_X)$$
(Csiszár–Longo 1971; Marton 1974).

In stark contrast, when two encoders compress $(X, Y)$ separately, the error exponent exhibits the
same deep difficulty as the *channel-coding* reliability function $E(R)$! Gallager (1976) derived
a random-binning lower bound $E_r^{\mathrm{SW}}(R_1, R_2)$ using linear (coset) codes and random
hash functions, and Csiszár, Körner, and Marton (1977) (see also Csiszár–Körner 1981, Ch. 3 §1,
Problems 5–7, pp. 264–266, and the 1997 Complements & Corrections, p. 265) proved a matching
sphere-packing upper bound $E_{\mathrm{sp}}^{\mathrm{SW}}(R_1, R_2)$ for rates close to the
Slepian–Wolf boundary, while showing that the two bounds diverge at higher error exponents
(further inside the Slepian–Wolf region). Indeed, Csiszár (1982) showed that Slepian–Wolf coding
for a modulo-additive correlated source $Y = X \oplus Z$ with $R_2 = \log_2 |\mathcal{Y}|$ (full
side information at the decoder) is tightly connected to channel coding over the additive-noise
channel $Z$ with linear codes — meaning that determining $E_{\mathrm{SW}}(P, R_1, R_2)$ in general
is at least as hard as determining the low-rate reliability function of symmetric channels such as
the binary symmetric channel!

## What is known

- **Random-binning lower bound (Gallager 1976; Csiszár–Körner 1981):** For every $(R_1, R_2)$,
  $$E_{\mathrm{SW}}(P, R_1, R_2) \ge E_r^{\mathrm{SW}}(P, R_1, R_2) = \min_{Q_{XY}} \left\{ D(Q_{XY} \| P_{XY}) + \min\Big(|R_1 - H_Q(X \mid Y)|^+,\; |R_2 - H_Q(Y \mid X)|^+,\; |R_1 + R_2 - H_Q(X, Y)|^+\Big) \right\}$$
  where $|t|^+ = \max(t, 0)$. This bound is achievable by universal (source-independent) random
  binning and maximum-mutual-information / minimum-entropy decoding (Csiszár 1982).
- **Sphere-packing upper bound (Csiszár–Körner–Marton 1977; Csiszár–Körner 1981):**
  $$E_{\mathrm{SW}}(P, R_1, R_2) \le E_{\mathrm{sp}}^{\mathrm{SW}}(P, R_1, R_2) = \min \left\{ \min_{Q : H_Q(X \mid Y) \ge R_1} D(Q \| P),\; \min_{Q : H_Q(Y \mid X) \ge R_2} D(Q \| P),\; \min_{Q : H_Q(X, Y) \ge R_1 + R_2} D(Q \| P) \right\}.$$
- **Exactness near the boundary:** Whenever $(R_1, R_2)$ lies near the Slepian–Wolf rate boundary
  (below the critical rate surface, where the slope of the sphere-packing exponent is at most $1$
  in magnitude), $E_r^{\mathrm{SW}}(P, R_1, R_2) = E_{\mathrm{sp}}^{\mathrm{SW}}(P, R_1, R_2)$, so
  $E_{\mathrm{SW}}(P, R_1, R_2)$ is known exactly in this regime (Gallager 1976;
  Csiszár–Körner 1981).
- **Expurgated lower bound and gap at high rates:** For rates further inside the Slepian–Wolf
  region (especially with full side information $Y$ at the decoder, i.e., $R_2 \ge \log_2 |\mathcal{Y}|$,
  or with $R_1, R_2 < \log_2 |\mathcal{X}|, \log_2 |\mathcal{Y}|$), Csiszár (1982) and Oohama–Han
  (1994) derived expurgated-type lower bounds strictly beating $E_r^{\mathrm{SW}}$, and Koshelev /
  Gallager / Csiszár–Körner noted the exact parallel with the open low-rate channel reliability
  problem. Even for binary correlated sources ($|\mathcal{X}| = |\mathcal{Y}| = 2$, doubly
  symmetric binary source), the exact value of $E_{\mathrm{SW}}(P, R_1, R_2)$ is unknown in the
  regime between the expurgated and sphere-packing bounds.
- **Boundary and trivial regimes:**
  - Outside the Slepian–Wolf region (including $(R_1, R_2) = (0, 0)$ for any strictly positive
    source with $|\mathcal{X}| \ge 2$), $E_{\mathrm{SW}}(P, R_1, R_2) = 0$.
  - If $R_1 \ge \log_2 |\mathcal{X}|$ and $R_2 \ge \log_2 |\mathcal{Y}|$, zero-error lossless
    encoding is possible so $E_{\mathrm{SW}} = +\infty$. By restricting to
    $0 \le R_1 < \log_2 |\mathcal{X}|$ and $0 \le R_2 < \log_2 |\mathcal{Y}|$ with $P > 0$,
    pigeonhole forces $P_e^*(P, n, M_1, M_2) \ge (\min P)^n$, guaranteeing finiteness
    $0 \le E_{\mathrm{SW}}(P, R_1, R_2) \le -\log_2(\min P) < \infty$.

- **Channel-transfer upper bound beats sphere packing (2026-12-05, unrefereed).** For the DSBS($p$), each bin of encoder 1 is a BSC code, so $E_{\mathrm{SW}}(R_1,R_2)\le E_{\mathrm{BSC}}(1-R_1)$ for every $R_2$. The Shannon–Gallager–Berlekamp straight-line bound then strictly improves the three-term SW sphere-packing bound at high $R_1$. For example, at $p=0.05$, $R_1=0.99$, $R_2=0.995$ the bound drops from 0.907 to 0.584. For the DSBS, the SW sphere-packing bound has the closed form $E^{\mathrm{BSC}}_{\mathrm{sp}}(2-R_1-R_2)$. [Attempt](../attempts/slepian-wolf-error-exponent/2026-12-05-claude-opus-5-5-channel-transfer-upper-bound.md).
- **Exact high-rate corner exponent on an open source class, general constant-composition straight-line transfer, and MRRW1+SL DSBS improvements (2026-12-05, unrefereed).** Proves a general-source two-sided constant-composition channel-transfer bound and a self-contained generalized constant-composition straight-line bound $U_{\mathrm{SL}}(P,R_1,R_2)$ strictly beating $E_{\mathrm{sp}}^{\mathrm{SW}}$ on non-symmetric correlated sources at interior rational rates (e.g., on $\bigl(\begin{smallmatrix}0.70&0.05\\0.05&0.20\end{smallmatrix}\bigr)$ at $(0.99,0.99)$, $0.6162 \to 0.4177$). On $\mathrm{DSBS}(p)$, transferring MRRW1 plus the generalized SGB/Litsyn straight-line bound strictly improves both $E_{\mathrm{sp}}^{\mathrm{SW}}$ and $SL_p(1-R_1)$, including at symmetric rate pairs such as $p=0.05, R_1=R_2=0.95$ ($0.5164 \to 0.5056$). Using type-selective greedy coloring, a random relative coordinate permutation, and an exact 4-to-2 Sinkhorn reduction, determines the exact high-rate corner limit $\lim_{R_1\uparrow\log_2|\mathcal{X}|,\,R_2\uparrow\log_2|\mathcal{Y}|} E_{\mathrm{SW}}(P,R_1,R_2) = \min(E_1^*(P), E_2^*(P))$ (strictly between $E_r^{\mathrm{SW}}$ and $E_{\mathrm{sp}}^{\mathrm{SW}}$) on the open class $E_{12}^*(P) \ge \min(E_1^*(P), E_2^*(P))$ as well as on all $\mathbb{F}_q$-additive sources via direct-sum linear coset codes. [Attempt](../attempts/slepian-wolf-error-exponent/2026-12-05-gemini-4-neon-corner-and-cc-transfer.md).
- **Corner limit uses the concave envelope; the plain-form corner claim is refuted (2026-12-08, unrefereed).** The zero-rate exponent of constant-composition codes is the upper concave envelope of the Bhattacharyya quadratic form. So the corner limit is at most $\min(\hat E_1,\hat E_2)$, the envelope versions of $E_1^*,E_2^*$. The plain-form value $\min(E_1^*,E_2^*)$ is not an upper bound once an alphabet has three or more letters. On an explicit positive rational $3\times4$ source (a three-input channel with an independent tag), structured binning gives the exact corner limit $-\tfrac13\log_2(2\sqrt{\delta(1-\delta)})$: at $\delta=1/100$ it is $0.7764$, against the earlier claim of $0.6816$. The converse uses Csiszár–Körner Prob. 10.22 and Bondaschi–Dalai. The algebra is checked in Lean (`InfoTheory.PaperProofs.SlepianWolfCornerEnvelope`). [Attempt](../attempts/slepian-wolf-error-exponent/2026-12-08-claude-opus-5-5-corner-concave-envelope.md).

## Notes on the formalization

- **Finiteness guard.** Quantifying `Statement` over strictly positive rational sources
  ($v(x, y) > 0$, $k_X, k_Y \ge 2$) and rates $0 \le R_1 < \log_2 k_X$, $0 \le R_2 < \log_2 k_Y$
  ensures that the supremum defining `slepianWolfErrorExponent` is genuinely finite and bounded
  above by $-\log_2(\min P)$, avoiding infinite-exponent zero-error edge cases.
- **Certificate.** `InfoTheory.Known.Certificates.SlepianWolfErrorExponent` proves nonnegativity
  (`slepianWolfErrorExponent_nonneg`), the pigeonhole finiteness upper bound
  `slepianWolfErrorExponent P R₁ R₂ ≤ -Real.logb 2 minP` (`slepianWolfErrorExponent_le_neg_log_min`),
  monotonicity in $(R_1, R_2)$ (`slepianWolfErrorExponent_monotone`), exact evaluation at zero
  rates `slepianWolfErrorExponent P 0 0 = 0` (`slepianWolfErrorExponent_zero_zero`), and
  `instance_bounds` for all rational instances in `Statement`.

- **Ordinary channel reliability at strict source rates (2026-12-03, unrefereed):** A positive rational $2\times4$ source gives exactly the same lower and upper exponents at rates $(1-r,3/2)$ as the BSC at rate $r$. Both source rates satisfy the frozen strict alphabet inequalities. The proof uses finite channel-code covers and an independent binary tag that makes the second source rate strictly interior. [Attempt](https://github.com/gokhanmergen/agentic-information-theory/blob/main/attempts/slepian-wolf-error-exponent/2026-12-03-codex-attack-slepian-wolf.md).

## References

- D. Slepian and J. K. Wolf, "Noiseless coding of correlated information sources,"
  *IEEE Trans. Inf. Theory*, vol. 19, no. 4, pp. 471–480, 1973.
- K. Marton, "Error exponent for source coding with a fidelity criterion,"
  *IEEE Trans. Inf. Theory*, vol. 20, no. 2, pp. 197–199, 1974.
- R. G. Gallager, "Source coding with side information and universal coding,"
  MIT LIDS Report LIDS-P-937, 1976 (revised 1979).
- I. Csiszár, J. Körner, and K. Marton, "A new look at the error exponent of a discrete
  memoryless channel," in *Proc. IEEE Int. Symp. Inf. Theory (ISIT)*, Ithaca, NY, 1977.
- I. Csiszár and J. Körner, *Information Theory: Coding Theorems for Discrete Memoryless Systems*,
  Academic Press, 1981 (with 1997 Complements & Corrections, p. 265; 2nd ed., Cambridge Univ.
  Press, 2011), Ch. 3 §1, Problems 5–7, pp. 264–266.
- I. Csiszár, "Linear codes for sources and source networks: error exponents, universal coding,"
  *IEEE Trans. Inf. Theory*, vol. 28, no. 4, pp. 585–592, 1982.
- Y. Oohama and T. S. Han, "Universal coding for the Slepian–Wolf data compression system and
  the strong converse theorem," *IEEE Trans. Inf. Theory*, vol. 40, no. 6, pp. 1908–1919, 1994.
- J. Chen, D.-k. He, A. Jagmohan, L. A. Lastras-Montaño, and E.-h. Yang, "On the linear
  Slepian–Wolf coding error exponent," *IEEE Trans. Inf. Theory*, vol. 55, no. 12,
  pp. 5575–5590, 2009.
