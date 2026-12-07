---
id: undetected-error-exponent-dmc
title: Optimal Undetected-Error Exponent of Discrete Memoryless Channels
summary: When a decoder for a discrete memoryless channel may declare an erasure instead of outputting a message, how fast can the undetected error probability decay exponentially while the total erasure probability merely vanishes? No single-letter formula or general computation algorithm for this optimal exponent is known.
status: attempted
category: channel-capacity
posed_by: G. David Forney Jr.; Imre Csiszár and János Körner; Emre Telatar
posed_year: 1968
tags: [channel-capacity, error-exponent, undetected-error, erasure-decoding, dmc, computability]
lean_module: InfoTheory.Problems.UndetectedErrorExponentDmc
lean_file: lean/InfoTheory/Problems/UndetectedErrorExponentDmc.lean
---

## Statement

Let $W : \mathcal{X} \to \mathcal{Y}$ be a strictly positive discrete memoryless channel (DMC) over
finite alphabets $\mathcal{X}, \mathcal{Y}$ ($W(y \mid x) > 0$ for all $x, y$), with Shannon
capacity $C(W)$. An *erasure-option* $(n, M)$ block code consists of an encoder
$f : \{1, \dots, M\} \to \mathcal{X}^n$ and a decoder
$g : \mathcal{Y}^n \to \{1, \dots, M\} \cup \{\mathsf{e}\}$, where $\mathsf{e}$ denotes an
erasure. Its **maximal total (erasure plus undetected) error probability** and **maximal undetected
error probability** are
$$P_{\mathrm{tot}}(f, g) = \max_{m \in \{1,\dots,M\}} \sum_{y^n :\, g(y^n) \ne m} W^n(y^n \mid f(m)),$$
$$P_{\mathrm{u}}(f, g) = \max_{m \in \{1,\dots,M\}} \sum_{\substack{y^n :\, g(y^n) \in \{1,\dots,M\} \\ g(y^n) \ne m}} W^n(y^n \mid f(m)).$$

For a rate $R \in (0, C(W))$, an undetected-error exponent $E \ge 0$ is **achievable under
vanishing total error** if for every $\varepsilon > 0$ and all sufficiently large $n$, there exists
an erasure-option $(n, \lceil 2^{nR} \rceil)$ code $(f, g)$ satisfying
$$P_{\mathrm{tot}}(f, g) \le \varepsilon \qquad \text{and} \qquad P_{\mathrm{u}}(f, g) \le 2^{-n(E - \varepsilon)}.$$
Let $E_u(W, R)$ denote the supremum of all such achievable undetected-error exponents.

**Informal problem (Forney 1968; Csiszár & Körner 1981, Ch. 2 §5, Theorem 5.11, Corollary 5.11B,
Discussion p. 179, Problem 14(b) p. 183; Telatar 1992).** Determine a single-letter characterization
or general computation procedure for $E_u(W, R)$ (and more generally the full erasure/undetected-error
exponent tradeoff $E_1(W, R, E_2)$) for strictly positive DMCs $W$ and rates $0 < R < C(W)$.

**Formal statement (Lean proxy).** Is $E_u(W, R)$ algorithmically computable from a rational
description of a strictly positive DMC $W$ and a rational rate $0 < R < C(W)$? Precisely: does
there exist a halting Turing machine that, given strictly positive integer transition weights
$v(x, y) > 0$ specifying $W$, a positive rational rate $R = r_{\mathrm{num}}/r_{\mathrm{den}} < C(W)$,
and a rational query $(p, q, \mathrm{prec})$, always halts and outputs `true` if
$E_u(W, R) \le p/q - 1/\mathrm{prec}$ and `false` if $E_u(W, R) \ge p/q + 1/\mathrm{prec}$?

## Background

Forney (1968) initiated the systematic study of erasure-option decoding, deriving an optimal
Neyman–Pearson-style generalized likelihood-ratio test for fixed codebooks and establishing an
achievable exponential tradeoff between the erasure probability $P_{\mathrm{er}} \approx 2^{-n E_2}$
and the undetected error probability $P_{\mathrm{u}} \approx 2^{-n E_1}$. Csiszár and Körner (1981,
Ch. 2 §5, Theorem 5.11 and Corollary 5.11B) strengthened Forney's achievability via universal
constant-composition codes and the method of types, giving an explicit single-letter lower bound on
the achievable tradeoff $(E_1, E_2)$ even when the erasure probability is only required to vanish
($E_2 = 0^+$, i.e., $P_{\mathrm{tot}} \to 0$).

In the Discussion on p. 179 and Problem 14(b) on p. 183 of *Information Theory* (1981; 2nd ed.
2011), Csiszár and Körner noted that the exact optimal undetected-error exponent $E_u(W, R)$ under
vanishing total error — and the general tradeoff $E_1(W, R, E_2)$ — remained open. Unlike ordinary
decoding above the critical rate where the random-coding and sphere-packing bounds match, in the
erasure-option setting there is a persistent gap between the best achievable exponents and the best
known upper bounds across a wide range of rates, even near capacity for asymmetric channels.

Restricting to **strictly positive** DMCs ($W(y \mid x) > 0$) is essential for finiteness: on
channels with zero transition probabilities such as the binary erasure channel, zero undetected
error is achievable at positive rates ($C_{0u}(W) > 0$), so $E_u(W, R) = +\infty$. Whenever
$W(y \mid x) \ge w_0 > 0$ for all $x, y$, any $(n, M)$ code with $M \ge 2$ and $P_{\mathrm{tot}} \le 1/2$
assigns at least one output $y^n$ to message $2$, forcing $P_{\mathrm{u}}(1) \ge w_0^n$ and hence
$0 \le E_u(W, R) \le -\log_2 w_0 < \infty$.

## What is known

- **Forney's and Csiszár–Körner's achievable lower bounds (Forney 1968; Csiszár–Körner 1981, Thm.
  5.11 & Cor. 5.11B):** For any input distribution $P$ with $I(P, W) > R$, the exponent
  $$E_{\mathrm{CK}}(P, W, R) = \min_{V :\, I(P, V) \le R} \big[ D(V \| W \mid P) + |I(P, V) - R|^+ \big]$$
  is achievable for $E_u(W, R)$ (in fact, Csiszár and Körner show that a single universal decoder
  achieves $E_1(R, E_2)$ simultaneously over all channels).
- **Telatar's upper bounds and symmetric-channel analysis (Telatar 1992):** In his MIT doctoral
  dissertation, Telatar derived improved upper and lower bounds on the erasure/undetected-error
  tradeoff and investigated when Forney's bound is tight, showing that even for the binary symmetric
  channel the exact tradeoff at low rates shares the full difficulty of the classical reliability
  function (and in particular determines the minimum-distance / expurgated behavior).
- **Exact random-coding exponent (Merhav 2008):** Merhav (2008) determined the *exact* random-coding
  erasure/undetected-error exponent (matching the ensemble average of the optimal Forney decoder
  without weakening via Gallager's union-bound step), demonstrating that Forney's 1968 bound can be
  strictly improved for random-coding ensembles, while leaving the *optimal-code* exponent
  $E_u(W, R)$ open.
- **Mismatched and erasure decoding exponents (Somekh-Baruch 2022):** Somekh-Baruch (2022) derived
  sharpened single-letter achievable exponents and converse bounds for erasure and list decoding
  under general (including mismatched) metrics, clarifying the relationship between maximal-error
  erasure decoding, constant-composition ensembles, and generalized sphere-packing bounds.
- **Positive-rate converse (Moeini–Dalai–Guillén i Fàbregas, October 2026 preprint):** A list-genie upper bound recovers Telatar’s exact zero-rate value and improves on the straight-line bound for a BSC example. Its binary symmetric auxiliary-channel family has an explicit one-variable near-capacity slope, analyzed in the [2026-12-02 attempt](https://github.com/gokhanmergen/agentic-information-theory/blob/main/attempts/undetected-error-exponent-dmc/2026-12-02-codex-cat-finite.md). [Preprint](https://arxiv.org/abs/2610.15420).
- **Zero-rate order for the BSC (2026-12-06 attempt, unrefereed):** $J/2-E_u(\mathrm{BSC}_p,R)=\Theta(\sqrt R)$ as $R\downarrow0$, where $J/2$ is Telatar's zero-rate value. Achievability uses Gilbert–Varshamov codes with pairwise tests. The converse applies Talagrand's Bernoulli Sudakov minoration to the channel noise. It improves on the order $\sqrt{R/\log(1/R)}$ of the first-LP and packing converses. See the [2026-12-06 attempt](https://github.com/gokhanmergen/agentic-information-theory/blob/main/attempts/undetected-error-exponent-dmc/2026-12-06-claude-opus-5-5-zero-rate-sqrt.md).
- **Zero-rate order for all strictly positive DMCs and near-sharp BSC constant (2026-12-07 attempt, unrefereed):** For every strictly positive DMC with two distinct rows, $F_W/\ln 2-E_u(W,R)=\Theta(\sqrt R)$, where $F_W=\max_P\sum_{x,x'}P(x)P(x')D(W_x\|W_{x'})$ in nats. Hence $E_u(W,0^+)=F_W/\ln2$. The Plotkin step needs only this quadratic form. For the BSC, $L\sqrt{2p(1-p)\ln2}\le\liminf (J/2-E_u)/\sqrt R\le\limsup\le L\sqrt{\ln2/2}$, so the constant is pinned up to the factor $1/(2\sqrt{p(1-p)})$. Both converses use Sudakov–Fernique comparison after Lindeberg replacement of the channel noise. The counting steps are Lean-verified; the analytic minoration is cited and not formalized. See the [2026-12-07 attempt](https://github.com/gokhanmergen/agentic-information-theory/blob/main/attempts/undetected-error-exponent-dmc/2026-12-07-claude-opus-5-5-dmc-sqrt-sharp-bsc.md).
- **Lean proof of the general-DMC $\sqrt R$ order (2026-12-07, unrefereed):** The $\Theta(\sqrt R)$ statement above is now kernel-checked against the frozen `undetectedErrorExponent`, uniformly on $(0,R_0]$, with crude explicit constants (`dmc_undetected_zero_rate_sqrt` in `lean/InfoTheory/PaperProofs/UndetectedZeroRateDmcSqrt.lean`). The converse replaces Sudakov–Fernique with an exponential-weights minoration for bounded, centred, label-valued product noise. The corollary `undetectedErrorExponent_tendsto_zero_rate` recovers Telatar's value $F_W/\ln2$, and for the BSC $F_W/\ln2=J/2$. The sharp BSC constant is not formalized. See the [Lean attempt](https://github.com/gokhanmergen/agentic-information-theory/blob/main/attempts/undetected-error-exponent-dmc/2026-12-07-claude-opus-5-5-lean-dmc-sqrt.md).
- **Finiteness and monotonicity:** For strictly positive $W$ and $0 < R < C(W)$,
  $0 \le E(W, R) \le E_u(W, R) \le -\log_2(\min_{x,y} W(y \mid x)) < \infty$, and $E_u(W, R)$ is
  non-increasing in $R$. For $R > \log_2 |\mathcal{Y}|$, no code can achieve
  $P_{\mathrm{tot}} \le 1/2$ for large $n$, so the achievable exponent set is empty.

## Notes on the formalization

- **Operational definition:** `totalMaxError` and `undetectedMaxError` measure the exact maximal
  total (erasure + undetected) error and maximal undetected error over all messages $m \in \mathrm{Fin}\, M$.
  `undetectedErrorExponent W R` is `sSup { E | IsUndetectedExponentAchievable W R E }`.
- **Strict positivity hypothesis:** `Statement` restricts to strictly positive rational DMCs
  ($\forall x\, y,\, 0 < v(x, y)$) and rational rates $0 < r_{\mathrm{num}}/r_{\mathrm{den}} < C(W)$,
  ensuring that `undetectedErrorExponent W R` is a genuine finite supremum bounded above by
  $-\log_2(\min_{x,y} W(y \mid x))$.
- **Certificate:** `InfoTheory.Known.Certificates.UndetectedErrorExponentDmc` certifies:
  - `0 ≤ undetectedErrorExponent W R` (`undetectedErrorExponent_nonneg`);
  - `undetectedErrorExponent W R ≤ -Real.logb 2 minW` for every strictly positive DMC and $R > 0$
    (`undetectedErrorExponent_le_neg_log_min`);
  - antitonicity in $R$ (`undetectedErrorExponent_antitone`, via direct codebook truncation on
    maximal error);
  - `undetectedErrorExponent W R = 0` whenever $R > \log_2 |\mathcal{Y}|$
    (`undetectedErrorExponent_eq_zero_of_gt_log_card`, via pigeonhole on decoded outputs);
  - explicit finite bounds on every rational strictly positive instance in `Statement`.
- **Paper-only results (not a proof of `Statement`):** `InfoTheory.PaperProofs.UndetectedZeroRateDmcSqrt` proves $c\sqrt R\le F_W/\ln2-E_u(W,R)\le C\sqrt R$ on $(0,R_0]$ for every strictly positive DMC with two distinct rows, and the zero-rate limit $E_u(W,0^+)=F_W/\ln2$. These say nothing about computability at a fixed positive rate, so the frozen computability `Statement` remains open.

## References

- G. D. Forney Jr., "Exponential error bounds for erasure, list, and decision feedback schemes,"
  *IEEE Trans. Inf. Theory*, vol. 14, no. 2, pp. 206–220, 1968.
- I. Csiszár and J. Körner, *Information Theory: Coding Theorems for Discrete Memoryless Systems*,
  Academic Press, 1981, Ch. 2 §5, Theorem 5.11, Corollary 5.11B, Discussion p. 179, and Problem
  14(b), p. 183; 2nd ed., Cambridge Univ. Press, 2011.
- İ. E. Telatar, "Multi-access communications with decision feedback decoding," Ph.D. dissertation,
  Massachusetts Institute of Technology, 1992.
- N. Merhav, "Error exponents of erasure/list decoding revisited via moments of distance enumerators,"
  *IEEE Trans. Inf. Theory*, vol. 54, no. 10, pp. 4439–4447, 2008.
- A. Somekh-Baruch, "On achievable and converse bounds for erasure and list decoding," *IEEE Trans.
  Inf. Theory*, vol. 68, 2022 (see also "A general formula for the mismatch capacity," *IEEE Trans.
  Inf. Theory*, 2015, and subsequent erasure-decoding exponent analyses).
