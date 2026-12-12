---
id: mac-noncausal-common-state
title: Capacity Region of the Multiple-Access Channel with Noncausal Common State at Both Encoders
summary: Two independent transmitters send messages over a discrete memoryless multiple-access channel affected by a random state sequence known noncausally to both encoders but unknown to the decoder. While Gelfand-Pinsker coding solves the single-user case, no computable single-letter capacity region or sum-capacity characterization is known.
status: attempted
category: network-info-theory
posed_by: Abbas El Gamal and Young-Han Kim
posed_year: 2010
tags: [network-information-theory, multiple-access-channel, channel-state, gelfand-pinsker, single-letter-characterization, computability]
lean_module: InfoTheory.Problems.MacNoncausalCommonState
lean_file: lean/InfoTheory/Problems/MacNoncausalCommonState.lean
---

## Statement

Let $(\mathcal{S}, P_S)$ be a finite memoryless state source and let $W(y \mid x_1, x_2, s)$ be a
finite-alphabet two-sender discrete memoryless multiple-access channel (DM-MAC) whose state sequence
$S^n \sim P_S^{\otimes n}$ is revealed **noncausally** to both encoders before transmission and is
unknown to the receiver. Encoder 1 maps its message $M_1 \in \{1,\dots,M_1\}$ and the entire state
sequence $S^n$ to a codeword $X_1^n(M_1, S^n)$; encoder 2 independently maps $(M_2, S^n)$ to
$X_2^n(M_2, S^n)$; and the decoder estimates $(\hat{M}_1, \hat{M}_2)$ from $Y^n$ with vanishing
average error probability. Let $\mathcal{C}(P_S, W)$ denote the operational capacity region and
$$C_{\mathrm{sum}}(P_S, W) = \sup_{(R_1, R_2) \in \mathcal{C}(P_S, W)} (R_1 + R_2)$$
the sum-capacity.

**Informal problem.** Determine a computable single-letter characterization of
$\mathcal{C}(P_S, W)$ (or even of the sum-capacity $C_{\mathrm{sum}}(P_S, W)$) for general
state-dependent two-sender DM-MACs with noncausal common state at both encoders.

**Formal statement (Lean proxy).** Is $C_{\mathrm{sum}}(P_S, W)$ algorithmically computable from
a rational description of $(P_S, W)$? Precisely: does there exist a halting Turing machine that,
given integer weights specifying a rational state distribution $P_S(s)$ and rational conditional
channel laws $W(y \mid x_1, x_2, s)$ (with nonempty input alphabets) and a rational threshold query
$(p, q, \mathrm{prec})$, always halts and outputs `true` if
$C_{\mathrm{sum}}(P_S, W) \le p/q - 1/\mathrm{prec}$ and `false` if
$C_{\mathrm{sum}}(P_S, W) \ge p/q + 1/\mathrm{prec}$?

A computable single-letter characterization of $\mathcal{C}(P_S, W)$ or $C_{\mathrm{sum}}(P_S, W)$
would yield a positive answer; a negative answer would prove that no computable single-letter
formula exists.

## Background

In the point-to-point setting, Gel'fand and Pinsker (1980) established the single-letter capacity
$$C = \max_{p(u, x \mid s)} \bigl(I(U; Y) - I(U; S)\bigr)$$
for a discrete memoryless channel with i.i.d. state known noncausally at the encoder, and Costa
(1983) showed that in the additive Gaussian case ("writing on dirty paper") the known interference
can be completely canceled.

When two independent encoders share the same noncausal state sequence $S^n$ over a DM-MAC, the
state acts simultaneously as interference to be canceled and as a shared source of randomness that
enables indirect coordination between the two encoders—even though their messages $(M_1, M_2)$ are
independent. El Gamal and Kim (2010, Lecture 7, p. 7–50; 2011, Ch. 7) highlight the capacity region
of the DM-MAC with noncausal common state at both encoders as a fundamental open problem in
state-dependent network information theory.

## What is known

- **Single-user case.** Completely solved by Gel'fand and Pinsker (1980) for DMCs and Costa (1983)
  for additive Gaussian channels.
- **Gaussian MAC with common additive state (dirty-paper MAC).** Kim, Sutivong, and Sigurjónsson
  (2004) determined the exact capacity region of the two-user Gaussian MAC with common additive
  Gaussian state known noncausally to both encoders, demonstrating that both transmitters can
  cooperatively amplify the state to enlarge the capacity region strictly beyond independent
  dirty-paper coding.
- **Suboptimality of standard Gel'fand–Pinsker random coding.** Extending Gel'fand–Pinsker binning
  directly with auxiliaries $(U_1, U_2)$ conditionally independent given $S$ yields an achievable
  region (e.g., Jafar 2006; El Gamal–Kim 2010, Lecture 7). However, Philosof and Zamir (2009)
  proved for the doubly dirty binary additive MAC that structured linear (nested lattice / linear)
  codes strictly outperform the standard random-coding Gel'fand–Pinsker inner bound by aligning the
  state interference—showing that unstructured single-letter random coding does not capture the
  full capacity region.
- **Outer bounds.** Allowing full encoder cooperation reduces the sum-rate to a single-user
  Gel'fand–Pinsker channel, giving
  $C_{\mathrm{sum}}(P_S, W) \le \max_{p(u, x_1, x_2 \mid s)} [I(U; Y) - I(U; S)]$, while revealing
  $S^n$ to the decoder gives $C_{\mathrm{sum}}(P_S, W) \le \max_{p(x_1, x_2 \mid s)} I(X_1, X_2; Y \mid S)$,
  and elementary counting gives $0 \le C_{\mathrm{sum}}(P_S, W) \le \log_2 |\mathcal{Y}|$. None of
  these outer bounds matches the best known inner bounds in general.
- **Related state-MAC models.** Asymmetric state (known at only one encoder) was studied by
  Kotagiri and Laneman (2008) and Somekh-Baruch, Shamai, and Verdú (2008); the causal common-state
  MAC was studied by Cemal and Steinberg (2005) and Lapidoth and Steinberg (2013), who showed that
  Shannon strategies are likewise not tight in general.

- **Binary switch MAC window (reviewed 2026-12-06).** For the fair binary switch with noncausal common state, $0.694242=\log_2\varphi\le C_{\rm sum}\le0.847702$. The upper bound is the switch-collision converse of the 2026-12-03 codex-attack attempt, re-checked step by step, and it supersedes the $<0.92$ bound. The exact implicit form gives no further gain. [Review](../attempts/mac-noncausal-common-state/2026-12-06-claude-opus-5-5-review-switch-collision.md).
- **Golden rate is the CGP optimum (2026-12-11).** On the fair binary switch, the common-auxiliary Gel'fand–Pinsker sum rate is exactly $\log_2\varphi$. This holds for any finite auxiliaries and time sharing. The slice inequality is Lean-checked. So raising the lower end of the window needs a non-CGP scheme. [Attempt](../attempts/mac-noncausal-common-state/2026-12-11-claude-opus-5-5-cgp-golden-ceiling-proof.md).

## References

- S. I. Gel'fand and M. S. Pinsker, "Coding for channel with random parameters," *Problems of
  Control and Information Theory*, vol. 9, no. 1, pp. 19–31, 1980.
- M. H. M. Costa, "Writing on dirty paper," *IEEE Trans. Inf. Theory*, vol. 29, no. 3,
  pp. 439–441, 1983.
- Y.-H. Kim, A. Sutivong, and S. Sigurjónsson, "Multiple user writing on dirty paper," in *Proc.
  IEEE Int. Symp. Inf. Theory (ISIT)*, p. 534, 2004.
- Y. Cemal and Y. Steinberg, "The multiple-access channel with partial state information at the
  encoders," *IEEE Trans. Inf. Theory*, vol. 51, no. 11, pp. 3992–4003, 2005.
- S. A. Jafar, "Capacity with causal and noncausal side information: A unified view," *IEEE Trans.
  Inf. Theory*, vol. 52, no. 12, pp. 5468–5474, 2006.
- S. Kotagiri and J. N. Laneman, "Multiaccess channels with state known to some encoders and
  independent messages," *EURASIP J. Wireless Commun. Netw.*, 2008.
- A. Somekh-Baruch, S. Shamai (Shitz), and S. Verdú, "Cooperative multiple-access encoding with
  states available at one transmitter," *IEEE Trans. Inf. Theory*, vol. 54, no. 10,
  pp. 4448–4469, 2008.
- T. Philosof and R. Zamir, "On the loss of single-letter characterization: The dirty multiple
  access channel," *IEEE Trans. Inf. Theory*, vol. 55, no. 6, pp. 2442–2454, 2009.
- A. El Gamal and Y.-H. Kim, *Lecture Notes on Network Information Theory*, arXiv:1001.3404v1,
  Jan. 2010, Lecture 7, p. 7–50.
- A. El Gamal and Y.-H. Kim, *Network Information Theory*, Cambridge Univ. Press, 2011, Ch. 7.
- A. Lapidoth and Y. Steinberg, "The multiple-access channel with causal side information: Common
  state," *IEEE Trans. Inf. Theory*, vol. 59, no. 1, pp. 32–50, 2013.
