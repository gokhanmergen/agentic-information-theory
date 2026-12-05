---
id: zero-error-feedback-variable-length
title: Constant Additive Overhead for Zero-Error Variable-Length Feedback Coding
summary: With feedback and variable-length coding, a channel with at least one impossible transition can deliver messages with zero error at the capacity rate. Is the expected number of extra channel uses bounded by a constant? A machine-checked proof here shows yes. It has been independently audited but not yet human-reviewed, and the argument may be folklore.
status: solved
formal_status: proved
formal_status_note: "Lean verifies MacEachern’s deterministic zero-error VLF bound log2(M)/C+B/C+4/p without a noiseless termination symbol. Published ingredients are classical. A prior statement of this general constant-overhead result was not located."
category: zero-error
posed_by: Mikhail V. Burnashev; Yury Polyanskiy, H. Vincent Poor, Sergio Verdú
posed_year: 2011
tags: [zero-error, feedback, variable-length, non-asymptotic, burnashev]
lean_module: InfoTheory.Problems.ZeroErrorFeedbackVariableLength
lean_file: lean/InfoTheory/Problems/ZeroErrorFeedbackVariableLength.lean
---

## Statement

Consider a discrete memoryless channel (DMC) $W(y \mid x)$ over finite alphabets
$\mathcal{X}, \mathcal{Y}$ with positive Shannon capacity $C(W) > 0$. Suppose $W$ admits
zero-error confirmation, meaning there exist inputs $x_1, x_2 \in \mathcal{X}$ and an output
$y \in \mathcal{Y}$ such that $W(y \mid x_1) > 0$ and $W(y \mid x_2) = 0$ (which is necessary
and sufficient for the zero-error variable-length feedback capacity to equal $C(W)$).

For $M \ge 2$ equiprobable messages, let $N_0^*(W, M)$ denote the minimum expected stopping
time $\mathbb{E}[\tau]$ over all causal **zero-error variable-length feedback (VLF)** codes
with noiseless output feedback (where the decoder stops at a causal stopping time $\tau$
adapted to $Y_1, Y_2, \dots$ and recovers the transmitted message $m$ with zero error on every
reachable stopping trajectory). By Wald's identity and zero-error Fano,
$$N_0^*(W, M) \ge \frac{\log_2 M}{C(W)} .$$

**Does every such DMC $W$ admit zero-error VLF codes with constant ($O(1)$) additive overhead
over $\frac{\log_2 M}{C(W)}$?** Equivalently, does there exist a constant $C_0(W) < \infty$
(depending only on $W$) such that for all $M \ge 2$,
$$N_0^*(W, M) \le \frac{\log_2 M}{C(W)} + C_0(W) ?$$

## Background

In fixed-length block coding without feedback, zero-error capacity $C_0(W)$ can be strictly
smaller than Shannon capacity $C(W)$ — or even $0$, as on the binary erasure channel
$\mathrm{BEC}(\varepsilon)$ and the binary Z-channel. Even with noiseless feedback under
fixed-length coding, Shannon's (1956) zero-error feedback capacity $C_{0,f}(W)$ remains $0$
whenever $C_0(W) = 0$.

Allowing **variable-length** transmission with noiseless feedback dramatically transforms the
picture: whenever $W$ has at least one zero transition probability $W(y \mid x_2) = 0 < W(y \mid x_1)$,
a two-slot confirmation trick (`(x_1, x_2)` vs. `(x_2, x_1)`) provides a zero-error ACK/NACK
in finite expected time, lifting the asymptotic zero-error VLF capacity all the way to the
ordinary Shannon capacity $C(W)$ (Burnashev 1976; Yamamoto–Itoh 1979; Polyanskiy–Poor–Verdú
2011).

In the non-asymptotic regime, Polyanskiy, Poor, and Verdú (2011) proved that for any fixed
target error probability $\varepsilon > 0$, VLF codes eliminate channel dispersion completely
and achieve $\log M_f^*(\ell, \varepsilon) = \frac{\ell C}{1 - \varepsilon} + O(\log \ell)$ (PPV
eq. (16); the $O(1)$ refinement is left open there). On
$\mathrm{BEC}(\varepsilon)$, simple symbol-by-symbol ARQ achieves zero error with $O(1)$
additive overhead. For general zero-error-confirmable DMCs (such as the binary Z-channel,
where $C_0(W) = C_{0,f}(W) = 0$ yet $C_{0,\mathrm{vlf}}(W) = C(W)$), the penalty bound in the literature is Burnashev's $a\sqrt{\ell\log\ell}$ term, quoted as PPV
eq. (133). PPV call that bound "rather loose", but they establish $O(1)$ only for the BEC. Whether
$O(1)$ overhead is achievable with strict zero error on every such channel was left unsettled
there; the proof recorded below settles it.

## What is known

- **Kernel-checked proof (L. MacEachern, 2026; independently audited 2026-12-01, not yet
  human-reviewed):** `lean/InfoTheory/Solutions/ZeroErrorFeedbackVariableLength.lean` proves
  `Statement` using only the standard axioms. The code is deterministic, which is stronger than the
  common randomness that PPV's VLF definition allows. The scheme runs a sequential likelihood-ratio test on a capacity-achieving input
  law: Wald's identity bounds the data phase by $(\log_2 M + B)/C$ uses, Ville's inequality bounds the
  expected number of false candidates, and each candidate is confirmed with zero error by the input
  pair $x_+x_0$ / $x_0x_+$ at a cost of about $2/p$ uses. Compactness then gives a deterministic
  codebook. The additive overhead is $C_0 = B/C + 4/p$. This sharpens PPV (2011) eq. (133) and may be
  folklore: it combines Ville's inequality for likelihood ratios with a Yamamoto–Itoh-style
  confirmation, but we found no published statement of it. See
  `attempts/zero-error-feedback-variable-length/2026-11-27-leonard-maceachern.md` and the audit
  `2026-12-01-claude-opus-5-5-audit.md`.
- **First-order asymptotics:** Whenever $\exists x_1, x_2, y$ with $W(y \mid x_1) > 0$ and
  $W(y \mid x_2) = 0$, the zero-error VLF capacity equals $C(W)$ (Burnashev 1976;
  Polyanskiy–Poor–Verdú 2011); otherwise no zero-error VLF code exists for $M \ge 2$.
- **Converse:** $N_0^*(W, M) \ge \frac{\log_2 M}{C(W)}$ for all $M \ge 1$.
- **Binary erasure channel:** For $\mathrm{BEC}(\varepsilon)$ ($0 < \varepsilon < 1$),
  retransmission ARQ achieves $N_0^*(\mathrm{BEC}(\varepsilon), M) \le \frac{\log_2 M}{1 - \varepsilon} + \frac{1}{1 - \varepsilon}$,
  matching the converse up to an $O(1)$ constant.
- **General confirmable DMCs:** Two-phase schemes combining Polyanskiy–Poor–Verdú VLF codes
  (with $\varepsilon = 1 / \log_2 M$) and zero-error ACK/NACK confirmation achieve
  $N_0^*(W, M) \le \frac{\log_2 M}{C(W)} + O(\log \log M)$. This figure is the catalog's own
  heuristic reconstruction, not a published theorem; the published general bound is the
  $\sqrt{\ell\log\ell}$ penalty of PPV eq. (133). The first bullet above supersedes both.

## Literature and scope audit

The frozen problem requires a deterministic causal feedback code, decoder stopping determined by ordinary channel outputs, and zero error on reachable stopping histories. A zero transition enables confirmation. Polyanskiy–Poor–Verdú's zero-error-with-termination bounds use a distinct termination mechanism. Their Eq. (133) quotes a weaker bound for ordinary zero-error VLF, and their BEC example has constant overhead directly. Combining a sequential likelihood threshold with a two-slot confirmation test gives the repository's verified channel-dependent $B/C+4/p$ overhead. The tests use classical Wald, Ville and Yamamoto–Itoh ingredients. The source search found first-order zero-error VLF and constant-overhead termination results, but no primary source stating the same general deterministic, ordinary-feedback bound. The result may be folklore.

[Polyanskiy–Poor–Verdú, author copy, §IV-A](https://people.lids.mit.edu/yp/homepage/data/vbf_journal.pdf)

[Audit record](../attempts/zero-error-feedback-variable-length/2026-12-05-sol-lit-audit.md)

## References

- C. E. Shannon, "The zero error capacity of a noisy channel,"
  IRE Trans. Inf. Theory, 1956.
- M. V. Burnashev, "Data transmission over a discrete channel with feedback. Random
  transmission time," Probl. Peredachi Inf., 1976.
- Y. Polyanskiy, H. V. Poor, and S. Verdú, "Feedback in the non-asymptotic regime,"
  IEEE Trans. Inf. Theory, 2011.
- A. R. Williamson, T.-Y. Chen, and R. D. Wesel, "Variable-length convolutional coding for
  short blocklengths with decision feedback," IEEE Trans. Commun., 2015.
- B. Nakiboğlu and L. Zheng, "Errors-and-erasures decoding for block codes with feedback,"
  IEEE Trans. Inf. Theory, 2012.

## Formal statement and certificate

- **Adversarial check (2026-11-27): Statement is faithful; we found it neither settled nor
  explicitly posed.** The Lean definitions match the text: a.s. termination, finite `E[τ]`,
  zero error on every reachable stopping path, and the hypothesis of a zero transition.
  Stopping at `t = 0` is harmless (it forces `M = 1`). Settlement check: Burnashev (1976) and
  Polyanskiy–Poor–Verdú (2011) give first-order zero-error VLF capacity `C` when a zero
  transition exists. Naghshvar–Javidi–Wigger (2015) give `log M / C + log(1/ε)/C₁ + K`
  achievability, and Yavas–Tan (2025) with Yavas (arXiv:2609.11368, Sept 2026) pin down the
  coefficient of the `log N` second-order term of VLF codes at a fixed `ε` (for `C₁ < ∞`). All of these assume `C₁ < ∞` or
  `ε > 0`, so none gives an additive `O(1)` bound for **zero** error with `C₁ = ∞`. The
  nonzero `log N` term at fixed `ε` suggests that the `O(1)` question is substantive.
  **Caveat:** neither Burnashev (1976) nor PPV (2011) poses the `O(1)` question verbatim, and
  the `O(log log M)` "standard two-phase" figure above is the catalog's own reconstruction
  (`[heuristic]`).
- **Provenance found (2026-11-28).** The PPV journal version is reachable at
  <https://www.mit.edu/~6.454/papers/vbf_journal.pdf> (draft dated April 18, 2011). Its
  Section IV.A, "Zero-error communication / No termination symbol", eq. (133), quotes
  Burnashev: if $C_1 = \infty$ then $\log M_f^*(\ell, 0) \ge \ell C - a\sqrt{\ell\log\ell} +
  O(\log\ell)$. PPV add that "the bound $\sqrt{\ell\log\ell}$ on the penalty term is rather
  loose". Their Theorem 8 gives $\log_2 M_f^*(\ell,0) = \ell C + O(1)$ for the BEC only, and
  Theorem 9 gives $M_f^*(\ell,0) = 1$ when $C_1 < \infty$. So the literature bound for a
  general channel with a zero transition has a $\sqrt{\ell\log\ell}$ penalty, and $O(1)$ is known
  only for the BEC. That makes the `Statement` a sharpening of PPV (133), which PPV suggest is
  loose. MacEachern's Lean proof (2026) proves the `Statement`; see the first bullet under
  "What is known".
- **Certificate** `lean/InfoTheory/Known/Certificates/ZeroErrorFeedbackVariableLength.lean`:
  `pathProb_nonneg`; `isStopPath_fixed_iff` (fixed-length stopping rules have exactly the
  intended first-stopping paths); and the regression on the binary noiseless channel. There,
  `noiseless_isZeroErrorVLFCode` and `noiseless_expectedStopTime` show that one-shot
  transmission is a zero-error VLF code with `E[τ] = 1 = log₂ 2 / C`. `noiseless_hyp` and
  `noiseless_bound_M2` show that the channel meets the hypotheses of `Statement` and that the
  bound holds at `M = 2` with `C₀ = 0`.
