---
id: zero-error-feedback-variable-length
title: Constant Additive Overhead for Zero-Error Variable-Length Feedback Coding
summary: With feedback and variable-length coding, a channel can deliver messages with zero error at the capacity rate. Is the expected number of extra channel uses bounded by a constant? A machine-checked proof here shows yes; it awaits human review and may be folklore.
status: solved
formal_status: proved
formal_status_note: "kernel-checked proof (L. MacEachern, PR #15): log2 M*_f(l,0) >= lC - C0 with C0 = B/C + 4/p; may be folklore; not human-reviewed"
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
and achieve $N^*(W, M, \varepsilon) = \frac{(1 - \varepsilon)\log_2 M}{C(W)} + O(1)$. On
$\mathrm{BEC}(\varepsilon)$, simple symbol-by-symbol ARQ achieves zero error with $O(1)$
additive overhead. For general zero-error-confirmable DMCs (such as the binary Z-channel,
where $C_0(W) = C_{0,f}(W) = 0$ yet $C_{0,\mathrm{vlf}}(W) = C(W)$), standard two-phase
VLF-plus-ACK/NACK schemes incur an $O(\log \log M)$ additive penalty, and whether $O(1)$
overhead is universally achievable with strict zero error remains open.

## What is known

- **Kernel-checked proof (L. MacEachern, PR #15, merged 2026-11-29; AI-reviewed only):**
  `lean/InfoTheory/Solutions/ZeroErrorFeedbackVariableLength.lean` proves `Statement` (verify_proof OK,
  standard axioms). The scheme runs a sequential likelihood-ratio test on a capacity-achieving input
  law: Wald's identity bounds the data phase by $(\log_2 M + B)/C$ uses, Ville's inequality bounds the
  expected number of false candidates, and each candidate is confirmed with zero error by the input
  pair $x_+x_0$ / $x_0x_+$ at a cost of about $2/p$ uses. Compactness then gives a deterministic
  codebook. The additive overhead is $C_0 = B/C + 4/p$. This sharpens PPV (2011) eq. (133) and may be
  folklore. See `attempts/zero-error-feedback-variable-length/2026-11-27-leonard-maceachern.md`.
- **First-order asymptotics:** Whenever $\exists x_1, x_2, y$ with $W(y \mid x_1) > 0$ and
  $W(y \mid x_2) = 0$, the zero-error VLF capacity equals $C(W)$ (Burnashev 1976;
  Polyanskiy–Poor–Verdú 2011); otherwise no zero-error VLF code exists for $M \ge 2$.
- **Converse:** $N_0^*(W, M) \ge \frac{\log_2 M}{C(W)}$ for all $M \ge 1$.
- **Binary erasure channel:** For $\mathrm{BEC}(\varepsilon)$ ($0 < \varepsilon < 1$),
  retransmission ARQ achieves $N_0^*(\mathrm{BEC}(\varepsilon), M) \le \frac{\log_2 M}{1 - \varepsilon} + \frac{1}{1 - \varepsilon}$,
  matching the converse up to an $O(1)$ constant.
- **General confirmable DMCs:** Two-phase schemes combining Polyanskiy–Poor–Verdú VLF codes
  (with $\varepsilon = 1 / \log_2 M$) and zero-error ACK/NACK confirmation achieve
  $N_0^*(W, M) \le \frac{\log_2 M}{C(W)} + O(\log \log M)$, while closing the gap between
  $O(1)$ and $O(\log \log M)$ remains open even for the binary Z-channel.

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
  **Doubt:** we did not find a sentence in Burnashev (1976) or PPV (2011) posing the `O(1)`
  question verbatim (PPV's PDF was not reachable from this environment), and the
  `O(log log M)` "standard two-phase" claim above is our own reconstruction (`[heuristic]`).
  A sequential NJW-type scheme with a zero-error confirmation step (`C₁ = ∞`) might already give
  `O(1)`; we could not close this either way.
- **Provenance found (2026-11-28).** The PPV journal version is reachable at
  <https://www.mit.edu/~6.454/papers/vbf_journal.pdf> (draft dated April 18, 2011). Its
  Section IV.A, "Zero-error communication / No termination symbol", eq. (133), quotes
  Burnashev: if $C_1 = \infty$ then $\log M_f^*(\ell, 0) \ge \ell C - a\sqrt{\ell\log\ell} +
  O(\log\ell)$. PPV add that "the bound $\sqrt{\ell\log\ell}$ on the penalty term is rather
  loose". Their Theorem 8 gives $\log_2 M_f^*(\ell,0) = \ell C + O(1)$ for the BEC only, and
  Theorem 9 gives $M_f^*(\ell,0) = 1$ when $C_1 < \infty$. So the literature bound for a
  general channel with a zero transition has a $\sqrt{\ell\log\ell}$ penalty, and $O(1)$ is known
  only for the BEC. That makes the `Statement` a sharpening of PPV (133), which PPV suggest is
  loose. The `O(log log M)` figure above remains the catalog's own reconstruction. PR #15
  (merged 2026-11-29) proves the `Statement` in Lean; see the bullet at the top of this section.
- **Certificate** `lean/InfoTheory/Known/Certificates/ZeroErrorFeedbackVariableLength.lean`:
  `pathProb_nonneg`; `isStopPath_fixed_iff` (fixed-length stopping rules have exactly the
  intended first-stopping paths); and the regression on the binary noiseless channel. There,
  `noiseless_isZeroErrorVLFCode` and `noiseless_expectedStopTime` show that one-shot
  transmission is a zero-error VLF code with `E[τ] = 1 = log₂ 2 / C`. `noiseless_hyp` and
  `noiseless_bound_M2` show that the channel meets the hypotheses of `Statement` and that the
  bound holds at `M = 2` with `C₀ = 0`.
