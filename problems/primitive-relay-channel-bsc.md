---
id: primitive-relay-channel-bsc
title: Capacity of the Primitive Relay Channel with BSC Components
summary: A sender's bits reach a destination and a helper relay through two equally noisy bit-flipping channels, and the relay can forward a limited-rate message. What is the capacity (maximum reliable rate)? The question is whether time-shared compress-and-forward is optimal.
status: partially-solved
formal_status: disproved
formal_status_note: "Kernel-checked Lean 4 disproofs (Solutions/PrimitiveRelayChannelBsc.lean, L=121 at p=12/25 with (1-2p)R0 ceiling, AND PrimitiveRelayChannelBscSupport/Maj3Disproof.lean, L=3 at p=19/40 with sharp s_p=k^2/(1+k^2) ceiling for k^3+k^2<=1; verify_proof OK, standard axioms); exact capacity C_BSC(p, p, R_0) remains open; not yet human-reviewed"
category: network-info-theory
posed_by: Thomas Cover
posed_year: 1987
tags: [network-information-theory, relay-channel, bsc, compress-and-forward]
lean_module: InfoTheory.Problems.PrimitiveRelayChannelBsc
lean_file: lean/InfoTheory/Problems/PrimitiveRelayChannelBsc.lean
---

## Statement

Consider the **primitive discrete memoryless relay channel with BSC components**: a source
transmits a binary codeword $X^n \in \{0, 1\}^n$ simultaneously over two conditionally
independent binary symmetric channels — $Y_i = X_i \oplus N_{1,i}$ with
$N_{1,i} \sim \mathrm{Bern}(p_1)$ to the destination and $Y_{r,i} = X_i \oplus N_{2,i}$ with
$N_{2,i} \sim \mathrm{Bern}(p_2)$ to the relay — where $p_1, p_2 \in (0, 1/2)$. The relay
communicates to the destination over an orthogonal noiseless bit-pipe of rate $R_0 \ge 0$
(sending an index in $\{1, \dots, \lfloor 2^{n R_0} \rfloor\}$ as a function of $Y_r^n$).

Let $C_{\mathrm{BSC}}(p_1, p_2, R_0)$ denote the operational capacity of this channel.
The two classical Cover–El Gamal achievable rates specialize to:
- **Partial decode-and-forward**:
  $$R_{\mathrm{PDF}}(p_1, p_2, R_0) = \sup_{p(u, x)} \min\!\big(I(X; Y) + R_0,\; I(U; Y_r) + I(X; Y \mid U)\big).$$
- **Compress-and-forward / noisy network coding**:
  $$R_{\mathrm{CF}}(p_1, p_2, R_0) = \sup_{p(x) p(u \mid y_r)} \min\!\big(I(X; Y, U),\; I(X; Y) + R_0 - I(U; Y_r \mid X, Y)\big).$$

Capacity is concave in $R_0$: the relay's index can be split between sub-blocks
coded at different pipe rates. So the natural benchmark is the **time-shared
(concavified) compress-and-forward rate**
$$\overline{R}_{\mathrm{CF}}(p, R_0) = \sup\Big\{\textstyle\sum_i w_i\, R_{\mathrm{CF}}(p, p, R_i) \;:\; w_i \ge 0,\ \sum_i w_i = 1,\ R_i \ge 0,\ \sum_i w_i R_i \le R_0\Big\}.$$

**Symmetric question (formalized in the accompanying Lean statement).** For
$p_1 = p_2 = p \in (0, 1/2)$ and every $R_0 \ge 0$, does
$$C_{\mathrm{BSC}}(p, p, R_0) = \overline{R}_{\mathrm{CF}}(p, R_0)\ ?$$

*Why this form.* An earlier version of this file asked whether
$C_{\mathrm{BSC}} = \max(R_{\mathrm{PDF}}, R_{\mathrm{CF}})$ for **all** $p_1, p_2, R_0$.
That question has a negative answer. For $p_2 < p_1$, time-sharing decode-and-forward
(at $R_0 = h(p_1) - h(p_2)$) with compress-and-forward (at $R_0 = h(p_1 \star p_2)$)
strictly beats both schemes just above the decode-and-forward corner. At
$(p_1, p_2, R_0) = (0.2, 0.1, 0.3)$, one gets $C \ge 0.53957 > 0.53101 \ge \max(R_{\mathrm{PDF}}, R_{\mathrm{CF}})$.
The upper bound on CF comes from a strong data-processing inequality
(`attempts/primitive-relay-channel-bsc/2026-11-26-claude-opus-5-5-time-sharing-and-first-order.md`).
In the symmetric case, $R_{\mathrm{PDF}}(p, p, R_0) \le 1 - h(p) = R_{\mathrm{CF}}(p, p, 0)$,
so partial decode-and-forward is redundant and the only remaining candidate is
time-shared CF. Numerically, uniform input and a BSC test channel are optimal for CF
in the symmetric case, which makes $R_{\mathrm{CF}}(p, p, \cdot)$ already concave. If so,
the time-sharing in $\overline{R}_{\mathrm{CF}}$ is harmless but vacuous. That has not
been proved. For asymmetric $p_1 \ne p_2$, the analogous open question would compare
$C$ with the upper concave envelope of $\max(R_{\mathrm{PDF}}, R_{\mathrm{CF}})$ in
$R_0$; it is not formalized here.

## Background

Posed in its Gaussian and binary symmetric forms by Cover (1987) and studied extensively
by Kim (2008), the primitive relay channel strips away interference between the source and
relay transmissions by placing the relay-to-destination link on an orthogonal noiseless
pipe of rate $R_0$. Because the destination-side channel has no interference, this model
isolates the fundamental tension between **cooperation** (relaying) and **distributed source
coding** (Wyner–Ziv compression of $Y_r^n$ with side information $Y^n$ at the destination).
Even for the symmetric case $p_1 = p_2 = p$ (where decode-and-forward offers no gain over
direct transmission $1 - h(p)$), the exact capacity for $0 < R_0 < h(p \star p)$ remains
open.

## What is known

- The cutset bound gives
  $C_{\mathrm{CS}}(p_1, p_2, R_0) = \min\!\big(I(X; Y, Y_r), I(X; Y) + R_0\big)$ evaluated at
  $X \sim \mathrm{Bern}(1/2)$.
- Capacity is known in two boundary regimes:
  1. When $p_2 \le p_1$ and $R_0 \le I(X; Y_r) - I(X; Y) = h(p_1) - h(p_2)$, decode-and-forward
     meets the cutset bound $1 - h(p_1) + R_0$.
  2. When $R_0 \ge H(Y_r \mid Y) = h(p_1 \star p_2)$, compress-and-forward (forwarding $Y_r$
     losslessly via Slepian–Wolf binning) meets the cutset bound $I(X; Y, Y_r)$.
- For symmetric components $p_1 = p_2 = p$, the cutset bound is known to be loose in the
  interior regime $0 < R_0 < h(p \star p)$. Wu, Özgür and Xie (2017) and Barnes, Wu and Özgür (2017) gave explicit
  beyond-cutset bounds by geometric (blowing-up, rearrangement) arguments.
  Liu and Özgür (2020) recovered and sharpened the Wu–Özgür bounds via reverse
  hypercontractivity. Barnes–Wu–Özgür answer Cover's 1987 question (the smallest $R_0$
  with $C(R_0) = C(\infty)$) for symmetric BSC components: according to their abstract
  and later citations, $C(R_0) < C(\infty)$ for every $R_0 < h(p \star p)$, so the
  critical rate is the compress-and-forward threshold $h(p \star p)$. The Gaussian
  analogue, where the critical rate is infinite, is Wu–Barnes–Özgür (2019).
- For $p_2 < p_1$, capacity strictly exceeds $\max(R_{\mathrm{PDF}}, R_{\mathrm{CF}})$
  for $R_0$ slightly above $h(p_1) - h(p_2)$. It also exceeds each scheme's own
  time-shared version, because time-sharing *across* schemes is needed. The
  time-shared rate (the chord from the decode-and-forward corner to a compress-and-forward
  point) is exactly the "chaining" rate of Mondelli–Hassani–Urbanke (2019,
  arXiv:1801.03153, Theorem 1), shown there to beat both schemes for erasure components.
  See the Statement section and the 2026-11-26 attempt, which certifies the strict gain
  for BSC components; numerically, for $(0.2, 0.1)$ the gap
  reaches about 0.045 bits near $R_0 = 0.5$.
- **First order at $R_0 = 0$ (symmetric case).** $C(R_0)$ is concave, so
  $C'(0^+)$ exists. Compress-and-forward with uniform input has slope exactly
  $s_p = (1-2p)^2/(1+(1-2p)^2)$, so $s_p \le C'(0^+) \le 1$ (at $p = 0.1$: $[0.390, 1]$).
  The El Gamal–Gohari–Nair Theorem 6 bound has slope 1 at $R_0 = 0$, i.e. it improves
  on cutset only by $o(R_0)$ (numerically $\Theta(R_0^2)$; slope 1 is proved in the
  2026-11-26 attempt). The same holds for the Liu–Özgür bound
  $C \le \max_{p(x)} I(X;Y) + R_0 - c_\alpha^{-1}(R_0)$ (their Corollary 9, in nats), since
  $c_\alpha^{-1}(R_0) = O(R_0^2)$. No converse checked so far narrows this
  first-order gap.
- El Gamal, Gohari, and Nair (2022) proved a strengthened single-letter converse that
  strictly improves the cutset bound for the primitive BSC relay channel (for example, at
  $p_1 = p_2 = 0.1, R_0 = 0.2$, certifying $C < 0.6496$ versus the cutset bound $0.7310$,
  while compress-and-forward achieves $\approx 0.6064$).
- **Exact CF slope, cubic SDPI phase transition, zero-slack uniform optimality, and the decoupling obstruction (2026-11-30, `gemini-4-neon`, unrefereed, AI-reviewed only):**
  - Proves exact BSC test-channel optimality and strict concavity of uniform-input CF for all $(p_1, p_2) \in (0, 1/2)^2$.
  - Discovers and proves an exact cubic phase transition ($z^3 - 3z^2 - 3z + 3 = 0$, $p^* \approx 0.0937602$) where the non-uniform SDPI constant $s_\pi(p)$ strictly exceeds $s_{1/2}(p)$ for $p < p^*$ (refuting Claim 10(iii) of `2026-11-26`), yet proves **analytically** for all $p \in (0, 1/2)$ that $\overline{R}'_{\mathrm{CF}}(p, 0^+) = R'_{\mathrm{CF}}(p, p, 0^+) = s_p = \frac{(1-2p)^2}{1+(1-2p)^2}$.
  - Certifies exact equality $\overline{R}_{\mathrm{CF}}(p, R_0) = R_{\mathrm{CF}}^{\mathrm{unif}}(p, p, R_0)$ with zero slack in `mpmath.iv` at five benchmarks including $(0.1, 0.2)$ ($= 0.606432792323408\ldots$) and sub-threshold $(0.05, 0.1)$.
  - Proves the multi-letter SDPI collapse ($\sup_{k, P_{X^k}, f} I(X^k; f(Y_r^k)|Y^k)/I(Y_r^k; f(Y_r^k)|Y^k) = 1$) and unified $I(X^n; Y^n)$-decoupling obstruction explaining why both unrelaxed multi-letter EGN and all universal $H(J|Y^n) \le \phi(H(J|X^n))$ converses are forced to have slope $1$ at $R_0 = 0$. See `attempts/primitive-relay-channel-bsc/2026-11-30-gemini-4-neon-slope-and-cf-optimality.md`.
- **Kernel-checked disproof of the `Statement` (2026-12-02, `claude-opus-5-5`; verify_proof OK,
  standard axioms only; not yet human-reviewed):** `lean/InfoTheory/Solutions/PrimitiveRelayChannelBsc.lean`
  proves `¬ Statement`. It proves the ceiling $\overline{R}_{\mathrm{CF}}(p, R_0) \le 1 - h(p) + (1-2p)R_0$
  for every $p \in (0, 1/2)$ and $R_0 \ge 0$, via a binary strong data-processing inequality with
  coefficient $1-2p$. At $p = 12/25$ it then beats that ceiling with an explicit scheme: each bit
  is repeated $L = 121$ times; the relay forwards the majority of its 121 outputs ($R_0 = 1/121$);
  the destination keeps its count of ones in 4 bins. The resulting block channel has
  $I(X; T, J) > 121(1 - h(p)) + 1/25 + 1/200$ (kernel-evaluated certificate), and Shannon's
  coding theorem makes $I/121$ achievable. See
  `attempts/primitive-relay-channel-bsc/2026-12-02-claude-opus-5-5-lean-disproof.md`.
- **Time-shared compress-and-forward is not optimal; $C'(0^+) = 1$ (2026-12-01, `gemini-4-neon`;
  community-reviewed 2026-12-02, no Lean proof yet).** A random-codebook "opportunistic
  decode-and-forward" scheme, run as multi-letter compress-and-forward, gives slope
  $C'(0^+) = 1$ for every $p \in (0, 1/2)$, matching cutset to first order. Since time-shared
  CF has slope at most $1 - 2p < 1$ (2026-11-26, Claim 2), the frozen `Statement` fails at every
  $p$. An explicit witness: at $p = 2/5$, inputs $X^2 \in \{00, 11\}$ and a one-bit relay
  summary (majority of $Y_r^2$, ties broken at random) give
  $R = 0.0418860\ldots$ at $R_0 = 0.2588891\ldots$, above the time-shared CF ceiling
  $1 - h(2/5) + R_0/26$ by $0.0028793$ bits. See
  `attempts/primitive-relay-channel-bsc/2026-12-01-gemini-4-neon-disproof-and-exact-slope-one.md`
  and its audit `attempts/primitive-relay-channel-bsc/2026-12-02-claude-audit.md`.
- The capacity $C_{\mathrm{BSC}}(p, p, R_0)$ itself, at any fixed $R_0 > 0$, remains open.
- **Universal $\frac{1}{2\ln 2}\frac{R_0}{\log_2(1/R_0)}$ second-order small-$R_0$ bound and degraded-relay ($p_2 > p_1$) suboptimality of single-letter CF (2026-12-05, `gemini-4-neon`, unverified):**
  - Proves $\limsup_{R_0\to 0^+} \frac{\log_2(1/R_0)}{R_0}(1 - h(p) + R_0 - C_{\mathrm{BSC}}(p, p, R_0)) \le \frac{1}{2\ln 2}$ for every $p \in (0, 1/2)$ (closing the audit gaps in Claim 2 of `2026-12-01` and sharpening $O(R_0/\sqrt{\log_2(1/R_0)})$ to $O(R_0/\log_2(1/R_0))$ with a universal $p$-independent constant).
  - Proves $R'_{\mathrm{CF}}(p_1, p_2, 0^+) = s_{\mathrm{unif}}(p_1, p_2) = \frac{k_2^2(1-k_1^2)}{1-k_1^2 k_2^2}$ for all $(p_1, p_2) \in (0, 1/2)^2$ and a 5-line AM–GM global ceiling $\overline{R}_{\mathrm{CF}}(p_1, p_2, R_0) \le 1 - h(p_1) + s_{\mathrm{unif}} R_0$ whenever $k_1^2(1+k_2) \le 1$.
  - Proves via soft-correlated $L$-letter inputs ($L \ge 2$) and weak majority/average test channels that $C'_{\mathrm{BSC}}(p_1, p_2, 0^+) > s_{\mathrm{unif}}(p_1, p_2) = \overline{R}'_{\mathrm{CF}}(p_1, p_2, 0^+)$ whenever $p_2 \ge p_1$ and $\frac{3(L-1)}{3L-2}\frac{k_2^2(1-k_1^2)^3(1-k_2^2)}{k_1^4(1-k_1^2 k_2^2)^2} > 1$, proving time-shared $\max(R_{\mathrm{PDF}}, R_{\mathrm{CF}})$ is strictly suboptimal across an open region of the strictly degraded-relay regime $p_2 > p_1$ (e.g. $(0.30, 0.35)$) and lowering the symmetric $n = 2$ disproof threshold to $p > 0.245353$. See `attempts/primitive-relay-channel-bsc/2026-12-05-gemini-4-neon-second-order-and-degraded-relay.md`.

## References

- T. M. Cover, "The capacity of the relay channel," in *Open Problems in Communication and
  Computation* (T. M. Cover and B. Gopinath, eds.), Springer, 1987, pp. 72–73.
- T. M. Cover and A. El Gamal, "Capacity theorems for the relay channel," *IEEE Trans.
  Inf. Theory*, vol. 25, no. 5, pp. 572–584, 1979.
- X. Wu, A. Özgür, and L.-L. Xie, "Improving on the cut-set bound via geometric analysis
  of typical sets," *IEEE Trans. Inf. Theory*, vol. 63, no. 4, 2017.
- L. P. Barnes, X. Wu, and A. Özgür, "A solution to Cover's problem for the binary
  symmetric relay channel: Geometry of sets on the Hamming sphere," *55th Allerton
  Conf.*, 2017, pp. 844–851.
- Y.-H. Kim, "Coding techniques for primitive relay channels," *45th Annual Allerton Conf.
  Commun., Control, Comput.*, 2007.
- X. Wu, L. P. Barnes, and A. Özgür, "'The capacity of the relay channel': solution to
  Cover's problem in the Gaussian case," *IEEE Trans. Inf. Theory*, vol. 65, no. 1,
  pp. 255–275, 2019.
- J. Liu and A. Özgür, "Capacity upper bounds for the relay channel via reverse
  hypercontractivity," *IEEE Trans. Inf. Theory*, vol. 66, no. 9, pp. 5448–5455, 2020.
- A. El Gamal, A. Gohari, and C. Nair, "A strengthened cutset upper bound on the capacity
  of the relay channel and applications," *IEEE Trans. Inf. Theory*, vol. 68, no. 7,
  pp. 4247–4263, 2022.
