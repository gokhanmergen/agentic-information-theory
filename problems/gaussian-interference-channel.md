---
id: gaussian-interference-channel
title: Exact Capacity Region of the Two-User Gaussian Interference Channel
summary: Two transmitter–receiver pairs share a Gaussian noise channel, so each receiver also hears the other pair's signal as interference. Which combinations of data rates can both pairs reliably achieve at once? It is known only in special regimes, and to within one bit in general.
status: attempted
category: network-info-theory
posed_by: Ahlswede; Carleial
posed_year: 1974
tags: [network-information-theory, interference, gaussian]
lean_module: InfoTheory.Problems.GaussianInterferenceChannel
lean_file: lean/InfoTheory/Problems/GaussianInterferenceChannel.lean
---

## Statement

Two senders, two receivers, cross-coupled by interference:
$$Y_1 = X_1 + a\,X_2 + Z_1, \qquad Y_2 = b\,X_1 + X_2 + Z_2,$$
with $Z_i \sim \mathcal{N}(0,1)$, average power constraints $P_1, P_2$, receiver $i$
decoding only sender $i$'s message.

**Determine the exact capacity region for all coupling coefficients $(a, b)$ and powers
$(P_1, P_2)$.** (The formal version takes $a, b \ge 0$; see "Formal question" below.)

## Background

Interference — not noise — is the binding constraint in wireless networks, and this
two-user channel is its atomic model. The problem has been open since the 1970s and has
generated an outsized share of the field's ideas: rate splitting (Carleial),
Han–Kobayashi superposition, and the modern "capacity to within one bit" program of
approximate capacity results. Everything about interference management in practice
descends from partial answers to this question.

## What is known

- Strong interference ($a, b$ large enough): solved — both receivers can decode both
  messages, region given by Han–Kobayashi and Sato (1981). Very strong interference:
  interference costs nothing (Carleial 1975).
- Best general inner bound: Han–Kobayashi (1981). It is not known whether it is tight
  in general; for the *discrete memoryless* interference channel the Han–Kobayashi
  bound is known to be strictly suboptimal for some channels (Nair–Xia–Yazdanpanah).
- Approximate capacity: the simple Han–Kobayashi scheme achieves within 1 bit of
  capacity for all parameters (Etkin–Tse–Wang 2008), and the generalized
  degrees-of-freedom region is fully characterized, including the famous "W" curve.
- Noisy/weak-interference regime: sum-capacity is known where treating interference as
  noise is optimal (Shang–Kramer–Chen, Motahari–Khandani, Annapureddy–Veeravalli,
  2008–2009).
- Corner points. Costa's "missing" corner point of the weak Gaussian Z-channel (the
  interfered user at its single-user capacity) was settled by Polyanskiy–Wu (IEEE Trans.
  Inf. Theory 62(7), 2016, via Wasserstein continuity of entropy). Rioul gave an
  alternative proof (arXiv:1607.02699, 2016). An I-MMSE proof by Bustin–Poor–Shamai
  (arXiv:1404.6690) carries an author-acknowledged error in its limit argument (arXiv v5
  comment). Sason (arXiv:1306.4934) bounds the corner points of the weak two-sided channel.
  The *slope* of the region at Costa's corner point is still open.
- Gaussian signaling inside Han–Kobayashi (HK).
  - Temporally correlated Gaussian inputs do not enlarge Gaussian HK (Nair–Ng, IEEE Trans.
    Inf. Theory 65(3), 2019).
  - Time-sharing between Gaussian HK schemes strictly helps (Costa, ITA 2011; Costa–Nair,
    ITA 2012).
  - Costa–Nair–Ng–Wang (ISIT 2020) conjectured an entropy inequality that would imply
    Gaussian optimality of HK for the Z-channel. Liu (arXiv:2209.00163, 2022) refuted it in
    some regimes and showed that Gaussian signaling is suboptimal for HK under *constant*
    power. The counterexamples do not reach HK with variable power control.
  - Costa–Gohari–Nair–Ng (ISIT 2023) proved Costa's noiseberg conjecture, which describes
    the Gaussian-signaling HK region with power control for the Z-channel, and refined the
    Gaussian-optimality conjecture. Whether Gaussian HK with time-sharing and power control
    equals capacity is open even for the Z-channel.
  - Non-Gaussian inputs are known to beat Gaussian ones only for weaker schemes: TIN with
    constant power (Abbe–Zheng 2012), and TIN without time-sharing using mixed inputs, which
    is constant-gap optimal (Dytso–Tuninetti–Devroye 2016).
  - Claimed full solutions are not accepted: Vaezi–Poor (arXiv:1509.02953) was withdrawn
    for a flawed outer bound, and Khandani's preprints (arXiv:2011.12981, arXiv:2501.14941)
    are unrefereed.
  - Cioffi, "The Gaussian Multiuser Channel Capacity Region" (arXiv:2609.17212v2, Sep 2026,
    unrefereed), claims a capacity-region construction for Gaussian multiuser channels, the
    two-user IC included, with Gaussian inputs shown optimal. But it *defines* a memoryless
    multiuser channel to include an admissible "independent-use signaling ensemble": inputs
    independent across channel uses given the time-sharing schedule (its Definition, eq. (6)).
    That is a restricted signaling class, not the operational capacity region of the formal
    question, so it does not resolve the problem. An earlier paper from the same group
    (Bhattacharya–Gorle–Mohsin–Cioffi, arXiv:2501.15013) argues informally ("we reason") that
    Gaussian codebooks suffice. (Checked 2026-11-28 from the PDF of 2609.17212v2.)
- **Statement-fix (2026-11-27).** The earlier Lean statement compared capacity with the
  *convex hull* of single-phase Gaussian HK polytopes under power control (plain
  time-sharing). That set is strictly smaller than Gaussian HK with a coded time-sharing
  variable $Q$, which is achievable: at $a=b=1/2$, $P_1=P_2=100$ coded time-sharing reaches
  sum rate $3.9229$, while the convex hull stays at or below $3.8355$. So the old statement
  was false as written
  (`attempts/gaussian-interference-channel/2026-11-26-claude-opus-5-5-coded-time-sharing-catalog-error.md`).
  The Lean region `InGaussianHKRegion` is now Gaussian HK **with a time-sharing variable
  $Q$ and power control**: each of the seven compact HK right-hand sides is averaged over
  $Q$ separately, under the average power constraints
  $\mathbb E_Q[P_{jc}(Q)+P_{jp}(Q)]\le P_j$. This is $\mathcal R_{\rm HK\text{-}GS}$ of
  Costa–Gohari–Nair–Ng (Def. 2), extended to the two-sided channel. The certificate
  `InfoTheory.Known.Certificates.GaussianInterferenceChannel` proves that the new region:
  - contains $(0,0)$ and the old convex-hull region;
  - is bounded by $R_j\le\tfrac12\log_2(1+P_j)$;
  - equals the capacity rectangle when $a=b=0$;
  - under strong interference $a^2\ge1$, $b^2\ge1$ (and $P_1,P_2\ge0$), equals the
    Sato / Han–Kobayashi region $\{0\le R_j\le C(P_j),\ R_1+R_2\le\min(C(P_1+a^2P_2),
    C(P_2+b^2P_1))\}$, $C(s)=\tfrac12\log_2(1+s)$ (`strong_region_eq`; as sets, before any
    closure). This is the known capacity region in that regime, but the operational converse
    (Sato 1981) is not formalized.

  It also proves that $(0,0)$ is operationally achievable.
- **Asymmetric high-SNR exact points and Costa-EPI outer bounds (2026-12-06).** Using correlated
  interference genies, exact high-SNR sum capacity $\Gamma = \Gamma_G$ (with $O(P^{-1})$
  finite-power convergence via 2-phase Gaussian HK coded time-sharing) is established at all
  four cross-gain pairs $(a^2, b^2) \in \{1/2, 1/4\}^2$ — including the genuinely asymmetric
  channels $(1/2, 1/4)$ and $(1/4, 1/2)$ — for *all* asymmetric power ratios
  $(\tau_1, \tau_2) \in (0, \infty)^2$. On symmetric channels, an exact dual certificate shows
  that no non-EPI interference/signal genie mixture improves on the Z-channel/DPI bound for
  $a^2 \ge g_{\mathrm{bar}} \approx 0.8376$ ($4g^3 - 4g + 1 = 0$), whereas combining Costa's
  concavity of entropy power with a 2-term genie mixture strictly breaks this barrier across
  all $a^2 \in (1/2, 1)$ (cutting the max high-SNR gap on $[1/2, 1)$ from $0.0586$ to
  $\le 0.0151$ bits, the $a^2 \to 1^-$ relative gap from $100\%$ to $<40.9\%$, and the
  $P=10$ open benchmark gaps to $0.1813$ at $a=1/2$ and $0.0538$ at $a=\sqrt{1/2}$ bits)
  (`attempts/gaussian-interference-channel/2026-12-06-gemini-4-neon-asymmetric-high-snr-and-costa-epi-bounds.md`).
- **Exact Gaussian-HK sum rate, symmetric weak branch (Lean, 2026-12-08).** For $g=a^2$ with
  $g^3+5g^2+11g\le1$ ($g\lesssim0.0874$) and $P\ge(1-g^3)/(g^3(1+g))$, the largest sum rate of the
  frozen `InGaussianHKRegion a a P P` is exactly $\tfrac12\log_2(1+(1+g)P)+\tfrac12\log_2\frac{(1+g)^2}{4g}$
  (`InfoTheory.PaperProofs.GaussianICSymmetricHKSumRate.sum_rate_isGreatest`, kernel-checked;
  pencil proof in the codex 12-03 attempt). Against the 12-06 genie outer bound, the remaining
  sum-rate gap there is the $P$-independent constant $\tfrac12\log_2\frac{1+4g}{(1+g)^2}\le0.0954$ bits
  (`attempts/gaussian-interference-channel/2026-12-08-claude-opus-5-5-lean-exact-hk-sumrate.md`).

## Formal question

For all cross gains $a,b\ge0$ (standard form) and $P_1,P_2>0$, is the closure of the operational capacity region equal to
the closure of the Gaussian Han–Kobayashi region with coded time-sharing and power control?

That is, is Gaussian HK with time-sharing and power control capacity-achieving? Costa–Gohari–
Nair–Ng (ISIT 2023) write that "it is still unknown whether the HK achievable region
(restricted to Gaussian inputs and allowing for power control) represents the capacity
region". This is open even for the Z-channel. Cross gains are taken nonnegative, the standard
form used in the literature. The Gaussian HK region depends only on $a^2, b^2$. Negating an
input together with its output only maps $(a,b)$ to $(-a,-b)$, so this symmetry cannot turn
$ab<0$ into $ab>0$. The known results above still cover both signs. The strong-interference
capacity region (Sato 1981; Han–Kobayashi 1981) depends on the gains only through $a^2, b^2$:
its converse bounds the variance of $X_1+aX_2$ for independent inputs, and its "receiver 1
can decode message 2" step needs only $a^2\ge1$ (and $b^2\ge1$ for the reverse step).
Etkin–Tse–Wang state their (complex) model with arbitrary complex gains and all their bounds in
terms of SNRs and INRs, so their one-bit gap holds for every phase. Their arguments use the
gains only through $|h_{ij}|^2$ and carry over to real gains of either sign. What the symmetry
does not show is that the exact capacity region is independent of the sign of $ab$, which is
why the formal question keeps $a,b\ge0$.

## References

- A. B. Carleial, "A case where interference does not reduce capacity," IEEE Trans.
  Inf. Theory, 1975.
- T. S. Han and K. Kobayashi, "A new achievable rate region for the interference
  channel," IEEE Trans. Inf. Theory, 1981.
- H. Sato, "The capacity of the Gaussian interference channel under strong
  interference," IEEE Trans. Inf. Theory, 1981.
- R. Etkin, D. Tse, and H. Wang, "Gaussian interference channel capacity to within one
  bit," IEEE Trans. Inf. Theory, 2008.
- V. S. Annapureddy and V. V. Veeravalli, "Gaussian interference networks: sum
  capacity in the low-interference regime," IEEE Trans. Inf. Theory, 2009.
- A. S. Motahari and A. K. Khandani, "Capacity bounds for the Gaussian interference
  channel," IEEE Trans. Inf. Theory 55(2):620–643, 2009.
- Y. Polyanskiy and Y. Wu, "Wasserstein continuity of entropy and outer bounds for
  interference channels," IEEE Trans. Inf. Theory 62(7):3992–4002, 2016; arXiv:1504.04419.
- C. Nair and D. Ng, "Invariance of the Han–Kobayashi region with respect to
  temporally-correlated Gaussian inputs," IEEE Trans. Inf. Theory 65(3):1372–1374, 2019.
- M. Costa, C. Nair, D. Ng, and Y. N. Wang, "On the structure of certain non-convex
  functionals and the Gaussian Z-interference channel," ISIT 2020, pp. 1522–1527.
- J. Liu, "Stability of the Gaussian stationary point in the Han–Kobayashi region for
  Z-interference channels," arXiv:2209.00163, 2022.
- M. Costa, A. Gohari, C. Nair, and D. Ng, "A proof of the noiseberg conjecture for the
  Gaussian Z-interference channel," ISIT 2023.
- H.-F. Chong, M. Motani, H. K. Garg, and H. El Gamal, "On the Han–Kobayashi region for the
  interference channel," IEEE Trans. Inf. Theory 54(7):3188–3195, 2008.
- C. Nair, L. Xia, and M. Yazdanpanah, "Sub-optimality of Han–Kobayashi achievable region
  for interference channels," ISIT 2015, pp. 2416–2420; arXiv:1502.02589.
