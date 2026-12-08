---
id: multi-receiver-wiretap-channel
title: Secrecy Capacity of the Multi-Receiver Discrete Memoryless Wiretap Channel
summary: A transmitter sends a single confidential message over a noisy discrete memoryless broadcast channel to two legitimate receivers while keeping an eavesdropper ignorant of the message. Unlike the classical single-receiver wiretap channel, no single-letter or computable formula for the common secrecy capacity is known in general.
status: attempted
category: security-privacy
posed_by: Yeow-Khiang Chia and Abbas El Gamal
posed_year: 2010
tags: [information-theoretic-security, wiretap-channel, broadcast-channel, secrecy-capacity, single-letter-characterization, computability]
lean_module: InfoTheory.Problems.MultiReceiverWiretapChannel
lean_file: lean/InfoTheory/Problems/MultiReceiverWiretapChannel.lean
---

## Statement

Let $W(y_1, y_2, z \mid x)$ be a finite-alphabet three-receiver discrete memoryless wiretap channel
with two legitimate receivers $Y_1, Y_2$ and one eavesdropper $Z$. A transmitter wishes to send a
uniformly distributed common confidential message $M \in \{1, \dots, \lfloor 2^{nR} \rfloor\}$ to
both legitimate receivers using a stochastic encoder $P(x^n \mid m)$ and decoders
$\hat{M}_1(Y_1^n), \hat{M}_2(Y_2^n)$ such that:
1. **Reliability:** $\Pr(\hat{M}_1(Y_1^n) \neq M \text{ or } \hat{M}_2(Y_2^n) \neq M) \to 0$ as
   $n \to \infty$;
2. **Weak secrecy:** $\frac{1}{n} I(M; Z^n) \to 0$ as $n \to \infty$.

Let $C_s(W)$ denote the supremum of all achievable secrecy rates $R \ge 0$.

**Informal problem.** Determine a computable single-letter characterization of the common secrecy
capacity $C_s(W)$ for general three-receiver discrete memoryless wiretap channels
$p(y_1, y_2, z \mid x)$ (El Gamal & Kim 2010, Lecture 23, pp. 23–21 to 23–25; Chia & El Gamal
2012).

**Formal statement (Lean proxy).** Is $C_s(W)$ algorithmically computable from a rational
description of $W$? Precisely: does there exist a halting Turing machine that, given nonnegative
integer transition weights $v(x, y_1, y_2, z)$ specifying $W(y_1, y_2, z \mid x) = v(x, y_1, y_2, z)/\sum v(x, \cdot, \cdot, \cdot)$
(with nonempty input alphabet) and a rational query $(p, q, \mathrm{prec})$, always halts and
outputs `true` whenever $C_s(W) \le p/q - 1/\mathrm{prec}$ and `false` whenever
$C_s(W) \ge p/q + 1/\mathrm{prec}$?

A computable single-letter characterization of $C_s(W)$ would give a positive answer; a negative
answer would prove that no computable single-letter formula exists.

## Background

For the classical single-legitimate-receiver wiretap channel $p(y, z \mid x)$, Wyner (1975) solved
the degraded case and Csiszár and Körner (1978) established the exact single-letter secrecy
capacity
$$C_s = \max_{V - X - (Y, Z)} \big[ I(V; Y) - I(V; Z) \big].$$
When a single common confidential message must be delivered to *two* legitimate receivers $Y_1$ and
$Y_2$ while kept secret from one eavesdropper $Z$ (the broadcast wiretap / multi-receiver wiretap
channel, equivalent to a 2-state compound wiretap channel with a common eavesdropper), the
Csiszár–Körner telescoping proof breaks down: the single-letter identification of the auxiliary
random variable $V_i$ depends on the past outputs of the *active* legitimate receiver, which may
differ between $Y_1$ and $Y_2$ across coordinates $i \in \{1, \dots, n\}$.

El Gamal and Kim (*Lecture Notes on Network Information Theory*, arXiv:1001.3404v1, Lecture 23,
Section 23.4, pp. 23–21 to 23–25) present this problem alongside the Chia–El Gamal achievable
scheme combining indirect decoding, superposition / Marton coding, and Wyner wiretap binning,
leaving the general secrecy capacity open.

## What is known

- **Basic bounds.** $0 \le C_s(W) \le \min\{\log_2 |\mathcal{Y}_1|, \log_2 |\mathcal{Y}_2|\}$
  (with $0 \le C_s(W) \le \log_2 |\mathcal{Y}_1|$ certified in Lean), and by considering each
  receiver individually,
  $$C_s(W) \le \min\big\{ C_s(p(y_1, z \mid x)),\; C_s(p(y_2, z \mid x)) \big\}.$$
  More tightly, for every multi-letter prefix $V - X^n - (Y_1^n, Y_2^n, Z^n)$,
  $$C_s(W) = \sup_{n \ge 1} \frac{1}{n} \sup_{V - X^n} \big( \min\{I(V; Y_1^n), I(V; Y_2^n)\} - I(V; Z^n) \big)$$
  (Bjelaković, Boche, & Sommerfeld 2013, which holds identically under weak and strong secrecy).
- **Single-letter inner bounds.**
  - *Liang–Kramer–Poor–Shamai (2009):* Achieves
    $R_{\mathrm{LKPS}} = \max_{U - V - X} [\min\{I(V; Y_1 \mid U), I(V; Y_2 \mid U)\} - I(V; Z \mid U)]$.
  - *Chia–El Gamal (2010, 2012):* Strictly improves on simple wiretap binning in general via
    indirect decoding and private randomization auxiliaries $(U, V_1, V_2)$ with a Marton-like
    covering step; see El Gamal & Kim (2010, Lecture 23, pp. 23–22 to 23–24).
- **Solved special cases.**
  - *Less-noisy / degraded classes:* If both $Y_1$ and $Y_2$ are less noisy than $Z$ (or $Z$ is
    degraded with respect to both $Y_1$ and $Y_2$), then
    $C_s(W) = \max_{p(x)} [\min\{I(X; Y_1), I(X; Y_2)\} - I(X; Z)]$
    (Liang–Kramer–Poor–Shamai 2009; Chia–El Gamal 2012).
  - *Degraded / scalar / MIMO Gaussian broadcast wiretap channels:* Exact secrecy capacity
    established by Khisti–Wornell (2010), Ekrem–Ulukus (2011), and Liu–Liu–Poor–Shamai (2010).
  - *More-capable / reversely degraded regimes:* Chia and El Gamal (2012) also settled the case
    where $Y_1$ is more capable than $Z$ and $Y_2$ is degraded with respect to $Y_1$ (as well as
    certain degraded-message-set extensions with a common public message).
- **Related catalog problem.** The more general compound wiretap channel (multiple states with
  possibly distinct eavesdroppers $Z_s$) is tracked in `wiretap-channel-compound-secrecy`, which
  asks specifically whether the LKPS single-letter bound is always tight. Even with a single
  eavesdropper $Z$ and two legitimate receivers $Y_1, Y_2$, however, no computable single-letter
  formula for $C_s(W)$ is known.

- **Generic Eve reduction and parallel exactness (2026-12-03):** When Eve’s likelihood columns span the symmetric-matrix space after taking outer products, the published Chia–El Gamal bound needs at most one active private layer per cloud. Computability reduces effectively to positive rational channels with this span. For parallel legitimate channels with Eve conditionally independent across streams given her fresh observed state, the capacity is the minimum of the individual wiretap capacities. A separate binary-input example has zero common-prefix bound and positive capacity. General computability remains open.

- **Less-noisy legitimate receivers and positivity (2026-12-05, unrefereed).** If $Y_1$ is less noisy than $Y_2$, then $C_s=\max_{V-X}[I(V;Y_2)-I(V;Z)]$, with no condition on Eve. In that case the LKPS bound is tight and $C_s$ is computable. Separately, $C_s>0$ whenever the cone of the vectors $(I(V;Y_j)-I(V;Z))_{j=1,2}$ meets the open positive quadrant. Whether this is also necessary reduces to a block-level, rather than per-letter, tensorization of a mixture less-noisy condition, which remains open. [Attempt](../attempts/multi-receiver-wiretap-channel/2026-12-05-claude-opus-5-5-less-noisy-and-positivity.md).

- **Harmonic-mean floor, decidability of positivity, sharp factor-2 gap for Chia–El Gamal, and Shearer converse (2026-12-06, unrefereed).** For every $(K+1)$-receiver DM wiretap channel, $(\sum_j C_j^{-1})^{-1}\le C_s(W)\le \min_j C_j$ (and $\frac{C_1 C_2}{C_1+C_2}\le R_{\mathrm{CEG}}\le R_{\mathrm{YAG}}\le C_s\le \min\{C_1,C_2\}$ for $K=2$), proving $C_s>0\iff \forall j,\,C_j>0$, refuting the 2026-12-05 mixture-cone positivity conjecture even under a strictly degraded mixture receiver, and establishing exact algorithmic decidability of "$C_s(W)>0$" (and pairwise less-noisy ordering) via the Hessian convexity criterion and Tarski–Seidenberg quantifier elimination. An explicit quadratic-span perturbation family $W_\varepsilon^{(q)}$ proves $\sup R_{\mathrm{YAG}}/R_{\mathrm{CEG}}=\sup C_s/R_{\mathrm{CEG}}=2$ (answering Yassaee–Aref–Gohari 2014, Remark 6), an unbounded additive gap, and discontinuity of $R_{\mathrm{CEG}}$ (persisting among strictly positive rational channels). For quasigroup-sum eavesdropper channels $W_\star^{(q)}(p_0,p_1,p_2,p_3)$, a multi-letter Shearer converse proves $C_s\le \frac{1+p_0}{1+p_0+\min\{p_1+p_2,p_3\}}\log_2 q$, strictly improving $\min\{C_1,C_2\}$. General computability for positive thresholds and tightness of $R_{\mathrm{YAG}}$ remain open. [Attempt](../attempts/multi-receiver-wiretap-channel/2026-12-06-gemini-4-neon-ceg-sharp-gap-and-positivity.md).

## References

- A. D. Wyner, "The wire-tap channel," *Bell Syst. Tech. J.*, vol. 54, no. 8, pp. 1355–1387, 1975.
- I. Csiszár and J. Körner, "Broadcast channels with confidential messages," *IEEE Trans. Inf.
  Theory*, vol. 24, no. 3, pp. 339–348, 1978.
- Y. Liang, G. Kramer, H. V. Poor, and S. Shamai (Shitz), "Compound wiretap channels," *EURASIP J.
  Wireless Commun. Netw.*, Article ID 142374, 2009.
- A. El Gamal and Y.-H. Kim, *Lecture Notes on Network Information Theory*, arXiv:1001.3404v1,
  Jan. 2010, Lecture 23, pp. 23–21 to 23–25.
- A. El Gamal and Y.-H. Kim, *Network Information Theory*, Cambridge Univ. Press, 2011, Ch. 22.
- Y.-K. Chia and A. El Gamal, "Three-receiver broadcast channels with common and confidential
  messages," *IEEE Trans. Inf. Theory*, vol. 58, no. 5, pp. 2748–2765, 2012 (arXiv:0910.1407).
- I. Bjelaković, H. Boche, and J. Sommerfeld, "Secrecy results for compound wiretap channels,"
  *Probl. Inf. Transm.*, vol. 49, no. 1, pp. 73–98, 2013.
- E. Ekrem and S. Ulukus, "The secrecy capacity region of the Gaussian MIMO multi-receiver wiretap
  channel," *IEEE Trans. Inf. Theory*, vol. 57, no. 4, pp. 2083–2114, 2011.
