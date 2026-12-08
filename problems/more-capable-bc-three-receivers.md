---
id: more-capable-bc-three-receivers
title: Capacity Region of the Three-Receiver More-Capable Broadcast Channel
summary: A single transmitter sends three independent private messages over a discrete memoryless broadcast channel whose receivers form a more-capable chain. Unlike the two-receiver case, superposition coding is strictly suboptimal for three more-capable receivers, and no computable single-letter characterization of the capacity region is known.
status: attempted
category: network-info-theory
posed_by: Abbas El Gamal and Young-Han Kim; Chandra Nair
posed_year: 2010
tags: [network-information-theory, broadcast-channel, more-capable, three-receivers, single-letter-characterization, computability]
lean_module: InfoTheory.Problems.MoreCapableBcThreeReceivers
lean_file: lean/InfoTheory/Problems/MoreCapableBcThreeReceivers.lean
---

## Statement

Let $W(y_1, y_2, y_3 \mid x)$ be a finite-alphabet three-receiver discrete memoryless broadcast
channel (3-DMBC) with marginal channels $W_j(y_j \mid x)$ for $j \in \{1, 2, 3\}$. Recall that
receiver $Y_a$ is *more capable* than receiver $Y_b$ (Körner–Marton 1975) if
$$I(X; Y_b) \le I(X; Y_a) \quad \text{for all input distributions } p(x).$$
Suppose $W$ satisfies the three-receiver more-capable chain condition
$$I(X; Y_1) \ge I(X; Y_2) \ge I(X; Y_3) \quad \text{for all } p(x).$$

The transmitter sends three independent private messages $M_j \in \{1, \dots, \lfloor 2^{n R_j} \rfloor\}$
($j = 1, 2, 3$) over $n$ channel uses, and receiver $j$ decodes $M_j$ from $Y_j^n$ with vanishing
average joint error probability. Let $\mathcal{C}(W) \subseteq \mathbb{R}_{\ge 0}^3$ denote the
operational capacity region, and for positive weights $\alpha_1, \alpha_2, \alpha_3 > 0$, let
$$C_{\alpha}(W) = \sup_{(R_1, R_2, R_3) \in \mathcal{C}(W)} (\alpha_1 R_1 + \alpha_2 R_2 + \alpha_3 R_3)$$
denote the weighted sum-capacity.

**Informal problem (El Gamal & Kim 2010, Lecture 5, pp. 5–47–5–48, Open Problem #2).** Determine a
computable single-letter characterization of the capacity region $\mathcal{C}(W)$ for general
three-receiver more-capable broadcast channels.

**Formal statement (Lean proxy).** Is the weighted sum-capacity $C_{\alpha}(W)$ algorithmically
computable from a rational description of $W$ and positive integer weights $(\alpha_1, \alpha_2,
\alpha_3)$? Precisely: does there exist a halting Turing machine that, given integer transition
weights specifying a rational 3-DMBC $W$ satisfying the more-capable chain condition, positive
integer weights $(\alpha_1, \alpha_2, \alpha_3)$, and a rational threshold query $(p, q, \mathrm{prec})$,
always halts and outputs `true` if $C_{\alpha}(W) \le p/q - 1/\mathrm{prec}$ and `false` if
$C_{\alpha}(W) \ge p/q + 1/\mathrm{prec}$?

*Why weighted sum-capacity?* For every three-receiver more-capable broadcast channel, the
*unweighted* sum-capacity ($\alpha_1 = \alpha_2 = \alpha_3 = 1$) trivially equals the point-to-point
capacity $C_1 = \max_{p(x)} I(X; Y_1)$ (which is easily computable), because
$I(M_1; Y_1^n) + I(M_2; Y_2^n \mid M_1) + I(M_3; Y_3^n \mid M_1, M_2) \le I(M_1; Y_1^n) + I(M_2; Y_2^n \mid M_1) + I(X^n; Y_2^n \mid M_1, M_2) = I(M_1; Y_1^n) + I(X^n; Y_2^n \mid M_1) \le I(X^n; Y_1^n) \le n C_1$.
In contrast, because $\mathcal{C}(W)$ is a compact convex set, determining $C_\alpha(W)$ for all
positive weights $(\alpha_1, \alpha_2, \alpha_3)$ is equivalent to determining the full capacity
region $\mathcal{C}(W)$ via its supporting hyperplanes.

## Background

For two receivers, El Gamal (1979) proved that the capacity region of a *more-capable* broadcast
channel ($I(X; Y_1) \ge I(X; Y_2)$ for all $p(x)$) is achieved by superposition coding:
$R_2 \le I(U; Y_2)$, $R_1 \le I(X; Y_1 \mid U)$, and $R_1 + R_2 \le I(X; Y_1)$ (with the additional
sum-rate constraint reflecting that receiver 1 can decode the cloud center only when the sum rate
permits, or equivalently via indirect decoding / non-unique decoding).

In *Lecture Notes on Network Information Theory* (`arXiv:1001.3404v1`, Jan 2010, Lecture 5,
pp. 5–47–5–48, Open Problem #2), El Gamal and Kim asked for the capacity region of the
three-receiver more-capable broadcast channel. Shortly thereafter, Nair and Wang (2011) proved that
three-level superposition coding is optimal for *three-receiver less-noisy* broadcast channels. One
might have expected a similar superposition coding characterization for three-receiver more-capable
channels, possibly with extra sum-rate inequalities as in El Gamal (1979).

Surprisingly, Nair and Xia (2012) disproved the optimality of superposition coding for
three-receiver more-capable broadcast channels: they constructed explicit three-receiver
more-capable channels where combining superposition coding with Marton's binning achieves rate
triples strictly outside the three-level superposition coding region (even with arbitrary rate
splitting and indirect decoding). Because the optimal coding scheme must involve binning and no
matching converse is known, the capacity region remains open.

## What is known

- **Two receivers:** Completely solved by El Gamal (1979); achieved by superposition coding.
- **Stronger ordering (three-receiver less-noisy):** Completely solved by Nair and Wang (2011);
  achieved by three-level superposition coding.
- **Suboptimality of superposition coding for three-receiver more-capable BCs:** Nair and Xia
  (2012) showed that three-level superposition coding is strictly suboptimal in general and derived
  strictly larger Marton-type inner bounds together with new outer bounds that do not match in
  general.
- **Unweighted sum-capacity:** Equals $C_1 = \max_{p(x)} I(X; Y_1)$ for every three-receiver
  more-capable broadcast channel (achieved by sending only to receiver 1, and upper-bounded by the
  chain-rule / more-capable tensorization argument above).
- **Special cases:** Capacity is known when stronger pairwise orderings hold (e.g., $Y_1$ less noisy
  than $Y_2$ and $Y_2$ less noisy than $Y_3$, or certain deterministic / degraded-component
  subclasses; see Nair–Wang 2011, Nair–Xia 2012, and Salman–Varanasi 2018 for degraded message sets).
- **General inner and outer bounds:** Multi-receiver Marton inner bounds (combining rate splitting,
  superposition, and mutual covering / binning; e.g., Romero–Varanasi 2020) and UV / Nair–El Gamal
  outer bounds apply, but no single-letter characterization is known to be tight for all
  three-receiver more-capable channels.

- **Exact BMS order criteria (2026-12-06).** For binary-input symmetric receivers with reliability-square laws $\mu_j$, $Y_i\succeq_{\rm ln}Y_j$ iff $\int u/(1-ux)\,d(\mu_i-\mu_j)\ge0$ for all $x\in[0,1)$. More-capable is a similar moment-series sign condition. The codex BMS capacity class (Claims 2–3) is re-derived and its rational example re-verified. [Attempt](../attempts/more-capable-bc-three-receivers/2026-12-06-claude-opus-5-5-bms-moment-criteria.md).

- **Virtual-receiver rate transfer and a new exact cone (2026-12-08).** For any $V\succeq_{\rm ln}Y_3$, every achievable triple has $tR_1+R_2+R_3\le C_2+\max_p[tJ_1-J_V]+\max_p[J_V-J_2]$, and $([tR_1+R_2-d_V]_+,R_3)\in\mathcal C(Y_2,Y_3)$. This generalizes the earlier $V\in\{Y_2,Y_3\}$ rate transfer. On $(X,\mathrm{BEC}(9/20),\mathrm{BSC}(11/100))$, $V=$ EBSC$(27/80,9/50)$ gives $C_\alpha=h_{23}(\alpha_2,\alpha_3)$ for all $\alpha_1\le\frac{27}{80}\alpha_2$, e.g. $C_{(t,1,1)}=11/20$ for $t\le27/80$. Earlier bounds left these directions open (their intersection allows $\approx0.5533$ at $(1/3,1,1)$). The finite certificate is Lean-checked. [Attempt](../attempts/more-capable-bc-three-receivers/2026-12-08-claude-opus-5-5-v-sandwich-cone.md).

## Notes on the formalization

- **More-capable chain predicate.** `IsMoreCapableChain3 W` directly formalizes
  $\forall P \in \Delta(X),\; I(X; Y_2) \le I(X; Y_1) \land I(X; Y_3) \le I(X; Y_2)$ using the
  marginal DMCs `bc3Marg1`, `bc3Marg2`, `bc3Marg3` and `DMC.mutualInfo`.
- **Computability proxy.** Since Nair and Xia (2012) ruled out the natural superposition coding
  conjecture and no candidate single-letter region is conjectured to be universally tight, the Lean
  statement asks whether the weighted sum-capacity `bc3WeightedSumCapacity` is algorithmically
  computable on rational 3-receiver more-capable instances. A computable single-letter formula for
  $\mathcal{C}(W)$ would yield a positive resolution.
- **Certificate.** `InfoTheory.Known.Certificates.MoreCapableBcThreeReceivers` proves
  `(0, 0, 0) ∈ bc3CapacityRegion W`, the elementary counting converse
  $R_1 + R_2 + R_3 \le \log_2(|Y_1||Y_2||Y_3|)$, and the instance bounds
  $0 \le C_\alpha(W) \le (\alpha_1 + \alpha_2 + \alpha_3)\log_2(b c d)$ for every rational instance
  quantified in `Statement`.

## References

- A. El Gamal and Y.-H. Kim, *Lecture Notes on Network Information Theory*, arXiv:1001.3404v1,
  Jan. 2010, Lecture 5, pp. 5–47–5–48 (Open Problem #2).
- A. El Gamal and Y.-H. Kim, *Network Information Theory*, Cambridge Univ. Press, 2011, Ch. 5.
- A. El Gamal, "The capacity of a class of broadcast channels," *IEEE Trans. Inf. Theory*, vol. 25,
  no. 2, pp. 166–169, 1979.
- J. Körner and K. Marton, "Comparison of two noisy channels," in *Topics in Information Theory*
  (Keszthely, 1975), Colloq. Math. Soc. János Bolyai, vol. 16, pp. 411–423, North-Holland, 1977.
- C. Nair and Z. V. Wang, "The capacity region of the three receiver less noisy broadcast channel,"
  *IEEE Trans. Inf. Theory*, vol. 57, no. 7, pp. 4058–4062, 2011 (arXiv:0909.2610).
- C. Nair and L. Xia, "On three-receiver more capable channels," in *Proc. IEEE ISIT*,
  pp. 378–382, 2012.
- M. Salman and M. K. Varanasi, "Capacity results for the $K$-user broadcast channel with two
  nested multicast messages," arXiv:1812.10520, 2018.
- H. Romero and M. K. Varanasi, "Rate splitting, superposition coding and binning for groupcasting
  over the broadcast channel: a general framework," arXiv:2011.04745, 2020.
