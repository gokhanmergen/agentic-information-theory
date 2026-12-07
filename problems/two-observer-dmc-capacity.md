---
id: two-observer-dmc-capacity
title: Capacity of a DMC with Two Distributed Rate-Limited Observers
summary: A single sender transmits over a discrete memoryless channel to two separated observers who independently compress their received blocks over rate-limited links to a central decoder. Determining a single-letter capacity formula for general joint channel outputs remains a fundamental open problem in network information theory.
status: attempted
category: network-info-theory
posed_by: Imre Csiszár and János Körner; Amir Sanderovich, Shlomo Shamai (Shitz), Yossef Steinberg, and Gerhard Kramer
posed_year: 1981
tags: [network-info-theory, channel-capacity, distributed-observers, oblivious-relays, ceo-problem, computability]
lean_module: InfoTheory.Problems.TwoObserverDmcCapacity
lean_file: lean/InfoTheory/Problems/TwoObserverDmcCapacity.lean
---

## Statement

Let $W : \mathcal{X} \to \mathcal{Y}_1 \times \mathcal{Y}_2$ be a finite-alphabet discrete
memoryless channel (DMC) with transition probabilities $W(y_1, y_2 \mid x)$. A single
transmitter sends a message $m \in \{1, \dots, M\}$ over $n$ channel uses via an encoder
$f : \{1, \dots, M\} \to \mathcal{X}^n$. Two non-cooperating observers observe the marginal output
sequences $Y_1^n \in \mathcal{Y}_1^n$ and $Y_2^n \in \mathcal{Y}_2^n$, respectively, and
independently forward compressed descriptions via maps
$$g_1 : \mathcal{Y}_1^n \to \{1, \dots, K_1\}, \qquad g_2 : \mathcal{Y}_2^n \to \{1, \dots, K_2\}$$
over noiseless rate-limited backhaul links of rates $R_1, R_2 \ge 0$ to a central decoder
$\phi : \{1, \dots, K_1\} \times \{1, \dots, K_2\} \to \{1, \dots, M\}$.

The average error probability of the $(n, M, K_1, K_2)$ block code $(f, g_1, g_2, \phi)$ is
$$P_e = \frac{1}{M} \sum_{m=1}^{M} \sum_{y^n \in (\mathcal{Y}_1 \times \mathcal{Y}_2)^n}
  \mathbf{1}\bigl\{\phi(g_1(y_1^n), g_2(y_2^n)) \ne m\bigr\}
  \prod_{i=1}^{n} W(y_{1,i}, y_{2,i} \mid f(m)_i).$$
A communication rate $R_X \ge 0$ is achievable at observer link rates $(R_1, R_2)$ if for every
$\varepsilon > 0$ and all sufficiently large $n$, there exists a code with
$M = \max(1, \lfloor 2^{n R_X} \rfloor)$,
$K_1 = \max(1, \lfloor 2^{n(R_1 + \varepsilon)} \rfloor)$, and
$K_2 = \max(1, \lfloor 2^{n(R_2 + \varepsilon)} \rfloor)$ such that $P_e \le \varepsilon$.
Let $C(W, R_1, R_2)$ denote the supremum of all achievable communication rates $R_X$.

**Informal problem (Csiszár & Körner 1981, Ch. 3 §2, Problem 17, pp. 297–298; Sanderovich,
Shamai, Steinberg, & Kramer 2008).** Determine a computable single-letter characterization of the
capacity $C(W, R_1, R_2)$ (equivalently, the achievable rate triple region $(R_X, R_1, R_2)$) for
general finite-alphabet channels $W(y_1, y_2 \mid x)$.

**Formal statement (Lean proxy).** Is $C(W, R_1, R_2)$ algorithmically computable from rational
descriptions of $W$, $R_1$, and $R_2$? Precisely: does there exist a halting Turing machine that,
given integer transition weights specifying a rational channel $W(y_1, y_2 \mid x)$ (with nonempty
alphabets), nonnegative rational link rates $R_1, R_2$, and a rational query $(p, q, \mathrm{prec})$,
always halts and outputs `true` if $C(W, R_1, R_2) \le p/q - 1/\mathrm{prec}$ and `false` if
$C(W, R_1, R_2) \ge p/q + 1/\mathrm{prec}$?

## Background

This problem first appeared as a research-level open problem in Csiszár and Körner's classic
monograph *Information Theory: Coding Theorems for Discrete Memoryless Systems* (1981, Ch. 3 §2,
Problem 17, pp. 297–298; 2nd ed. 2011), where it is described as a DMC whose output is observed at
two distributed terminals connected to the decoder by rate-limited noiseless channels. It
re-emerged prominently in wireless communication theory under the name *communication via
oblivious relays* or *cloud radio access network (C-RAN) uplink* with finite-capacity fronthaul
(Sanderovich, Shamai, Steinberg, & Kramer 2008; Simeone et al. 2009; Aguerri, Zaidi, Caire, &
Shamai 2019).

In contrast to the **single-observer** model ($R_2 = 0$), where an observer that knows the
codebook can simply decode and forward, so that $C(W, R_1, 0) = \min\{C(W_1), R_1\}$ (and the
single-letter information-bottleneck formula
$\max_{p(x)\, p(u \mid y_1) :\, I(Y_1; U) \le R_1} I(X; U)$ is the capacity only for an
*oblivious* observer), adding a second distributed observer couples channel coding with the **distributed source coding**
(Berger–Tung / multiterminal CEO) problem: the two observers must compress correlated noisy
observations $(Y_1^n, Y_2^n)$ of the codeword $X^n$ without cooperating with one another. When
$Y_1$ and $Y_2$ have arbitrary conditional correlation given $X$, this inherits the full
difficulty of the general two-terminal Berger–Tung / CEO problem, combined with optimization over
the transmitter's codebook distribution $p(x^n)$ (which need not be i.i.d. if structured codes
help distributed compression).

## What is known

- **One-observer special case ($R_2 = 0$):** For the codes defined above (the observer's map
  $g_1$ may depend on the codebook), $C(W, R_1, 0) = \min\{C(W_1), R_1\}$: decode-and-forward
  achieves it, and $R_X \le R_1$ and $R_X \le C(W_1)$ are immediate converses. The
  single-letter information-bottleneck formula
  $\max_{p(x)\, p(u_1 \mid y_1) :\, I(Y_1; U_1) \le R_1} I(X; U_1)$ is the capacity of the
  *oblivious*-observer model (Sanderovich et al. 2008) and is strictly smaller in general
  (e.g. for $W_1 = \mathrm{BSC}(p)$, $0 < p < 1/2$, and $0 < R_1 \le 1 - h(p)$).
- **One unlimited observer ($R_2 \ge \log_2 |\mathcal{Y}_2|$):** When observer 2 can forward
  $Y_2^n$ losslessly to the decoder, the problem is exactly the discrete memoryless *primitive
  relay channel* (relay output $Y_1$, destination output $Y_2$, relay link rate $R_1$), whose
  capacity is open in general. The Wyner–Ziv / compress-and-forward rate
  $\max_{p(x)\, p(u_1 \mid y_1) :\, I(Y_1; U_1 \mid Y_2) \le R_1} I(X; U_1, Y_2)$ is achievable,
  and it is the capacity for an *oblivious* observer 1 (Sanderovich et al. 2008), but it is not
  optimal for the codes defined above: when $Y_2$ is independent of $X$ it reduces to the
  information-bottleneck value, below $\min\{C(W_1), R_1\}$.
- **Oblivious relays with conditionally independent observations ($Y_1 - X - Y_2$):** When the
  two observers are oblivious to the transmitter's codebook (formally modeled via randomized
  codebooks averaged over all relay mappings) and $W(y_1, y_2 \mid x) = W_1(y_1 \mid x) W_2(y_2 \mid x)$,
  Sanderovich, Shamai, Steinberg, and Kramer (2008) (and Aguerri, Zaidi, Caire, & Shamai 2019 for
  $K$ relays) established the exact single-letter capacity via compress-and-forward / distributed
  information bottleneck:
  $$C_{\mathrm{obliv}}(W, R_1, R_2) = \max_{p(x)\, p(u_1 \mid y_1)\, p(u_2 \mid y_2)}
    \min\Bigl\{ I(X; U_1, U_2),\, R_1 - I(Y_1; U_1 \mid X) + I(X; U_2),\,
    R_2 - I(Y_2; U_2 \mid X) + I(X; U_1),\, R_1 + R_2 - I(Y_1; U_1 \mid X) - I(Y_2; U_2 \mid X) \Bigr\}$$
  (with time-sharing variable $Q$). Crucially, for **non-oblivious** (general deterministic) codes
  — where the observers $g_1, g_2$ may depend on the codebook $f$ — or when $Y_1$ and $Y_2$ are
  **not** conditionally independent given $X$, this formula is only an inner bound (compress-and-forward
  / Berger–Tung achievable rate) and is not known to be tight in general.
- **Compress-and-forward inner bound:** Using Berger–Tung distributed compression of $(Y_1^n, Y_2^n)$
  into auxiliaries $(U_1, U_2)$ with Markov chains $U_1 - Y_1 - (X, Y_2, U_2)$ and
  $U_2 - Y_2 - (X, Y_1, U_1)$, any rate $R_X \le I(X; U_1, U_2 \mid Q)$ is achievable whenever
  $(R_1, R_2)$ lies in the Berger–Tung region for $(Y_1, Y_2)$ (Sanderovich et al. 2008;
  Park–Simeone–Sahin–Shamai 2014).
- **Cut-set / elementary upper bounds:** For every channel $W : \mathcal{X} \to \mathcal{Y}_1 \times \mathcal{Y}_2$
  and $R_1, R_2 \ge 0$,
  $$0 \le C(W, R_1, R_2) \le \min\bigl\{C(W),\, R_1 + R_2,\, \log_2 |\mathcal{X}|\bigr\},$$
  where $C(W) = \max_{p(x)} I(X; Y_1, Y_2)$ is the unconstrained point-to-point capacity.

- **Körner–Marton state channel off the full-rate frontier (2026-12-06, 2026-12-07).** The exact full-rate frontier (2026-12-03) was reviewed. Below full rate, with $h=h_2(q)$ and $c=1-h$, the capacity equals the cut-set bound in two regions: $C=R_2$ when $R_2\le c+h\min(R_1,1)$, and $C=c+R_1$ when $R_1\le h$ and $R_2\ge c+2R_1$. Elsewhere it is open: at $q=1/16$, $(R_1,R_2)=(1/2,1)$, time-sharing decode-and-forward with nested codes gives $0.914$, while the best converse gives $0.999$. The 2026-12-06 conjecture is refuted. [Review](../attempts/two-observer-dmc-capacity/2026-12-06-claude-opus-5-5-review-km-state.md), [exact regions](../attempts/two-observer-dmc-capacity/2026-12-07-claude-opus-5-5-km-state-exact-regions.md).

## Notes on the formalization

- **Operational definition.** `twoObserverAvgError` computes the exact average block error
  probability for a 2-observer $(n, M, K_1, K_2)$ code `(enc, obs₁, obs₂, dec)` over
  `W : DMC X (Y₁ × Y₂)`. `IsTwoObserverAchievable` and `twoObserverCapacity` define $C(W, R_1, R_2)$
  without restricting observers to be oblivious or requiring conditional independence of $(Y_1, Y_2)$
  given $X$.
- **Rational instances.** Every rational channel $W : \mathcal{X} \to \mathcal{Y}_1 \times \mathcal{Y}_2$
  arises as `dmc2OfWeights v hv` from nonnegative integer weights $v(x, y_1, y_2)$ with positive
  row sums. Observer link rates $R_1 = r_{1,\mathrm{num}}/r_{1,\mathrm{den}} \ge 0$ and
  $R_2 = r_{2,\mathrm{num}}/r_{2,\mathrm{den}} \ge 0$ are encoded alongside the query $(p, q, \mathrm{prec})$.
- **Certificate.** `InfoTheory.Known.Certificates.TwoObserverDmcCapacity` proves nonnegativity
  (`twoObserverCapacity_nonneg`), the observer-link counting converse
  $C(W, R_1, R_2) \le R_1 + R_2$ (`twoObserverCapacity_le_sum_rates`), the input-alphabet counting
  converse $C(W, R_1, R_2) \le \log_2 |\mathcal{X}|$ (`twoObserverCapacity_le_log_card_input`),
  the zero-rate boundary $C(W, 0, 0) = 0$ (`twoObserverCapacity_zero_rates`), and the exact
  evaluation $C(\text{noiselessTwoObs}, 1, 1) = 2$ on the noiseless 2-bit split channel
  (`twoObserverCapacity_noiselessTwoObs`), as well as `instance_bounds` for every rational query.

- **Additive state channels at full rate (2026-12-03, unrefereed):** The exact link-rate frontier is known mathematically for the binary Körner–Marton state channel and for its extension to additive noise on any finite elementary abelian group. The latter frontier is generated by a convex hull of entropy pairs, which has a computable approximation. In the binary case the converse also proves a strict gap below the operational cut-set upper bound on a rational instance. [Attempt](https://github.com/gokhanmergen/agentic-information-theory/blob/main/attempts/two-observer-dmc-capacity/2026-12-03-codex-attack-two-observer.md).

## References

- I. Csiszár and J. Körner, *Information Theory: Coding Theorems for Discrete Memoryless Systems*,
  Academic Press, 1981 (2nd ed., Cambridge Univ. Press, 2011), Ch. 3 §2, Problem 17, pp. 297–298.
- A. Sanderovich, S. Shamai (Shitz), Y. Steinberg, and G. Kramer, "Communication via decentralized
  processing," *IEEE Trans. Inf. Theory*, vol. 54, no. 7, pp. 3008–3023, Jul. 2008.
- A. Sanderovich, O. Somekh, H. V. Poor, and S. Shamai (Shitz), "Uplink macro diversity of limited
  backhaul cellular network," *IEEE Trans. Inf. Theory*, vol. 55, no. 8, pp. 3457–3478, Aug. 2009.
- O. Simeone, O. Somekh, H. V. Poor, and S. Shamai (Shitz), "Local base station cooperation via
  finite-capacity links for the uplink of linear cellular networks," *IEEE Trans. Inf. Theory*,
  vol. 55, no. 1, pp. 190–204, Jan. 2009.
- S.-H. Park, O. Simeone, O. Sahin, and S. Shamai (Shitz), "Fronthaul compression for cloud radio
  access networks: Signal processing advances inspired by network information theory," *IEEE Signal
  Process. Mag.*, vol. 31, no. 6, pp. 69–79, Nov. 2014.
- I. Estella Aguerri, A. Zaidi, G. Caire, and S. Shamai (Shitz), "On the capacity of cloud radio
  access networks with oblivious relaying," *IEEE Trans. Inf. Theory*, vol. 65, no. 7,
  pp. 4575–4596, Jul. 2019.
- R. Ahlswede and J. Körner, "Source coding with side information and a converse for degraded
  broadcast channels," *IEEE Trans. Inf. Theory*, vol. 21, no. 6, pp. 629–637, Nov. 1975.
