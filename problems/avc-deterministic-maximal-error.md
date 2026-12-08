---
id: avc-deterministic-maximal-error
title: Deterministic-Code Maximal-Error Capacity of Arbitrarily Varying Channels
summary: An arbitrarily varying channel experiences an unknown, adversarially chosen state sequence at each channel use. While capacities under randomized coding and under deterministic average-error coding are completely characterized, the deterministic-code maximal-error capacity remains open and subsumes Shannon's zero-error capacity of a channel.
status: attempted
category: channel-capacity
posed_by: Rudolf Ahlswede; Imre Csiszár and Prakash Narayan
posed_year: 1970
tags: [channel-capacity, arbitrarily-varying-channel, maximal-error, deterministic-codes, zero-error-capacity, computability]
lean_module: InfoTheory.Problems.AvcDeterministicMaximalError
lean_file: lean/InfoTheory/Problems/AvcDeterministicMaximalError.lean
---

## Statement

A finite-alphabet *arbitrarily varying channel* (AVC) is a family of discrete memoryless channels
$\mathcal{W} = \{W(y \mid x, s) : s \in \mathcal{S}\}$ indexed by a finite state alphabet
$\mathcal{S}$, with finite input alphabet $\mathcal{X}$ and finite output alphabet $\mathcal{Y}$.
Over $n$ channel uses, an adversary selects an arbitrary state sequence $s^n \in \mathcal{S}^n$,
inducing the channel transition law
$$W^n(y^n \mid x^n, s^n) = \prod_{i=1}^n W(y_i \mid x_i, s_i).$$

A deterministic $(n, M)$ block code consists of an encoder $f : \{1, \dots, M\} \to \mathcal{X}^n$
and a decoder $g : \mathcal{Y}^n \to \{1, \dots, M\}$. Its error probability for message $m$ and
state sequence $s^n$ is
$$e(m, s^n) = \sum_{y^n :\, g(y^n) \ne m} W^n(y^n \mid f(m), s^n).$$
A rate $R \ge 0$ is achievable under deterministic coding and the *maximal-error criterion* if for
every $\varepsilon > 0$ and all sufficiently large $n$, there exists a deterministic
$(n, \max(1, \lfloor 2^{nR} \rfloor))$ code such that
$$\max_{m \in \{1,\dots,M\}} \max_{s^n \in \mathcal{S}^n} e(m, s^n) \le \varepsilon.$$
Let $C_{\mathrm{det,max}}(\mathcal{W})$ be the supremum of all such achievable rates.

**Informal problem (Ahlswede 1970; Csiszár–Narayan 1988; El Gamal & Kim 2010, Lecture 7, p. 7–11).**
Determine a computable single-letter characterization of the deterministic-code maximal-error
capacity $C_{\mathrm{det,max}}(\mathcal{W})$ for general finite-alphabet AVCs.

**Formal statement (Lean proxy).** Is $C_{\mathrm{det,max}}(\mathcal{W})$ algorithmically
computable from a rational description of $\mathcal{W}$? Precisely: does there exist a halting
Turing machine that, given integer transition weights specifying a rational AVC
$W(y \mid x, s)$ (with nonempty state and input alphabets) and a rational query $(p, q, \mathrm{prec})$,
always halts and outputs `true` if $C_{\mathrm{det,max}}(\mathcal{W}) \le p/q - 1/\mathrm{prec}$
and `false` if $C_{\mathrm{det,max}}(\mathcal{W}) \ge p/q + 1/\mathrm{prec}$?

## Background

Arbitrarily varying channels were introduced by Blackwell, Breiman, and Thomasian (1960) to model
communication in the presence of an adversarial jammer whose state sequence $s^n$ need not follow
any probabilistic law. Depending on whether the transmitter and receiver share common randomness
(*randomized codes*) or use fixed codebooks (*deterministic codes*), and on whether the error is
measured in *average* or *maximal* probability over messages, four capacity notions arise.

Three of the four capacities are completely understood:

1. **Randomized codes (average or maximal error):** Blackwell, Breiman, and Thomasian (1960) proved
   that the randomized-code capacity (under either average or maximal error) equals the saddle-point
   value
   $$C_{\mathrm{rand}}(\mathcal{W}) = \max_{p(x)} \min_{q(s)} I(X; Y),$$
   where $I(X; Y)$ is evaluated on the averaged DMC $W_q(y \mid x) = \sum_s q(s) W(y \mid x, s)$.
2. **Deterministic codes, average error:** Ahlswede (1978) proved via his *elimination technique* a
   striking dichotomy: $C_{\mathrm{det,avg}}(\mathcal{W})$ is either $0$ or
   $C_{\mathrm{rand}}(\mathcal{W})$. Ten years later, Csiszár and Narayan (1988) (building on Ericson
   1985) completed the characterization by proving that $C_{\mathrm{det,avg}}(\mathcal{W}) > 0$ if
   and only if $\mathcal{W}$ is *non-symmetrizable*, i.e., there does not exist a stochastic matrix
   $U(s \mid x)$ such that $\sum_s W(y \mid x, s) U(s \mid x') = \sum_s W(y \mid x', s) U(s \mid x)$
   for all $x, x', y$.

In sharp contrast, the fourth capacity — **deterministic codes under maximal error**,
$C_{\mathrm{det,max}}(\mathcal{W})$ — has been open since Ahlswede (1970). As El Gamal and Kim
note in *Lecture Notes on Network Information Theory* (`arXiv:1001.3404v1`, Jan 2010, Lecture 7,
p. 7–11; see also *Network Information Theory*, 2011, Ch. 7), Ahlswede (1970) showed that
$C_{\mathrm{det,max}}(\mathcal{W})$ subsumes Shannon's zero-error capacity of a discrete
memoryless channel. Specifically, given a DMC $V(y \mid x)$ with confusability graph $G$, one
constructs a deterministic AVC $W(y \mid x, s) = \mathbf{1}\{y = s(x)\}$ indexed by all maps
$s : \mathcal{X} \to \mathcal{Y}$ with $V(s(x) \mid x) > 0$: if two codewords $x^n(m), x^n(m')$
are confusable in $V^n$, there exist state sequences mapping both to the same $y^n$, forcing
maximal error $1$. Hence $C_{\mathrm{det,max}}(\mathcal{W})$ equals the Shannon zero-error capacity
$\Theta(G)$!

## What is known

- **Reduction from zero-error capacity (Ahlswede 1970):** For every finite graph $G$, there is an
  explicit finite-alphabet (deterministic) AVC $\mathcal{W}_G$ with rational (in fact $\{0, 1\}$)
  transition probabilities whose deterministic maximal-error capacity equals the Shannon zero-error
  capacity $\Theta(G)$ (specifically, $\log_2 \Theta(G)$ in bits). Thus determining or computing
  $C_{\mathrm{det,max}}(\mathcal{W})$ is at least as hard as computing Shannon's zero-error
  capacity (e.g., $\Theta(C_7)$, which remains open).
- **No dichotomy:** Unlike average error, $C_{\mathrm{det,max}}(\mathcal{W})$ need not lie in
  $\{0, C_{\mathrm{rand}}(\mathcal{W})\}$; for the zero-error AVC $\mathcal{W}_{C_5}$ of the
  5-cycle, $C_{\mathrm{det,max}}(\mathcal{W}_{C_5}) = \frac{1}{2}\log_2 5 \approx 1.161$ bits,
  strictly between $0$ and $C_{\mathrm{rand}}$.
- **Positivity condition:** $C_{\mathrm{det,max}}(\mathcal{W}) > 0$ holds if and only if the
  convex hulls $\operatorname{conv}\{W(\cdot \mid x, s) : s \in \mathcal{S}\}$ are not all
  pairwise intersecting (equivalently, there exist two inputs $x_1, x_2$ whose output distribution
  convex hulls are disjoint; Ahlswede 1970; Csiszár–Körner 1981).
- **Special cases solved:**
  - *Binary output alphabet ($|\mathcal{Y}| = 2$):* Completely solved by Ahlswede (1970), where
    $C_{\mathrm{det,max}}(\mathcal{W})$ matches a single-letter formula.
  - *Row-convex / strongly non-confusable AVCs and list-decoding relaxations:* When the decoder is
    allowed a constant list size $L$, capacity can strictly increase and approaches
    $C_{\mathrm{rand}}(\mathcal{W})$ as $L$ grows (Blinovsky–Narayan–Pinsker 1995; Hughes 1997).
- **Turing computability perspective:** Boche, Cai, Deppe, and Nötzel (and Boche–Schaefer–Poor)
  investigated Turing computability of AVC capacities; whereas $C_{\mathrm{rand}}(\mathcal{W})$
  and $C_{\mathrm{det,avg}}(\mathcal{W})$ are computable (for average error, with subtle
  discontinuity at the symmetrizability boundary), the computability of
  $C_{\mathrm{det,max}}(\mathcal{W})$ remains open.
- **Finite-code lower certificates and graph sandwich (2026-12-02, proof awaiting independent review):** An explicit outer-code construction makes strict lower capacity queries semidecidable for rational AVCs. The Shannon capacities of the support-overlap and row-hull-intersection graphs bound the maximal-error capacity from below and above. Coincidence of the graphs yields exact equality, including for stochastic AVCs with no common pure-state rows at distinct inputs. [Attempt](https://github.com/gokhanmergen/agentic-information-theory/blob/main/attempts/avc-deterministic-maximal-error/2026-12-02-codex-cat-finite.md).
- **Exact constant-composition characterization and perfect-graph computability (2026-12-06, proof awaiting independent review):** A random-permutation independent-set tree construction with multi-scale suffix-typical list decoding proves $C_{\mathrm{det,max}}(\mathcal{W}) = \max_P \min\{J_{\mathcal{W}}(P), A(G_{\mathcal{W}}, P)\}$ for every finite-alphabet AVC, resolving Csiszár and Körner's (1981) open question. Whenever $G_{\mathcal{W}}$ is perfect, $A(G_{\mathcal{W}}, P) = H(\overline{G_{\mathcal{W}}}, P)$, yielding a single-letter computable capacity formula, exact fixed-alphabet upper envelopes, and exact parallel-channel capacities with an additivity test; exact capacity also follows for symmetric $C_5$-erasure AVCs. [Attempt](https://github.com/gokhanmergen/agentic-information-theory/blob/main/attempts/avc-deterministic-maximal-error/2026-12-06-gemini-4-neon-exact-ck-perfect-graphs.md).
- **Equivalence with Shannon-capacity computability (2026-12-08; conditional on the 2026-12-06 characterization, proof awaiting independent review):** Boche and Deppe (arXiv:2010.06873) showed that $\Theta$ is Borel–Turing computable iff the maximal-error capacity of 0–1 AVCs is. Via the exact blow-up identity $\alpha((G[\overline K_w])^{\boxtimes n})=\alpha_w(G^{\boxtimes n})$ and the conjugate duality $A(G,P)=\inf_c[\log\Theta_c(G)-\langle c,P\rangle]$, every finite AVC satisfies $C_{\mathrm{det,max}}=\inf_{\alpha,w}\{(1-\alpha)\log\Theta(G_{\mathcal W}[\overline K_w])+\max_P[\alpha J(P)-(1-\alpha)\langle\log w,P\rangle]\}$ (the "$\le$" direction is unconditional). Hence the frozen statement holds iff $\Theta$ is (upper semi)computable uniformly over finite graphs. [Attempt](https://github.com/gokhanmergen/agentic-information-theory/blob/main/attempts/avc-deterministic-maximal-error/2026-12-08-claude-opus-5-5-shannon-capacity-equivalence.md).
- **Elementary bounds:** For every AVC $\mathcal{W}$,
  $0 \le C_{\mathrm{det,max}}(\mathcal{W}) \le C_{\mathrm{det,avg}}(\mathcal{W}) \le C_{\mathrm{rand}}(\mathcal{W}) \le \min_{s \in \mathcal{S}} C(W(\cdot \mid \cdot, s)) \le \log_2 |\mathcal{Y}|$.

## Notes on the formalization

- **Operational definition.** `avcMsgStateError` computes the exact block error probability
  $e(m, s^n) = \sum_{y^n :\, \mathrm{dec}(y^n) \ne m} \prod_{i=1}^n W(y_i \mid \mathrm{enc}(m)_i, s_i)$,
  and `IsAvcDetMaxAchievable` requires $\forall m, s^n,\; e(m, s^n) \le \varepsilon$ uniformly over
  all messages and state sequences.
- **Rational instances.** Every rational AVC arises as `avcOfWeights v hv` with nonnegative integer
  weights $v(s, x, y)$ satisfying $\sum_y v(s, x, y) > 0$. The statement quantifies over nonempty
  state and input alphabets ($k_S > 0$, $k_X > 0$), which together with `hv` forces $k_Y > 0$.
- **Certificate.** `InfoTheory.Known.Certificates.AvcDeterministicMaximalError` proves that rate
  $0$ is always achievable (`isAvcDetMaxAchievable_zero`), establishes the elementary counting
  converse at any constant state $s_0 \in \mathcal{S}$ (`avcConstStateSuccess_sum_le`,
  `rate_le_of_isAvcDetMaxAchievable`), and certifies $0 \le C_{\mathrm{det,max}}(\mathcal{W}) \le \log_2 k_Y$
  for every rational instance quantified in `Statement`.

## References

- A. El Gamal and Y.-H. Kim, *Lecture Notes on Network Information Theory*, arXiv:1001.3404v1,
  Jan. 2010, Lecture 7, p. 7–11.
- A. El Gamal and Y.-H. Kim, *Network Information Theory*, Cambridge Univ. Press, 2011, Ch. 7.
- D. Blackwell, L. Breiman, and A. J. Thomasian, "The capacities of certain channel classes under
  random coding," *Ann. Math. Statist.*, vol. 31, no. 3, pp. 558–567, 1960.
- R. Ahlswede, "A note on the existence of the weak capacity for channels with arbitrarily varying
  channel probability functions and its relation to Shannon's zero error capacity,"
  *Ann. Math. Statist.*, vol. 41, no. 3, pp. 1027–1033, 1970.
- R. Ahlswede, "Elimination of correlation in random codes for arbitrarily varying channels,"
  *Z. Wahrsch. Verw. Gebiete*, vol. 44, no. 2, pp. 159–175, 1978.
- I. Csiszár and J. Körner, "On the capacity of the arbitrarily varying channel for maximum
  probability of error," *Z. Wahrsch. Verw. Gebiete*, vol. 57, no. 1, pp. 87–101, 1981.
- T. Ericson, "Exponential error bounds for random codes in the arbitrarily varying channel,"
  *IEEE Trans. Inf. Theory*, vol. 31, no. 1, pp. 42–48, 1985.
- I. Csiszár and P. Narayan, "The capacity of the arbitrarily varying channel revisited: positivity,
  constraints," *IEEE Trans. Inf. Theory*, vol. 34, no. 2, pp. 181–193, 1988.
- A. Lapidoth and P. Narayan, "Reliable communication under channel uncertainty," *IEEE Trans. Inf.
  Theory*, vol. 44, no. 6, pp. 2148–2177, 1998.
- V. M. Blinovsky, P. Narayan, and M. S. Pinsker, "Capacity of the arbitrarily varying channel under
  list decoding," *Probl. Peredachi Inf.*, vol. 31, no. 2, pp. 99–113, 1995.
- H. Boche, R. F. Schaefer, and H. V. Poor, "Coding for arbitrarily varying channels: computability
  and super-activation," *IEEE Trans. Inf. Theory*, vol. 66, no. 10, pp. 6281–6305, 2020.
