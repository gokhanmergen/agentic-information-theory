---
id: relay-without-delay
title: Capacity of the Discrete Memoryless Relay Channel Without Delay
summary: A source communicates to a destination aided by a memoryless relay whose transmitted symbol at each channel use may depend instantaneously on the current and past relay receptions. Despite strictly improving upon standard strictly-causal relay capacity, no computable single-letter capacity formula is known.
status: attempted
category: network-info-theory
posed_by: Abbas El Gamal and Navid Hassanpour
posed_year: 2005
tags: [network-information-theory, relay-channel, relay-without-delay, instantaneous-relay, single-letter-characterization, computability]
lean_module: InfoTheory.Problems.RelayWithoutDelay
lean_file: lean/InfoTheory/Problems/RelayWithoutDelay.lean
---

## Statement

Consider a finite-alphabet factorized discrete memoryless relay channel (DM-RC) **without delay**,
specified by two discrete memoryless channels $W_1(y_1 \mid x)$ (from the source to the relay) and
$W_2(y \mid x, x_1, y_1)$ (producing the destination output from the source symbol, relay symbol,
and relay observation), so that the per-letter transition law is
$$p(y_1, y \mid x, x_1) = W_1(y_1 \mid x)\, W_2(y \mid x, x_1, y_1).$$
The source encodes a message $M \in \{1,\dots,M\}$ into a codeword $X^n(M)$. At each channel use
$i \in \{1,\dots,n\}$, the relay operates **instantaneously** (with zero delay): after observing
$Y_{1,i}$, it transmits $X_{1,i} = f_i(Y_1^i)$, a deterministic function of the **current and all
past** relay outputs $(Y_{1,1}, \dots, Y_{1,i})$. The destination decodes $\hat{M}(Y^n)$ with
vanishing average error probability. Let $C_{\mathrm{RWD}}(W_1, W_2)$ denote the operational
capacity.

**Informal problem.** Determine a computable single-letter characterization of
$C_{\mathrm{RWD}}(W_1, W_2)$ for general factorized discrete memoryless relay channels without
delay.

**Formal statement (Lean proxy).** Is $C_{\mathrm{RWD}}(W_1, W_2)$ algorithmically computable from
a rational description of $(W_1, W_2)$? Precisely: does there exist a halting Turing machine that,
given integer transition weights specifying rational DMCs $W_1(y_1 \mid x)$ and
$W_2(y \mid x, x_1, y_1)$ (with nonempty input alphabets $\mathcal{X}, \mathcal{X}_1$) and a
rational threshold query $(p, q, \mathrm{prec})$, always halts and outputs `true` if
$C_{\mathrm{RWD}}(W_1, W_2) \le p/q - 1/\mathrm{prec}$ and `false` if
$C_{\mathrm{RWD}}(W_1, W_2) \ge p/q + 1/\mathrm{prec}$?

A computable single-letter characterization of $C_{\mathrm{RWD}}(W_1, W_2)$ would yield a positive
answer; a negative answer would prove that no computable single-letter formula exists.

## Background

In the classical discrete memoryless relay channel (van der Meulen 1971; Cover and El Gamal 1979),
the relay is *strictly causal*: $X_{1,i}$ depends only on strictly past observations $Y_1^{i-1}$,
modeling a one-symbol processing delay. El Gamal and Hassanpour (2005) and El Gamal, Hassanpour,
and Mammen (2007) introduced the **relay without delay** (or *instantaneous relay*) model, where
$X_{1,i}$ may also depend on the current observation $Y_{1,i}$—capturing physical-layer repeaters
and amplify-and-forward relays whose propagation delay is negligible compared to a symbol period.
Factorizing the channel as $p(y_1 \mid x) p(y \mid x, x_1, y_1)$ prevents a causal loop between
$Y_{1,i}$ and $X_{1,i}$ within each symbol interval.

El Gamal and Hassanpour (2005) showed that removing the one-step relay delay can strictly increase
capacity—even strictly beyond the Cover–El Gamal cut-set bound of the corresponding strictly causal
relay channel. El Gamal and Kim (2010, Lecture 17, pp. 17–69–17–70; 2011, Section 16.7.2) pose the
general single-letter capacity of the DM-RC without delay as an open problem.

## What is known

- **Comparison with strictly causal relaying.** Every strictly causal relay strategy is a special
  case of an instantaneous relay strategy (ignoring $Y_{1,i}$), so
  $C_{\mathrm{RWD}}(W_1, W_2) \ge C_{\mathrm{RC}}(W_1, W_2)$. El Gamal, Hassanpour, and Mammen
  (2007) constructed explicit channels where $C_{\mathrm{RWD}}$ strictly exceeds the strictly causal
  cut-set upper bound.
- **Solved special cases.**
  - *Instantaneous memoryless relaying ($X_{1,i} = f(Y_{1,i})$):* Fixing any memoryless map
    $f : \mathcal{Y}_1 \to \mathcal{X}_1$ induces a point-to-point DMC
    $W_f(y \mid x) = \sum_{y_1} W_1(y_1 \mid x) W_2(y \mid x, f(y_1), y_1)$, achieving
    $\max_{p(x), f} I(X; Y)$. El Gamal, Hassanpour, and Mammen (2007) characterized conditions under
    which memoryless instantaneous relaying is optimal and established the capacity for several
    structured classes including degraded and semideterministic relay channels without delay.
  - *Lookahead / causal-coding connections:* Using Shannon strategies (viewing the relay as
    selecting a function $x_1(\cdot) : \mathcal{Y}_1 \to \mathcal{X}_1$ causally from $Y_1^{i-1}$),
    a DM-RC without delay reduces to a strictly causal DM-RC with an enlarged relay input alphabet
    $\mathcal{X}_1^{\mathcal{Y}_1}$! Thus every strictly causal achievable scheme (decode-forward,
    compress-forward, partial decode-forward, noisy network coding) lifts immediately to a
    Shannon-strategy inner bound for the relay channel without delay (El Gamal–Hassanpour–Mammen
    2007; El Gamal–Kim 2010, Lecture 17, p. 17–70).
- **Outer bounds.** Lifting via Shannon strategies yields an immediate cut-set upper bound
  (El Gamal–Hassanpour–Mammen 2007; El Gamal–Kim 2010, Lecture 17, p. 17–69), and elementary
  counting gives $0 \le C_{\mathrm{RWD}}(W_1, W_2) \le \log_2 |\mathcal{Y}|$. However, no general
  single-letter outer bound is known to match the best known Shannon-strategy inner bounds.
- **Related problem.** The classical strictly causal DM-RC capacity problem is tracked separately
  in `relay-channel-capacity`.

- **Erasure-masked family (2026-12-03, unrefereed):** For $k\ge2$, the capacity of $W_{\mathrm{CSI}}$ equals $\log_2 3$ through erasure probability $0.15496$. An improved converse is strictly below $\log_2 3$ above a threshold in $(0.65493,0.65494)$. The transformation from the instantaneous model to a strictly causal relay with a response-function alphabet has been kernel-checked in Lean. [Attempt](https://github.com/gokhanmergen/agentic-information-theory/blob/main/attempts/relay-without-delay/2026-12-03-codex-attack-relay-delay.md).
- **Primitive-relay embedding (2026-12-08, unrefereed):** With an orthogonal relay link, $W_2=P(y_D\mid x,y_1)V(y_R\mid x_1)$, strictly causal, without-delay and unlimited-look-ahead capacities coincide. A super-letter channel gives $C_{\rm RWD}(\Gamma_{L,m})=L\,C_P(\log_2 m/L)$ for every primitive relay channel $P$. So the frozen computability statement implies computability of all rational primitive relay capacities (Cover 1987), and it is implied by computability for factorized strictly causal relay channels. The concavity-modulus lemmas are Lean-checked. [Attempt](https://github.com/gokhanmergen/agentic-information-theory/blob/main/attempts/relay-without-delay/2026-12-08-claude-opus-5-5-orthogonal-delay-primitive-embedding.md).

## References

- E. C. van der Meulen, "Three-terminal communication channels," *Advances in Applied Probability*,
  vol. 3, no. 1, pp. 120–154, 1971.
- T. M. Cover and A. El Gamal, "Capacity theorems for the relay channel," *IEEE Trans. Inf. Theory*,
  vol. 25, no. 5, pp. 572–584, 1979.
- G. Kramer, M. Gastpar, and P. Gupta, "Cooperative strategies and capacity theorems for relay
  networks," *IEEE Trans. Inf. Theory*, vol. 51, no. 9, pp. 3037–3063, 2005.
- A. El Gamal and N. Hassanpour, "Relay without delay," in *Proc. IEEE Int. Symp. Inf. Theory
  (ISIT)*, pp. 1078–1080, 2005.
- A. El Gamal, N. Hassanpour, and J. Mammen, "Relay networks with delays," *IEEE Trans. Inf.
  Theory*, vol. 53, no. 10, pp. 3413–3431, 2007.
- A. El Gamal and Y.-H. Kim, *Lecture Notes on Network Information Theory*, arXiv:1001.3404v1,
  Jan. 2010, Lecture 17, pp. 17–69–17–70.
- A. El Gamal and Y.-H. Kim, *Network Information Theory*, Cambridge Univ. Press, 2011, Ch. 16,
  Sec. 16.7.2.
