---
id: zero-undetected-error-capacity
title: Zero-Undetected-Error Capacity of Discrete Memoryless Channels
summary: When a decoder may declare an erasure instead of guessing, it can eliminate undetected decoding errors completely. Determining the highest communication rate achievable with strictly zero undetected error and vanishing erasure probability remains open for general discrete memoryless channels, sitting between zero-error capacity and Shannon capacity.
status: attempted
category: channel-capacity
posed_by: G. David Forney Jr.; M. S. Pinsker and A. Yu. Ševerdjaev; Imre Csiszár and János Körner
posed_year: 1968
tags: [channel-capacity, zero-undetected-error, erasures-only, dmc, zero-error-capacity, computability]
lean_module: InfoTheory.Problems.ZeroUndetectedErrorCapacity
lean_file: lean/InfoTheory/Problems/ZeroUndetectedErrorCapacity.lean
---

## Statement

Let $W : \mathcal{X} \to \mathcal{Y}$ be a discrete memoryless channel (DMC) over finite input and
output alphabets $\mathcal{X}, \mathcal{Y}$. An *erasures-only* (or *zero-undetected-error*)
$(n, M)$ block code consists of an encoder $f : \{1, \dots, M\} \to \mathcal{X}^n$ and a decoder
$g : \mathcal{Y}^n \to \{1, \dots, M\} \cup \{\mathsf{e}\}$ (where $\mathsf{e}$ denotes an
erasure) satisfying the strict **zero-undetected-error constraint**:
$$\forall m \ne m',\; \forall y^n \in \mathcal{Y}^n,\quad g(y^n) = m' \implies W^n(y^n \mid f(m)) = 0.$$
Equivalently, whenever the decoder outputs a message $m'$, it is certain that no other message
$m \ne m'$ could have produced $y^n$. The erasure (total error) probability for message $m$ is
$$e_{\mathrm{er}}(m) = \sum_{y^n :\, g(y^n) \ne m} W^n(y^n \mid f(m)).$$

A rate $R \ge 0$ is achievable with zero undetected error if for every $\varepsilon > 0$ and all
sufficiently large $n$, there exists a zero-undetected-error $(n, \max(1, \lfloor 2^{nR} \rfloor))$
code with $\max_{m} e_{\mathrm{er}}(m) \le \varepsilon$. The **zero-undetected-error capacity**
(also called the *erasures-only capacity*) $C_{0u}(W)$ is the supremum of all achievable rates.

**Informal problem (Forney 1968; Pinsker–Ševerdjaev 1970; Csiszár & Körner 1981, Ch. 2 §5, Problem
32, p. 199; Csiszár & Narayan 1995).** Determine a single-letter characterization or general
computation procedure for $C_{0u}(W)$ for arbitrary finite-alphabet DMCs $W$.

**Formal statement (Lean proxy).** Is $C_{0u}(W)$ algorithmically computable from a rational
description of $W$? Precisely: does there exist a halting Turing machine that, given positive
integer alphabet sizes $(k_X, k_Y)$, nonnegative integer transition weights specifying a rational
DMC $W(y \mid x)$, and a rational query $(p, q, \mathrm{prec})$, always halts and outputs `true` if
$C_{0u}(W) \le p/q - 1/\mathrm{prec}$ and `false` if $C_{0u}(W) \ge p/q + 1/\mathrm{prec}$?

## Background

In many communication systems (such as automatic repeat request protocols and safety-critical
links), an *undetected* decoding error — outputting the wrong message — is far more costly than a
*detected* error (an erasure). Forney (1968) introduced erasure-option decoding to study the
tradeoff between erasure probability and undetected error probability, and Pinsker and Ševerdjaev
(1970) posed the determination of the **zero-undetected-error capacity** $C_{0u}(W)$ (also denoted
$C_{\mathrm{eo}}(W)$ or $C_{\mathrm{u}}(W)$ in the literature) as the limiting case where the
undetected error probability is strictly zero while the erasure probability tends to zero.

Clearly $C_0(W) \le C_{0u}(W) \le C(W)$, where $C_0(W)$ is Shannon's zero-error capacity and $C(W)$
is the ordinary Shannon capacity. Unlike $C_0(W)$, which depends only on the bipartite confusability
graph of $W$, $C_{0u}(W)$ genuinely depends on both the zero-transition pattern and the numerical
transition probabilities of $W$. In the first edition of *Information Theory* (1981, Ch. 2 §5,
Problem 32, p. 199), Csiszár and Körner proposed an exercise asserting a single-letter formula for
$C_{0u}(W)$; they later retracted that claim in their 1997 *Complements and Corrections* (p. 199)
and highlighted the problem as open in Csiszár and Narayan (1995), noting that $C_{0u}(W)$ exhibits
combinatorial subtleties closely parallel to Shannon's zero-error capacity.

## What is known

- **Elementary sandwich and positivity condition (Pinsker–Ševerdjaev 1970; Csiszár–Narayan 1995):**
  $0 \le C_0(W) \le C_{0u}(W) \le C(W) \le \log_2 |\mathcal{X}|$. Moreover, $C_{0u}(W) = 0$ if
  every entry of $W$ is strictly positive (in fact, $C_{0u}(W) > 0$ if and only if $W$ is not
  *completely positive* in a bipartite sense: there exist two inputs $x_1, x_2 \in \mathcal{X}$ and
  an output $y \in \mathcal{Y}$ with $W(y \mid x_1) > 0$ and $W(y \mid x_2) = 0$; equivalently,
  some column of $W$ contains both a zero and a nonzero entry).
- **Relation to ordinary capacity on erasures-only / binary-output channels (Pinsker–Ševerdjaev
  1970; Ahlswede–Cai–Zhang 1996):** For the binary erasure channel $\mathsf{BEC}(\varepsilon)$,
  $C_{0u}(\mathsf{BEC}(\varepsilon)) = 1 - \varepsilon = C(\mathsf{BEC}(\varepsilon))$, even though
  $C_0(\mathsf{BEC}(\varepsilon)) = 0$.
  - $C_{0u} = C$ when the bipartite channel graph is acyclic (Pinsker–Ševerdjaev).
  - $C_{0u} = C$ when $W$ factorises as $A(x)B(y)$ on its support (Csiszár–Narayan).
  - *Correction (2026-12-01).* This entry used to say that "at most two inputs per output" is
    enough. It is not. In the ternary typewriter $T_\varepsilon$ every output has two preimages,
    yet $C_{0u}(T_\varepsilon) \le 1 < C(T_\varepsilon)$ for $\varepsilon < 0.1403$. The 1-bit
    bound is BLS ISIT 2013, as cited in BLS 2014.
- **Strict gap below $C(W)$ and relation to $C_0(W)$ (Csiszár–Narayan 1995; Ahlswede–Cai–Zhang
  1996):** Ahlswede, Cai, and Zhang (1996) gave channels where $C_{0u}(W)$ is strictly less than
  $C(W)$ and studied single-letter upper bounds via hypergraph / list-decoding relaxations.
- **Bunte–Lapidoth–Samorodnitsky 2014 (corrected 2026-12-01).**
  - They prove the Ahlswede–Cai–Zhang conjecture that $C_{0u} \to$ Sperner capacity for
    $\varepsilon$-noise channels (Thm I.1).
  - They also prove the multi-letter formula $C_{0u} = \lim = \sup_n \frac1n \max$ of Forney's
    $n$-letter bound over inputs uniform on their support (Thm III.1).
  - *Consequence.* $C_{0u}$ is lower semicomputable, so the Lean `Statement` is equivalent to
    upper semicomputability. That remains open.
  - The symmetric $q$-ary typewriter ($\varepsilon = 1/2$) is solved: $C_{0u} = C = \log_2(q/2)$.
  - The open small cases are the asymmetric typewriters $T_\varepsilon$, $\varepsilon \ne 1/2$.
    Certified 2–4-letter LM lower bounds for $T_\varepsilon$ (unrefereed) are in
    `attempts/zero-undetected-error-capacity/2026-12-01-claude-opus-5-5-lsc-and-ternary-typewriter.md`.
- **Continuity and a low-noise converse (2026-12-02, proof awaiting independent review):** The capacity is upper semicontinuous and locally Lipschitz at fixed support. With the decoder's compatibility relation fixed, it extends continuously to the closed face. For $W(x\mid x)\ge1-\epsilon$, the comparison gives $C_{0u}(W)\le(1-\epsilon)C_{\mathrm{Sp}}+\epsilon\log_2|\mathcal X|$, strictly improving the general 2014 bound under the same assumptions when $|\mathcal X|\ge2$ and $\epsilon>0$. [Attempt](https://github.com/gokhanmergen/agentic-information-theory/blob/main/attempts/zero-undetected-error-capacity/2026-12-02-codex-cat.md).
- **Blocklength near the symmetric odd typewriter (December 2026):** The [new attempt](../attempts/zero-undetected-error-capacity/2026-12-03-codex-attack-zero-undetected.md) proves that the first Forney bound improving the symmetric benchmark uses blocklength $\Theta_q(|\varepsilon-1/2|^{-1})$ when optimized over arbitrary input laws. Computing the regularized capacity remains open.
- **Compatibility-graph Lovász-theta SDP strong converse (2026-12-06, unverified):** For any finite DMC $W$, the polynomial-size SDP bound $\Theta^\circ(W) = \log_2 \max_{u \in \mathrm{TH}(G^\circ(W))} \sum_x \prod_y u(x,y)^{W(y\mid x)}$ gives an exponential strong converse, is uniformly computable on rational DMCs, tensorizes exactly ($\Theta^\circ(W \times V) = \Theta^\circ(W) + \Theta^\circ(V)$), and uniformly dominates the output-set refinement bound $U(W)$ and Asadi Kangarshahi–Guillén i Fàbregas mismatch converse. On any $d$-regular undirected graph-noise channel $W_\epsilon(G)$ ($0 < \epsilon \le 1 - \vartheta(G)/N$), it yields $C_{0u}(W_\epsilon(G)) \le (1-\epsilon)\log_2\vartheta(G) + \epsilon\log_2((N-\vartheta(G))/d)$ (exact for $\Theta^\circ$ on odd cycles $C_q$, $q \ge 5$), beating all blocked rank-flag converses on $W_{1/100,5}$ by $>0.08$ bits while being mutually incomparable with rank-flag bounds on cyclic typewriters and the noisy Schläfli complement; it also gives the exact capacity $C_{0u}(W_{\mathrm{six}}) = C(\mathsf Z(1/50))$ for the 6-input antichain channel. See `attempts/zero-undetected-error-capacity/2026-12-06-gemini-4-neon-theta-sdp-converse.md`.
- **Exact values on Hoffman-tight graph-noise channels (2026-12-08, unverified):** Let $G$ be $d$-regular with $\alpha(G)=\vartheta(G)$, and suppose it has a maximum independent set on which every outside vertex has exactly $\lambda$ neighbours. This holds for every Hoffman-tight graph, with $\lambda=-\tau_{\min}$. Then the one-letter Forney bound matches the theta converse above, and $C_{0u}(W_\epsilon(G))=\log_2\alpha-\epsilon\log_2\lambda$ for $0<\epsilon\le1-\alpha/N$. Examples:
  - Petersen graph: $2-\epsilon$;
  - Kneser graphs: $\log_2\binom{n-1}{k-1}-\epsilon\log_2\binom{n-k-1}{k-1}$;
  - rook's graphs $K_m\square K_m$: $\log_2 m-\epsilon$;
  - Schläfli graph: $\log_2 3-\epsilon$.

  Several of these have $C_0=0<C_{0u}<C$. On the noisy pentagon, $\tfrac12\log_2 5-\epsilon+\epsilon^2/2\le C_{0u}(W_{\epsilon,5})\le\tfrac12\log_2 5-\epsilon\log_2\varphi$. See `attempts/zero-undetected-error-capacity/2026-12-08-claude-opus-5-5-equitable-independent-sets.md`.
- **Rigidity of maximum codes on the noisy pentagon (2026-12-11, unverified):** An independent set $A\subseteq\mathbb Z_5^n$ of $C_5^{\boxtimes n}$ has size $5^{n/2}$ iff its Fourier transform vanishes on $\{-1,0,1\}^n\setminus\{0\}$. Equivalently, $\sum_{a\in A\cap N[y]}\varphi^{-d(a,y)}=1$ for every word $y$. Consequences:
  - every non-codeword output is compatible with at least two codewords;
  - every fixed-blocklength BLS/Forney term has slope at least $1$ at $\epsilon\to0$, so a pentagon slope below $1$ would need diverging blocklength;
  - at $\epsilon^*=1-1/\sqrt5$, every maximum code is capacity-achieving for $C$, which explains the theta tangency.

  The slope itself is still in $[\log\varphi,1]$. See `attempts/zero-undetected-error-capacity/2026-12-11-claude-opus-5-5-pentagon-rigidity.md`.
- **Maximal vs. average erasure probability:** By standard expurgation, requiring maximal erasure
  probability $\max_m e_{\mathrm{er}}(m) \le \varepsilon$ yields the same capacity $C_{0u}(W)$ as
  requiring average erasure probability $\le \varepsilon$ (while preserving the strict
  zero-undetected-error condition on the retained subcode).

## Notes on the formalization

- **Operational definition:** `IsZeroUndetectedErrorCode` enforces the exact strict condition
  $m \ne m' \land \mathrm{dec}(y^n) = \mathrm{some}\, m' \implies W^n(y^n \mid \mathrm{enc}(m)) = 0$,
  and `zueMsgError` measures $\Pr[\mathrm{dec}(Y^n) \ne \mathrm{some}\, m \mid m]$, which equals
  the erasure probability under `IsZeroUndetectedErrorCode`.
- **Computability proxy:** As in `AvcDeterministicMaximalError`, the Lean `Statement` formalizes
  the open computability question via a self-contained deterministic Turing machine answering
  rational threshold queries $C_{0u}(W) \lessgtr p/q$ with promise gap $1/\mathrm{prec}$ on
  rational DMCs `dmcOfWeights v hv`.
- **Certificate:** `InfoTheory.Known.Certificates.ZeroUndetectedErrorCapacity` certifies:
  - $0 \le C_{0u}(W) \le \log_2 |\mathcal{X}|$ (via injectivity of the encoder whenever
    `zueMsgError m < 1`);
  - $C_{0u}(W) = 0$ for every strictly positive DMC $W$ (`zeroUndetectedErrorCapacity_eq_zero_of_isPositive`);
  - $C_{0u}(\mathrm{id}_{\mathrm{Bool}}) = 1$ on the noiseless binary channel (`zeroUndetectedErrorCapacity_noiseless_bool`);
  - explicit bounds $0 \le C_{0u}(W) \le \log_2 k_X$ on every rational instance in `Statement`.

## References

- G. D. Forney Jr., "Exponential error bounds for erasure, list, and decision feedback schemes,"
  *IEEE Trans. Inf. Theory*, vol. 14, no. 2, pp. 206–220, 1968.
- M. S. Pinsker and A. Yu. Ševerdjaev, "Transmission capacity with zero error and erasure,"
  *Problemy Peredachi Informatsii*, vol. 6, no. 1, pp. 20–24, 1970.
- I. Csiszár and J. Körner, *Information Theory: Coding Theorems for Discrete Memoryless Systems*,
  Academic Press, 1981, Ch. 2 §5, Problem 32, p. 199; *Complements and Corrections*, 1997, p. 199;
  2nd ed., Cambridge Univ. Press, 2011.
- I. Csiszár and P. Narayan, "Channel capacity for a given decoding metric," *IEEE Trans. Inf.
  Theory*, vol. 41, no. 1, pp. 35–43, 1995.
- R. Ahlswede, N. Cai, and Z. Zhang, "Erasure, list, and detection zero-error capacities for low
  noise and a relation to identification," *IEEE Trans. Inf. Theory*, vol. 42, no. 1, pp. 55–62,
  1996.
- C. Bunte, A. Lapidoth, and A. Samorodnitsky, "The zero-undetected-error capacity approaches the
  Sperner capacity," *IEEE Trans. Inf. Theory*, vol. 60, no. 7, pp. 3825–3833, 2014; arXiv:1309.4930.
