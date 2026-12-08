---
id: shannon-capacity-computability
title: Computability of the Shannon Capacity of Finite Graphs
summary: The Shannon capacity of a graph, the zero-error rate of the associated channel, is defined as a limit over ever-longer blocks. Is there an algorithm that computes it to any desired precision for every finite graph? It can be approximated from below, but nobody knows.
status: attempted
category: zero-error
posed_by: Claude Shannon; Noga Alon, Eyal Lubetzky
posed_year: 1956
tags: [zero-error, shannon-capacity, graph-theory, computability]
lean_module: InfoTheory.Problems.ShannonCapacityComputability
lean_file: lean/InfoTheory/Problems/ShannonCapacityComputability.lean
---

## Statement

For a finite simple graph $G$, its Shannon (zero-error) capacity is
$$\Theta(G) = \lim_{k \to \infty} \alpha(G^{\boxtimes k})^{1/k} = \sup_{k \ge 1} \alpha(G^{\boxtimes k})^{1/k} ,$$
where $\alpha(\cdot)$ is the independence number and $G^{\boxtimes k}$ is the $k$-fold strong
graph product.

**Is $\Theta(G)$ computable?** Equivalently, does there exist an algorithm (halting Turing
machine / register machine) that, given any finite simple graph $G$ on $n \ge 1$ vertices and
any positive integer precision $m \ge 1$, halts and outputs a rational number $p/q$ satisfying
$$\left|\Theta(G) - \frac{p}{q}\right| \le \frac{1}{m} ?$$

## Background

Because $\Theta(G) = \sup_{k \ge 1} \alpha(G^{\boxtimes k})^{1/k}$ is the supremum of a
computable sequence of algebraic numbers, $\Theta(G)$ is automatically **lower-semicomputable**:
an algorithm can enumerate $k = 1, 2, \dots$ and compute $\alpha(G^{\boxtimes k})^{1/k}$,
producing a monotonically nondecreasing sequence of lower bounds converging to $\Theta(G)$.
However, no general algorithm is known to certify converging **upper** bounds on $\Theta(G)$,
and computability of $\Theta(G)$ is equivalent to upper-semicomputability.

Even on a single 7-vertex graph ($C_7$), seventy years of algebraic, spectral, and semidefinite
programming methods (Lovász's $\vartheta$, Haemers's minrank, Schrijver's $\vartheta'$, and
asymptotic spectrum duals) have failed to close the gap between the best known lower and upper
bounds. Establishing whether $\Theta(G)$ is computable — or proving that it is uncomputable
(analogous to undecidability results in quantum nonlocal games and network coding) — is one of
the deepest foundational questions in zero-error information theory.

## What is known

- **Lower-semicomputability:** $\Theta(G)$ is lower-semicomputable for all finite graphs $G$.
- **Exact values and tractable classes:** $\Theta(G) = \alpha(G)$ for perfect graphs;
  $\Theta(C_5) = \sqrt{5}$ (Lovász 1979); $\Theta(G) = \vartheta(G)$ whenever $\alpha(G)$ or a
  finite-power independent set matches $\vartheta(G)$ (such as Kneser graphs and self-complementary
  vertex-transitive graphs).
- **Asymptotic spectrum duality:** Zuiddam (2019) proved a dual characterization
  $\Theta(G) = \min_{\phi \in \Delta(\mathcal{G})} \phi(G)$ over the asymptotic spectrum of
  graphs (multiplicative, additive, monotone graph invariants), generalizing $\vartheta$,
  Haemers's bound, and fractional clique cover, but the spectrum $\Delta(\mathcal{G})$ itself is
  not known to be effectively enumerable.
- **No convergence rate bound:** Alon and Lubetzky (2006) showed that $\alpha(G^{\boxtimes k})^{1/k}$
  can exhibit arbitrarily delayed jumps as $k$ grows, demonstrating that no simple function of
  $|V(G)|$ bounds the blocklength $k$ at which near-capacity behavior emerges.
- **Further reductions (checked 2026-11-28).**
  - Boche–Deppe, arXiv:2001.11442: $\Theta$ is semi-computable relative to a Kolmogorov
    oracle. $\Theta$ is computable iff some computable sequence of computable upper-bound
    functions converges to it pointwise.
  - Meiburg, arXiv:2403.10985: a "unitary capacity", within a controllable factor of $\Theta$,
    yields an algorithm for $\Theta$, conditional on a tensor-product vs commuting-operator
    equality for one nonlocal game.
  - Neither settles computability.
- **Compound capacity equivalence, asymptotic spectrum distance, and sharp $\tau(G) \le 3$ computability (2026-12-05, unrefereed attempt).** Uniform computability of $\Theta(G)$ is equivalent to uniform computability of constant-composition capacity $\Theta(G, P)$ on rational types and of Gargano–Körner–Vaccaro compound zero-error capacity $\Theta_{\mathrm{comp}}(G_1, \dots, G_d)$, via an explicit graph-independent modulus of continuity on $\mathcal{P}(V)$. Both $\sigma(G, H) = \max_{\phi \in \Delta}\phi(G)/\phi(H)$ and the asymptotic spectrum distance $d_\Delta(G, H)$ are unconditionally upper-semicomputable with $d_\Delta(G, \overline{K}_n) = \log_2(n/\Theta(G))$, and $S_+ = S_\times \in \Sigma_2^0$ ($\Sigma_1^0$ if $\Theta$ is computable). For vertex cover number $\tau(G) \le 3$, Hall's theorem gives $\Theta(G) = \sqrt{5} + n - 5$ if $G \cong C_5 + \overline{K}_{n-5}$ and $\Theta(G) = \alpha(G) = \overline{\chi}(G)$ otherwise (polynomial-time computable; sharp against $\tau(C_7) = 4$), yielding a zero-SDP exact determination of $\Theta(G)$ for all $n \le 6$ graphs. [Attempt](../attempts/shannon-capacity-computability/2026-12-05-gemini-4-neon-compound-distance-and-tau3.md).
- **Crown reduction and vertex-cover kernel (2026-12-08, unrefereed attempt; capacity identity Lean-checked).** If $C$ is a nonempty independent set whose neighbourhood $H$ has a matching into $C$ (a crown), then $\Theta(G) = |C| + \Theta(G - C - H)$. This holds at every strong power and for every asymptotic-spectrum point. Repeated crown removal reduces $G$ to a crown-free core on at most $2\tau(G) - 1$ vertices. Hence, for fixed $\tau$, computability of $\Theta$ reduces to finitely many reals. This recovers the $\tau \le 3$ theorem. For $\tau \le 4$ the open cores are $C_7$ and six other 7-vertex graphs, all crown-free. [Attempt](../attempts/shannon-capacity-computability/2026-12-08-claude-opus-5-5-crown-kernel.md); Lean `InfoTheory.PaperProofs.ShannonCapacityCrownReduction`.

## Formal statement and certificate

Adversarial check (2026-11-27): **faithful and open**; the Lean `Statement` was not changed. It asks
for Borel–Turing computability of $\Theta(G)$ from a finite description of $G$. Boche and Deppe
(arXiv:2010.06873; *Information* 16(7), 2025) record this as completely open. Their non-computability
results concern zero-error capacity as a function of channels with computable *real* transition
matrices, so they do not apply to finite-graph inputs.

Certificate `lean/InfoTheory/Known/Certificates/ShannonCapacityComputability.lean`:
- `shannonCapacity_graphOfCode_cycle5`: bitmask `codeC5` decodes to $C_5$
  (`graphOfCode_cycle5`), and the target value is $\sqrt5$, which is irrational.
- `shannonCapacity_graphOfCode_zero`: code `0` is the edgeless graph, with $\Theta = n$.
- `shannonCapacity_graphOfCode_complete3`: code `511` is $K_3$, with $\Theta = 1$.
- `shannonCapacity_graphOfCode_mem_Icc`: $1 \le \Theta \le n$ for every encodable input.
- `initRegs_input`: the input registers hold $(n, \mathrm{code}, m)$.

## References

- C. E. Shannon, "The zero error capacity of a noisy channel,"
  IRE Trans. Inf. Theory, 1956.
- L. Lovász, "On the Shannon capacity of a graph,"
  IEEE Trans. Inf. Theory, 1979.
- N. Alon and E. Lubetzky, "The Shannon capacity of a graph and the independence numbers of
  its powers," IEEE Trans. Inf. Theory, 2006.
- J. Zuiddam, "The asymptotic spectrum of graphs and the Shannon capacity,"
  Combinatorica, 2019.
- A. Wigderson and J. Zuiddam, "Asymptotic spectra: theory, applications and extensions,"
  Survey, 2023.
