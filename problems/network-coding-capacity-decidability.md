---
id: network-coding-capacity-decidability
title: Decidability of the Asymptotic Multi-Source Network Coding Capacity Region
summary: Given a network with several sources and demands, can an algorithm compute its network coding capacity (best achievable symmetric rate) to any desired precision? Exact rate-one comparison is undecidable even for vanishing error. Approximation to a prescribed precision remains open.
status: attempted
category: network-coding
posed_by: X. Yan, Raymond W. Yeung, and Zhen Zhang
posed_year: 2007
tags: [network-coding, decidability, entropy-region, multi-source]
lean_module: InfoTheory.Problems.NetworkCodingCapacityDecidability
lean_file: lean/InfoTheory/Problems/NetworkCodingCapacityDecidability.lean
---

## Statement

Consider a finite directed acyclic multi-source network $\mathcal{N}$ on $V$ vertices with unit-capacity directed edges, $K$ independent sources located at vertices $s_1, \dots, s_K$, and arbitrary sink demands specifying which subset of sources each vertex must reconstruct. Let $C_{\mathrm{asymp}}(\mathcal{N})$ denote its **asymptotic (vanishing-error) symmetric network coding capacity**: the supremum of rates $R \ge 0$ such that for every $\varepsilon > 0$ there exist a blocklength $t \ge 1$ and local causal edge encoders transmitting $t$ bits per edge so that all sinks simultaneously recover their demanded messages (each of size $\lfloor 2^{t R} \rfloor$) with average error probability at most $\varepsilon$.

Yan, Yeung, and Zhang (2007) characterized the asymptotic multi-source network coding capacity region via an entropy cone with source-independence and local-encoding constraints imposed before taking closure. In 2022–2023, Cheuk Ting Li proved that **exact zero-error solvability** of general network coding instances is algorithmically **undecidable**. However, the reduction to exact finite-alphabet zero-error solvability does not determine whether the **asymptotic** (vanishing-error / $\overline{\Gamma^*_n}$) capacity is algorithmically computable.

**Open Problem:** Is the asymptotic multi-source network coding capacity $C_{\mathrm{asymp}}(\mathcal{N})$ algorithmically **computable** (approximable to arbitrary rational precision $1/k$ by a halting Turing machine)? Equivalently, is membership in the asymptotic capacity region (up to an arbitrary tolerance $\varepsilon > 0$) decidable?

## Background

A central goal of network information theory is to compute the capacity region of an arbitrary multi-source, multi-sink acyclic communication network. For single-source multicast, the Ahlswede–Cai–Li–Yeung (2000) max-flow/min-cut theorem yields a polynomial-time computable characterization. For general multi-source networks, Yan, Yeung, and Zhang (2007, 2012) proved an exact inner-and-outer characterization in terms of the almost-entropic cone $\overline{\Gamma^*_n}$, establishing a deep equivalence between multi-source network coding capacity and the complete characterization of entropy vectors (and hence non-Shannon information inequalities).

Because $\overline{\Gamma^*_n}$ is non-polyhedral for $n \ge 4$ (Matúš 2007), even the basic question of algorithmic decidability—whether any Turing machine can decide network solvability or compute network capacity—remained open for decades. Cheuk Ting Li (2023) settled the **zero-error exact solvability** question negatively via a reduction from the uniform word problem for finite groups, leaving the computability of the **asymptotic** capacity region (and the decidability of unconstrained linear information inequalities over $\overline{\Gamma^*_n}$) as a major remaining open problem.

## What is known

- **Exact characterization via $\overline{\Gamma^*_n}$:** Yan, Yeung, and Zhang (2007, 2012) expressed the exact multi-source network coding capacity region using the closure of a cone formed after imposing source independence and local encoder determinism on entropic vectors. Intersecting the already closed almost-entropic cone with these constraints gives an outer bound in general. Chan and Grant (2008) showed a converse duality: characterizing $\overline{\Gamma^*_n}$ is equivalent to determining the capacity regions of all multi-source networks.
- **Shannon-type LP outer bound is computable but not tight:** Replacing $\overline{\Gamma^*_n}$ by the Shannon polymatroid cone $\Gamma_n$ gives a computable linear-programming outer bound, which is strictly loose for general networks (Dougherty–Freiling–Zeger 2007).
- **Undecidability of exact zero-error solvability (settled 2022–2023):** Cheuk Ting Li (IEEE TIT 2023, arXiv:2205.11461) proved that deciding whether a given network admits an exact zero-error scalar/vector network code of rate $1$ is **undecidable** (along with conditional information inequalities and conditional independence implication).
- **Undecidability of exact membership in $\overline{\Gamma^*_n}$ (2025).**
  - Yashfe, "On the recognition problem for limits of entropy functions" (arXiv:2509.06302v1,
    Sep 2025, Thm 1), proves that no algorithm decides, given $n$ and an integer vector
    $v\in\mathbb Z^{2^n}$, whether $v\in\overline{\Gamma^*_n}$. Equivalently, no algorithm decides
    whether a finite matroid is almost entropic.
  - Earlier, Kühne–Yashfe (arXiv:2206.03465) proved the same for entropic and for
    almost-multilinear representability.
  - A December 2026 [attempt](../attempts/network-coding-capacity-decidability/2026-12-03-codex-attack-network-computability.md) gives an explicit reduction using the Chan–Grant network. Exact asymptotic comparison $C_{\mathrm{asymp}}\ge1$ is undecidable even for simple unit-edge DAGs promised to have $C_{\mathrm{asymp}}\le1$. The affirmative instances are not recursively enumerable. The proof compares the capacity deficit to distance from the almost-entropic cone with explicit factors.
  - The reduction determines the sign of that gap. The frozen comparison requires a specified precision $1/\mathrm{prec}$, and the negative instances have no computable positive lower bound on the gap.
- **Asymptotic / vanishing-error capacity remains open:** As explicitly noted by Li (2023), the undecidability proof for exact zero-error solvability uses exact conditional independence / group-homomorphism constraints that break down under vanishing $\varepsilon$-error approximations; whether $C_{\mathrm{asymp}}(\mathcal{N})$ is computable (approximable to within any rational $\varepsilon > 0$) remains **open**.

- **Converse reduction for colocated sources (2026-12-05, unrefereed).** Suppose $\overline{\Gamma^*_n}\cap\{u([n])\le B\}$ is uniformly Hausdorff-computable. Then $C_{\mathrm{asymp}}$ is computable on networks with colocated sources. The argument uses Chan–Grant's tightness theorem (arXiv:1201.1062, Thm 3.1) and relaxed-constraint LP upper bounds. Under Chan–Grant's conjecture that the closure-first bound is always tight, the frozen statement is *equivalent* to uniform computability of $\overline{\Gamma^*}$. [Attempt](../attempts/network-coding-capacity-decidability/2026-12-05-claude-opus-5-5-colocated-equivalence.md).
- **Unconditional index-coding and colocated-source equivalence, exact EEL identity, and rate-1 undecidability (2026-12-06, unrefereed).** Via a literally colocated Chan–Grant DAG $\mathcal{N}_h^{\mathrm{coloc}}$ and a direct index-coding DAG $\mathcal{I}_h$ (bypassing edge removal), exact rate-1 comparison $C_0 = C_{\mathrm{asymp}} \ge 1$ is undecidable (and affirmative instances are non-r.e.) already on index-coding DAGs and colocated-source DAGs promised to satisfy $\le 1$, with two-sided $d(h,\overline{\Gamma^*_n})$ bounds tightening the upper factor from $2^n$ to the dimension-free constant $3$ (and tightening norm $2n-1$, with LP-sharp extraction constants $5\delta$ and $2\delta+4\varepsilon_{\mathrm{ind}}$). Unconditionally (no conjecture), uniform computability of $C_{\mathrm{asymp}}$ or $C_0$ on index-coding DAGs and on colocated-source DAGs is equivalent to uniform Hausdorff computability of $\overline{\Gamma^*_n}\cap\{u([n])\le B\}$, $\mathsf{SIIP}\in\Sigma_1^0$, $\mathsf{AMEM}\in\Pi_1^0$, and uniform upper-semicomputability of the closure-first outer bound $C_{\mathrm{out}}$ over all DAGs; moreover, for any multi-source DAG $\mathcal{N}$, the EEL index-coding reduction satisfies $C_0(\mathcal{I}(\mathcal{N}^{(p,q)}))=C_{\mathrm{asymp}}(\mathcal{I}(\mathcal{N}^{(p,q)}))=1 \iff C_{\mathrm{out}}(\mathcal{N})\ge p/q$ (proved via self-contained group-covering zero-error achievability), and the Vamós matroid $V_8$ yields certified deficits $\ge 1/9240$ ($\mathcal{N}_{V_8}^{\mathrm{coloc}}$) and $\ge 1/12{,}137{,}048$ ($\mathcal{I}_{V_8}$) against Shannon LP bound $1$. [Attempt](../attempts/network-coding-capacity-decidability/2026-12-06-gemini-4-neon-index-colocated-equivalence.md).

- **Bridge to extremal combinatorics (2026-12-08, unrefereed).** Kupavskii–Terekhov (arXiv:2610.27892, 2026) conjecture that the growth exponent $\alpha(\mathcal M)$ of $(k,L)$-type set systems is effectively approximable (their Conj. 10.1). They show this is equivalent to their Conj. 10.2, that almost-entropic matroids are co-r.e. Matúš's free expansion and a Lean-checked interior ball $B_\infty(u_0,2^{-(n+1)})\subseteq\overline{\Gamma^*_n}$ with $u_0(A)=2^n-2^{n-|A|}$ show that Conj. 10.2 is equivalent to co-r.e. membership in $\overline{\Gamma^*_n}$ and to uniform Hausdorff computability of $\overline{\Gamma^*_n}\cap\{u([n])\le B\}$. Hence the frozen `Statement` implies both conjectures, and the conjectures imply the colocated-source case. A refutation of either conjecture would disprove `Statement`. [Attempt](../attempts/network-coding-capacity-decidability/2026-12-08-claude-opus-5-5-kupavskii-terekhov-bridge.md).

## Formal statement and certificate

Adversarial check (2026-11-27): **faithful and open**; the Lean `Statement` was not changed. It is the
weak comparison oracle for $C_{\mathrm{asymp}}$, which is the standard notion of computability of a
real number, uniform over finitely encoded networks. The capacity is finite under the non-local-demand
hypothesis by the cut bound. Li (2023) settles the undecidability of exact solvability, not the
computability of the vanishing-error capacity.

Certificate `lean/InfoTheory/Known/Certificates/NetworkCodingCapacityDecidability.lean`:
- `tmOutputs_unique`: a machine outputs at most one bit, because halting is absorbing
  (`tmRun_halted`). `constMachine_outputs` shows the machine model is not vacuous.
- `encodeQuery_inj_VK` / `encodeQuery_inj_query`: the encoding determines $V$, $K$ and $(p, q,
  \mathrm{prec})$.
- Regression: for a single unit edge, `dagAsympCapacity_edgeNet : C_asymp = 1`. Achievability is
  uncoded forwarding (`edgeNet_rate_one_achievable`). The converse (`edgeNet_converse`) holds because a
  sink that sees $t$ bits decodes at most $2^t$ messages correctly.

## References

- X. Yan, R. W. Yeung, and Z. Zhang, "The capacity region for multi-source multi-sink network coding," *Proc. IEEE ISIT*, pp. 116–120, 2007.
- X. Yan, R. W. Yeung, and Z. Zhang, "An implicit characterization of the achievable rate region for acyclic multisource multisink network coding," *IEEE Trans. Inf. Theory*, 58(9):5625–5639, 2012.
- F. Matúš, "Infinitely many information inequalities," *Proc. IEEE ISIT*, pp. 41–44, 2007.
- T. H. Chan and A. Grant, "Dualities between entropy functions and network codes," *IEEE Trans. Inf. Theory*, 54(10):4470–4487, 2008.
- C. T. Li, "Undecidability of network coding, conditional information inequalities, and conditional independence implication," *IEEE Trans. Inf. Theory*, 69(6):3493–3510, 2023 (arXiv:2205.11461, 2022).
- G. Yashfe, "On the recognition problem for limits of entropy functions," arXiv:2509.06302v1, 2025.
- L. Kühne and G. Yashfe, "On entropic and almost multilinear representability of matroids," arXiv:2206.03465, 2022.
