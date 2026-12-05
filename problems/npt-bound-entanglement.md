---
id: npt-bound-entanglement
title: Existence of NPT Bound Entangled Quantum States
summary: Some entangled states cannot be distilled into pure entanglement. A 2026 preprint gives explicit negative-partial-transpose examples and an external Lean development formalizes the all-copy condition. The local frozen statement has a checked reindexing bridge.
status: attempted
category: quantum-info
posed_by: David P. DiVincenzo, Peter W. Shor, John A. Smolin, Barbara M. Terhal, and Ashish V. Thapliyal
posed_year: 2000
tags: [quantum-information, entanglement, bound-entanglement, distillation, npt]
lean_module: InfoTheory.Problems.NptBoundEntanglement
lean_file: lean/InfoTheory/Problems/NptBoundEntanglement.lean
formal_status: claimed-resolved
formal_status_note: "External Faisal preprint claims all-copy undistillable NPT Werner states, enough for the frozen existence statement. External NPTEnt and the local conditional index bridge cover the eight-dimensional witness. The exact Werner threshold is a separate question."
---

## Statement

A bipartite density matrix $\rho \in \mathcal{D}(\mathbb{C}^{d_A} \otimes \mathbb{C}^{d_B})$ is **Positive Partial Transpose (PPT)** if its partial transpose $\rho^{T_B}$ is positive semidefinite, and **Non-Positive Partial Transpose (NPT)** otherwise. By the Horodecki distillation criterion, $\rho$ is **distillable** under local operations and classical communication (LOCC) if and only if there exists $n \ge 1$ and a Schmidt-rank-2 vector $|\psi\rangle \in \mathbb{C}^{d_A^n} \otimes \mathbb{C}^{d_B^n}$ such that
$$
\langle \psi | (\rho^{\otimes n})^{T_B} | \psi \rangle < 0.
$$
Every PPT state is undistillable, and entangled PPT states (which exist for $d_A d_B > 6$) are called PPT bound entangled states.

**Determine whether there exist NPT bound entangled states — that is, finite dimensions $d_A, d_B \ge 1$ and a bipartite state $\rho \in \mathcal{D}(\mathbb{C}^{d_A} \otimes \mathbb{C}^{d_B})$ that is simultaneously NPT ($\rho^{T_B} \not\succeq 0$) and undistillable.**

## Background

Entanglement distillation — converting many noisy entangled states into pure Bell pairs via LOCC — is the operational foundation of quantum repeaters, quantum key distribution, and two-way quantum capacities. The Horodeckis (1998) proved that PPT states can never be distilled, uncovering the phenomenon of *bound entanglement* (entanglement that requires pure entanglement to create but from which zero pure entanglement can be distilled).

Whether the PPT condition is *exact* for undistillability — or whether there exist NPT states that are nevertheless completely undistillable — is arguably the single most famous open problem in entanglement theory.

## What is known

- **Reduction to Werner states:** DiVincenzo, Shor, Smolin, Terhal, and Thapliyal (2000) and Dür, Cirac, Lewenstein, and Bruß (2000) independently proved that NPT bound entanglement exists if and only if there exists an undistillable NPT **Werner state** $\rho_W(\alpha)$ on $\mathbb{C}^d \otimes \mathbb{C}^d$ (in particular, it suffices to consider a single one-parameter family of Werner states with $d \ge 3$ and parameter in the range where $\rho_W$ is $1$-copy undistillable).
- **Low-dimensional results:** Every NPT state in $2 \times 2$ or $2 \times 3$ dimensions is distillable (Horodecki–Horodecki–Horodecki 1997; Horodecki–Horodecki 1999). Every NPT state of rank $\le \max(d_A, d_B)$ is distillable (Chen–Đoković 2011).
- **$n$-copy undistillability:** Watrous (2004) proved that for every integer $n \ge 1$ there exist NPT states (in sufficiently high dimension $d(n)$) that are $n$-copy undistillable yet distillable at larger copy numbers. Strong analytical and numerical evidence (DiVincenzo et al. 2000; Dür et al. 2000; Pankowski–Piani–Horodecki–Horodecki 2010) suggests that Werner states with $\alpha = -1/2$ in dimension $d = 3$ (or $d \ge 4$) are $n$-copy undistillable for all $n \ge 1$, The exact all-copy threshold at $\alpha=-1/2$ remains a separate question.
- **Implications:** If NPT bound entanglement exists, then the set of undistillable states is non-convex (Shor–Smolin–Terhal 2001), and distillable entanglement $E_D$ is non-additive even on states of zero distillable entanglement.
- **2026 finite-copy claims.** Fu, Gao, and Park (Theorem 1.1) and Bharti, Gajjala, and Haug (Corollary 1.2) give the two-copy threshold $\alpha<-1/2$ for Werner states $\rho_\alpha\propto I+\alpha F$ in every local dimension $d\ge2$. Tomar's computer-assisted preprint claims the same three-copy threshold and the sufficient undistillability conditions $\alpha\ge-79/160$ for four copies and $\alpha\ge-9/20$ for five copies. These results concern finite copy numbers. [Fu–Gao–Park](https://arxiv.org/html/2607.21367v3), [Bharti–Gajjala–Haug](https://arxiv.org/html/2607.24479v1), [Tomar, Theorems 1.1 and 1.3](https://hexagonmath.org/pdf/2611.00464v1).

- **All-copy witnesses (2026, unrefereed).** Faisal gives an explicit $8\times8$ NPT Werner state whose tensor powers have nonnegative partial-transpose expectation on every Schmidt-rank-at-most-two vector. The December 1 revision gives examples in every local dimension at least three. The [external Lean proof](https://sirui-lu.com/NPTEnt/) covers the eight-dimensional witness. The [December 3 audit](../attempts/npt-bound-entanglement/2026-12-03-codex-attack-npt.md) replays exact certificates in dimensions eight and three and checks the Lean bridge to the local indexing convention. [Faisal v2](https://arxiv.org/abs/2611.34921v2).

## Formal statement and certificate

Adversarial re-check (2026-11-27): the Lean `Statement` encodes the Horodecki criterion faithfully, with `(ρ^{⊗n})^{T_B} = (ρ^{T_B})^{⊗n}` and Schmidt rank `≤ 2` across the true `A₁…Aₙ | B₁…Bₙ` cut after de-interleaving. The claimed proofs from 2001 and 2006 were not accepted, a 2024 survey still calls the problem open, and the November audit preceded the all-copy certificate replay. The certificate `InfoTheory.Known.Certificates.NptBoundEntanglement` proves `bell_not_PPT` and `bell_distillable` (the Bell state is NPT and 1-copy distillable), `mixed_PPT` and `mixed_not_distillable` (the maximally mixed 2×2 state is PPT and undistillable for every `n`, via `kronPowerMat_smul_one`), and `isPPT_dB_one` (every state with `d_B = 1` is PPT). So both predicates take both truth values, and the Statement is not trivially settled.

## Literature and scope audit

The frozen existential conjecture needs one bipartite NPT state whose partial transpose is nonnegative on Schmidt-rank-at-most-two vectors at every positive tensor power. The external eight-dimensional Werner witness is enough. The local Lean bridge uses the external witness theorem as a premise and accounts for the party-major indexing. Replaying exact certificates in particular dimensions and checking the bridge distinguish the evidence from an unconditional local proof. The source does not determine the general Werner distillability threshold.

[Faisal v2](https://arxiv.org/abs/2611.34921v2) · [External NPTEnt proof](https://sirui-lu.com/NPTEnt/)

[Audit record](../attempts/npt-bound-entanglement/2026-12-05-sol-lit-audit.md)

## References

- M. Horodecki, P. Horodecki, and R. Horodecki, "Mixed-state entanglement and distillation: Is there a 'bound' entanglement in nature?," *Phys. Rev. Lett.* **80**, 5239–5242 (1998).
- D. P. DiVincenzo, P. W. Shor, J. A. Smolin, B. M. Terhal, and A. V. Thapliyal, "Evidence for bound entangled states with negative partial transpose," *Phys. Rev. A* **61**, 062312 (2000).
- W. Dür, J. I. Cirac, M. Lewenstein, and D. Bruß, "Distillability and partial transposition in bipartite systems," *Phys. Rev. A* **61**, 062313 (2000).
- P. W. Shor, J. A. Smolin, and B. M. Terhal, "Nonadditivity of bipartite distillable entanglement follows from a conjecture on bound entangled Werner states," *Phys. Rev. Lett.* **86**, 2681–2684 (2001).
- J. Watrous, "Many copies may be required for entanglement distillation," *Phys. Rev. Lett.* **93**, 010502 (2004).
- Ł. Pankowski, M. Piani, M. Horodecki, and P. Horodecki, "A few steps more towards NPT bound entanglement," *IEEE Trans. Inf. Theory* **56**(8), 4085–4100 (2010).
- L. Chen and D. Ž. Đoković, "Distillability and PPT entanglement of low-rank quantum states," *J. Phys. A: Math. Theor.* **44**, 285303 (2011).
