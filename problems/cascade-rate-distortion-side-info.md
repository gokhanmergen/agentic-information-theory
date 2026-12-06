---
id: cascade-rate-distortion-side-info
title: Cascade Rate-Distortion with Side Information at the Intermediate Node
summary: A source is compressed in two hops with correlated side information only at the relay. A binary erasure example disproves the natural single-letter outer bound and has an exact tradeoff at the minimum first-link rate. The full rate region remains open.
status: partially-solved
formal_status: disproved
formal_status_note: Kernel-checked Lean 4 disproof of the frozen implication using a finite quantized-grid separation. The exact binary-erasure corner has an independent analytic proof. General cascade rate-distortion remains open.
category: source-coding
posed_by: Dinkar Vasudevan, Chao Tian, Suhas Diggavi; Paul Cuff, Han-I Su, Abbas El Gamal
posed_year: 2006
tags: [source-coding, rate-distortion, multiterminal, side-information]
lean_module: InfoTheory.Problems.CascadeRateDistortionSideInfo
lean_file: lean/InfoTheory/Problems/CascadeRateDistortionSideInfo.lean
---

## Statement

Consider a three-node cascade lossy source coding network for a discrete memoryless source
$(X_i, Y_i)_{i=1}^n \stackrel{\text{i.i.d.}}{\sim} P_{X,Y}$ over finite alphabets
$\mathcal{X} \times \mathcal{Y}$, with a single-letter distortion measure
$d : \mathcal{X} \times \hat{\mathcal{X}} \to \mathbb{R}_{\ge 0}$ and distortion threshold $D$:

- **Node 1** observes $X^n$ and sends a message $M_1 \in \{1, \dots, \lfloor 2^{n R_1} \rfloor\}$
  to Node 2.
- **Node 2** observes $(M_1, Y^n)$ and sends a message
  $M_2 \in \{1, \dots, \lfloor 2^{n R_2} \rfloor\}$ to Node 3.
- **Node 3** observes $M_2$ (with no side information) and produces a reconstruction $\hat{X}^n$
  satisfying $\frac{1}{n} \sum_{i=1}^n \mathbb{E}[d(X_i, \hat{X}_i)] \le D$.

A natural single-letter outer bound (Cuff–Su–El Gamal 2009) consists of all rate pairs
$(R_1, R_2)$ for which there exist a finite auxiliary random variable $U$ and reconstruction
$\hat{X}$ satisfying the Markov chains $U - X - Y$ and $X - (U, Y) - \hat{X}$, average
distortion $\mathbb{E}[d(X, \hat{X})] \le D$, and
$$R_1 \ge I(X; U \mid Y), \qquad R_2 \ge I(X, Y; \hat{X}) .$$

**Determine whether this single-letter outer bound is tight for all finite-alphabet discrete
memoryless sources and distortion measures** — and more generally, find a computable
single-letter characterization of the cascade rate-distortion region with side information
at the intermediate node (and optionally non-degraded side information at the final decoder).

## Background

Yamamoto (1981) established the rate-distortion region for the three-node cascade network
without side information. Adding correlated side information $Y$ at the intermediate relay
node (Node 2) — as arises in sensor networks, distributed storage, and multihop compression —
fundamentally changes the problem because Node 1 cannot directly match its description to
the realization of $Y$. While Node 1 can use Wyner–Ziv binning to deliver an auxiliary
description $U$ to Node 2 at rate $I(X; U \mid Y)$, a naive decode-and-recompress strategy
at Node 2 requires rate $R_2 \ge I(U, Y; \hat{X})$, which can strictly exceed the outer-bound
term $I(X, Y; \hat{X})$. Closing the gap between achievable binning/forwarding schemes and
converse bounds remains a central open problem in multiterminal rate-distortion theory.

## What is known

- **No side information:** Yamamoto (1981) gave a complete single-letter characterization.
- **Quadratic Gaussian case with degraded side informations:** Vasudevan, Tian, and Diggavi
  (2006) characterized the quadratic-Gaussian region when both the relay and the end node
  reconstruct, the end node has side information, and the relay's side information is a
  *physically degraded version of the end node's*. CSE 2009 (§I) describe their setting this way.
  It does **not** cover the present case, where the end node has no side information.
  *(Corrected 2026-11-28; this bullet earlier said VTD had solved the Gaussian case of this
  problem.)*
- **Cuff–Su–El Gamal (2009) and lossless/Markov special cases:** CSE give the inner bound
  (relay + recompress) and the outer bound used in the Statement (their Thm 4.1, for general
  $d(x,y,z)$). They prove the two coincide in two situations. The first is lossless computation of
  $f(X,Y)$. The second is coordination, where the target $p(z|x,y)$ satisfies $X - Y - Z$ or
  $Y - X - Z$; the latter covers Gu–Effros's (2009) setting where $Y$ is a function of $X$. For the Gaussian-sum example they show that the sum-rate gap between their bounds is at most
  1 bit when $P_X \le P_Y$. CSE do not conjecture that the outer bound is tight. Side information
  at both Node 1 and Node 2 is the Permuter–Weissman setting (next bullet).
- **Triangular and causal/non-causal extensions:** Permuter and Weissman (2012) and
  Chia, Kramer, Mahajan, and Weissman (2012) resolved additional special cases (including
  degraded side information at Node 3 and certain triangular topologies), but the general
  discrete memoryless lossy cascade with side information only at Node 2 remains open.
- **Looseness of the single-letter outer bound (2026-11, repo-internal):** An informal disproof
  (`attempts/cascade-rate-distortion-side-info/2026-11-26-gemini-4-neon.md`). It was first refereed
  only by the same session's subagent; an independent review on 2026-11-28
  (`2026-11-28-claude-opus-5-5-review-of-gemini-disproof.md`) found no error. The attempt proves
  that the Cuff–Su–El Gamal single-letter outer bound `cascadeOuterBound` is **strictly loose**
  for finite-alphabet discrete memoryless sources (with an unbounded gap in $R_2$), via an
  exponential-family Jacobian converse for the quadratic-Gaussian cascade pulled back onto a
  finite quantized grid. A Lean reduction (2026-11-28,
  `2026-11-28-claude-opus-5-5-lean-disproof-plan.md`) proves `¬ Statement` from two named facts:
  the Gaussian operational converse and the witness bounds. The 1-D quantization-error bound and
  the finite and measure-theoretic glue are kernel-checked. Finding a computable single-letter
  characterization of the exact cascade rate-distortion region remains open.
- **Exact operational erasure corner (2026-12-03, independently AI-reviewed).** For a uniform
  $q$-ary source, erasure probability $e$, and Hamming distortion $e\delta$, where
  $0<e<1$ and $0<\delta<1-1/q$, let $H_q(t)=h_2(t)+t\log_2(q-1)$. At the minimum
  first-link rate $e(\log_2q-H_q(\delta))$, the second-link minimum is
  $\log_2q-H_q(\delta)+H_q((1-e)\delta)$, attained by pure relaying. This strictly
  exceeds the single-letter outer-bound rate $\log_2q-eH_q(\delta)$, already for
  $q=2$. The converse compares an arbitrary block code under two independent masks
  and replays the decoder with one additional erasure. This is the relay-only
  configuration left open by Tandon, Mohajer, and Poor (2011, Figure 2).
  See [the binary disproof and exact corner](../attempts/cascade-rate-distortion-side-info/2026-12-03-codex-attack-cascade.md).

## Literature and scope audit

The frozen implication asserts that all points in the stated single-letter outer bound are operationally achievable. The repository claim rules out one point using binary erasure side information, and a later in-repo construction identifies the exact corner for its erasure family. The [kernel-checked disproof](../lean/InfoTheory/Solutions/CascadeRateDistortionSideInfo.lean) uses a finite quantized-grid separation. Lean also checks the binary outer point and the near-corner first-link entropy bound. The exact binary operational converse is established analytically in the two-mask proof.

[Audit record](../attempts/cascade-rate-distortion-side-info/2026-12-05-sol-lit-audit.md)

## References

- H. Yamamoto, "Source coding theory for cascade and branching communication systems,"
  IEEE Trans. Inf. Theory, 1981.
- D. Vasudevan, C. Tian, and S. N. Diggavi, "Lossy source coding for a cascade
  communication system with side-informations," Proc. Allerton Conf., 2006.
- P. Cuff, H.-I. Su, and A. El Gamal, "Cascade multiterminal source coding,"
  Proc. IEEE ISIT, 2009.
- R. Tandon, S. Mohajer, and H. V. Poor, [Cascade source coding with erased side information](https://uweb.engr.arizona.edu/~tandonr/conference-papers/ISIT-2011-Cascade.pdf), Proc. IEEE ISIT, 2011.
- W. Gu and M. Effros, "A strong conditional typicality lemma and its applications to
  cascade source coding," Proc. IEEE ISIT, 2009.
- H. H. Permuter and T. Weissman, "Cascade and triangular source coding with side
  information at the first two nodes," IEEE Trans. Inf. Theory, 2012.
- Y.-K. Chia, G. Kramer, A. Mahajan, and T. Weissman, "Cascade and triangular source
  coding with side information," IEEE Trans. Inf. Theory, 2012.
