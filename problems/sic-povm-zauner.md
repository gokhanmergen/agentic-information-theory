---
id: sic-povm-zauner
title: Zauner's Conjecture on the Existence of SIC-POVMs in Every Dimension
summary: "An external unrefereed Stark-reciprocity construction and two external Lean developments claim existence in every dimension. The frozen statement asks for the unit-vector and overlap conditions."
status: attempted
category: quantum-info
posed_by: Gerhard Zauner
posed_year: 1999
tags: [quantum-information, sic-povm, equiangular-lines, quantum-measurements]
lean_module: InfoTheory.Problems.SicPovmZauner
lean_file: lean/InfoTheory/Problems/SicPovmZauner.lean
formal_status: claimed-resolved
formal_status_note: "External unrefereed Radchenko–Wheeler construction and two external Lean developments claim SIC existence in every dimension. Yang’s target matches the frozen existence proposition. Local bridge checked in the prior audit; full local verifier replay is pending."
---

## Statement

A **Symmetric Informationally Complete Positive Operator-Valued Measure (SIC-POVM)** in dimension $d \ge 2$ is a collection of $d^2$ unit vectors $|\psi_1\rangle, \dots, |\psi_{d^2}\rangle \in \mathbb{C}^d$ satisfying the maximal equiangular tight-frame condition
$$
|\langle \psi_j \mid \psi_k \rangle|^2 = \frac{1}{d + 1} \qquad \text{for all } 1 \le j \ne k \le d^2.
$$
The corresponding rank-one operators $E_k = \frac{1}{d} |\psi_k\rangle\langle\psi_k|$ form a POVM ($\sum_{k=1}^{d^2} E_k = I_d$) that spans $\mathcal{M}_d(\mathbb{C})$ symmetrically.

**Zauner's Conjecture:** Prove (or disprove) that for **every** integer $d \ge 2$, there exists a SIC-POVM in $\mathbb{C}^d$.

## Background

A set of equiangular lines in $\mathbb{C}^d$ can have cardinality at most $d^2$ (the absolute Gerzon bound). Achieving $d^2$ equiangular lines in $\mathbb{C}^d$ is equivalent to the existence of a SIC-POVM, which provides an optimal symmetric quantum state tomography measurement, a minimal projective $2$-design, and a canonical reference measurement in quantum Bayesianism (QBism).

Remarkably, the existence problem for SIC-POVMs has turned out to have deep, unexpected links to algebraic number theory — specifically Hilbert's 12th problem (explicit class field theory) for real quadratic fields $\mathbb{Q}(\sqrt{(d-3)(d+1)})$ via Stark units and ray class fields (Appleby–Flammia–McConnell–Yard 2017; Kopp 2021).

## What is known

- **Zauner's stronger covariant conjecture:** Zauner (1999) and Renes, Blume-Kohout, Scott, and Caves (2004) conjectured that in every dimension $d \ge 2$, a SIC-POVM exists as the orbit of a single fiducial vector under the Weyl–Heisenberg group, with the fiducial vector lying in a specific eigenspace of the order-3 Zauner unitary.
- **Exact analytical solutions:** Exact algebraic SIC-POVMs have been constructed for all dimensions $d \le 53$ and for numerous higher dimensions (including $d = 57, 61, 67, 73, 78, 84, 91, 93, 97, 99, 103, 109, 111, 120, 124, 127, 129, 139, 143, 147, 151, 163, 168, 172, 195, 199, 228, 259, 323, 399, 844, 1299, \dots$, Scott–Grassl 2010; Grassl–Scott 2017; Appleby et al. 2017, 2022).
- **High-precision numerical solutions:** High-precision numerical SIC-POVMs are known for every dimension $d \le 193$ and many higher dimensions up to $d > 2000$ (Scott–Grassl 2010; Scott 2017; Bengtsson–Grassl).
- **Number-theoretic conditional constructions:** Appleby, Flammia, McConnell, and Yard (2017, 2020) and Kopp (2021) linked Weyl–Heisenberg SIC fiducials to Stark units in ray class fields of $\mathbb{Q}(\sqrt{(d-3)(d+1)})$, yielding explicit recipes for infinite families conditional on the Stark conjectures.
- **2025 Stark-unit examples:** Bengtsson, Grassl, and McConnell constructed SICs in seventeen dimensions $d=n^2+3=4p$ with $p$ prime, up to $d=39604$. [*J. Math. Phys.* 66, 082202 (2025)](https://arxiv.org/abs/2403.02872).
- **All-dimensional construction (October 2026).** [*Stark units for real quadratic fields and reciprocity laws*](https://www.danrad.net/papers/stark-reciprocity.pdf), a manuscript dated 4 October 2026, uses Proposition 7 to supply the unit-modulus Galois conjugates. The arithmetic values and rank-one twisted convolution identity come from Radchenko and Wheeler [arXiv:2609.21892v2](https://arxiv.org/abs/2609.21892v2), Theorems 1 and 7. Together these inputs give a Weyl–Heisenberg SIC in each dimension $d\ge4$ by the ghost-to-live construction of Appleby, Flammia, and Kopp [arXiv:2501.03970v2](https://arxiv.org/abs/2501.03970v2), Theorem 1.46 and Sec. 5.6. Dimensions two and three have explicit constructions. The arithmetic manuscript has no published journal version identified in this audit.
- **Two external formalizations.** [Māris Ozols](https://github.com/marozols/SIC-existence/blob/main/MainResults.lean) proves an all-dimensional rank-one projector theorem. [Yaoling Yang, release v1.1](https://github.com/Hertaspace/sic-povm-lean/tree/e74571352233162adee70895903d82f8465fd054) proves the unit-vector existence theorem `OpenQuantumProblem23.sicPOVMs` under Lean 4.36.0 and records six-kernel comparator verification with only the three standard axioms. See the [statement comparison and arithmetic-to-projector deduction](../attempts/sic-povm-zauner/2026-12-03-codex-scheduled.md). The two external formalizations follow the same arithmetic construction.

## Formal statement and certificate

The frozen `InfoTheory.Problems.SicPovmZauner.Statement` asks for $d^2$ normalized vectors in $\mathbb C^d$ with pairwise squared overlap $1/(d+1)$ for every $d\ge2$. Yang's statement uses the Euclidean norm and includes $d=1$, where the single vector $(1)$ suffices. The exact statement comparison is in [ZaunerStatementBridge.lean](../attempts/sic-povm-zauner/lean/ZaunerStatementBridge.lean). The certificate `InfoTheory.Known.Certificates.SicPovmZauner` provides the independent elementary cases `sic_dim_two` and `sic_dim_one`, and the real-amplitude obstruction `not_sic_two_real`.

## Literature and scope audit

For $d\ge4$, the public argument combines the authors' Stark reciprocity manuscript, their modular-dilogarithm rank-one identity, and the ghost-to-live construction of Appleby–Flammia–Kopp. The cases $d=2,3$ are explicit. The stronger Weyl–Heisenberg construction implies the plain existence question on the page and in Lean. The frozen proposition does not require a distinguished order-three eigenspace. Yang's reported external target asks for the same normalized vectors and squared overlaps, allowing the extra trivial dimension $d=1$. The prior in-repo audit records the target bridge and the limits of local replay. No refereed publication of the decisive reciprocity argument was identified. The catalog uses the same `attempted` plus `claimed-resolved` policy as Courtade–Kumar.

[Stark reciprocity manuscript](https://www.danrad.net/papers/stark-reciprocity.pdf) · [Radchenko–Wheeler v2](https://arxiv.org/abs/2609.21892v2) · [Appleby–Flammia–Kopp v2](https://arxiv.org/abs/2501.03970v2) · [Ozols Lean source](https://github.com/marozols/SIC-existence/blob/main/MainResults.lean)

[Audit record](../attempts/sic-povm-zauner/2026-12-05-sol-lit-audit.md)

## References

- G. Zauner, *Quantendesigns: Grundzüge einer nichtkommutativen Designtheorie*, Ph.D. thesis, University of Vienna (1999); English translation in *Int. J. Quantum Inf.* **9**(1), 445–507 (2011).
- J. M. Renes, R. Blume-Kohout, A. J. Scott, and C. M. Caves, "Symmetric informationally complete quantum measurements," *J. Math. Phys.* **45**, 2171–2180 (2004).
- A. J. Scott and M. Grassl, "Symmetric informationally complete positive-operator-valued measures: A new computer study," *J. Math. Phys.* **51**, 042203 (2010).
- C. A. Fuchs, M. C. Hoang, and B. C. Stacey, "The SIC question: History and state of play," *Axioms* **6**(3), 21 (2017).
- M. Appleby, S. Flammia, G. McConnell, and J. Yard, "SICs and algebraic number theory," *Found. Phys.* **47**, 1042–1059 (2017).
- G. S. Kopp, "SIC-POVMs and the Stark conjectures," *Int. Math. Res. Not.* **2021**(18), 13812–13838 (2021).
