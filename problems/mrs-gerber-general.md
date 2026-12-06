---
id: mrs-gerber-general
title: Generalization of Mrs. Gerber's Lemma to Cyclic Groups
summary: Mrs. Gerber's Lemma bounds the entropy of a sum of independent binary variables. Jog and Anantharam (2012) conjectured a convexity property extending it to every finite abelian group. This is false: Lean-verified counterexamples on the integers mod 6 refute both the cyclic inequality-constrained form stated here and their exact-entropy form.
status: solved
category: entropy-inequalities
posed_by: Aaron D. Wyner and Jacob Ziv; Varun Jog and Venkat Anantharam
posed_year: 1973
tags: [entropy-inequalities, mrs-gerber-lemma, finite-groups, discrete-epi]
lean_module: InfoTheory.Problems.MrsGerberGeneral
lean_file: lean/InfoTheory/Problems/MrsGerberGeneral.lean
formal_status: disproved
formal_status_note: "Lean Solutions disproof covers the frozen cyclic H≥ envelope. PaperProofs/MrsGerberCyclicGroups.lean separately proves the H= counterexample at Z/6Z, which refutes Jog–Anantharam’s preprint Conjecture 1."
---

## Statement

For an integer $q \ge 2$, consider the cyclic group $\mathbb{Z}/q\mathbb{Z}$. For $u, v \in [0, \log_2 q]$, define the minimum sum-entropy function
$$f_q(u, v) := \inf \Big\{ H(X + Y) \;\Big|\; X, Y \text{ independent on } \mathbb{Z}/q\mathbb{Z},\; H(X) \ge u,\; H(Y) \ge v \Big\},$$
where $H(\cdot)$ denotes Shannon entropy in bits and addition is taken modulo $q$.

**Conjecture (Generalized Mrs. Gerber's Lemma for Cyclic Groups with entropy lower constraints).** For every integer $q \ge 2$ and every fixed $v \in [0, \log_2 q]$, the function $u \mapsto f_q(u, v)$ is convex on $[0, \log_2 q]$: for all $u_1, u_2 \in [0, \log_2 q]$ and $\lambda \in [0, 1]$,
$$f_q(\lambda u_1 + (1 - \lambda) u_2,\, v) \;\le\; \lambda f_q(u_1, v) + (1 - \lambda) f_q(u_2, v).$$

**Provenance (audited 2026-11-28).** Jog and Anantharam (arXiv:1207.6355v1, 2012, p. 3) posed
"Conjecture 1 (Generalized MGL). If G is a finite abelian group, then f_G(x, y) is convex in x for a
fixed y, and by symmetry convex in y for a fixed x." Their $f_G$ uses **equality** constraints,
$f_G(x,y)=\min_{H(X)=x,\,H(Y)=y}H(X+Y)$. The statement above, and the frozen Lean `Statement`, use a cyclic variant with $H \ge$ constraints. The $\mathbb Z/6\mathbb Z$ counterexample refutes
both forms (`attempts/mrs-gerber-general/2026-11-28-claude-opus-5-5-provenance-audit.md`).

## Background

In 1973, Wyner and Ziv proved **Mrs. Gerber's Lemma (MGL)** for $\mathbb{Z}/2\mathbb{Z}$: for independent binary random variables $X, Z$ with $H(Z) = h(\alpha)$, the map $u \mapsto h(h^{-1}(u) \star \alpha)$ is convex on $[0, 1]$, which immediately tensorizes via the chain rule and data processing to give the sharp $n$-letter inequality
$$\frac{1}{n} H(X^n \oplus Z^n) \;\ge\; h\!\left(h^{-1}\!\left(\frac{1}{n} H(X^n)\right) \star \alpha\right).$$
MGL is the canonical discrete counterpart of Shannon's Entropy Power Inequality (EPI) and is an indispensable tool in multiuser information theory (e.g., the binary symmetric broadcast channel, Wyner–Ziv coding, and wiretap channels).

For a fixed channel, Witsenhausen (1974) and Ahlswede–Körner studied the minimum output entropy $g(x)$ at input entropy $x$. They showed $g$ is convex for every binary-input binary-output channel, and that counterexamples to convexity exist for other channels (as summarized by Jog–Anantharam 2012, p. 3). The claim that $\mathsf{QSC}(q,\alpha)$ in particular is such a counterexample has not been checked here. Jog and Anantharam (2014) formulated the right group-theoretic generalization via the two-variable extremal function $f_G(u, v)$ over arbitrary independent $X, Y$ on a finite abelian group $G$, proving convexity for all groups of order $2^m$ and conjecturing convexity for all finite abelian groups — in particular all cyclic groups $\mathbb{Z}/q\mathbb{Z}$. Convexity of $u \mapsto f_G(u, v)$ is what Jog–Anantharam use to tensorize to an $n$-letter Mrs. Gerber's Lemma on $G^n$ (their §6). They do not claim the converse.

## What is known

- **Formal disproof (2026-11-27/28).** `lean/InfoTheory/Solutions/MrsGerberGeneral.lean` (2,008 lines)
  proves `¬ MrsGerberGeneral.Statement`. Convexity of $u\mapsto f_q(u,v)$ fails on $\mathbb Z/6\mathbb Z$.
  - The mechanism is the competing subgroups $H_2$ and $H_3$, analysed through Fourier multiplicativity.
  - The write-up extends this to an infinite family of composite cyclic groups.
  - It was re-verified with `scripts/verify_proof.py` (standard axioms only), most recently in the 2026-12-01 independent audit
    (`attempts/mrs-gerber-general/2026-12-01-claude-opus-5-5-audit.md`).
  - Write-up: `paper/mrs-gerber-cyclic-groups-disproof/`. Attempt: `attempts/mrs-gerber-general/2026-11-27-gemini-4-neon.md`.
  - **Provenance (confirmed 2026-11-28).** Jog–Anantharam's Conjecture 1 (arXiv:1207.6355v1, p. 3) covers *every finite abelian
    group*, so this is a genuine counterexample to a posed conjecture, not just to a catalog formulation.
    - The Lean witnesses have exact entropies, and the Lean lower bound covers every pair with $H\ge v$.
      So their equality-constrained $f_G$ fails convexity on $\mathbb Z/6\mathbb Z$ as well. The original Solutions theorem is about the $H\ge$ form. The separate PaperProofs module now proves the $H=$ violation as well.
    - Prior art: no earlier rigorous counterexample was found among the 26 OpenAlex-listed citing works, nor in 2026
      preprints on EPIs for groups. There was, however, earlier *numerical* evidence against convexity. Goldin and
      Burshtein (ISIT 2015, arXiv:1502.02925, §III, Property 1 and Figs. 1–3), studying ternary polar codes, computed
      the entropy-deficit function $g(G_1,G_2)=1-f_{\mathbb Z_3}(1-G_1,1-G_2)$ (base-3 entropies). They reported
      that it is concave "except for small values of $G_1$ and $G_2$", that is, $f_{\mathbb Z_3}$ is not convex near
      the uniform law. They did not cite Jog–Anantharam and gave no proof.
    - The published IEEE text (2014) was not checked (paywall).
    - Audit: `attempts/mrs-gerber-general/2026-11-28-claude-opus-5-5-provenance-audit.md`.
  - **Scope.** The Solutions theorem uses $\mathbb Z/6\mathbb Z$. The separate PaperProofs module includes Theorem 2 on the subgroup-threshold slope.
  - Not human-reviewed.
- **Surviving open question.** Convexity for prime cyclic groups $\mathbb Z/p\mathbb Z$ with $p \ge 7$, or odd prime-power cyclic
  groups beyond the cases covered below. These have no incomparable subgroups, so the $\mathbb Z/6\mathbb Z$ mechanism does not apply. A separate catalog
  entry is recommended. **$p = 3$ is settled negatively** (kernel-checked), and **$p = 5$ has a parallel replayable-certificate counterexample** (MacEachern, Dec. 2026; see the prime-order bullet below).
- **$q = 2$ (Wyner–Ziv, 1973):** Proved completely; $f_2(u, v) = h(h^{-1}(u) \star h^{-1}(v))$ is strictly convex in $u$ for every $v \in (0, 1)$.
- **Binary-input memoryless symmetric channels (Chayat–Shamai, 1989):** Extended MGL convexity to arbitrary BMS channels.
- **Abelian groups of order $2^m$ (Jog–Anantharam, 2014):** Proved that $u \mapsto f_G(u, v)$ is convex for every finite abelian group $G$ of order $2^m$ (including $\mathbb{Z}/2^m\mathbb{Z}$ and $\mathbb{F}_2^m$), characterizing the extremal distributions via subgroup mixtures.
- **General DMCs via lower convex envelopes (Witsenhausen, 1974; Ahlswede–Körner; Nair–El Gamal):** The *lower convex envelope* $\breve{F}_W$ of the single-letter input-output entropy curve always tensorizes to $W^{\otimes n}$, but for $q \ge 3$ and $\mathsf{QSC}(q, \alpha)$ the single-letter curve itself is strictly non-convex for small $\alpha$ (this QSC-specific claim was not checked in the 2026-11-28 audit).
- **Prime-order cyclic groups $\mathbb{Z}/q\mathbb{Z}$ ($q = 3, 5, 7, \dots$):** Jog–Anantharam (2012, p. 3) report: "We have carried out simulations to test Conjecture 1 for Z3 and Z5 and it appears to hold for these groups." **$q = 3$ is false (kernel-checked; L. MacEachern, 2026; AI-audited 2026-12-01, not human-reviewed):** `Solutions/MrsGerberTernaryPrime.lean` proves `ternary_disproof` (the catalog `Statement` fails at $q=3$) and `exact_entropy_reverse_jensen` (the same failure for Jog–Anantharam's equality-constrained $f_G$). The violation sits near the uniform law: $v=\log_2 3-1/3$, the chord runs from $u_1=v$ to $u_2=\log_2 3$, and the weight is $10^{-6}$. An independent interval computation, submitted to the catalog but not merged or audited, reports a larger violation of the same mechanism at $v\approx1.1514$. Goldin–Burshtein's 2015 numerics (above) had already pointed to this near-uniform non-convexity. **$q = 5$ parallel counterexample (L. MacEachern, Dec. 2026, Zenodo `10.5281/zenodo.24898962`; not yet audited here):** deposits a proof note and replayable Python/C++ verifier certifying a strict reverse Jensen gap $> 0.0001014$ nats at fixed second-input entropy $v = 0.450$ nats on $\mathbb{Z}/5\mathbb{Z}$ for both exact input entropies and entropy lower bounds, with Lean 4 formalization reported underway by the author. Odd primes $q \ge 7$ remain open. For composite $q$ with incomparable subgroups, such as $q=6$, convexity is false (see above).

## Literature and scope audit

There are two different value functions. The frozen minimum ranges over independent cyclic inputs with $H(X)\ge u$ and $H(Y)\ge v$. Conjecture 1 in Jog–Anantharam's arXiv v1 ranges over all finite abelian groups and takes equalities. Failure of convexity for a general lower-constraint envelope does not by itself transfer to the equality envelope. Here the paper module proves both violations directly. In particular `theorem1_violation_fEq` and `theorem1_not_convex` certify the equality-envelope counterexample on $\mathbb Z/6\mathbb Z$, which suffices for the universal conjecture. The 2014 journal text was not accessible for this comparison. The attribution to Conjecture 1 refers to arXiv v1.

[Jog–Anantharam, arXiv v1](https://arxiv.org/pdf/1207.6355v1) · [Lean paper proof](../lean/InfoTheory/PaperProofs/MrsGerberCyclicGroups.lean)

[Audit record](../attempts/mrs-gerber-general/2026-12-05-sol-lit-audit.md)

## References

- A. D. Wyner and J. Ziv, "A theorem on the entropy of certain binary sequences and applications — Part I," *IEEE Trans. Inf. Theory*, 19(6):769–772, 1973.
- H. S. Witsenhausen, "Entropy inequalities for discrete channels," *IEEE Trans. Inf. Theory*, 20(5):610–616, 1974.
- N. Chayat and S. Shamai (Shitz), "Extension of an entropy property for binary input memoryless symmetric channels," *IEEE Trans. Inf. Theory*, 35(5):1077–1079, 1989.
- V. Jog and V. Anantharam, "The entropy power inequality and Mrs. Gerber's lemma for abelian groups of order $2^n$," *IEEE Trans. Inf. Theory*, 60(7):3773–3786, 2014; arXiv:1207.6355 (2012), Conjecture 1 on p. 3.
- D. Goldin and D. Burshtein, "On the finite length scaling of ternary polar codes," *Proc. IEEE ISIT*, 2015, pp. 226–230 (DOI 10.1109/ISIT.2015.7282450), arXiv:1502.02925; see also "On the finite length scaling of $q$-ary polar codes," *IEEE Trans. Inf. Theory*, 64(11):7153–7170, 2018.
- C. Nair and A. El Gamal, "The capacity region of a class of three-receiver broadcast channels with degraded message sets," *IEEE Trans. Inf. Theory*, 55(10):4479–4493, 2009.
- L. MacEachern, "A counterexample to convexity of minimum sum entropy on the ternary cyclic group," Zenodo, Nov. 2026 (DOI `10.5281/zenodo.24618281`); and "A finite counterexample to generalized Mrs. Gerber convexity on the cyclic group of order five," Zenodo, Dec. 2026 (DOI `10.5281/zenodo.24898962`).
