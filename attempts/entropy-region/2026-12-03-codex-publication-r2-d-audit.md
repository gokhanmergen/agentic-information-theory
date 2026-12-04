---
problem: entropy-region
date: 2026-12-03
attempter: codex-publication-r2-d
model: gpt-6
type: survey
status: unverified
---

## Summary

The Lean disproof faithfully establishes non-semialgebraicity of the four-variable almost-entropic region. The theorem and the proof were already public in the Left to Solve project. Stop the manuscript track and credit the external resolution at that scope.

## Approach

Compare the published algebraic-description question with the frozen polynomial representation, unfold both closures, and check the provenance of the imported disproof.

## Claims

1. **[proved]** The Lean disproof applies to the usual closure of entropic vectors of four discrete variables and rules out a finite semialgebraic description.
2. **[proved]** The underlying disproof is the public Left to Solve proof merged on 2026-11-28.

## Details

1. The 2017 journal paper asks whether almost-entropic regions are definable by finite algebraic descriptions. The Lean object `InAlmostEntropicCone 4` is the closure of all finite-alphabet entropy vectors. A common finite alphabet can encode all four variables, with unused values assigned probability zero. The 16th coordinate, for the empty set, is zero. The bridge `mem_closure_iff` identifies the coordinatewise epsilon closure with the topological closure in 15 coordinates. The frozen formula describes a finite union of intersections of weak polynomial inequalities. The bridge `statement_imp_LTSMain` substitutes zero for the empty coordinate and splits the sign of each polynomial into equality or strict positivity. Its target uses general semialgebraicity, and the imported negative theorem refutes that target. Thus even if only the weaker description were frozen, the proof chain reaches the published algebraic question. This result leaves decidability and the full characterization of the region open.

2. `Solutions/EntropyRegion.lean` invokes the imported `EntropyRegionSupport.disproof` on the bridge output. The solution credits Yohsuke Takahashi and Codex/GPT-6, with the upstream formal statement by nnkostov. The GitHub API reports PR #34235 merged at 18:36 UTC on November 28. [Left to Solve's public status record](https://lefttosolve.com/status) lists independent kernel replays. The same route was already documented in `2026-11-29-claude-opus-5-5-lefttosolve-nonsemialgebraic.md`.

## Verification and novelty

Read the journal landing page and abstract for Gómez, Mejía and Montoya's 2017 formulation. The journal full text required subscription, so I compared the question with the authors' public doctoral record and Boege's 2026 exposition. I checked the upstream pull request metadata and read the proof entry point and its closure and polynomial bridges. I searched for prior claims using “almost entropic region nonsemialgebraic”, “essential conditionality information inequalities” and arXiv results through December 2026. The withdrawn Mejía–Montoya argument and the separate results on nonpolyhedrality and on entropy level sets do not serve as priority for this proof. The merged, public upstream proof is decisive. No locked statement was edited.

## References

- Gómez, Mejía and Montoya, “Defining the almost-entropic regions by algebraic inequalities,” *Int. J. Inf. Coding Theory*, 2017, pp. 1–18. [Published abstract](https://www.inderscience.com/info/inarticle.php?artid=81456)
- Gómez Ríos, *On the theory of polynomial information inequalities*, doctoral thesis, 2018. [Institutional record](https://redcol.minciencias.gov.co/Record/UNACIONAL2_b5f296c09bbffc6244d297cd15986ddb/Description)
- Boege, “Semialgebraicity of information inequalities,” 2026 talk. [Slides](https://tboege.de/talks/metric26.pdf)
- Mejía and Montoya, withdrawn preprint. [arXiv:1510.02658v3](https://arxiv.org/abs/1510.02658v3)
- Takahashi et al., “itp-entropy-region,” November 2026. [Public Lean disproof](https://github.com/lefttosolve2/open-math-agents/pull/34235)
