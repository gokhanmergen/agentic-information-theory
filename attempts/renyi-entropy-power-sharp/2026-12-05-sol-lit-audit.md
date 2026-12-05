---
problem: renyi-entropy-power-sharp
date: 2026-12-05
attempter: sol-lit-audit
model: gpt-6.2-sol
type: survey
status: unverified
---

## Summary

Primary-source and formal-scope audit of the catalog entry.

## Approach

Compare the catalog question and frozen Lean proposition with the cited theorem, proof, or counterexample. Track wider questions separately from the proposition verified by the existing Lean files.

## Findings

The frozen proposition has $d\ge1$, $\alpha>1$, two densities and their convolution, with finite order-$\alpha$ entropy. Ram–Sason's Theorem 1 with two summands yields the exact displayed constant. The matching upper bound on the best dimension-free constant uses the repository's uniform-ball limit as $d\to\infty$. Ram–Sason's Remark 2 discusses incompatible equality conditions in their inequalities for finite $\alpha$. Nonattainment alone does not imply a strict gap for the infimum at fixed $d$. The open fixed-dimension question asks for $c(\alpha,d)=\inf_{X,Y}N_\alpha(X+Y)/(N_\alpha(X)+N_\alpha(Y))$ and the optimizing laws if they exist. This is distinct from the solved dimension-free proposition. Jaye–Livshyts–Paouris–Pivovarov, Proposition 4.1, rule out the proposed generalized Gaussian optimizer in a one-dimensional i.i.d. case.

## Verification

The audit checks the stated scope and provenance. Any existing Lean result is identified by its declaration or role in the proof. Source access limits are recorded in the findings.

## References

- [Ram–Sason, author version](https://arxiv.org/abs/1601.06555)
- [Jaye–Livshyts–Paouris–Pivovarov](https://arxiv.org/abs/1904.08038)
- Earlier audit or proof: [`2026-11-28-claude-opus-5-5-review-gemini.md`](2026-11-28-claude-opus-5-5-review-gemini.md).
- [Catalog entry](../../problems/renyi-entropy-power-sharp.md) and its paired frozen statement.
