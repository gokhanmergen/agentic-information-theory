---
problem: trace-reconstruction-average-case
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

The frozen question is the polylogarithmic sample bound at deletion probability $1/2$, with uniform source and success probability $2/3$. The September 24 OpenAI source gives the hard pair and its worst-case indistinguishability. The local proof uses the port of that upstream one-trace result and the finite hard-block transfer to the uniform-source experiment. This credits the hard pair to the external work and the formal average-case transfer to the repository, with the general transfer idea already present in McGregor–Price–Vorotnikova, Lemma 10. The exact asymptotic sample complexity is a separate question.

## Verification

The audit checks the stated scope and provenance. Any existing Lean result is identified by its declaration or role in the proof. Source access limits are recorded in the findings.

## References

- [OpenAI, external preprint](https://github.com/openai/math/blob/main/lean/docs/122.md)
- [McGregor–Price–Vorotnikova](https://www.cs.utexas.edu/~ecprice/papers/traces.pdf)
- [Catalog entry](../../problems/trace-reconstruction-average-case.md) and its paired frozen statement.
