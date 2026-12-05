---
problem: wiretap-channel-compound-secrecy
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

Liang–Kramer–Poor–Shamai’s published Theorem 1, (6)–(7), maximizes $\min_s I(V;Y_s)-\max_s I(V;Z_s)$ over a single unconditioned stochastic prefix $V-X$. Appendix A uses stochastic encoding. The frozen bound admits an additional conditioning variable and arbitrary joint prefix laws. Setting that extra variable constant embeds every published prefix. Thus the certified zero upper bound for the larger conditioned class in the selector channel also bounds the published formula, while the positive regularized rate gives the strict separation. The upper bound and the regularized rate concern a state held fixed across channel uses.

## Verification

The audit checks the stated scope and provenance. Any existing Lean result is identified by its declaration or role in the proof. Source access limits are recorded in the findings.

## References

- [Liang–Kramer–Poor–Shamai, journal article](https://doi.org/10.1155/2009/142374)
- Earlier audit or proof: [`2026-12-03-codex-publication-d-audit.md`](2026-12-03-codex-publication-d-audit.md).
- [Catalog entry](../../problems/wiretap-channel-compound-secrecy.md) and its paired frozen statement.
