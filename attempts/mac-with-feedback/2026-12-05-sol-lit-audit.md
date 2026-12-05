---
problem: mac-with-feedback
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

For the frozen negation a single channel must defeat every finite horizon, including channel-dependent choices of $k$. The rational in-repo witness claims an explicit positive lower gap $2^{-k}/4000$ for one fixed channel at each $k$. A finite list of checked horizons, or a single failure of Cover–Leung at $k=1$, would not prove this proposition. The analytic all-horizon part awaits local Lean certification.

## Verification

The audit checks the stated scope and provenance. Any existing Lean result is identified by its declaration or role in the proof. Source access limits are recorded in the findings.

## References

- Earlier audit or proof: [`2026-12-03-codex-wave-mac-feedback.md`](2026-12-03-codex-wave-mac-feedback.md).
- Earlier audit or proof: [`2026-12-03-codex-attack-mac-feedback.md`](2026-12-03-codex-attack-mac-feedback.md).
- [Catalog entry](../../problems/mac-with-feedback.md) and its paired frozen statement.
