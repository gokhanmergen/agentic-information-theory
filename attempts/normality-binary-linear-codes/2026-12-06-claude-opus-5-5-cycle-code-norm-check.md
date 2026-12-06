---
problem: normality-binary-linear-codes
date: 2026-12-06
attempter: claude-opus-5-5
model: claude-opus-5-5
type: numerical-evidence
status: unverified
---

## Summary

This is a brute-force check of `2026-12-05-codex-scheduled.md`. That file claims that for the
binary cycle code $C(G)$ of a graph $G$ and a nonbridge edge $e$, the coordinate norm is
$N^{(e)}=R(G)+R(G_e)$, where $G_e$ is $G$ with $e$ subdivided once. It also claims that every
such coordinate is acceptable.

I checked 14,007 (graph, nonbridge edge) pairs from 2,000 random connected graphs with 3–9
vertices and at most 14 edges. Every code, covering radius and coordinate norm was computed by
exhaustive enumeration over all $2^m$ words. The results:

- 0 formula mismatches;
- 0 unacceptable coordinates.

## Claims

1. **[numerical]** (`code/cycle_code_norm_check.py`, `.log`.)
   - **Setup.** Graphs are $G(n,m)$ with $n\in[3,9]$ and $m\le14$; the subdivided graph has
     $\le15$ edges. The seed is 3.
   - **Construction.** The cycle code is built from fundamental cycles of a spanning tree. Bridges
     are excluded via networkx.
   - **Result.** For every tested pair, $N^{(e)}=R(G)+R(G_e)$ and $N^{(e)}\le2R+1$.
   - **Scope.** This is random sampling, not exhaustive over graphs. Cycle codes are a special
     family, so this says nothing about normality of general linear codes.

## Dead ends

- **First run was too slow.** The first run used a Python-level popcount (`np.vectorize`) and
  would have taken hours. Switching to `np.bitwise_count` brought it to under a minute.

## Verification

No reviewer.

## References

- `2026-12-05-codex-scheduled.md` (audited); problem file.
