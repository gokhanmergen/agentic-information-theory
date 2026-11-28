---
problem: shannon-capacity-c7
date: 2026-11-28
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

The catalog quoted Polak–Schrijver's $\alpha(C_7^{\boxtimes5}) \ge 367$, i.e.
$\Theta(C_7) \ge 3.257866$, as the record. Between July and August 2026 it was improved four
times, by recursive "gadget" product constructions, several of them AI-assisted. The best
bound we found is $\Theta(C_7) \ge 3.25883262\ldots$ (Tandon, arXiv:2608.30273). One step,
Buys–Polak–Zuiddam's $3.258805\ldots$, is fully formalised in Lean. No upper bound below
$\vartheta(C_7) = 3.3176672\ldots$ is known. This file records literature only. It does not
overlap the exchange searches in external PR #6.

## Claims

1. **[proved]** (cited, all unrefereed, from the arXiv abstracts)

   | source | construction | lower bound on $\Theta(C_7)$ |
   |---|---|---|
   | Polak–Schrijver, IPL 143 (2019), arXiv:1808.07438 | $367$ in $C_7^{\boxtimes5}$ | $3.257866$ |
   | Itty–Rosin–Carstensen–Reichman, arXiv:2607.21517 | $134753$ in $C_7^{\boxtimes10}$ | $3.258020$ |
   | Gao, arXiv:2607.27869 | recursive, $C_7^{\boxtimes200}$ | $3.2587891539\ldots$ |
   | Buys–Polak–Zuiddam, arXiv:2607.29681 (Lean-verified) | Gao-type iteration | $3.258805369885\ldots$ |
   | Tandon, arXiv:2608.30273 | heterogeneous recursion, $C_7^{\boxtimes500}$ | $3.25883262\ldots$ |

   ($134753^{1/10} = 3.2580207$, recomputed here.)
2. **[proved]** (cited) Tandon's paper states that $\vartheta(C_7) = 3.31766720\ldots$
   "remains the best known upper bound". This comes from a sub-agent's reading of the paper;
   the sentence is not in the abstract. We found no improvement either. The gap is now
   $\vartheta(C_7) - 3.25883262 \approx 0.05883$.
3. **[heuristic]** The recursive constructions have produced steady small gains of
   $\sim 10^{-5}$ per paper. Nothing in them suggests the gap to $\vartheta$ can close, so the
   frozen `Statement` $\Theta(C_7) < \vartheta(C_7)$ stays as plausible and as open as before.

## Verification

arXiv API metadata and abstracts for 2607.21517, 2607.27869, 2607.29681 and 2608.30273 were
fetched and read on 2026-11-28. The independent sets and the Lean development of
Buys–Polak–Zuiddam were not re-checked here. A natural follow-up is to import the BPZ Lean
proof as a certificate improving `sqrt10_le_shannonCapacity_cycle7`. That belongs to the owner
of `Known/Certificates/`.

## Dead ends

None.

## References

As in the table. Also Lavi–Sason, arXiv:2509.24600 (graphs whose capacity is attained by no
finite power).
