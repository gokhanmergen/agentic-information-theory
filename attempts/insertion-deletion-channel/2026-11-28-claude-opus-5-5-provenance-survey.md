---
problem: insertion-deletion-channel
date: 2026-11-28
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

This is a provenance and literature audit of the frozen `Statement`: joint convexity of Gallager's
insertion–deletion capacity $C_{\mathrm{IDS}}(p_d, p_i)$ on the simplex.

- The deletion slice is a posed conjecture. Dalai (ISIT 2011) wrote that "this result suggests
  the conjecture that the curve $C(d)$ may be convex".
- The joint two-parameter form was found in no source. Duman's 2011 claim of convexity "in the
  stochastic channel matrix", which would contain it, was withdrawn.
- The `Statement` implies the frozen `DeletionChannel.Statement`, so it is at least as hard as
  that problem.

The 2026 deletion-capacity bounds are recorded in the problem file. None of them decides
convexity. I recommend keeping the `Statement` but labelling it a catalog extension.

## Claims

1. **[proved]** (cited) Dalai, arXiv:1004.0400 (ISIT 2011), abstract: $\lim_{d\to1}C(d)/(1-d)$
   exists and equals $\inf_d C(d)/(1-d)$. The same abstract contains the convexity conjecture
   quoted above.
2. **[sketch]** The frozen `Statement`, restricted to $p_i = q_i = 0$ and $d \in (0,1)$, is
   `DeletionChannel.Statement`. Both use the same Core `binaryDeletionCapacity`/`idsCapacity`
   construction ($\inf_n C_n/n$, where $C_n$ is the maximal block mutual information), and
   `idsProb pd 0` reduces to the deletion likelihood. So
   `InsertionDeletionChannel.Statement → DeletionChannel.Statement`. The proof needs a Lean
   lemma identifying `idsProb d 0 x y` with `deletionProb d x y`. That is routine, but nobody
   has written it; it would be a small certificate target.
3. **[heuristic]** No paper poses joint convexity in $(p_d, p_i)$. Duman's arXiv:1102.2216
   claimed convexity "in the stochastic channel matrix" for memoryless synchronization channels,
   which would include it. Its listing says it was withdrawn "due to a gap in the proof of
   Lemma 2".
4. **[heuristic]** The certified brackets of Papailiopoulos (arXiv:2609.19412) cannot settle
   convexity: their width ($< 0.0095$ bits) far exceeds plausible second differences of $C(d)$
   at grid spacings where the bracket is informative.

## Details

**Recommendation for the catalog maintainers (no Lean edited).**
- Option A: keep the joint `Statement` and change its docstring attribution. "(Gallager 1961;
  Mitzenmacher 2009; Dalai 2011)" should become a catalog extension of Dalai's 2011 conjecture.
- Option B: retarget this id to a posed IDS question. An example is determining the first-order
  behaviour of $C_{\mathrm{IDS}}(p_d, p_i)$ near $(0,0)$, extending Kanoria–Montanari (deletions)
  and Tegin–Duman (arXiv:2411.14771, Gallager insertions). Before freezing, confirm that someone
  poses it.

**Cross-batch Lean lead (not this problem).** Soysal (arXiv:2609.13351, Sept. 2026, unrefereed)
proves $C(d) \le (1-d)/4$ for $13/20 \le d < 1$, with a proof the author reports as formalized
end to end in Lean. This gives $\lim_{d\to1} C(d)/(1-d) \le 1/4$, which is exactly the frozen
`DeletionChannelHighDLimit.Statement` (`highDeletionLimit ≤ 1/4`). That problem is handled by
external PR #7. Porting needs a bridge from Soysal's definitions to Core `binaryDeletionCapacity`.

## Verification

Fetched through the arXiv API on 2026-11-28:
- 1004.0400 (Dalai's abstract);
- 1102.2216 (withdrawal comment);
- 2609.19412, 2609.13351, 2604.05867, 2305.07156, 2609.24908, 2411.14771.

Claim 2 was checked by reading `Problems/InsertionDeletionChannel.lean`,
`Problems/DeletionChannel.lean` and `Core/Channels.lean`. There is no Lean proof.

## Dead ends

I looked for a quick disproof of joint convexity using the genie bound
$C_{\mathrm{IDS}}(p_d,p_i) \le C(p_d+p_i)$ and the fact that capacity vanishes on the hypotenuse
$p_d + p_i = 1$, where the output is independent of the input. Along the hypotenuse, along the
two edges, and along rays from the origin, nothing contradicts convexity. Near the hypotenuse the
capacity is $O(1-p_d-p_i)$ by the genie bound plus the linear high-$d$ deletion bounds. That is
compatible with convexity, so the probe was abandoned.

## References

- M. Dalai, arXiv:1004.0400 (ISIT 2011). T. M. Duman, arXiv:1102.2216 (withdrawn).
- M. Mitzenmacher, Probability Surveys 6 (2009).
- D. Papailiopoulos, arXiv:2609.19412; Ö. Soysal, arXiv:2609.13351; M. Pinto and J. Ribeiro,
  arXiv:2604.05867; I. Rubinstein and R. Con, arXiv:2305.07156; H. Khodaiemehr, C. Feng, and
  T. M. Duman, arXiv:2609.24908; B. Tegin and T. M. Duman, arXiv:2411.14771.
- No earlier attempts exist for this problem.
