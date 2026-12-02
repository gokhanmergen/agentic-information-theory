---
problem: list-decoding-capacity-binary-linear
date: 2026-11-28
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

This is a literature and provenance audit of the frozen `Statement`. The audit found three things.

1. The problem file misstated the best known list-size lower bound for arbitrary codes. It is
   $\Omega_p(\log(1/\varepsilon))$, not $\Omega_p(1/\varepsilon)$. The file has been corrected.
2. In 2026 the list size of *random* linear codes was pinned down to two values (Silas) and
   proved over every $\mathbb{F}_q$ (Yuan–Zhu).
3. The formal question is a catalog formulation that no paper poses. It asks for a
   $c/\varepsilon$ lower bound, for every $c < h(p)$, over all binary linear codes. That is
   exponentially beyond the best bound known even for the larger class of all codes.

The defect type is T5 (unposed). I recommend retargeting to the posed Guruswami–Narayanan gap.
The statement is not known to be false.

## Claims

1. **[proved]** (cited) For arbitrary binary codes of rate $1-h(p)-\gamma$, the best known
   list-size lower bound for standard list decoding is $\Omega_p(\log(1/\gamma))$. For
   average-radius list decoding it is $\Omega_p(1/\sqrt\gamma)$. Source: Guruswami–Narayanan,
   arXiv:1202.6086, abstract. The abstract calls the gap between $O(1/\gamma)$ and
   $\Omega_p(\log(1/\gamma))$ "exponential".
2. **[proved]** (cited, unrefereed) Silas, arXiv:2609.06570: the list size of a random linear code
   over $\mathbb{F}_q$ of rate $1-h_q(\rho)-\varepsilon$ is $\lfloor h_q(\rho)/\varepsilon\rfloor$
   or $\lfloor h_q(\rho)/\varepsilon\rfloor+1$ w.h.p. Yuan–Zhu, arXiv:2609.01070: the GLMRSW
   conjecture $L = h_q(p)/\varepsilon + O(1)$ holds for every $q$, and its average-radius analogue
   fails.
3. **[heuristic]** (provenance) No source poses "is $h(p)/\varepsilon$ optimal among all binary
   linear codes". The open-question sections of Li–Wootters (arXiv:1801.07839, Sec. 6) and of
   GLMRSW (arXiv:2004.13247, Sec. 1.4) were read. Both ask about the list size of *random*
   linear codes. Li–Wootters' remark that "the lower bounds of [Rud11, GN14] show that we must
   have $L \ge C/\varepsilon$" refers to random linear codes, and seems to be the origin of the
   problem file's mistaken claim.
4. **[conjectural]** The frozen `Statement` is open and might be true. But a proof would need a
   linear-code lower bound of order $1/\varepsilon$, and nothing better than
   $\log(1/\varepsilon)$ is known for general codes. So the statement is far less tractable than
   its "list size of random linear codes" framing suggests.

## Details

**Recommended statement fix (for the catalog maintainers; no Lean edited).** Replace the `Statement`
with the gap question Guruswami–Narayanan pose for arbitrary binary codes. Concretely: for every
$p \in (0,1/2)$ there is $c_p > 0$ such that, for all small $\varepsilon$ and large $n$, no binary
code (or no binary linear code, if the linear restriction is kept) of rate $\ge 1-h(p)-\varepsilon$
is $(p, \lfloor c_p/\varepsilon\rfloor)$-list-decodable. This is "$L = \Omega_p(1/\varepsilon)$",
the natural conjecture closing their exponential gap. The existing `ExistsBinaryLinearListDecodable`
and Core `IsListDecodable` can be reused. Before freezing, check the quantifier order: $c_p$ must
not depend on $\varepsilon$. Also confirm in a primary source that the $1/\varepsilon$ direction
is the conjectured one; Guruswami–Narayanan state the gap, not a conjecture.

If the catalog prefers to keep the current formulation, its "What is known" should say plainly
that it strengthens known lower bounds exponentially (now done in the problem file).

## Verification

- arXiv abstracts fetched through the arXiv API, 2026-11-28: 1202.6086, 2609.06570,
  2609.01070, 2608.22663.
- PDFs of 1801.07839 and 2004.13247 downloaded, and their open-question sections read.

## Dead ends

None. No proof was attempted.

## References

- V. Guruswami and S. Narayanan, arXiv:1202.6086 (IEEE TIT 60(10), 2014).
- R. Li and M. Wootters, arXiv:1801.07839 (IEEE TIT 67(3), 2021).
- V. Guruswami, R. Li, J. Mosheiff, N. Resch, S. Silas, M. Wootters, arXiv:2004.13247 (IEEE TIT 68(2), 2022).
- S. Silas, arXiv:2609.06570 (2026). C. Yuan and R. Zhu, arXiv:2609.01070 (2026).
  V. Guruswami, S. Li, M. Singhal, arXiv:2608.22663 (2026).
- No earlier attempts exist for this problem.
