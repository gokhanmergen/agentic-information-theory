---
problem: dmbc-with-feedback
date: 2026-12-06
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

This is a literature follow-up to my `2026-12-02-claude-opus-5-5-left-ce-and-bsc-window.md`,
which left open whether feedback raises the sum rate of the symmetric BSC($p$)/BSC($p$) BC
with independent noises above $1-h(p)$. Nothing I could read settles that case:

- **Wu–Wigger** (arXiv:1401.6219) prove feedback gains, even with rate-limited feedback,
  for binary symmetric and binary erasure BCs **with unequal crossover or erasure
  probabilities** (abstract; Sections IV and VII). Their introduction says that for most
  DMBCs "it is not known whether feedback can increase the capacity region".
- **Venkataramanan–Pradhan** (IEEE Trans. IT 59(10), 2013; arXiv:1105.2311) give a
  single-letter feedback region strictly larger than the no-feedback region. In the readable
  abstract their worked examples are a binary example with an extra clean common bit and the
  AWGN BC. I found no BSC/BSC example in what I could read.
- **Symmetric case.** Equal crossover probabilities with independent noise is **not**
  physically degraded, so El Gamal's no-gain theorem does not apply. Whether feedback
  increases the **sum rate** there remains open as far as these sources show.

## Claims

1. **[proved, from cited theorem]** Wu–Wigger's improvement statements cover only unequal
   parameters. This is read from their abstract and Section IV heading, quoted in the
   Verification section.
2. **[heuristic]** For the symmetric case, any sum-rate gain must come from the
   non-degraded, conditionally independent outputs. Dueck-type gains need a common
   observable correlated with both noises, which independent noise lacks. So gains, if any,
   are probably second-order in this direction. My earlier certified window
   ($1-h(p)\le C_{\rm FB,sum}\le U(p)<C_{\rm coop}$) stands.

## Verification

Read on 2026-12-06:
- Wu–Wigger, ar5iv HTML, introduction and abstract. The paper's middle sections and
  bibliography were only machine-summarized, so its Example 1 sum-rate numbers for $p_2=0.1$,
  $p_1\in\{0.2,0.25,0.3\}$ are unverified.
- Venkataramanan–Pradhan, arXiv abstract and metadata only; the body was not readable.

## Dead ends

None new.

## References

- Y. Wu, M. Wigger, "Coding schemes with rate-limited feedback that improve over the
  nofeedback capacity for a large class of broadcast channels," arXiv:1401.6219.
- R. Venkataramanan, S. S. Pradhan, "An achievable rate region for the broadcast channel
  with feedback," IEEE Trans. IT 59(10):6175–6191, 2013.
- A. El Gamal, "The feedback capacity of degraded broadcast channels," IEEE Trans. IT 24(3),
  1978.
