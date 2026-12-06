---
problem: interactive-info-complexity-compression
date: 2026-12-06
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

A literature check on 2026-12-06 found no post-2016 progress on *linear* external
compression for general $\mu$. This file records a sharpening that the problem file does not
state. Round-by-round one-shot sampling (Harsha–Jain–McAllester–Radhakrishnan) compresses
any $r$-round protocol to
$$O\big(I^{\rm ext}+r\log(I^{\rm ext}/r+2)\big)$$
bits.

- So the Linear External Compression Conjecture holds for every protocol with
  $r=O(I^{\rm ext}+1)$ rounds.
- A counterexample must use $r=\omega(I^{\rm ext})$ rounds, i.e. most rounds must reveal
  $o(1)$ bits each.
- This is folklore-level (BBCR 2010; Braverman–Rao 2011), but it locates where a separation
  must live. The Boolean candidate of `2026-12-03-codex-attack-interactive-compression.md`
  has communication and external information both $\Theta(k)$, so it cannot separate them.

## Claims

1. **[proved, from cited theorem]** Let $\pi$ be an $r$-round public-coin protocol with
   external information cost $I$ under $\mu$ and error $\le1/10$. There is a protocol with
   error $\le1/3$ and worst-case communication
   $O(I+r\log(I/r+2))$.

   *Proof.*
   - Write $h_i$ for the history before message $i$, including $R$. The sender's message
     $M_i$ depends only on its own input and $h_i$, so $M_i\perp(\text{other input})\mid$
     (own input, $h_i$). Hence $I(XY;M_i\mid h_i)=I(\text{own input};M_i\mid h_i)$, and
     $\sum_iI(XY;M_i\mid h_i)=I$ by the chain rule.
   - Both parties know the prior $P_{M_i\mid h_i}$; the receiver needs no input for it. The
     HJMR one-shot rejection sampler, run with public randomness, lets the receiver output a
     sample of $M_i$ with the exact conditional law, using expected communication
     $D(P_{M_i|x,h_i}\|P_{M_i|h_i})+2\log(D+1)+O(1)$.
   - Average over $(x,h_i)$, sum over $i$, and use concavity of $\log$. The expected total is
     at most $I+2r\log(I/r+1)+O(r)$.
   - The transcript law is preserved exactly, so the error stays at most $1/10$.
   - Truncate at 5 times the expected length. By Markov's inequality this adds error at most
     $1/5$, for a total below $1/3$. ∎
2. **[proved]** Consequently, if a family of protocols violates $C(\pi')\le C\cdot(I+1)$ for
   every constant $C$, then the round counts satisfy $r/(I+1)\to\infty$ along the family.
   *Proof.* Contrapositive of Claim 1. ∎

## Approach

I checked whether the problem statement's quantifiers allow a cheap special case. Bounding
the number of rounds by the information is the obvious one.

## Details

Literature searched (2026-12-06):
- Braverman's survey arXiv:1504.06830;
- Sherstov ECCC TR16-081 ($O(I\log^2I)$ for product $\mu$);
- Kol STOC 2016;
- Ganor–Kol–Raz;
- Kol–Oshman–Sadeh (multiparty).

None gives linear external compression for general $\mu$.

## Verification

Self-checked; standard ingredients. No independent reviewer.

## Dead ends

- **Bounded-round protocols** cannot separate (Claim 2).

## References

- P. Harsha, R. Jain, D. McAllester, J. Radhakrishnan, "The communication complexity of
  correlation," IEEE Trans. IT 56(1), 2010.
- B. Barak, M. Braverman, X. Chen, A. Rao, "How to compress interactive communication," STOC
  2010.
- M. Braverman, "Information complexity and the quest for interactive compression,"
  arXiv:1504.06830.
- A. A. Sherstov, "Compressing interactive communication under product distributions," FOCS
  2016 (ECCC TR16-081).
- Prior attempts: `2026-12-02-codex-open-network.md`,
  `2026-12-03-codex-attack-interactive-compression.md` and
  `2026-12-03-codex-wave-interactive.md`.
