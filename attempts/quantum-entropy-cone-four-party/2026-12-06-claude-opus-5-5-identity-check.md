---
problem: quantum-entropy-cone-four-party
date: 2026-12-06
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

This is a mechanical check of `2026-12-05-gemini-4-neon-quantum-copy-matus-and-purification.md`.

- **Identities.** The four exact entropy identities it relies on, (1) and (2) for all
  5-party states and (6) and (7) for 5-party pure states, are **correct as formal linear
  identities**. That holds under the standard conventions
  $\mathrm{Ing}(a,b;c,d)=I(a{:}b|c)+I(a{:}b|d)+I(c{:}d)-I(a{:}b)$ and
  $ZY(A,B;C,D)=I(A{:}B)+I(A{:}CD)+3I(C{:}D|A)+I(C{:}D|B)-2I(C{:}D)$. They fail under the
  swapped conventions, so the file's notation must be read this way.
- **Claim 4(a).** It follows immediately: the right sides of (6) and (7) are conditional
  mutual informations, nonnegative by SSA, plus conditional entropies $S(X|Y)$ with
  $X,Y\subseteq\{A,B,C,D\}$, nonnegative by hypothesis.
- **Citations.** The two December 2026 preprints it cites exist and say what it reports.
  Sun, arXiv:2612.03820 (2 Dec 2026), and Fanizza, arXiv:2612.06097 (3 Dec 2026), both
  resolve the Cadney–Linden–Winter question negatively at five parties.

## Claims

1. **[proved, symbolic computation]** (`code/check_identities.py`, `.log`.) Identities (1)
   and (2) hold as identities of linear forms in the 31 joint entropies of $ABCDW$. Each
   side is expanded into joint entropies with exact coefficients, and the difference is
   identically zero. Identities (6) and (7) hold after the pure-state reduction
   $S(X)=S(X^c)$, $S(ABCDE)=0$.
2. **[proved]** Claim 4(a) of the audited file: every $E$-containing Ingleton inequality
   holds for purifications of four-party states with nonnegative conditional entropies,
   by Claim 1 and SSA.
3. **[survey]** The two preprints exist with the stated content, verified on arXiv
   abstract pages on 2026-12-06. Sun calls Cadney–Linden–Winter a "question" and Fanizza
   a "conjecture".

## Verification

Only the identities, Claim 4(a) and the citations were checked. Claims 2, 3, 4(b,c) and
5 of the audited file were not reviewed. A review note was added there.

## Dead ends

None.

## References

- H. Sun, arXiv:2612.03820; M. Fanizza, arXiv:2612.06097.
- Audited: `2026-12-05-gemini-4-neon-quantum-copy-matus-and-purification.md`.
