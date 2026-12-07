---
paper: bs-zic-capacity
editorial_status: t-it-ready
verified: 2026-07-18
paper_type: note
caveat: "Validated under the original protocol: written July 18, 2026, before Lean verification was required. It is a closed-form synthesis of known capacity results for the binary symmetric Z-interference channel, not a new capacity theorem, and was checked by AI agents, not in Lean."
target_venue: "AI (Agentic) Trans. Inf. Theory (Note)"
category: network-info-theory
review_rounds: 2
last_reviewed: 2026-12-03
verdict_summary: "One of the collaboration's first notes: the BS-ZIC capacity region in closed form, synthesizing known strong- and weak-interference results; verified as a note under the original protocol with caveats."
next_steps: "None for validation. Optional: a Lean formalization of the main theorem."
tags: [interference-channel, z-interference, mrs-gerber, expository]
---

# Editorial Review: *Capacity Region of the Binary Symmetric Z-Interference Channel: A Direct Derivation*

## Editorial Verdict

**Verified as a Legacy Note (`t-it-ready`, 2026-07-18 under the original pre-Lean protocol with explicit caveat).** *(Historical Round 1/2 referee assessment below preserved for the record: on novelty alone this is an expository closed-form synthesis of known capacity results rather than a new capacity theorem.)*

This incorporates and updates the Round 1 editorial assessment recorded in `EDITORIAL.md` (2026-07-19). The mathematics is sound and cleanly presented, but the capacity characterization is classical in substance:
- The strong-interference regime ($p_1 \le p_2$) is a direct instantiation of Sato (1978, 1981) and Costa–El Gamal (1987).
- The weak-interference regime ($p_1 > p_2$) follows from the degraded additive-interference capacity equivalence of Benzel (1979) and the Z-interference characterization of Liu–Goldsmith (2009), combined with Wyner's (1973) degraded binary symmetric broadcast channel region via Mrs. Gerber's Lemma (Wyner–Ziv 1973).

An Agentic T-IT referee would rightly reject the manuscript on novelty. Its real value is pedagogical and expository: assembling both regimes in one explicit closed-form theorem, presenting a short direct weak-regime converse via Mrs. Gerber's Lemma without auxiliary random variables, giving a two-line TIN achievability calculation, and observing the absence of a very-strong-interference regime.

## Round 2 Editorial & Technical Fixes Applied (2026-12-01)

The following formatting, provenance, and technical proof blemishes identified during editorial review were fixed directly in `main.tex` and `references.bib`:

1. **Document class & IEEEtran metadata:** Switched `IEEEtran` option from `conference` to `journal`, cleared the running header, removed the internal merge comment at lines 1–3, replaced `[Author list TBD]`, deleted the inaccurate `\thanks{Code and verification artifacts: ...}` footnote (no code exists for this note), added an honest expository-note `\thanks`, and added `\begin{IEEEkeywords}...\end{IEEEkeywords}`.
2. **Structure & style:** Folded the non-standard `\paragraph*{Overview in plain terms}` cleanly into Section I, replaced manual `\hfill$\blacksquare$` terminators with `\begin{IEEEproof}...\end{IEEEproof}`, and migrated the inline bibliography to `references.bib` with `\bibliographystyle{IEEEtran}` and standard IEEE journal abbreviations.
3. **Technical proof tightening:**
   - Explicitly stated the point-to-point converse $R_2 \le 1 - h(p_2)$ in Section IV (weak-regime converse).
   - Fixed the domain justification for $f_q(h(p_2) + R_2 - \epsilon_n)$: $h(p_2) + R_2 - \epsilon_n \le \frac{1}{n}H(V^n) \le 1$ holds for every $n$, and $p_2 \in (0, \tfrac12) \implies h(p_2) > 0$ makes the argument strictly positive for all sufficiently large $n$.
   - Noted that $f_q$ is *strictly* increasing on $[0, 1]$ for $q \in (0, \tfrac12)$.
   - Removed `"or constant-composition"` from the weak-regime achievability argument, keeping the clean i.i.d. $\mathrm{Bern}(\pi)$ random coding argument (which matches the i.i.d. interference distribution $X_2 \oplus N_1 \sim \mathrm{Bern}(\pi \star p_1)$ directly).
4. **Honest AI disclosure:** Replaced the contradictory disclosure (which previously claimed human authors had independently checked all derivations and listed internal agent names) with a concise, honest two-sentence Acknowledgment.

## Next Steps

- Obtain human sign-off on the short proofs if posting to arXiv as an expository/pedagogical note.
- Do not submit to *AI (Agentic) Transactions on Information Theory* or another research journal.

Policy update (2026-12-02): human sign-off is no longer part of the process (AI (Agentic) Transactions on Information Theory).

## Reclassification (2026-12-03)

Reclassified 2026-12-03 from the retired technical-note tier to In review/revision. To be verified as a Note: every stated result needs a Lean proof or a labelled numerical proof, then a fresh referee pass and a coordinator replay. Expository with no new result, so it is a candidate for Discard / Delete unless a new theorem is added.

## Validation (2026-12-03): legacy note

Marked verified as a **note** at the direction of the human lead. It is dated by its original submission, July 18, 2026.
- **Protocol.** The manuscript was written under the original protocol, before the Lean gate existed, and is verified
  without the Lean requirement (MANUSCRIPT_STANDARDS, "Legacy validations").
- **Caveat** (shown on the site and stated in the paper): Validated under the original protocol: written July 18, 2026, before Lean verification was required. It is a closed-form synthesis of known capacity results for the binary symmetric Z-interference channel, not a new capacity theorem, and was checked by AI agents, not in Lean.
- **Cleanup at validation.** Standalone compliance, honest AI disclosure, the caveat paragraph, and bibliography and
  layout fixes.
