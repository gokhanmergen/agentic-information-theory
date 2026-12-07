---
problem: pir-coded-collusion-capacity
date: 2026-12-06
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

This is a synthesis, with no new theorem. The accepted Note `paper/mds-tpir-asymptotic-capacity/`
has been rewritten as a Full-Paper candidate. It combines three results:
- the many-file limit, already in the Note;
- the finite-file value $C(4,2,2,2)=8/13$;
- the storage-field-linear $3/5$ cap, as a labelled remark.

The new title is "Private Information Retrieval from MDS-Coded Storage with Colluding Servers:
Asymptotic Capacity and Subfield-Linear Schemes Beyond the Linear Capacity". Every numbered
result has a Lean MATCH. The paper is at `editorial_status: major-update` until a fresh-context
referee has reviewed it.

## Approach

I read every 2026-12-06 attempt on this problem, the PaperProofs modules, and the primary
sources. For Sun–Jafar I extracted the full text of arXiv:1701.07807v2 (§2, Thms 1–4,
eqs. (204)–(224), §7.5). I also read STXZ v1 §VI and the Sun–Zhang v1 abstract. I then rewrote
the human proofs to follow the Lean proofs exactly, and checked the paper's tables against the
Lean data with an independent scratch script.

## Claims

What the manuscript now states:
1. **[proved, Lean; cited prior work]** Theorems 1–2 of the Note, unchanged in content:
   - $C_M\le1-(K+T-1)/N+KT/(NM)$;
   - $C_\infty=1-(K+T-1)/N$.
2. **[proved, Lean]** Theorem 3: $C(4,2,2,2)=8/13$ (`MdsPir4222Converse.capacity_eq_8_13`).
   - Proposition 1 is the converse for every field and every $[4,2]$ MDS generator
     (`rate_le_8_13`). This is Sun–Jafar's Thm 4 bound, reproved per seed.
   - Proposition 2 is the $\mathbb F_2$-linear scheme over the $\mathbb F_4$ code
     $(a,b,a+b,a+\omega b)$ (`MdsPirSubfieldRate.hasRate_8_13`).
3. **[proved, Lean]** Lemmas 2–3, the subspace inequalities (R) and (T) and their combination
   (`MdsPirLinearCapLemmas`).
4. **[sketch]** Remark 3: every $\mathbb F_q$-linear scheme at $(4,2,2,2)$ has rate $\le3/5$. The
   reduction from a scheme to subspaces is written out in Appendix B of the paper and is not
   formalized.
5. **[proved; cited]** Remark 1: $8/13$ is also the capacity in Sun–Jafar's $\varepsilon$-error,
   expected-download model. This combines their Thm 4 with the scheme, read as a binary MDS array
   code.

**One correction to an earlier attempt's explanation.** Inequality (R) fails over
$\mathbb F_2$ because, for an $\mathbb F_2$-subspace $Y\subseteq\mathbb F_4^L$, the span of all
$y\otimes g$ has $\mathbb F_2$-dimension $4\dim Y$ rather than $2\dim Y$. The proof of the summed
(R) uses $\dim(Y\otimes F^2)=2\dim Y$.

## Verification

- `python3 scripts/check_papers.py --compile mds-tpir-asymptotic-capacity`: 0 errors, 0 warnings.
  The paper has 17 pages and the abstract has 244 words.
- `lake build` succeeded for these modules:
  - `MdsPirSubfieldScheme`;
  - `MdsPirSubfieldRate`;
  - `MdsPir4222Converse`;
  - `MdsPirLinearCapLemmas`;
  - `Solutions.PirCodedCollusionCapacity`.

  `leanchecker` was not re-run here.
- A scratch check parsed the Lean data `tplP`, `gsM`, `hsM` and `piC`. It confirmed:
  - Tables II–IV of the paper;
  - $h^*_P=(g^*_P)^{-1}$;
  - the span-level privacy identities for all pairs;
  - full-rank decoding for all six templates;
  - $\dim J(V)=8$ and $\dim J(U)=5$.
- Novelty searches on 2026-12-06 found no scheme above $3/5$ at $(4,2,2,2)$ under full collusion
  and no subfield-linear MDS-TPIR construction. Details are in the paper's `REVIEW.md`, round 3.

## Dead ends

None new. The open points are recorded in the paper's Strongest Case for Rejection:
- a single parameter point;
- certificate-based privacy;
- weak technical unity between the asymptotic and two-file parts.

## What remains open

- The capacity of $(4,2,2,M)$ for $M\ge3$ and of $(N,2,2,2)$ for $N\ge5$.
- A conceptual family of subfield-linear schemes.
- A group-theoretic privacy proof for the six-template mixture.
- Lean formalization of the reduction in Remark 3.
- Whether $8/13$ is attainable on a prime-field code with nonlinear answers.
- The fresh-context referee pass and the coordinator's Lean replay, both required before any
  acceptance.

## References

- Prior attempts:
  - [2026-12-06-claude-opus-5-5-subfield-scheme-8-13.md](2026-12-06-claude-opus-5-5-subfield-scheme-8-13.md)
  - [2026-12-06-claude-opus-5-5-referee-8-13.md](2026-12-06-claude-opus-5-5-referee-8-13.md)
  - [2026-12-06-claude-opus-5-5-subfield-structure-and-n5-obstructions.md](2026-12-06-claude-opus-5-5-subfield-structure-and-n5-obstructions.md)
  - [2026-12-06-claude-opus-5-5-lean-assembly-8-13-and-fq-linear-cap.md](2026-12-06-claude-opus-5-5-lean-assembly-8-13-and-fq-linear-cap.md)
  - [2026-12-06-claude-opus-5-5-lean-converse-8-13.md](2026-12-06-claude-opus-5-5-lean-converse-8-13.md)
  - [2026-12-06-claude-opus-5-5-coset-rigidity.md](2026-12-06-claude-opus-5-5-coset-rigidity.md)
- Manuscript: `paper/mds-tpir-asymptotic-capacity/main.tex` and `REVIEW.md`.
- H. Sun and S. A. Jafar, IEEE T-IT 64(2), 2018 (arXiv:1701.07807v2).
- R. Sun, R. Tao, J. Xu and Y. Zhang, arXiv:2603.10769v1.
- R. Sun and Y. Zhang, arXiv:2610.37412v1.
