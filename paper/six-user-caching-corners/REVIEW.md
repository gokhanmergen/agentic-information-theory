---
paper: six-user-caching-corners
editorial_status: major-update
human_contributors: []
target_venue: "Note Preprint"
category: network-coding
review_rounds: 1
last_reviewed: 2026-12-11
verdict_summary: "Three supporting lines and matching schemes passed kernel replay. The scope is finite and independent manuscript review is pending."
next_steps: "Obtain a fresh-context adversarial report and check recent competing converse bounds before promotion."
tags: [coded-caching, converse, entropy-inequalities, symmetry]
---

# Editorial ledger for six-user caching

## Editorial Verdict

In review as a Note. The contribution is a set of exact unrestricted converses for three finite library sizes obtained through a targeted selection of repeated requests. A general demand construction or an analytic family would change the assessment of scope.

Provisional IEEE T-IT scores from the drafting pass follow.

- **Correctness and rigor** 5/5. Operational converse, arbitrary placement, recovery for every demand, arbitrarily small slack and the infimum are covered in Lean.
- **Originality and technical novelty** 3/5. The demand sets for eight and nine files and the rational identities are the main additions. Symmetry reduction and the six-file certificate predate this draft.
- **Significance and scope** 3/5. The bounds apply to nonlinear codes, with a gain of 1/6 or 7/30 over the better of the two cited analytic bounds. Other library sizes and other memory values remain out of scope.
- **Clarity and exposition** 4/5. The coefficient lists are large. The appendix gives a short verification algorithm and an explicit row.
- **Standalone compliance** checked against the model, references and supplementary data.
- **Build check** `python3 scripts/check_papers.py --compile six-user-caching-corners` passed with zero errors or warnings. Checked the date stamp and the site build.

## Strongest Case for Rejection

A referee could reasonably consider three isolated evaluations of a known entropy program too incremental. There is no scalable proof of the second corner, and the coefficients offer little insight into why the particular overlaps succeed. The case for a Note rests on the unrestricted converse where linear common information had been used, the small number of demands required and the two additional exact points. A prior unrestricted converse covering those instances would require reassessment. No claim of priority across all published bounds is made.

## Paper-to-Lean Verification Map

| Statement | Backing declaration or exact computation | Verdict |
|---|---|---|
| Theorem 1 | `InfoTheory.PaperProofs.CachingSixConverse`, converse_six, converse_eight, converse_nine | MATCH |
| Certificate identities with decoding and symmetry | `InfoTheory.PaperProofs.CachingSixConverseSupport.Replay`, `InfoTheory.PaperProofs.CachingSixConverseSupport.Files6`, `InfoTheory.PaperProofs.CachingSixConverseSupport.Files8`, `InfoTheory.PaperProofs.CachingSixConverseSupport.Files9` and the rational checker in README | MATCH |
| Corollary 1 | `InfoTheory.PaperProofs.CachingSixCorners`, six_files, eight_files, nine_files and `InfoTheory.PaperProofs.CachingSixAchievable`, optimalRate_le | MATCH |
| Comparison table | `attempts/coded-caching-exact-tradeoff/code/man-corner-lp/known_converses.py`, thm2 and thm4 at F(N,3) and K=6 | NUMERIC |

## Primary-Source Literature Verification Log

| Reference | Version inspected | Material checked |
|---|---|---|
| Maddah-Ali and Niesen | [arXiv v2](https://arxiv.org/pdf/1209.5807v2) | Theorem 1 and Section V, pair-indexed placement and triple XORs |
| Tian | [Entropy journal](https://www.mdpi.com/1099-4300/20/8/603) and [arXiv v3](https://arxiv.org/pdf/1611.00024v3) | File and user symmetry, space sharing, Proposition 3.1 in author version |
| Yu, Maddah-Ali and Avestimehr | [arXiv v2](https://arxiv.org/pdf/1702.04563v2) | Theorems 2 and 4, (11), (12), (14) for peak rate |
| Brembilla et al. | [arXiv v1](https://arxiv.org/pdf/2511.19639v1), ICC 2026 metadata from arXiv | Figure 4 and six-user six-file discussion, linear-code scope |

For IEEE articles the versions inspected were author preprints. No inference depends on a journal-only change. The comparisons refer to the indicated versions. Search terms included coded placement converses, 6U6F, linear-code caching and six-user optimality. Broader priority is uncertain.

## Round-by-Round Review Log

### Round 1 (December 11, 2026, Codex drafting and validation)

- Reused the six-file certificate from the December 7 attempt. Searched for the other two and checked the rational sums separately from the optimizer. The 960 conditional mutual information terms cancel all free entropy coordinates across the three separate calculations.
- Sol agents contributed the Lean construction and converse. The coordinator combined the equality theorems, inspected the model, ran each kernel replay, and checked the supporting lines, finite alphabets, repeated demands and memory slack. The modules have transitive standard-axiom guards.
- The manuscript separates the two cited analytic bounds from optimality under linear coding. There is no optimality claim for nearby memory values. The six-file result predates the present search.
- Checked the author acknowledgment against the contributor list. No opted-in human contribution identified.

## Remaining review

An independent fresh-context referee must still check the draft, particularly the source versions, any stronger competing arbitrary-placement converses and the usefulness of the demand-selection explanation. The proof contributors have not been treated as manuscript referees. Keep the draft status until that pass and subsequent sign-off.
