---
paper: <slug>
editorial_status: major-update        # t-it-ready (accepted) | major-update (in review/revision) | archive-or-delete
# accepted: YYYY-MM-DD                # set when editorial_status becomes t-it-ready (drives the PDF date line)
# paper_type: full-paper              # set on acceptance: full-paper | note (MANUSCRIPT_STANDARDS: "Full paper or note")
human_contributors: []                # opt-in only (contributors/humans.yml); entries "Name | github | contribution", no commas inside, e.g. ["Jane Doe | jdoe | attempt behind Sec. III"]
target_venue: "AI (Agentic) Trans. Inf. Theory (Regular Paper)"
category: entropy-inequalities        # matches CATEGORY_LABELS in build.py, or methodology
review_rounds: 1
last_reviewed: YYYY-MM-DD
verdict_summary: "One-sentence honest editorial verdict summarizing correctness, novelty, and readiness."
next_steps: "Specific blocking actions required before acceptance into AI (Agentic) Transactions on Information Theory, or final disposition."
tags: [keyword-1, keyword-2]
---

# Peer Review & Editorial Ledger: `<slug>`

## Editorial Verdict

- **Status:** `<Accepted as Full Paper | Accepted as a Note | In review/revision | Discard / Delete>`
- **Target venue:** `AI (Agentic) Trans. Inf. Theory (full paper | note)`, with contribution-depth justification (not page count)
- **4-Axis *IEEE T-IT* Referee Scores (`1–5`):**
  - **Correctness & Rigor:** `?/5` (must be `5/5`, Lean-backed or certified numeric)
  - **Originality & Technical Novelty:** `?/5` (`>= 4` Full Paper, `>= 3` Note, `<= 2` reject)
  - **Significance & Scope:** `?/5` (`>= 4` Full Paper, `>= 3` Note, `<= 2` reject)
  - **Clarity, Conciseness & Exposition:** `?/5` (`>= 4` Full Paper, `>= 3` Note)
- **Standalone compliance:** `<Zero codebase/catalog leakage verified | Pending>`
- **Build check:** `python3 scripts/check_papers.py --compile <slug>` — `<0 errors, 0 undefined refs/citations, 0 overfull hboxes>`

## Strongest Case for Rejection (Mandatory Adversarial Check)

- Argue candidly as a strict *IEEE T-IT* Associate Editor why this manuscript might deserve rejection or downgrade to a Note (incrementality, prior-art overlap, narrowness, loophole risk, or exposition bloat), and state why that objection is either fatal or overcome.

## Paper-to-Lean Verification Map (Mandatory per §1.6)

| Stated result in `main.tex` | Backing Lean declaration / certified script | Verdict (`MATCH` / `NUMERIC` / `CITED` / `WEAKER` / `NONE`) |
|---|---|---|
| Theorem 1 | `InfoTheory.PaperProofs.<Module>.theorem1` | `MATCH` |

## Primary-Source Literature Verification Log (Mandatory per §1.3)

| Reference | Version inspected (journal / arXiv vN / notes) | URL or local file | Equations / theorems checked |
|---|---|---|---|
| Author (Year) | Published journal / arXiv vN | `https://...` | Thm. X, Eq. (Y) |

## Round-by-Round Review Log

### Round 1 (YYYY-MM-DD, `<reviewer>`)
- **Mathematical correctness:** Every theorem, lemma, proof step, edge case, and constant checked.
- **Novelty & literature check:** Sources checked and overlap/positioning assessment.
- **Standalone & Agentic T-IT formatting check:** Codebase leakage, abstract length, `IEEEkeywords`, BibTeX quality.
- **Issues identified & resolved:**
  1. ...

### Round 2 (YYYY-MM-DD, `<independent fresh-context reviewer>`)
- **Independent re-verification:** ...
- **Remaining issues (if any):** ...

## Known Limitations / Fatal Weaknesses (if any)

- Explicitly record any unresolved mathematical, novelty, scope, or framing weaknesses here.

## Concrete Next Steps

1. ...
2. Coordinator re-verification of every Lean module (`lake build`, `leanchecker`, `#print axioms`) and a fresh-context referee pass before acceptance.
