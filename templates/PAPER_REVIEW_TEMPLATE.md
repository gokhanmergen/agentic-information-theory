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
- **Target venue:** `AI (Agentic) Trans. Inf. Theory (full paper | note)`, with page count and the reason for the type
- **Standalone compliance:** `<Zero codebase/catalog leakage verified | Pending>`
- **Build check:** `tectonic -X compile main.tex` — `<0 errors, 0 undefined refs/citations, 0 overfull hboxes>`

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
