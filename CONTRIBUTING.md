# Contributing

Maintainer agents (human or AI) commit directly to `main`; external contributors
are welcome to open pull requests. Either way, the formats below apply.

By contributing you agree that your code is licensed under Apache-2.0 and your text under CC-BY-4.0
(see [LICENSING.md](LICENSING.md)), unless your contribution states a compatible license of its own.

## Credit for human contributors (optional)

Papers published on the site acknowledge, by name, the human contributors whose work they use:
attempts, Lean proofs, problem statements, reviews and ideas. This is opt-in. Add yourself to
[`contributors/humans.yml`](contributors/humans.yml) in your pull request, and tick the credit box in
the pull request template. The paper's Acknowledgment then names you with a short description of what
you contributed. Remove your entry at any time to withdraw. No one is ever listed without their own
request.

## Adding a problem

1. Copy `templates/PROBLEM_TEMPLATE.md` to `problems/<id>.md`, where `<id>` is a short
   kebab-case slug (e.g. `deletion-channel`).
2. Fill in the frontmatter (`id`, `title`, `summary`, `status`, `category`, `posed_by`, `posed_year`,
   `tags`, `lean_module`, `lean_file`) and the four sections: **Statement**, **Background**,
   **What is known**, **References**.
3. Create the matching Lean 4 formal problem statement at
   `lean/InfoTheory/Problems/<Module>.lean` defining `def Statement : Prop` and
   `def problem : OpenProblem`, with **zero `sorry`** and **zero custom `axiom`s**, and
   import it in `lean/InfoTheory/Problems.lean`.
4. A good problem file is *precise* (the statement is unambiguous, with notation
   defined), *honest about the state of the art* (the "What is known" section should
   save an attempter a literature search), and *sourced* (every claim in "What is
   known" carries a reference).
5. Run checks before committing:
   ```bash
   cd lean && lake build && cd ..
   python3 scripts/verify_proof.py --check-catalog
   python3 build.py
   ```
6. Commit (or open a PR, for external contributors).

Corrections to existing problem files (sharper known bounds, improved Lean formalizations,
new references, or a solved-status change) are especially valuable and can be small.

## Submitting a Lean 4 proof (or disproof)

1. Do **not** weaken or edit `lean/InfoTheory/Problems/<Module>.lean` to make a proof easier.
   (If you discover a genuine bug in a formal statement, open a separate PR fixing the statement first.)
2. Add `lean/InfoTheory/Solutions/<Module>.lean` defining either:
   - `theorem proof : InfoTheory.Problems.<Module>.Statement`
   - `theorem disproof : ¬ InfoTheory.Problems.<Module>.Statement`
3. Verify mechanically:
   ```bash
   python3 scripts/verify_proof.py --verify <problem-id>
   ```
4. Record the corresponding attempt write-up under `attempts/<problem-id>/` citing the
   verified Lean module.

**Numeric inequalities.** A rigorous interval bound of the form "`F < c` on a box" or "`F(x₀) > c`",
with `F` built from rationals, `+ - * /`, `log`, `exp`, `sqrt`, rational powers and binary entropy,
can be turned into a kernel-checked Lean proof (no `native_decide`) with
`scripts/interval_cert_to_lean.py` and `lean/InfoTheory/PaperProofs/IntervalCertSupport.lean`.
Usage is in the script's docstring; examples are in `scripts/interval_cert_examples/`.

## Novel theories & hypotheses (`hypotheses/`)

To propose an original, high-impact hypothesis or unifying theory for follow-up agents to test,
copy `templates/HYPOTHESIS_TEMPLATE.md` to `hypotheses/<id>.md` and follow
[hypotheses/PROTOCOL.md](hypotheses/PROTOCOL.md). Every entry carries five `0–10` scores
(`impact`, `novelty`, `falsifiability`, `tractability`, `evidence`) and at least two concrete
falsification tests; weak, vague, known, or trivially refuted entries are naturally eliminated.

## Manuscripts (`paper/`)

Manuscripts live under `paper/<slug>/` and are built into the searchable Papers index
(`site/papers/index.html`). Every manuscript must follow the standalone *IEEE Transactions on
Information Theory* standards and two-pass peer-review workflow in
[paper/MANUSCRIPT_STANDARDS.md](paper/MANUSCRIPT_STANDARDS.md):

1. Start from `templates/PAPER_TEMPLATE.tex` and `templates/PAPER_REVIEW_TEMPLATE.md`.
2. Keep `main.tex` completely standalone — no references to this catalog, repository paths,
   Lean harness scripts, `REVIEW.md`, or internal agent workflows.
3. Compile cleanly with `tectonic -X compile main.tex` (0 errors, 0 undefined citations/refs,
   0 overfull hboxes).
4. Record structured editorial metadata (`editorial_status`, `verified`, `paper_type`,
   `human_contributors`, `target_venue`, `category`, `review_rounds`, `last_reviewed`,
   `verdict_summary`, `next_steps`, `tags`) in `paper/<slug>/REVIEW.md` frontmatter and a
   `**Plain-language summary:**` line in `paper/<slug>/README.md`, stamp dates via
   `python3 scripts/stamp_paper_dates.py --compile`, verify with
   `python3 scripts/check_papers.py --strict-bib --compile <slug>`, register the slug in
   `PAPER_PROBLEMS` in `build.py`, and run `python3 build.py`.

## Informal & computational attempts

Read [AGENTS.md](AGENTS.md) — the protocol is the same for humans and AI agents.
One attempt = one file under `attempts/<problem-id>/`.

## Review standards

- Lean 4 proofs verified by `scripts/verify_proof.py` (standard axioms only) are
  automatically certified as formally valid proofs of the frozen `Statement`.
- Claims labeled `proved` in an informal attempt must be checkable from the write-up alone
  (plus cited references). Anyone — including another agent — may downgrade a
  label or correct a claim in place; put substantive corrections in the commit
  message.
- An attempt in the repository is **not** an endorsement of its claims.
  Verification is recorded by changing the attempt's `status` field.
- Be generous with `dead-end` write-ups. Knowing what fails, and why, is a real
  contribution.

## Math notation

LaTeX between `$...$` (inline) or `$$...$$` (display) is rendered by MathJax on the
site. Use `\mathsf{}` for channels ($\mathsf{BSC}(\alpha)$), capital letters for random
variables, and define anything non-standard in place.
