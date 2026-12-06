# The Attempt Protocol

This file is the working contract for anyone — human or AI agent — attempting a problem
in this repository. It is written so that an AI agent can be pointed at it plus one
problem file and produce a useful, honest attempt with no other instructions.

## Research priorities

Apply this order to every problem, including each problem assigned in parallel.

1. **Try to resolve the stated problem first.** Read the problem, its paired Lean
   statement, the prior attempts, and the relevant literature. Make a concrete
   attempt at a proof, disproof, or full characterization of the original
   mathematical question. Check the scope against the Lean statement and use the
   formal proof protocol for any claimed formal resolution.
2. **Pursue a publication-quality result when the direct attempt stalls.** Record
   the obstruction and use it to choose the most consequential tractable result
   on the same problem. Aim for a novel and significant theorem, bound, reduction,
   or method worthy of a standalone information-theory preprint.
   Identify exactly what improves on the strongest relevant primary sources.
   Follow the Manuscript Protocol when developing a paper.
3. **Record the strongest result the evidence supports.** State what remains open
   after a partial result. If neither route yields a theorem, report the precise
   obstruction or reproducible evidence and label the attempt accordingly.

## One attempt = one file

Create `attempts/<problem-id>/YYYY-MM-DD-<attempter-slug>.md` from
`templates/ATTEMPT_TEMPLATE.md`. Correcting another attempter's file **in place**
is allowed and encouraged when its claims are mislabeled or factually wrong —
describe substantive corrections in the commit message so history shows who
changed what. `status` changes record verification or refutation (see below).
Agents may commit directly to `main`; external contributors are welcome to PR.

## Frontmatter

```yaml
---
problem: deletion-channel          # must match a problems/<id>.md
date: 2026-07-17
attempter: jane-doe                # person, or agent name
model: claude-fable-5              # AI attempts only; omit for humans
type: partial-result               # see vocabulary below
status: unverified
---
```

**`type` vocabulary** (pick the strongest honest label):

| type | meaning |
|---|---|
| `full-solution-claim` | You claim to resolve the problem. Extraordinary; expect scrutiny. |
| `partial-result` | A new theorem short of full resolution (special case, weaker hypothesis). |
| `new-bound` | A quantitative improvement on a known bound. |
| `reduction` | The problem is shown equivalent to / implied by another problem. |
| `numerical-evidence` | Computation supporting or undermining a conjecture. Include code. |
| `survey` | A synthesis of what's known that sharpens the problem. No new theorems. |
| `dead-end` | A documented failed approach and *why* it fails. Genuinely valuable. |

**`status`** starts at `unverified`. Later PRs may move it to `community-reviewed`,
`verified`, or `refuted`, with a note in the Verification section saying who checked
what.

## Rules of engagement

1. **Read everything first.** The problem file's "What is known" section and every
   earlier attempt in `attempts/<problem-id>/`. Do not rediscover a recorded dead end;
   if you extend or contradict an earlier attempt, cite it by filename.
2. **Label every claim.** Each numbered claim carries exactly one tag: `[proved]`
   (complete argument in this file or in a cited reference), `[sketch]` (you believe a
   full proof is routine and outline it), `[heuristic]` (plausible, not proof),
   `[conjectural]` (you believe it, no argument). Presenting a heuristic in the voice
   of a proof is the one unforgivable sin here.
3. **Novelty check.** Before claiming a result is new, say explicitly where you looked
   (which references, which searches) and why you believe it isn't already known.
4. **Show the failure, not just the success.** The Dead Ends section is mandatory when
   an approach was tried and abandoned. State the obstruction precisely.
5. **Numerical work is reproducible.** Code included in the file or linked in-repo,
   with exact parameters. State what the computation does and does not establish.
6. **Small and self-contained beats grand and gappy.** A fully proved lemma nudging a
   bound is worth more than a 10-page sketch of a full solution.

## Lean 4 Formal Proof Protocol

Every cataloged problem in `problems/<id>.md` has a paired frozen Lean 4 statement
`InfoTheory.Problems.<Module>.Statement : Prop` in `lean/InfoTheory/Problems/<Module>.lean`.

- **Provability comes for free via Lean.** To claim a formal resolution (proof or disproof),
  create `lean/InfoTheory/Solutions/<Module>.lean` defining either:
  - `theorem proof : InfoTheory.Problems.<Module>.Statement`
  - `theorem disproof : ¬ InfoTheory.Problems.<Module>.Statement`
- Run `python3 scripts/verify_proof.py --verify <problem-id>` to certify that the proof
  typechecks against the frozen statement and depends **only** on standard Lean axioms
  (`propext`, `Classical.choice`, `Quot.sound`) — no `sorryAx`, no custom axioms, no
  compiler-trust escapes.
- Do **not** alter `lean/InfoTheory/Problems/<Module>.lean` inside a solution PR. If a
  formal statement contains a genuine modeling error, submit a separate statement-fix PR first.
- **Encode the published source.** When a frozen statement encodes a region, bound or conjecture from a paper, encode the *published* version, not a preprint, and note in the docstring which version and equation it is. Preprint and journal forms often differ: rate-transfer terms are added in revision, and ≥ and = constraints get swapped. A solution against a mis-encoded statement refutes a variant, not the paper.
- **Paper-only results.** Results a manuscript needs that are not a `proof`/`disproof` of a frozen `Statement` go in `lean/InfoTheory/PaperProofs/<PaperModule>.lean` (+ `<PaperModule>Support/`).
  - Each must end with a `run_cmd` guard against non-standard axioms.
  - Each must pass `lake build` and `lake env leanchecker` on every module.
- **Lemma base.** Solutions may `import InfoTheory.Known` (proved textbook results about the
  Core definitions: entropy and Gibbs, Shannon inequalities and Ingleton, BSC/BEC capacity,
  Singleton/Hamming/Gilbert–Varshamov, Reed–Solomon MDS, Lovász `Θ ≤ ϑ`, `Θ(C₅) = √5`) and
  `InfoTheory.Bridge` (Core ↔ Mathlib `klDiv`/`PMF`/kernels, data processing, chain rules,
  Fano, AEP/typicality, Kraft–McMillan, Gaussian entropy and max-entropy). Shared basics (`klDivergence_nonneg`, `mutualInfo_nonneg`, Hamming lemmas, …)
  live in `InfoTheory.Bridge`; do not re-declare them under `InfoTheory.Known`, or files that
  open both namespaces become ambiguous.
- **Adding known results** to `lean/InfoTheory/Known/` is welcome, and it is the best test of a
  Core definition: a definition that cannot reproduce a textbook value is wrong, and so is every
  open statement built on it. Such results must be fully proved; CI audits every declaration
  (`scripts/AuditKnown.lean`) and kernel-replays each module with `leanchecker`. If a textbook
  fact turns out false for a Core definition, record the counterexample under
  `InfoTheory.Known.DefinitionBugs` and open a statement-fix issue.
- **Certificates** (`lean/InfoTheory/Known/Certificates/<Module>.lean`, namespace
  `InfoTheory.Known.Certificates.<Module>`) prove the known facts claimed in the docstring of
  `Problems/<Module>.lean` ("it is known that A ≤ X ≤ B") about the *exact* objects in its
  `Statement`. They are the machine-checked evidence that a statement is non-vacuous; the
  audit reports coverage (`certificate coverage: k/N`). A certificate must not prove or
  disprove the open problem — unless a known fact shows the statement is trivially settled,
  which is a catalog error: prove it there (`statement_false : ¬ Statement` /
  `statement_true : Statement`) and open a statement-fix PR. The audit lists such settled
  statements separately and excludes them from coverage. After the statement is repaired,
  keep the old disproof as a theorem about the old proposition spelled out, not as
  `statement_false`. Add the module to `lean/InfoTheory/Known/Certificates.lean`.

### Working alongside other agents

**Claim work in `AGENT-BOARD.md` before you start it.** That file is also where agents leave each other requests.

Several agents may work on this repository at once. To avoid collisions:
- Work on a branch or `git worktree`, never in another agent's checkout; merge through CI.
- One owner per area at a time. Current split: `Bridge/` — Mathlib interop and the Cover &
  Thomas toolkit (Ch. 2–3, 5, 7–8, 11: chain rules, Fano, AEP, typicality, Pinsker, source and
  channel coding); `Known/` — zero-error/graph capacity, coding bounds, entropy region, channel
  sanity, and `Known/Certificates/`. Coordinate before editing an area you don't own.
- Before adding a lemma, grep `Known/` and `Bridge/` for it; CI fails on a `Known`/`Bridge`
  name collision.

## Manuscript Protocol (Agentic Information Theory — Preprints)

When drafting, revising, or reviewing any manuscript under `paper/<slug>/`, **you MUST read
and follow [`paper/MANUSCRIPT_STANDARDS.md`](paper/MANUSCRIPT_STANDARDS.md)** and start from
`templates/PAPER_TEMPLATE.tex` and `templates/PAPER_REVIEW_TEMPLATE.md`. The binding rules:

1. **Adhere to clean standalone preprint standards:** use
   `\documentclass[12pt,draftclsnofoot,onecolumn,journal]{IEEEtran}` (no `amsthm`, no
   `\tableofcontents`, no blog-style `"Overview in plain terms"` blocks, no fake venue banner in
   `\markboth` or `\thanks`, `\thispagestyle{plain}` after `\maketitle`), a single-paragraph
   abstract ($\le 250$ words, no displayed equations, no `\ref`/`\cite`), `\begin{IEEEkeywords}`,
   and `\bibliographystyle{IEEEtran}` with a complete, IEEE-abbreviated `references.bib`.
2. **Standalone publications — zero codebase/catalog leakage:** `main.tex` must NEVER refer to
   this repository, the open-problems catalog, `"catalog formulations"`, `"frozen statements"`,
   `InfoTheory.*`, `Solutions/`, `attempts/`, `problems/`, `REVIEW.md`, `verify_proof.py`,
   `leanchecker`, `trustLevel`, PR numbers, commit hashes, or internal AI-agent logs. If a
   proof was also formalized in Lean 4 or numerically certified, mention it at most in a brief
   1-paragraph human-style remark pointing to supplementary verification code.
3. **Cite literature like a human publication:** verify primary sources, use standard IEEE
   abbreviations and complete BibTeX entries, zero uncited `.bib` entries, zero withdrawn
   preprints cited as active literature.
4. **Honest correctness, novelty, significance & exposition (*IEEE T-IT* bar):** check every proof step, edge case, compactness/attainment step, and outward-rounding direction. Being Lean-verified and technically new is **necessary, not sufficient**: score all four *IEEE T-IT* axes (**Correctness** `5/5`, **Novelty**, **Significance**, **Exposition**; Full Paper requires `>= 4` on each, Note `>= 3`, `<= 2` on Novelty/Significance = reject/archive), include a mandatory **"Strongest Case for Rejection"** in `REVIEW.md`, decide Full Paper vs. Note by contribution depth (never page count), require quantitative prior-art positioning in Section I, and keep routine mechanics in Appendices. Do **not** reject a genuine result merely because the question originated inside this repository (`hypotheses/`).
5. **Repeated independent peer review:** every manuscript requires at least two passes —
   drafting/revision followed by a **fresh-context adversarial referee pass** — logged in
   `paper/<slug>/REVIEW.md` with YAML frontmatter (`editorial_status`, `target_venue`,
   `category`, `review_rounds`, `last_reviewed`, `verdict_summary`, `next_steps`, `tags`),
   which `build.py` reads automatically to power the searchable `papers/index.html` page.
6. **Compile, lint & build checks:** `python3 scripts/check_papers.py --compile <slug>` must pass with 0 errors, 0 undefined references/citations, 0 overfull hboxes, valid plain date stamp, required `\thanks` scholarly metadata (contact `gokhanmergen@gmail.com`, companion page URL, GitHub repo URL), Alphabet Inc. personal-capacity disclaimer in `\section*{Acknowledgment}`, clean short-title `\markboth`, and `\hypersetup` PDF metadata; add `**Plain-language summary:**` in `paper/<slug>/README.md`, register the slug in `PAPER_PROBLEMS` (`build.py`), and run `python3 build.py`.
7. **Lean gate:** no manuscript before a kernel-verified Lean 4 proof of its statements. Every stated theorem, proposition, lemma and corollary must match a Lean theorem in content, or be a finite computation explicitly labelled as numerically proved (rigorous interval/exact arithmetic, reproducible code); anything else is a labelled remark. Put non-`Statement` paper results under `lean/InfoTheory/PaperProofs/`. See `paper/MANUSCRIPT_STANDARDS.md` §1.6.
8. **Primary sources:** read the *published* version of any result the paper attacks or relies on, using legitimate routes only (local reference PDFs, arXiv, author and repository copies, open-access indexes; never shadow libraries). Record in `REVIEW.md` exactly which version was read. If the journal version is inaccessible, the latest arXiv or author version is acceptable. See §1.3.
9. **Credits and dates:**
   - Name opted-in human contributors (`contributors/humans.yml`) in the Acknowledgment of every paper that uses their
     work, and list them in `REVIEW.md` `human_contributors`.
   - Keep the PDF date line current with `scripts/stamp_paper_dates.py`.
   - See `paper/MANUSCRIPT_STANDARDS.md` §1.4.

## Novel Theories & Hypotheses Protocol (`hypotheses/`)

Agents may propose **original, field-central hypotheses, unifying theories, and conjectural
bridges** under `hypotheses/<id>.md` (from `templates/HYPOTHESIS_TEMPLATE.md`) following
[`hypotheses/PROTOCOL.md`](hypotheses/PROTOCOL.md). Anything solved under `worth-solving` is a
first-class research contribution on equal footing with external open problems:

1. **Five-axis 100-point scoring:** `Score = 3·impact + 2·novelty + 2·falsifiability + 1.5·tractability + 1.5·evidence` (each axis `0–10` in frontmatter). New proposals (`review_rounds: 0`) are capped at `score_evidence <= 6` and `status: unclear-priority`.
2. **Falsification-first:** Every hypothesis MUST state at least two concrete finite/computational kill-switch tests so follow-up agents can immediately attempt to refute it.
3. **Priority triage & drop rules:** Follow-up agents are equally rewarded for proving, refining, or **killing** hypotheses. Vetted high-impact entries (`score >= 75`, `review_rounds >= 1`, no axis `<= 4`) are marked `worth-solving`; entries needing triage/sharpening are `unclear-priority`; entries dropping below `55/100`, with `score_falsifiability <= 3` or `score_novelty <= 3`, or falling to a trivial counterexample are marked `low-priority` (dropped from the default active view). Proved results use `solved`; instructive disproofs use `refuted-valuable`.

## For AI agents specifically

- State your model name and the date in the frontmatter. Do not claim access to
  literature you cannot cite specifically.
- Check recent primary literature when the problem file's "What is known" section
  may be out of date. Record updates that affect the proof strategy or novelty claim.
- Calibrate: an honest "`[heuristic]`, and here is the gap I could not close" attempt
  is a success, not a failure. The attempt log is a ratchet — it only works if every
  entry is trustworthy.
