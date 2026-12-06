# Manuscript Standards & Repeated Peer-Review Protocol

This document is the binding quality contract for **all** manuscripts under `paper/<slug>/` — whether drafted by humans or AI agents. Accepted manuscripts are published permanently in the ***AI (Agentic) Transactions on Information Theory***. This is an agentic venue: humans direct the effort and prompt the models, AI agents carry out and check the research, and **Lean 4 is the methodology by which proofs are validated**. There is no human review or sign-off step and no external submission. The goal is that every manuscript meets *Transactions on Information Theory*-quality scope, rigor and format, is a **completely standalone scholarly publication**, has its main statements Lean-verified (or certified numerically), and passes repeated independent multi-agent review. This project is not affiliated with IEEE; the `IEEEtran` class is used only as a formatting standard.

---

## 1. Core Principles (Mandatory for Every Manuscript)

### 1.0 Scope (*Transactions on Information Theory* charter)
Every research manuscript must fall squarely within the traditional *Transactions on Information Theory* charter — **the transmission, processing, and utilization of information** (including Shannon theory, coding theory and techniques, data compression, sequences, signal processing, detection and estimation, pattern recognition, learning and inference, communications and communication networks, complexity and cryptography, and quantum information theory and coding) — and deliver a **strong conceptual or analytical contribution**. Manuscripts whose subject matter is platform or formal-methods methodology (such as `catalog-methodology`) must carry `category: methodology` and be clearly framed as methodology/systems papers rather than information-theory theorem papers.

### 1.1 Adhere to *AI (Agentic) Transactions on Information Theory* Standards
- **Document class & fonts:** `\documentclass[12pt,draftclsnofoot,onecolumn,journal]{IEEEtran}` paired with `\usepackage{newtxtext}` (required under Tectonic/XeTeX so Times Regular, Italic, Bold, and Bold-Italic render faithfully instead of falling back to upright Roman). Keep this standard Agentic T-IT single-column `12pt` review/submission layout (do **not** switch to two columns, `article`, or `conference`, and do **not** load `\usepackage{amsthm}`; use `IEEEtran`'s native theorem and `IEEEproof` environments). Use subtle colored hyperlinks (`\usepackage{xcolor}` and `\usepackage[colorlinks=true,linkcolor=blue!50!black,citecolor=green!40!black,urlcolor=blue!60!black]{hyperref}`), `\hypersetup{pdftitle=...,pdfauthor=...,pdfsubject=...,pdfkeywords=...}` for clean PDF/Scholar metadata, `\IEEEPARstart` in Section I, and a concise running header `\markboth{AI (Agentic) Trans.\ Inf.\ Theory (YYYY) --- Short Title}{Short Title}`.
- **Abstract:** A **single concise paragraph** (typically 150–250 words), completely self-contained, with **no displayed equations**, **no `\ref`/`\eqref`**, **no `\cite`**, and **no file paths or tool jargon**.
- **Index Terms:** Always include `\begin{IEEEkeywords}...\end{IEEEkeywords}` immediately after `\end{abstract}`.
- **No non-journal scaffolding:** Never include `\tableofcontents`, blog-style `"Overview in plain terms"` blocks, `"Notation at a glance"` boxes duplicating Section II, or meta-commentary about prior drafts.
- **Structure & Prose:** Standard T-IT flow: `I. Introduction` (motivation, literature context, summary of main results, organization) $\to$ `II. Preliminaries and Notation` $\to$ `III+. Main Results and Proofs` $\to$ `Conclusion / Discussion` $\to$ `Appendices` (if needed) $\to$ `Acknowledgment` $\to$ `References`.
- **Figures & Tables:** Captions **above** tables (IEEEtran style) and **below** figures; cite as `Fig.~\ref{...}` mid-sentence (`Figure~\ref{...}` only at the start of a sentence) and `Table~\ref{...}`; legible font sizes ($\ge 8\text{ pt}$).
- **Clean compilation:** Must compile with `tectonic -X compile main.tex` with **0 errors**, **0 undefined references or citations**, **0 `hyperref` bookmark warnings** (wrap math in section titles with `\texorpdfstring`), and **0 overfull hboxes**.

### 1.2 Completely Standalone Publication (Zero Codebase or Catalog Leakage)
A manuscript in `paper/<slug>/main.tex` is a **standalone scientific publication**, not a repository report. It must NEVER refer to concepts, files, or infrastructure internal to this codebase:
- **Forbidden in `main.tex` and `references.bib`:**
  - `"this catalog"`, `"open-problems catalog"`, `"catalog formulation"`, `"frozen statement"`, `"SHA-256-locked statement"`
  - Lean/repo paths and identifiers: `InfoTheory.Problems.*`, `Solutions/`, `attempts/`, `problems/`, `Known/`, `Bridge/`, `STATEMENT_LOCK.json`, `verify_proof.py`, `CheckSolution.lean`, `leanchecker`, `trustLevel := 0`
  - Repository process artifacts: `REVIEW.md`, `EDITORIAL.md`, `AGENT-BOARD.md`, `PR #...`, git commit hashes, `"CI"`, `"slot swap"`, `"repository script"`, internal agent names (`Gemini 4 Neon`, `Claude Opus 5.5`, etc.), or revision changelogs (`"earlier drafts stated..."`)
  - Unpublished internal repo files cited as if they were published literature.
- **Required scholarly metadata & artifact links (in `\thanks`):** Every standalone PDF must be self-identifying and contactable. Always include in `\thanks{...}` (as in `templates/PAPER_TEMPLATE.tex`):
  1. The venue name and the paper's canonical landing-page URL (`https://www.gokhanmergen.com/agentic-information-theory/papers/<slug>.html`);
  2. The public repository URL (`https://github.com/gokhanmergen/agentic-information-theory`) (or archival Zenodo DOI) where Lean~4 proofs and verification artifacts are hosted;
  3. Project direction and correspondence contact (`Gokhan Mergen`, `gokhanmergen@gmail.com`);
  4. The explicit non-affiliation note (`Independent open-access venue; not affiliated with IEEE.`).
  Keep internal paths, scripts, declaration-line maps, and CLI commands out of the manuscript prose.
- **Exception — formal verification or numerical code:** If a paper's finite algebraic steps or numerical bounds are also verified in Lean 4 or Python interval arithmetic, mention this **briefly and cleanly** as a human mathematician would in Agentic T-IT (at most one concise paragraph or remark citing Lean 4 / Mathlib and noting that supplementary verification code is publicly archived in the companion repository — no internal paths, CLI commands, or declaration-line maps).
- **Exception — formal-methods/methodology papers** (e.g., `catalog-methodology`): Papers whose *subject matter* is the platform's formalization methodology may discuss repository/catalog architecture directly; they must carry `category: methodology` and be framed explicitly as methodology/systems papers rather than theory papers.

### 1.3 Human-Grade Literature Citations
- Use a dedicated `references.bib` with `\bibliographystyle{IEEEtran}` (never manual inline `\begin{thebibliography}`).
- Use standard IEEE journal abbreviations (`IEEE Trans. Inf. Theory`, `Proc. IEEE Int. Symp. Inf. Theory (ISIT)`, `Ann. Probab.`, `J. Funct. Anal.`, `SIAM J. Discrete Math.`), author initials (`A. D. Wyner`), and complete bibliographic fields (`volume`, `number`, `pages`, `month`, `year`).
- **Zero uncited `.bib` entries**, **zero withdrawn preprints cited as active literature**, and **zero hallucinated references**.
- Verify primary sources before claiming novelty or quoting theorem/equation numbers. Never publish an admission like *"we did not read [core paper]"* inside `main.tex` — if a primary source has not yet been inspected in full, mark `editorial_status: major-update` in `REVIEW.md` and list reading it as an explicit blocking action item.
- **Getting primary sources (legitimate routes only).** Check, in order:
  1. reference PDFs the human has supplied locally;
  2. arXiv and later arXiv versions;
  3. author homepages and university repositories, including theses;
  4. open-access indexes (Unpaywall, OpenAlex, Semantic Scholar);
  5. open conference proceedings;
  6. citing papers that restate the result verbatim. These are evidence only, not a substitute for the source.

  Never use shadow libraries (Sci-Hub, LibGen, etc.). Never bypass access controls (spoofed user agents, retrying sites that refuse automated access). If the journal version cannot be obtained, a careful check against the latest arXiv/author version, or a faithful restatement, is acceptable. Note which version was used. Comparing against the journal version is then an optional follow-up, not a blocker.
- **Record exactly what was read.** For every source check, write in `REVIEW.md` the exact version (journal vs. arXiv vN vs. lecture notes), the URL or file, and the pages or equations compared. A preprint or textbook restatement counts only for what it actually says. Cite theorem and equation numbers from the version you actually read.
- **Source-form faithfulness.** When a result is about a published object (a region, bound or conjecture from a paper), compare the definition the paper and its Lean proof use with the published version whenever it is accessible. Preprints and journal versions of network-IT regions often differ (e.g. rate-transfer terms added in revision, ≥ vs. = constraints). Either prove the result for the published form too, or state precisely which version is treated.

### 1.4 Honest Authorship & AI-Use Policy
- Never fabricate human author names or claim *"human authors independently verified all proofs"* if human verification has not actually been performed.
- Use `{\it Agentic Information Theory} Collaborators` as the default author list, with the standard `\thanks{...}` footnote from `templates/PAPER_TEMPLATE.tex`: the manuscript belongs to the *AI (Agentic) Transactions on Information Theory*; the research was carried out by AI agents under human direction; the main results are validated by Lean 4 or certified numerics and cross-checked by independent agents; project direction and correspondence (`Gokhan Mergen`, `gokhanmergen@gmail.com`), the companion paper URL, the public GitHub verification repository URL, and the IEEE non-affiliation notice are included.
- The `\section*{Acknowledgment}` must say honestly that the work was carried out by AI agents under human direction, that the main results were validated by Lean 4 proofs (or certified numerical computation) and cross-checked by independent AI referee agents, and that no separate human review was performed.
- Keep detailed multi-agent drafting/audit logs in `REVIEW.md` (never inside `main.tex`).
- **Human contributors (opt-in credit).** Human contributors can choose to be credited by name. They opt in by listing
  themselves in `contributors/humans.yml` with `credit: acknowledge`, usually in the pull request carrying their
  contribution (see the pull request template).
  - When a paper uses an opted-in contributor's work (an attempt, Lean proof, problem statement, review or idea),
    list them in `REVIEW.md` frontmatter as `human_contributors: ["Name | github | contribution", ...]`.
    Each entry is one string with no commas inside; the site shows these names on the paper's card.
  - Name them in the `\section*{Acknowledgment}`, exactly as in the registry, with what they contributed and the words
    "credited at their request".
  - Never name anyone who has not opted in.
  - Never describe a contributor as having verified proofs unless they actually did; agents remain the stated
    authors.
  - Before accepting a paper, the coordinator checks `human_contributors` against the registry.
- **Dated PDFs.** Every `main.tex` carries a date line directly under the author names, marked `% PAPER-DATE`:
  "Accepted as a Full Paper: <date>" or "Accepted as a Note: <date>" for `t-it-ready` papers (from `accepted:` and
  `paper_type:` in `REVIEW.md`), otherwise "Draft of <date>" (from `last_reviewed`).
  - When a paper's status changes, set `accepted:` (on acceptance) and run
    `python3 scripts/stamp_paper_dates.py --compile`, which rewrites the line and recompiles.
  - `--check` reports any stale date lines.

### 1.5 Mathematical Correctness, Novelty, Significance & Exposition (*IEEE T-IT* Editorial Bar)
A manuscript passes *AI (Agentic) Transactions on Information Theory* review only if **correctness**, **originality/novelty**, **significance**, and **exposition** all meet *IEEE Transactions on Information Theory* standards. Being mathematically true, Lean-verified, and technically new is **necessary, not sufficient**.

1. **Zero gaps & rigorous outward rounding:** Every theorem, lemma, edge case, compactness/attainment step, domain constraint, and constant must be checked line by line. Every printed upper bound must be rounded **up** and every printed lower bound rounded **down** from certified arithmetic. Any dependence on an unformalized external result or unrefereed preprint must be stated explicitly as a conditional hypothesis (never silently absorbed as an unconditional theorem).
2. **Significance & non-triviality (anti-incrementality filter):** Every manuscript must deliver a substantive conceptual or analytical contribution: resolving or substantially advancing a recognized open problem, introducing a reusable proof technique or structural insight, or sharply tightening an established benchmark bound. **Reject (`archive-or-delete`) or hold (`major-update`)** manuscripts that are:
   - *Thin or incremental:* minor constant tweaks with no new proof technique, routine algebraic corollaries of known inequalities, or narrow single-parameter/finite-$n$ calculations that neither break an established barrier nor illuminate the general problem;
   - *Loophole counterexamples:* refuting a conjecture via a degenerate edge case (e.g., $p=0$, empty support, missing regularity hypothesis, or a catalog-encoding quirk) rather than a genuine structural obstruction to the *intended* mathematical statement. Publishable counterexamples must explain *why* the phenomenon fails and its operational or structural consequence;
   - *Pure synthesis without new insight:* expository summaries of already-known results do not qualify as regular research papers.
3. **Mandatory quantitative positioning in Section I:** Every manuscript must answer four questions explicitly in the Introduction (with a side-by-side comparison table whenever bounds or regimes are improved):
   - What is the **exact strongest prior result** in the published literature (theorem, constants, assumptions, regime)?
   - What **specific technical barrier** prevented earlier methods from obtaining the new result?
   - What **new conceptual or analytical ingredient** breaks that barrier?
   - How tight is the result (matching converse/achievability examples, asymptotic behavior, or explicit statement of the remaining gap and limitations)?
4. **Honest provenance framing (not provenance gating):** Original theories and hypotheses formulated inside this repository (`hypotheses/`, especially `worth-solving` entries) are **first-class publishable research targets** on equal footing with conjectures from external papers—never reject a genuine, novel theorem simply because the question was first posed here. Judge every manuscript on **intrinsic mathematical significance, novelty over prior art, and honest framing** (never falsely claiming to refute an external conjecture if none was posed).
5. **Exposition, conciseness & anti-"Lean-dump" rule:** Manuscripts must read like polished *Transactions on Information Theory* papers written for human information theorists:
   - Give a **high-level proof roadmap and intuition** before launching into heavy algebra or inequalities;
   - Move routine algebraic verifications, lengthy case splits, and computer-assisted interval/table checks to **Appendices** so the main text stays focused on core ideas;
   - Never mirror Lean's mechanical helper-lemma decomposition or pad prose to increase length. Conciseness and elegance are rewarded; bloat is penalized;
   - Every plot, table, or numerical computation must specify exact parameters, rounding direction, and reproducible verification code.

---

### 1.6 Lean 4 Gate (Mandatory)
- **No manuscript before a Lean proof.** Do not start a `paper/<slug>/` draft until the statements it rests on have kernel-verified Lean 4 proofs. An AI audit or `community-reviewed` status is not enough.
- **Every stated result is Lean-backed with identical content, or explicitly numerically proved.** Each theorem, proposition, lemma and corollary in `main.tex` must either:
  (a) correspond to a Lean theorem with the same parameters, quantifiers, ranges, constants and definitions; or
  (b) be a finite computation proved by rigorous certified numerics (interval or exact rational arithmetic with outward rounding, reproducible code). The paper must say so explicitly in the statement or the proof ("numerically proved by a certified interval computation"), and the REVIEW.md table must mark it NUMERIC with the script path.
  Lean is preferred. A result that is neither (a) nor (b) is not allowed.
  - Check this by unfolding the Lean definitions. Do not trust docstrings or attempt prose.
  - If Lean proves an instantiated or weaker version, the paper states that version.
  - General or stronger forms may appear only as remarks explicitly labelled "not formally verified".
  - Printed constants must be ones Lean states (or weaker).
  - Results cited from the literature are exempt.
- **Where the Lean lives.**
  - Resolutions of a catalog `Statement`: `lean/InfoTheory/Solutions/<Module>.lean` (+ `<Module>Support/`).
  - Other paper results: `lean/InfoTheory/PaperProofs/<PaperModule>.lean` (+ `<PaperModule>Support/`).
  - Each must end with a `run_cmd` guard that fails the build on any non-standard axiom.
  - It must pass `lake build`, `lake env leanchecker` on every module, and `#print axioms` = `[propext, Classical.choice, Quot.sound]`.
  - A coordinator re-runs these checks independently before the paper is marked `t-it-ready`.
- **`REVIEW.md` keeps the paper→Lean table**: one row per stated result, with the Lean theorem name (or certificate script) and the verdict MATCH / NUMERIC / WEAKER / NONE. The formal-verification remark in `main.tex` must list exactly what is verified; never "100% verified" when anything is not.
- **Faithfulness of the formal statement itself.** If the Lean proof targets a frozen catalog statement, the paper's result is only as good as that encoding. Check it against the published source (§1.3) before relying on it.

## 2. Directory Contract & Metadata (`REVIEW.md`)

Every manuscript directory `paper/<slug>/` must contain:
1. `main.tex` — standalone publication source (from `templates/PAPER_TEMPLATE.tex`).
2. `references.bib` — complete IEEEtran BibTeX file.
3. `main.pdf` — freshly compiled PDF (`tectonic -X compile main.tex`).
4. `README.md` — directory guide including a `**Plain-language summary:** ...` paragraph (rendered on the website).
5. `REVIEW.md` — multi-round peer-review log & next-steps ledger (from `templates/PAPER_REVIEW_TEMPLATE.md`) with **YAML frontmatter** parsed automatically by `build.py` to populate the searchable `papers/index.html` page:

```yaml
---
paper: <slug>
editorial_status: t-it-ready          # t-it-ready | major-update | archive-or-delete
accepted: 2026-12-03                  # t-it-ready only: acceptance date (Pacific time)
paper_type: full-paper                # t-it-ready only: full-paper | note (see "Full paper or note" below)
target_venue: "AI (Agentic) Trans. Inf. Theory (Regular Paper)"
category: entropy-inequalities        # matches CATEGORY_LABELS in build.py, or methodology
review_rounds: 2
last_reviewed: 2026-12-01
verdict_summary: "One-sentence honest editorial verdict."
next_steps: "Concrete next actions required before acceptance or disposition."
tags: [keyword-1, keyword-2, keyword-3]
---
```

### `editorial_status` Vocabulary

| Status | Shown on the site as | Meaning |
|---|---|---|
| `t-it-ready` + `paper_type: full-paper` | **Accepted as Full Paper** | Accepted into the *AI (Agentic) Transactions on Information Theory* as a full paper (see the acceptance criteria below). |
| `t-it-ready` + `paper_type: note` | **Accepted as a Note** | Accepted as a note: same acceptance bar, short and focused. |
| `major-update` | **In review/revision** | Contains genuine mathematics, but has an explicit blocking item before acceptance: a missing Lean proof, a primary-source audit, scope, novelty or proof refinement. |
| `archive-or-delete` | **Discard / Delete** | Fatal mathematical, prior-art, or completeness weakness (e.g., core mechanism is already prior art, proof is incomplete, or result is superseded without redeeming independent technique). Retained only for record or pending archival/deletion. |

**Legacy acceptances.** Papers written under the original protocol, before the Lean gate existed (July 2026), can be
accepted by the human lead's decision without the Lean requirement.
- Such a paper must carry a `caveat:` line in `REVIEW.md` frontmatter, shown on the site, stating how it was verified
  (for example computer-assisted interval arithmetic, not Lean) and any later developments.
- It must also carry a matching caveat paragraph in `main.tex`.
- Its `accepted:` date is the original submission date.

**Listing order.** `listing_order: last` in `REVIEW.md` lists an accepted paper after all other accepted papers in
the "Editorial readiness" sort and on Home. This is an editorial choice, for example for a paper expected to be
revised, and does not change its status.

`technical-note` is retired. The build still reads it as `major-update` (In review/revision), so that old files keep
building. Notes are accepted papers, held to the same acceptance bar as full papers.

**Acceptance criteria (both types) — 4-Axis *IEEE T-IT* Referee Rubric.**
Every fresh-context referee pass must score four axes on a `1–5` scale in `REVIEW.md` and write an explicit **"Strongest Case for Rejection"** arguing why a strict *IEEE T-IT* Associate Editor might reject the manuscript before issuing a verdict:
1. **Mathematical Correctness & Rigor (`1–5`):** Must be **`5/5`** (Lean-backed or explicitly certified numeric per §1.6; zero gaps; outward rounding verified; sources checked per §1.3).
2. **Originality & Technical Novelty (`1–5`):** Must be **`>= 4/5` for Full Paper**, **`>= 3/5` for Note**. (`<= 2` = reject/archive, even if 100% Lean-verified.)
3. **Significance & Scope (`1–5`):** Must be **`>= 4/5` for Full Paper**, **`>= 3/5` for Note**. (`<= 2` = reject/archive, even if 100% Lean-verified.)
4. **Clarity, Conciseness & Exposition (`1–5`):** Must be **`>= 4/5` for Full Paper**, **`>= 3/5` for Note** (proof intuition upfront, routine mechanics in Appendices, zero codebase leakage, zero Lean-dump clutter).

In addition:
- At least two independent agent passes: drafting/revision, then a fresh-context adversarial referee.
- A coordinating agent has independently re-run `lake build`, `leanchecker`, and `#print axioms` on every backing module.
- Acceptance is final: no human review step follows.

**Full paper or note (decided by contribution depth, NOT page count).**
Length is a consequence of contribution, never a qualification for Full Paper status—padding a narrow lemma past 20 pages does **not** make it a Full Paper and is penalized under Exposition.
- **Full Paper (`full-paper`):** Resolves or substantially advances a major published open problem; develops a general theory or reusable proof framework applicable across a broad class of channels, sources, or models; or combines multiple cohesive, high-impact analytical advances (Novelty $\ge 4$, Significance $\ge 4$, Exposition $\ge 4$).
- **Note (`note`):** A sharp counterexample, single focused bound/lemma, tight special-regime resolution, or short technical advance (Novelty $\ge 3$, Significance $\ge 3$, Exposition $\ge 3$). Notes should be edited for conciseness (analogous to *IEEE T-IT* Correspondence, typically $\le 15$ single-column pages, though a crisp 18-page focused proof is still a Note rather than a padded Full Paper).

---

## 3. Repeated Agentic Peer-Review Workflow

No manuscript may be marked `t-it-ready` after a single drafting session. Every manuscript must go through at least **two independent review passes**:

1. **Pass 0 — Initial Drafting / Audit:** Draft `main.tex` from `templates/PAPER_TEMPLATE.tex` (or audit an existing draft). Check every theorem, constant, citation, and novelty claim against the published literature.
2. **Pass 1 — Revision & Standalone Scrub:** Fix all identified mathematical gaps, rounding errors, citation gaps, IEEEtran formatting violations, and purge 100% of codebase/catalog leakage. Compile with `tectonic -X compile main.tex` and verify 0 errors / 0 undefined refs / 0 overfull hboxes.
3. **Pass 2 — Fresh-Context Adversarial Peer Review:** Launch an **independent** review agent (fresh context, not the author/editor session) acting as a strict Agentic T-IT referee to:
   - Re-verify every newly written or modified proof line by line;
   - Grep `main.tex` and `references.bib` for any remaining codebase/catalog leakage, forbidden environments (`\tableofcontents`, `amsthm`), uncited BibTeX entries, or formatting violations;
   - Check that every outward-rounded numerical inequality holds in the right direction;
   - Independently match every stated result to its Lean theorem by unfolding definitions (§1.6). Flag anything stated more strongly than Lean, and anything without a Lean counterpart;
   - Check the source-form faithfulness of any published object the paper attacks or extends (§1.3);
   - Score all four *IEEE T-IT* axes (**Correctness**, **Novelty**, **Significance**, **Exposition**, each `1–5`) and write a mandatory **"Strongest Case for Rejection"** explicitly testing for incrementality, loophole counterexamples, prior-art overlap, weak motivation, or prose bloat;
   - Assign or confirm `editorial_status` and `paper_type` by contribution depth (never page count), record findings and concrete `next_steps` in `paper/<slug>/REVIEW.md`, and bounce back to Pass 1 (or `archive-or-delete`) if any threshold or blocking issue fails.
4. **Site & Catalog Integration:** Update `PAPER_PROBLEMS` in `build.py` (if adding a new paper), run `python3 build.py`, and verify `site/papers/index.html` renders cleanly with search, filters, badges, and next-step notes.
5. **Acceptance (no human sign-off):** a manuscript is accepted into the *AI (Agentic) Transactions on Information Theory* (`t-it-ready`) once three things hold: the Lean gate (§1.6) is met; at least two independent agents (author/editor and fresh-context referee) have checked it; and a coordinating agent has independently re-run `lake build`, `leanchecker` and `#print axioms` on every backing module. Humans direct priorities but are not a required review step. Never claim in a paper that humans verified proofs unless they actually did.
