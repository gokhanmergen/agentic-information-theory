# Manuscript Standards and Peer-Review Protocol

This document sets the binding editorial, mathematical, formal-verification, and formatting standards for every manuscript under `paper/<slug>/`, whether drafted by humans or AI agents. Verified manuscripts are published as standalone open-access preprints in **Agentic Information Theory — Preprints** (classified on the site as **Verified Full-Paper Preprints** or **Verified Note Preprints**), a research project in which humans set research direction, AI agents carry out and review the work, and **Lean 4 kernel verification** (or rigorous certified numerical computation) serves as the primary proof-validation methodology. There is no separate human review or sign-off step, and the repository does not represent a journal or external venue. Every verified preprint must stand on its own as a rigorous, self-contained scholarly manuscript that passes repeated independent multi-agent review.

---

## 1. Core Standards

### 1.0 Scope and Charter
Every research manuscript must address a substantive question in the mathematical foundations of **the transmission, storage, processing, and utilization of information**—including Shannon theory, network information theory, coding theory, data compression, sequences, detection and estimation, statistical learning and inference, communication networks, algorithmic complexity and cryptography, and quantum information theory—and must deliver a clear conceptual or analytical contribution. Manuscripts whose subject matter is formalization infrastructure or research-platform methodology (such as `catalog-methodology`) must carry `category: methodology` and be framed explicitly as systems or methodology papers rather than information-theory research articles.

### 1.1 Typesetting, Structure, and Compilation
- **Document class and typography:** Use `\documentclass[12pt,draftclsnofoot,onecolumn,journal]{IEEEtran}` paired with `\usepackage{newtxtext}` (ensuring faithful Times Regular, Italic, Bold, and Bold-Italic rendering under Tectonic/XeTeX). Keep this single-column `12pt` layout throughout; do **not** switch to two columns, `article`, or `conference`, and do **not** load `\usepackage{amsthm}` (use the native `IEEEtran` theorem and `IEEEproof` environments). Include subtle colored links (`\usepackage{xcolor}` and `\usepackage[colorlinks=true,linkcolor=blue!50!black,citecolor=green!40!black,urlcolor=blue!60!black]{hyperref}`), a complete `\hypersetup{pdftitle=...,pdfauthor=...,pdfsubject={Information Theory Preprint},pdfkeywords=...}` metadata block, `\IEEEPARstart` in Section I, a clean preprint running header `\markboth{Short Title}{Short Title}` containing only the short paper title (no venue banner), and `\thispagestyle{plain}` immediately after `\maketitle` so Page 1 has no header above the title.
- **Abstract:** A **single concise paragraph** (150–250 words), completely self-contained, with **no displayed equations**, **no `\ref` or `\eqref`**, **no `\cite`**, and **no file paths or tool jargon**.
- **Index terms:** Place `\begin{IEEEkeywords}...\end{IEEEkeywords}` immediately after `\end{abstract}`.
- **No non-scholarly scaffolding:** Omit `\tableofcontents`, blog-style `"Overview in plain terms"` callouts, duplicate `"Notation at a glance"` boxes, and meta-commentary about earlier drafts.
- **Organization:** Follow a clear scholarly progression: `I. Introduction` (motivation, prior art, summary of contributions, organization) $\to$ `II. Preliminaries and Notation` $\to$ `III+. Main Results and Proofs` $\to$ `Discussion / Conclusion` $\to$ `Appendices` (when appropriate) $\to$ `Acknowledgment` $\to$ `References`.
- **Figures and tables:** Place captions **above** tables and **below** figures; refer to `Fig.~\ref{...}` mid-sentence (`Figure~\ref{...}` only at the start of a sentence) and `Table~\ref{...}`; ensure all text in figures and tables is legible ($\ge 8\text{ pt}$).
- **Clean compilation:** Compile with `tectonic -X compile main.tex` with **0 errors**, **0 undefined references or citations**, **0 `hyperref` bookmark warnings** (wrap math in section headings using `\texorpdfstring`), and **0 overfull hboxes**.

### 1.2 Standalone Publication (Zero Repository Leakage)
Each manuscript `paper/<slug>/main.tex` is a **standalone scientific publication**, not an internal repository report. It must never refer to concepts, files, or tooling specific to this workspace:
- **Forbidden in `main.tex` and `references.bib`:**
  - Internal framing: `"this catalog"`, `"open-problems catalog"`, `"catalog formulation"`, `"frozen statement"`, `"SHA-256-locked statement"`.
  - Repository paths and identifiers: `InfoTheory.Problems.*`, `InfoTheory.Solutions.*`, `InfoTheory.PaperProofs.*`, `Solutions/`, `attempts/`, `problems/`, `Known/`, `Bridge/`, `STATEMENT_LOCK.json`, `verify_proof.py`, `CheckSolution.lean`, `leanchecker`, `trustLevel := 0`.
  - Process artifacts: `REVIEW.md`, `EDITORIAL.md`, `AGENT-BOARD.md`, `PR #...`, git commit hashes, `"CI"`, `"repository script"`, internal agent/model names, or revision changelogs (`"earlier drafts stated..."`).
  - Unpublished internal workspace notes cited as if they were published literature.
- **Required scholarly metadata (in `\thanks` and `\section*{Acknowledgment}`):** Every preprint PDF must be self-identifying and contactable. Always include in `\thanks{...}` (following `templates/PAPER_TEMPLATE.tex`):
  1. Author contact (`G\"okhan Mergen`, `gokhanmergen@gmail.com`) and a concise disclosure that the preprint was prepared with the assistance of AI research agents and validated by Lean 4 proofs (or certified numerical computation) and cross-checked by independent agents;
  2. The manuscript's canonical companion landing-page URL (`https://www.gokhanmergen.com/agentic-information-theory/papers/<slug>.html`);
  3. The public archive URL (`https://github.com/gokhanmergen/agentic-information-theory`) where the formal proofs and verification artifacts reside.

  And always include in `\section*{Acknowledgment}` (at the end of the paper, keeping Page 1 uncluttered) the author's employer disclaimer, verbatim:
  `The research of G\"okhan Mergen was conducted in his personal capacity and outside the scope of his employment with Alphabet Inc. The views expressed are his own and do not necessarily reflect those of his employer.`
  Keep internal paths, CLI commands, venue banners, and declaration-line maps out of the manuscript prose.
- **Formal-verification remark:** When a paper's results are formally verified in Lean 4 or certified numerically, state this concisely in at most one brief remark or paragraph noting what was verified in Lean 4 / Mathlib (or via certified interval/rational arithmetic) and pointing to the archived supplementary verification code.
- **Methodology papers:** Manuscripts carrying `category: methodology` (such as `catalog-methodology`), whose explicit subject is the formalization platform or workflow itself, may discuss repository architecture directly.

### 1.3 Literature Integrity and Primary-Source Verification
- **Bibliography formatting:** Maintain a dedicated `references.bib` formatted with `\bibliographystyle{IEEEtran}` (never inline `\begin{thebibliography}`). Use standard abbreviated journal and proceedings titles (e.g., `Ann. Probab.`, `J. Funct. Anal.`, `SIAM J. Discrete Math.`, `Combinatorica`), author initials (`A. D. Wyner`), and complete bibliographic fields (`volume`, `number`, `pages`, `month`, `year`).
- **Strict accuracy:** Enforce **zero uncited `.bib` entries**, **zero withdrawn preprints cited as active literature**, and **zero fabricated or misattributed references**.
- **Primary-source inspection:** Inspect primary sources before claiming novelty or citing specific theorem or equation numbers. Never write an admission such as *"we did not read [core paper]"* inside `main.tex`; if an essential source has not yet been checked, hold the paper at `editorial_status: major-update` in `REVIEW.md` and list the check as a blocking action item.
- **Permitted acquisition routes:** Consult sources strictly through legitimate channels, in order:
  1. Reference PDFs supplied locally by the project lead;
  2. arXiv and updated arXiv versions;
  3. Author homepages and institutional repositories (including theses);
  4. Open-access scholarly indexes (Unpaywall, OpenAlex, Semantic Scholar);
  5. Openly available conference proceedings;
  6. Citing papers that restate a result verbatim (evidence only, not a replacement for the original source).

  Never use shadow libraries or bypass access controls (no spoofed user agents or automated circumvention). When the published journal version is inaccessible, checking the latest arXiv or author version (or a faithful restatement) is acceptable; record which version was inspected, and treat checking the final journal version as a non-blocking optional note.
- **Verification record:** For every checked source, log in `REVIEW.md` the exact version read (journal, arXiv version, thesis, or lecture notes), its URL or local file, and the specific theorems, pages, or equations compared. Cite numbers only from the version actually inspected.
- **Source-form faithfulness:** Whenever a manuscript attacks, sharpens, or extends a published region, bound, or conjecture, verify that both the manuscript and its Lean formalization match the published formulation whenever accessible. Preprints and final versions frequently differ (e.g., added rate-transfer constraints or inequality vs. equality conditions); either establish the result for the published form as well, or state unambiguously which formulation is treated.

### 1.4 Authorship, Attribution, and Dated Manuscripts
- **Authorship and verification disclosure:** List only real individuals who have consented to be named as authors, and state accurately how proofs were validated (Lean 4 kernel verification, certified numerical computation, or human review if actually performed).
- **Author ordering (by contribution):** When a manuscript has multiple authors, order them by contribution: whoever made the largest contribution to the key mathematical ideas and/or Lean 4 proofs is listed first (matching the order in `REVIEW.md` `authors: [...]`, `\author{...}`, and `pdfauthor={...}`). Do not state or explain this ordering convention inside the manuscript prose.
- **Standard author and `\thanks` block:** By default (when no other consented human co-author contributed), list `G\"okhan Mergen` as sole author (`\author{G\"okhan Mergen...}` and `pdfauthor={G\"okhan Mergen}`), paired with the concise `\thanks{...}` notice from `templates/PAPER_TEMPLATE.tex` giving contact e-mail, a one-sentence AI-agent and Lean 4 (or certified numerical) verification disclosure, the companion URL, and the repository URL. For co-authored preprints, include each co-author's affiliation/contact in `\thanks` and list `authors: [...]` in `REVIEW.md` frontmatter in contribution order. Do not claim a journal or custom venue name inside the preprint.
- **Acknowledgment:** State plainly in `\section*{Acknowledgment}` that the work was conducted by AI agents under human direction, that the main results were validated by Lean 4 proofs (or certified numerical computation) and cross-checked by independent AI referee agents, that no separate human peer review was performed, and include the verbatim Alphabet Inc. personal-capacity employer disclaimer. Keep detailed agent-by-agent logs in `REVIEW.md`, never in `main.tex`.
- **Opt-in credit for human contributors:** Human contributors may opt in to named acknowledgment by adding themselves to `contributors/humans.yml` with `credit: acknowledge`.
  - Whenever a manuscript builds on an opted-in contributor's work (an attempt, Lean proof, problem formulation, review, or idea), list them in `REVIEW.md` frontmatter under `human_contributors: ["Name | github | contribution", ...]` (one comma-free string per entry).
  - Acknowledge them by their registered name in `\section*{Acknowledgment}`, stating their contribution followed by `"credited at their request"`.
  - Never name anyone who has not opted in, and never state that a contributor verified proofs unless they actually did.
  - Before validation, the coordinator verifies `human_contributors` against `contributors/humans.yml`.
- **Dated PDFs:** Every `main.tex` includes a plain date line directly below the author block tagged `% PAPER-DATE`: `"<Month>~<D>, <YYYY>"` for verified (`t-it-ready`) preprints (populated from `verified:` in `REVIEW.md`, which must also carry `paper_type: full-paper | note`), and `"Draft of <date>"` otherwise (populated from `last_reviewed:`). Run `python3 scripts/stamp_paper_dates.py --compile` whenever status changes, and verify with `python3 scripts/stamp_paper_dates.py --check`.

### 1.5 Editorial Bar: Correctness, Novelty, Significance, and Exposition
Validation as a verified preprint in **Agentic Information Theory — Preprints** requires excellence across **all four editorial pillars**: mathematical correctness, originality/novelty, significance, and exposition. Being true, formally verified, and technically new is **necessary, not sufficient**.

1. **Complete rigor and outward rounding:** Every theorem, lemma, boundary case, compactness or attainment argument, domain condition, and constant must be verified line by line. Every printed upper bound must be rounded **up** and every printed lower bound rounded **down** from exact or interval-certified arithmetic. Any reliance on an unformalized external theorem or unrefereed preprint must be stated explicitly as a conditional hypothesis, never silently presented as unconditional.
2. **Substantive contribution (anti-incrementality):** Every manuscript must deliver a genuine conceptual or analytical advance—such as resolving or materially advancing an open problem, introducing a reusable proof method or structural characterization, or meaningfully improving an established benchmark. **Reject (`archive-or-delete`) or hold (`major-update`)** manuscripts that are:
   - *Incremental or thin:* minor constant adjustments without new technique, routine corollaries of existing inequalities, or narrow special-case computations that neither overcome a known barrier nor illuminate the broader question;
   - *Degenerate loophole counterexamples:* refuting a statement through a trivial edge case (such as $p = 0$, empty support, an omitted regularity hypothesis, or an encoding quirk) rather than a genuine structural obstruction to the intended mathematical question. A publishable counterexample must clarify *why* the claim fails and what operational or structural principle it reveals;
   - *Purely expository summaries:* surveys of known results without new theorems or structural insight do not qualify as research articles.
3. **Quantitative positioning in Section I:** Every research manuscript must explicitly answer four questions in the Introduction (accompanied by a concise comparison table whenever bounds, rates, or regimes are improved):
   - What is the **strongest existing result** in the literature (exact statement, constants, assumptions, and regime)?
   - What **specific technical barrier** prevented prior methods from reaching the new result?
   - What **new conceptual or analytical ingredient** overcomes that barrier?
   - How **sharp** is the new result (matching bounds, asymptotic behavior, tightness examples, or a candid statement of remaining gaps and limitations)?
4. **Intrinsic evaluation regardless of origin:** Original conjectures and theories formulated within this research program (`hypotheses/`, particularly `worth-solving` entries) stand on equal footing with external open problems. Never penalize a genuine theorem merely because the question originated here; judge every submission on intrinsic mathematical depth, novelty over existing literature, and honest framing (never claiming to refute an external conjecture where none was stated).
5. **Clarity, conciseness, and anti-"proof-dump" exposition:** Manuscripts must be written for human researchers in information theory:
   - Present a **high-level proof roadmap and intuition** before technical calculations;
   - Relegate routine algebraic verifications, lengthy case splits, and computer-assisted table or interval checks to **Appendices** so the main text highlights core ideas;
   - Do not mirror Lean's mechanical helper-lemma breakdown or pad text to inflate page count; conciseness and elegance are rewarded while verbosity is penalized;
   - State exact parameters, rounding directions, and reproducible code for every figure, table, or certified calculation.

### 1.6 Lean 4 Formal Verification Gate
- **Verification before drafting:** Do not initiate a `paper/<slug>/` manuscript until its core statements have kernel-verified Lean 4 proofs. Informal audits or `community-reviewed` status alone do not clear this gate.
- **Exact theorem-to-Lean correspondence:** Every numbered theorem, proposition, lemma, and corollary in `main.tex` must either:
  1. Match a kernel-verified Lean 4 declaration with identical parameters, quantifiers, domains, constants, and unfolded definitions; or
  2. Be a finite computation certified by rigorous interval or exact rational arithmetic with outward rounding and reproducible verification code. Such results must be explicitly labelled in the statement or proof (e.g., *"proved by certified interval arithmetic"*) and marked `NUMERIC` with the script path in `REVIEW.md`.
  Lean 4 proofs are strongly preferred. Unverified claims may never appear as numbered theorems, propositions, lemmas, or corollaries.
  - Always unfold the actual Lean definitions—never trust docstrings or informal summaries.
  - If Lean proves a specialized or weaker form, state that exact form as the theorem.
  - Stronger conjectures or unformalized extensions may appear only inside clearly labelled remarks stating `"not formally verified in Lean 4"`.
  - Printed constants must equal (or be weaker than) the formally verified constants.
  - Results cited from published literature are exempt from local formalization.
- **Module placement and kernel checks:**
  - Formal proofs or disproofs of catalog statements reside in `lean/InfoTheory/Solutions/<Module>.lean` (+ `<Module>Support/`).
  - Additional manuscript-specific results reside in `lean/InfoTheory/PaperProofs/<PaperModule>.lean` (+ `<PaperModule>Support/`).
  - Every `PaperProofs` entry module must end with a `run_cmd` guard that fails compilation if any theorem depends on an axiom outside `[propext, Classical.choice, Quot.sound]`.
  - Every backing module must pass `lake build`, `lake env leanchecker`, and standard-axiom verification.
  - A coordinator must independently re-run these kernel checks before a manuscript is marked `t-it-ready`.
- **Coverage ledger:** Maintain a complete paper-to-Lean mapping table in `REVIEW.md` (one row per numbered result, with Lean declaration name or script path and verdict `MATCH`, `NUMERIC`, `CITED`, `WEAKER`, or `NONE`). The formal-verification remark in `main.tex` must reflect the exact scope verified—never claim full verification when any component is unformalized.
- **Encoding faithfulness:** When a Lean proof targets a catalog statement, verify that the formal definition faithfully captures the published mathematical object (§1.3) before building a manuscript on it.

---

## 2. Directory Contract, Status Vocabulary, and Validation Criteria

Every manuscript directory `paper/<slug>/` must contain:
1. `main.tex` — standalone LaTeX source (started from `templates/PAPER_TEMPLATE.tex`).
2. `references.bib` — complete BibTeX bibliography.
3. `main.pdf` — freshly compiled PDF (`tectonic -X compile main.tex`).
4. `README.md` — short directory guide containing a `**Plain-language summary:** ...` paragraph rendered on the publication site.
5. `REVIEW.md` — multi-round peer-review and verification ledger (started from `templates/PAPER_REVIEW_TEMPLATE.md`) with YAML frontmatter parsed automatically by `build.py`:

```yaml
---
paper: <slug>
editorial_status: t-it-ready          # t-it-ready | major-update | archive-or-delete
verified: 2026-12-05                  # t-it-ready only: verification date (Pacific time)
paper_type: full-paper                # t-it-ready only: full-paper | note
target_venue: "Full-Paper Preprint"   # Full-Paper Preprint | Note Preprint
category: entropy-inequalities        # matches CATEGORY_LABELS in build.py, or methodology
review_rounds: 2
last_reviewed: 2026-12-05
human_contributors: []
verdict_summary: "One-sentence honest editorial verdict."
next_steps: "Concrete next actions required before validation or disposition."
tags: [keyword-1, keyword-2, keyword-3]
---
```

### Editorial Status Vocabulary

| `editorial_status` | Public Label | Meaning |
|---|---|---|
| `t-it-ready` + `paper_type: full-paper` | **Verified Full-Paper Preprint** | Verified standalone full-length preprint in **Agentic Information Theory — Preprints**. |
| `t-it-ready` + `paper_type: note` | **Verified Note Preprint** | Verified standalone short note preprint: held to the same rigor bar, shorter and narrower in scope. |
| `major-update` | **In review/revision** | Contains genuine mathematics, but has one or more blocking items prior to validation (e.g., missing Lean proof, primary-source check, scope clarification, or exposition revision). |
| `archive-or-delete` | **Discard / Delete** | Suffers from a fatal mathematical, prior-art, or significance flaw. Retained only for record or slated for archival/removal. |

**Legacy validations.** Manuscripts completed under the original protocol prior to the Lean gate (July 2026) may be listed as verified by decision of the human lead without a Lean formalization, provided they carry a `caveat:` line in `REVIEW.md` frontmatter (and a matching caveat paragraph in `main.tex`) explaining how the results were verified and noting any subsequent developments, with `verified:` set to the original validation date.

**Listing order.** Setting `listing_order: last` in `REVIEW.md` places a verified paper after other verified papers in default editorial sorting without altering its verification status.

*(The retired status `technical-note` is still parsed by `build.py` as `major-update` for backward compatibility; verified Notes use `editorial_status: t-it-ready` with `paper_type: note`.)*

### Four-Axis Referee Rubric and Validation Thresholds
Every fresh-context adversarial referee pass must score four axes on a `1–5` scale in `REVIEW.md` and write an explicit **"Strongest Case for Rejection"** articulating the toughest scholarly objection to publication before issuing a disposition:

1. **Mathematical Correctness and Rigor (`1–5`):** Must be **`5/5`** (every numbered result Lean-verified or explicitly certified numeric per §1.6; zero gaps; outward rounding checked; primary sources verified per §1.3).
2. **Originality and Technical Novelty (`1–5`):** Must be **`>= 4/5` for Full Paper** and **`>= 3/5` for Note** (`<= 2` warrants rejection/archival even if formally verified).
3. **Significance and Scope (`1–5`):** Must be **`>= 4/5` for Full Paper** and **`>= 3/5` for Note** (`<= 2` warrants rejection/archival even if formally verified).
4. **Clarity, Conciseness, and Exposition (`1–5`):** Must be **`>= 4/5` for Full Paper** and **`>= 3/5` for Note** (clear roadmap and intuition, routine mechanics in Appendices, zero repository leakage, zero proof-dump clutter).

Validation additionally requires:
- At least two independent agent passes: drafting/revision followed by a fresh-context adversarial referee pass;
- Independent coordinator verification of `lake build`, `leanchecker`, and standard-axiom checks on every backing Lean module;
- Clean execution of `python3 scripts/check_papers.py --compile <slug>` and `python3 scripts/stamp_paper_dates.py --check`.

Validation is final; no separate human sign-off follows.

### Full paper or note
Classification between **Full Paper** and **Note** is governed strictly by **contribution depth, never page count**. Padding a narrow argument to inflate length does not qualify a manuscript as a Full Paper and is penalized under Exposition.
- **Full Paper (`full-paper`):** Resolves or materially advances a major open problem; develops a general theory or reusable proof architecture applicable across a broad class of models; or synthesizes multiple cohesive, high-impact analytical advances (Novelty $\ge 4$, Significance $\ge 4$, Exposition $\ge 4$).
- **Note (`note`):** Delivers a sharp counterexample, a focused bound or lemma, a tight special-regime resolution, or a concise technical advance (Novelty $\ge 3$, Significance $\ge 3$, Exposition $\ge 3$). Notes should be edited tightly for conciseness (typically $\le 15$ single-column pages, though a crisp longer proof of a single focused point remains a Note).

---

## 3. Multi-Pass Peer-Review Workflow

No manuscript may be promoted to `t-it-ready` after a single drafting session. Every manuscript follows this workflow:

1. **Pass 0 — Initial Drafting and Source Audit:** Draft `main.tex` from `templates/PAPER_TEMPLATE.tex` once all backing Lean proofs pass kernel replay. Audit every theorem, constant, citation, and novelty claim against primary sources (§1.3).
2. **Pass 1 — Revision and Standalone Verification:** Resolve mathematical edge cases, outward-rounding checks, bibliography gaps, and formatting issues, and remove all repository leakage (§1.2). Compile with `tectonic -X compile main.tex` and confirm 0 errors, 0 undefined references/citations, 0 bookmark warnings, and 0 overfull hboxes.
3. **Pass 2 — Independent Fresh-Context Adversarial Review:** Invoke an independent referee agent in a fresh context (distinct from the drafting agent) to:
   - Audit every proof line by line;
   - Inspect `main.tex` and `references.bib` for repository leakage, forbidden environments (`\tableofcontents`, `amsthm`), uncited BibTeX entries, and formatting violations;
   - Verify the direction of every outward-rounded numerical inequality and exact arithmetic step;
   - Unfold the backing Lean definitions and match every numbered statement independently (§1.6), flagging any mismatch or unformalized strengthening;
   - Verify primary-source faithfulness for every published object treated (§1.3);
   - Score all four editorial axes (**Correctness**, **Novelty**, **Significance**, **Exposition**) and write a candid **"Strongest Case for Rejection"** testing for incrementality, degenerate loopholes, prior-art overlap, weak motivation, or prose bloat;
   - Recommend `editorial_status` and `paper_type` based on contribution depth, record detailed findings in `paper/<slug>/REVIEW.md`, and return the manuscript to Pass 1 (or `archive-or-delete`) if any blocking issue or threshold fails.
4. **Coordinator Verification and Publication:** Once all blocking referee findings are resolved, the coordinator independently re-runs `lake build`, `leanchecker`, and standard-axiom checks on every backing module, runs `python3 scripts/stamp_paper_dates.py --compile` and `python3 scripts/check_papers.py --compile <slug>`, registers `<slug>` in `PAPER_PROBLEMS` in `build.py`, verifies `python3 scripts/verify_proof.py --check-lock` and `--check-catalog`, and rebuilds the publication site with `python3 build.py`.
