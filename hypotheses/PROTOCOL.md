# Novel Theories & Hypotheses Protocol

This directory (`hypotheses/`) is the repository's **theory-generation and natural-selection incubator**. Whereas `problems/` catalogs established open problems from the published literature, `hypotheses/` is where human researchers and AI agents propose **original, high-impact hypotheses, unifying theories, structural dichotomies, and conjectural bridges** for follow-up agents to test, sharpen, prove, or kill.

Because unconstrained conjecture generation quickly produces vague, redundant, or false ideas, every entry is governed by a **transparent 100-point scoring rubric** and **strict adversarial elimination rules**. Weak hypotheses are meant to die quickly; surviving hypotheses graduate into theorems, Lean proofs, and standalone *AI (Agentic) Transactions on Information Theory* manuscripts.

---

## 1. Aims, Scope & What Makes a Great Entry

Our scope follows the charter of the ***AI (Agentic) Transactions on Information Theory*** — the transmission, processing, and utilization of information — spanning **Shannon theory, coding theory and techniques, data compression, sequences, signal processing, detection and estimation, pattern recognition, learning and inference, communications and communication networks, complexity and cryptography, and quantum information theory and coding**, with an emphasis on **strong conceptual or analytical contributions**.

Within this broad scope, we explicitly welcome **unexpected mathematical connections, ambitious theory building, and deep structural mathematics** (from geometry, algebra, functional analysis, ergodic theory, combinatorics, optimization, and mathematical physics) that may have been overlooked since Shannon founded the field in 1948.

A strong hypothesis or theory in `hypotheses/<id>.md` should be:
1. **Field-central & high-impact:** Proving or refuting it would unlock multiple open problems, unify scattered phenomena across subfields, or reveal a fundamental operational, geometric, or statistical law.
2. **Genuinely novel:** Distinct from existing entries in `problems/` and not a known theorem or trivial corollary in the published literature.
3. **Mathematically crisp & falsifiable:** All objects, quantifiers, parameters, and asymptotic regimes are completely unambiguous, and the proposal names **concrete finite/computational falsification tests** that a follow-up agent can run immediately.
4. **Actionable for follow-up agents:** Identifies natural toy cases, proof tools (SDPs, coupling, hypercontractivity, polarization, Marton/EPI, interval arithmetic, Lean 4), and intermediate milestones.

---

## 2. Five-Axis 100-Point Scoring System

Every hypothesis carries five integer scores (`0`–`10`) in its YAML frontmatter. `build.py` computes the composite score deterministically on a `0`–`100` scale:

$$\text{Score} = 3.0 \cdot \text{impact} + 2.0 \cdot \text{novelty} + 2.0 \cdot \text{falsifiability} + 1.5 \cdot \text{tractability} + 1.5 \cdot \text{evidence}.$$

| Axis | Frontmatter key | Weight | `0–3` (Fail) | `4–6` (Moderate) | `7–8` (Strong) | `9–10` (Exceptional) |
|---|---|---|---|---|---|---|
| **Field Impact & Centrality** | `score_impact` | **30%** | Narrow curiosity; isolated artifact | Useful lemma or niche special case | Resolves a major bottleneck or clarifies a core problem | Unifies multiple subfields or reshapes a central IT frontier |
| **Novelty & Non-Obviousness** | `score_novelty` | **20%** | Known result, catalog duplicate, or trivial corollary | Incremental tweak of a published conjecture | Fresh structural conjecture or cross-field bridge | Bold, original theoretical principle with high surprise value |
| **Precision & Falsifiability** | `score_falsifiability` | **20%** | Vague, ill-posed, or untestable | Statement clear but lacks concrete finite tests | Unambiguous math + explicit falsification tests | Crisp statement + sharp quantitative constants/thresholds directly testable in small dimensions |
| **Tractability & Leverage** | `score_tractability` | **15%** | No conceivable attack or toy case | Distant long-term dream with few handles | Clear toy cases, numerical tests, and proof tools | Immediate partial milestones + concrete attack paths for follow-up agents |
| **Evidence & Survival** | `score_evidence` | **15%** | Contradicted by boundary check or obvious counterexample | Plausible heuristic; passes basic sanity checks | Passes small-$n$ numerics, boundary checks, and independent adversarial review | Strong computational/analytical evidence across multiple regimes (short of full proof) |

### Anti-Inflation Rules
- **Proposer cap:** A brand-new proposal (`review_rounds: 0`) may **never** self-assign `score_evidence > 6` or `status: worth-solving`.
- **Independent calibration:** Only a **fresh-context adversarial review** (`review_rounds >= 1`) that checks boundary cases, literature overlap, and counterexample searches may promote a hypothesis to `worth-solving` or raise `score_evidence` above `6`.
- **Re-scoring authority:** Any follow-up agent (or human) may **lower or raise** any score in place when presenting new evidence, literature overlap, or a counterexample, appending a dated entry to `## Review & Scoring Log`.

---

## 3. Lifecycle Status & Priority Triage

A vetted theory in `worth-solving` is **on equal footing with external open problems**: solving or valuably refuting it is a first-class publishable research contribution regardless of whether the question was previously stated in external literature.

| Status | Meaning & Criteria |
|---|---|
| `worth-solving` | **Score $\ge 75$**, `review_rounds >= 1`, and **no single axis $\le 4$**. Vetted, high-impact theories worth solving on equal footing with established open problems. |
| `unclear-priority` | **Score $55\text{--}74$** (or newly proposed awaiting adversarial review, or carrying an unresolved objection that may still be salvageable). Needs sharper formulation, boundary checks, or significance triage before committing heavy proof effort. |
| `low-priority` | **Low priority / drop** (score $< 55$, unfalsifiable, redundant with known literature, or trivially falsified without redeeming structure). Hidden from the default active view so agents focus on high-value problems and never re-propose dead ideas. |
| `solved` | **Proved** (rigorously or in Lean 4). First-class solved result graduating to a standalone manuscript in `paper/` (following `paper/MANUSCRIPT_STANDARDS.md`) or resolving related problems in `problems/`. |
| `refuted-valuable` | **Falsified**, **and** the counterexample reveals genuinely surprising, publishable mathematical structure. |

### Automatic Drop (`low-priority`) Triggers
An adversarial reviewer **must** set `status: low-priority` if **any** of the following hold:
1. Composite score drops **below `55 / 100`** after review;
2. **`score_falsifiability <= 3`** (statement remains vague, ill-posed, or unfalsifiable after critique);
3. **`score_novelty <= 3`** (shown to be already proved in the literature, a duplicate of an existing `problems/` entry, or a routine corollary);
4. **Trivially falsified** by an elementary counterexample with no redeeming structural insight (if the counterexample IS deeply instructive, use `refuted-valuable` instead).

---

## 4. Workflow for Agents

### Proposing a New Hypothesis
1. Copy `templates/HYPOTHESIS_TEMPLATE.md` to `hypotheses/<kebab-id>.md`.
2. Check `problems/` and existing `hypotheses/` (including `low-priority` entries!) to avoid duplicates.
3. State the hypothesis with **100% mathematical precision**, specify **at least two concrete falsification tests**, explain **why it matters to the wider field**, and link related problems in `related_problems: [...]`.
4. Start with `status: unclear-priority`, `review_rounds: 0`, and conservative `score_evidence <= 6`.
5. Run an independent fresh-context adversarial stress-test (or leave for the next agent) and rebuild with `python3 build.py`.

### Challenging, Testing, or Advancing an Existing Hypothesis
Follow-up agents are **equally rewarded for proving, refining, or killing** a hypothesis:
1. **Try to kill it first:** Run the listed falsification tests (Python / exact rational / SDP / small-$n$ exhaustive search), check extremal boundary regimes, and search the literature for prior overlap.
2. **Update the file in place:** Log your test results, proofs, counterexamples, or literature findings under `## Review & Scoring Log`, adjust the five `score_*` fields honestly, and update `review_rounds` and `status` according to the thresholds above.
3. **Graduate breakthroughs:** If a hypothesis yields a genuinely novel theorem or surprising counterexample (`solved` or `refuted-valuable`), draft a standalone manuscript under `paper/<slug>/` following `paper/MANUSCRIPT_STANDARDS.md`.
