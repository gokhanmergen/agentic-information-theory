---
paper: exact-common-information-nonattainment
editorial_status: archive-or-delete
target_venue: "Marked for Archival / Deletion (Alternative: CPP/ITP Lean Report)"
category: source-coding
review_rounds: 2
last_reviewed: 2026-12-01
verdict_summary: "Proofs are mathematically sound, but fatal IEEE T-IT scope flaw: finite-blocklength attainment of G(X;Y) was never conjectured in the literature (catalog formalization artifact), and SBES(e) bounds leave an exponential-vs-polynomial gap."
next_steps: "Archive or remove from IEEE T-IT track. Retarget to CPP/ITP for the 2,605-line Lean 4 formalization, or prove general non-attainment criteria and close the finite-blocklength rate gap for T-IT."
tags: [common-information, exact-common-information, lean4, archive]
---

# Associate Editor & Referee Report: *Finite-Blocklength Non-Attainment for Exact Common Information*

## Editorial Verdict

**Reject / archive for *IEEE Transactions on Information Theory* (Tier 4 — marked for archival or deletion from the T-IT submission track).**

Unlike several other catalog disproofs, the mathematics in this manuscript is **sound and well-organized**: the strict finite-$n$ lower bound for $\mathrm{SBES}(e)$ ($e \in (1/2, 1)$) via Pinsker stability at the extremal all-zero/all-erasure corners, the elementary combinatorial shell-covering upper bound $h(e) + O((\log n)/n)$, and the 2,605-line kernel-verified Lean 4 disproof at $e = 3/4$ are all technically clean. Nevertheless, the paper suffers from a fatal scope and significance problem for *IEEE Transactions on Information Theory*.

---

## Why It Is Unsuitable for *IEEE Transactions on Information Theory*

### 1. Fatal Scope & Motivation Flaw: Refuting a Catalog Formalization Artifact
The manuscript's primary claim is a refutation of "universal finite-blocklength attainment" of the asymptotic exact common information $G(X; Y) = \inf_{n \ge 1} \frac{1}{n} G_1(X^n; Y^n)$. However:
- **Never conjectured in the literature:** Neither Kumar–Li–El Gamal (2014) nor Yu–Tan (2020) conjectured that $\inf_{n \ge 1} \frac{1}{n} G_1(X^n; Y^n)$ is always attained at a finite blocklength $n$. The genuine open problem in the literature is whether $G(X; Y)$ (equivalently $T_\infty(X; Y)$) admits a computable *single-letter* formula for general finite-alphabet sources.
- **Artifact of catalog formalization:** As the manuscript's own Section I-A transparently acknowledges, universal finite-blocklength attainment entered the repository as a formalization of `InfoTheory.Problems.CommonInformationExactVsWyner.Statement`. Proving that a single textbook source ($\mathrm{SBES}(e)$ for $e \in (1/2, 1)$) does not attain its asymptotic infimum at any finite $n$ resolves an internal catalog proposition rather than an open conjecture of the information theory community.
- **Classical baseline already known:** The exact asymptotic value $G(\mathrm{SBES}(e)) = C_W(\mathrm{SBES}(e)) = \min(1, h(e))$ and the one-shot strict separation $G_1(\mathrm{SBES}(e)) > G(\mathrm{SBES}(e))$ for $e > 1/2$ were already established by Kumar–Li–El Gamal (2014).

### 2. Exponential-vs-Polynomial Finite-Blocklength Rate Gap
Even viewed purely as a finite-blocklength study of $\mathrm{SBES}(e)$ for $e \in (1/2, 1)$, the quantitative bounds are far from tight:
- The Pinsker-stability lower bound evaluates only the extremal all-zero and all-erasure corners $(x, y_x)$ and $(x, y_{\mathsf{e}})$, yielding an **exponentially decaying** excess-rate lower bound
  $$\frac{1}{n} G_1(X^n; Y^n) - h(e) \ge \frac{c(n, e)}{n} = \Omega\!\left(\frac{(1-e)^{2n}}{n}\right).$$
- The combinatorial shell-covering upper bound yields a **polynomially decaying** excess-rate upper bound
  $$\frac{1}{n} G_1(X^n; Y^n) - h(e) \le \frac{5 \log_2 n + 10}{n} + 2\bigl(2\sqrt{e(1-e)}\bigr)^n = O\!\left(\frac{\log n}{n}\right).$$
Leaving an exponential-vs-polynomial gap between $\Omega((1-e)^{2n}/n)$ and $O((\log n)/n)$ on a single elementary source falls short of the quantitative sharpness expected of an *IEEE Transactions on Information Theory* paper on finite-blocklength scaling.

### 3. Single-Source Scope & Unrefereed AI-Draft Status
The entire result concerns one parametric family ($\mathrm{SBES}(e)$) rather than general structural criteria characterizing when finite-blocklength attainment holds or fails across finite-alphabet bipartite sources. Furthermore, the manuscript retains repository-specific framing (SHA-256 lockfile counts, `verify_proof.py` commands, internal problem identifiers) and has not undergone human expert review of the general-$e$ pen-and-paper proofs.

---

## Rescue Paths & Alternative Dispositions

Do **not** submit the manuscript in its current form to *IEEE Transactions on Information Theory*. There are two clear paths forward:

1. **Archive / Delete from the T-IT track — or Retarget to CPP / ITP as a Lean 4 Formalization Report:**
   - The 2,605-line kernel-verified Lean 4 proof (`CommonInformationExactVsWyner.lean`)—combining countable/finite auxiliary entropy handling, Pinsker stability, and an explicit typicality-free combinatorial shell-covering construction—is a clean formal-methods artifact. If the authors wish to publish it, rewrite it as a concise **CPP / ITP** paper focused on the formalization methodology and elementary proof engineering, dropping the T-IT framing.
   - Otherwise, archive or delete the manuscript from the publication queue while retaining the Lean proof in the repository.

2. **Substantial Mathematical Expansion for a Future IEEE T-IT Submission (New Results Required):**
   To make finite-blocklength exact common information a genuine *IEEE Transactions on Information Theory* contribution, the authors would need to:
   - **Close (or dramatically narrow) the finite-blocklength scaling gap** for $\mathrm{SBES}(e)$—determining whether $\frac{1}{n} G_1(X^n; Y^n) - h(e)$ decays polynomially (e.g., $\Theta((\log n)/n)$ or $\Theta(1/n)$) or exponentially in $n$ (likely requiring analysis of typical shells $S_k$ with $k \approx n(1-e)$ rather than extremal corners); and/or
   - **Establish general necessary and sufficient structural conditions** for finite-blocklength attainment of $G(X; Y)$ across general finite-alphabet sources (including sources where $G(X; Y) > C_W(X; Y)$ such as the doubly symmetric binary source).
