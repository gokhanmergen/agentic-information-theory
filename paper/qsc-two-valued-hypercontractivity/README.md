# Two-Valued Extremality for the Hypercontractivity Ribbon of the $m$-ary Symmetric Channel and a Sharp Operator-Norm Dichotomy

Manuscript resolving the catalog-formulated Two-Valued Extremizer Conjecture for the uniform-input $m$-ary symmetric channel $\mathrm{QSC}(m, \alpha)$ formalized in `lean/InfoTheory/Problems/HypercontractivityRibbonDiscrete.lean` (catalog problem `problems/hypercontractivity-ribbon-discrete.md`).

**Plain-language summary:** When a symbol from an alphabet of size $m$ is sent through a noisy channel that either keeps it or replaces it by a uniformly random other symbol, hypercontractivity measures how much the noise smooths out functions of the symbol, and the question is whether checking only functions that take two values is enough to decide when this smoothing inequality holds. While the positive-correlation half ($\lambda \in [0, 1]$) already follows from Wolff (2007, Theorem 3.1), this paper establishes the genuinely new negative-correlation half ($\lambda < 0$) across every alphabet size $m \ge 3$ and uncovers a sharp dichotomy: certified three-valued functions can strictly beat all two-valued functions for the $L^p \to L^q$ operator norm when $\lambda < 0$ and $1 < p < 2 < q$, yet two-valued (and even single-partition) testing still decides the hypercontractivity ribbon. The full theorem across all $\alpha \in [0, 1]$ is kernel-checked in Lean 4; the manuscript was AI-generated (Gemini 4 Neon), independently provenance-audited (Claude Opus 5.5), and is pending independent human expert peer review.

## Provenance and Novelty Boundaries

An independent provenance and faithfulness audit (`attempts/hypercontractivity-ribbon-discrete/2026-11-28-claude-opus-5-5-faithfulness-audit.md`) established the exact relationship to prior work, which is now integrated directly into `main.tex`:

- **Catalog formulation:** The "Two-Valued Extremizer Conjecture for $\mathrm{QSC}(m, \alpha)$" was formulated by this open-problems catalog (not posed in Anantharam–Gohari–Kamath–Nair 2013, `arXiv:1304.6133`, or elsewhere in the published literature).
- **Positive-correlation half ($\alpha \in [0, \frac{m-1}{m}]$, $\lambda \in [0, 1]$) is Wolff (2007):** For $\lambda \in (0, 1]$, $T_\lambda = \lambda I + (1 - \lambda)\mathbb{E}$ coincides with the Potts semigroup at time $t = -\ln \lambda$. Paweł Wolff (*Studia Math.* **180**(3), 219–236, 2007, Theorem 3.1) proved via Rothaus's variational method that supercritical extremizers of $T_\lambda$ on *any* finite probability space take at most two values. Thus the $\lambda \in [0, 1]$ half of Theorems 1 and 2 follows directly from Wolff (2007), which our variational proof independently re-proves and formalizes in Lean 4.
- **Exact $m = 3$, $\lambda \in [0, 1]$ closed form & $m \ge 4$ minimal-atom conjecture (Cao–Fan–Han–Qiu–Wang, Feb 2026, `arXiv:2602.17248`):** Theorem 1.2 of Cao–Fan–Han–Qiu–Wang gives the exact closed-form hypercontractive constant $r_{p,q}(\mathbb{Z}_3)$ for all $1 < p < q$ and $\lambda \in [0, 1]$, and conjectures that the minimal-atom (one-vs-rest) two-point space suffices on general finite probability spaces (and uniform $m \ge 4$). Theorem 5 here proves one-vs-rest sufficiency in the sub-region $1 < p \le 2 \le q$, and a subsequent companion Lean 4 formalization (`lean/InfoTheory/Solutions/HypercontractivityRibbonDiscreteOneCoordinate.lean`, L. MacEachern, Nov 2026) establishes single-coordinate / scalar sufficiency (`ribbon_iff_oneCoordinate`, `ribbon_iff_scalar`) for uniform $\mathrm{QSC}(m, \alpha)$ across all $m \ge 3$, $\alpha \in [0, 1]$, and $1 < p \le q$.
- **Genuine new mathematics in this paper:** (i) the entire **negative-correlation regime** $\alpha \in (\frac{m-1}{m}, 1]$ ($\lambda < 0$), where Wolff's convexity argument breaks down; (ii) the **sharp operator-norm vs. hypercontractivity-ribbon dichotomy** (certified strict 3-valued operator-norm maximizers for $\lambda < 0, 1 < p < 2 < q$ vs. restored two-valued and single-partition sufficiency on the ribbon); (iii) the elementary weighted AM–GM proof of universal self-dual contraction $\|T_{-\mu} f\|_{1+1/\mu} \le \|f\|_{1+\mu}$ at $(1 + \mu, 1 + 1/\mu)$; and (iv) the first kernel-verified Lean 4 formalization of the full theorem across all $\alpha \in [0, 1]$ via the 7-dimensional Carathéodory relaxation $\mathcal{K}_m$.

## Main Results

1. **Theorem 1 (Complete, Lean 4 Kernel-Verified Resolution of `InfoTheory.Problems.HypercontractivityRibbonDiscrete.Statement`):**
   For every alphabet size $m \ge 3$, every crossover probability $\alpha \in [0, 1]$, and all exponents $1 < p \le q$, the forward hypercontractivity ribbon membership $(p, q) \in \mathcal{R}(\mathrm{QSC}(m, \alpha))$ (both the functional inequality $\|T_\lambda f\|_q \le \|f\|_p$ and Nair's KL-divergence characterization) holds if and only if the bilinear hypercontractivity inequality holds for all two-valued nonnegative functions $f, g : [m] \to \mathbb{R}_{\ge 0}$.
   In the negative-correlation quadrant $\lambda = -\mu \in [-\frac{1}{m-1}, 0)$ with $1 < p < 2 < q$, ribbon membership reduces even further to a **single** extremal two-valued partition ($k = m - 1$ for $1 < p < 1 + \mu, q > 2$; $k = 1$ for $1 + \mu \le p < 2, q > 1 + 1/\mu$).
   **Machine verification:** Formally proved in `lean/InfoTheory/Solutions/HypercontractivityRibbonDiscrete.lean` ($4{,}316$ lines, Lean `v4.36.0` + Mathlib) and certified via `python3 scripts/verify_proof.py --verify hypercontractivity-ribbon-discrete --check-lock` (`leanchecker` + `CheckSolution.lean` at `trustLevel := 0`, standard axioms only: `propext`, `Quot.sound`, `Classical.choice`). The formal proof eliminates all measure theory by replacing $\mathcal{D}_m$ with a compact $7$-dimensional Carathéodory mixture space $\mathcal{K}_m$ (`Mix3`, `Km`, `caratheodory_reduce_3`).

2. **Theorem 2 (Operator-Norm Two-Valued Extremality Outside $\{\lambda < 0,\; 1 < p < 2 < q\}$; Case (i) cf. Wolff 2007):**
   Whenever $\lambda \in [0, 1]$ (all $1 < p \le q$, recovering Wolff 2007, Thm. 3.1 on the uniform space) or $\lambda \in [-\frac{1}{m-1}, 0)$ with either $p \ge 2$ or $q \le 2$, the $L^p \to L^q$ operator norm $\|T_\lambda\|_{p \to q}$ is attained by two-valued functions; moreover, for $\alpha \notin \{0, \frac{m-1}{m}\}$ and $p < q$, **every** global maximizer is strictly positive and two-valued.

3. **Theorem 3 (Three-Valued Structure and Certified Operator-Norm Failure for $\lambda < 0,\; 1 < p < 2 < q$):**
   In the exact remaining quadrant $\lambda = -\mu < 0, 1 < p < 2 < q$, every global maximizer of $\|T_{-\mu} f\|_q / \|f\|_p$ is strictly positive and takes at most three distinct values $0 < x_1 < x_2 < x_3$, with the middle value $x_2$ having multiplicity at most $1$. Strict three-valued operator-norm maximizers exist both at $\alpha = 1$ (Case A: $m = 3, \lambda = -1/2, p = 29/20, q = 161/50$) and for strictly positive channels (Case B: $m = 3, \alpha = 14/15, \lambda = -2/5, p = 53/40, q = 2041/500$), certified via 50-digit outward-rounded interval arithmetic.

4. **Theorem 4 (Universal Self-Dual Hypercontractivity at $(1 + \mu, 1 + 1/\mu)$):**
   For every $m \ge 3$ and $\mu \in (0, \frac{1}{m-1}]$, $\|T_{-\mu} f\|_{1+1/\mu} \le \|f\|_{1+\mu}$ holds unconditionally for all $f \ge 0$, proved via weighted AM–GM. The pair $(1 + \mu, 1 + 1/\mu)$ is the unique self-dual point on the spectral line $(q - 1)\mu^2 = p - 1$, certifying the entire rectangle $p \ge 1 + \mu, q \le 1 + 1/\mu$.

5. **Theorem 5 & Corollary 1 (Single-Partition Sufficiency for Positive Correlation in $1 < p \le 2 \le q$ & Computable Ribbon):**
   For $\lambda \in (0, 1)$ and $1 < p \le 2 \le q$, testing only the one-vs-rest partition $k = m - 1$ suffices to certify $(p, q) \in \mathcal{R}(\mathrm{QSC}(m, \alpha))$ (partially addressing the minimal-atom conjecture of Cao–Fan–Han–Qiu–Wang 2026). Across all $m \ge 3$ and $\alpha \in [0, 1]$, membership in $\mathcal{R}(\mathrm{QSC}(m, \alpha))$ reduces to a 1-dimensional supremum over $t \in [0, 1]$.

## AI-Use Disclosure and Audit Status

- **Initial generation:** Proofs, 50-digit interval-arithmetic certification code (`attempts/hypercontractivity-ribbon-discrete/code/certify_results.py`), and the Lean 4 proof module (`lean/InfoTheory/Solutions/HypercontractivityRibbonDiscrete.lean`) were initially generated by **Gemini 4 Neon** (Google).
- **Formal verification:** Theorem 1 (`HypercontractivityRibbonDiscrete.Statement`) is **kernel-verified in Lean 4** (`trustLevel := 0`, `leanchecker`, standard axioms `propext`, `Quot.sound`, `Classical.choice` only).
- **Independent AI provenance & mathematical audits:** An initial AI referee pass verified the interval enclosures using a dependency-free affine form and strengthened Theorem 2 (Case (iii)) and Theorem 3(a). An independent provenance and faithfulness audit by **Claude Opus 5.5** (`attempts/hypercontractivity-ribbon-discrete/2026-11-28-claude-opus-5-5-faithfulness-audit.md`) verified the encoding faithfulness, identified Wolff (2007) and Cao–Fan–Han–Qiu–Wang (2026) as prior art, and confirmed the novelty of the negative-correlation results.
- **Human review status:** **Pending independent human expert peer review.** No independent human mathematical refereeing has yet been completed.

## Building and Reproducing

Compile the manuscript from this directory:

```bash
/opt/homebrew/bin/tectonic main.tex
```

Certify the Lean 4 proof and frozen statement lock from the repository root:

```bash
python3 scripts/verify_proof.py --verify hypercontractivity-ribbon-discrete --check-lock
```

Re-run the 50-digit interval-arithmetic certification and numerical verification script from the repository root:

```bash
.venv/bin/python3 attempts/hypercontractivity-ribbon-discrete/code/certify_results.py
```

## Scope and Limitations

- **Resolves (kernel-verified in Lean 4):** The catalog-formulated conjecture `InfoTheory.Problems.HypercontractivityRibbonDiscrete.Statement` for $\mathrm{QSC}(m, \alpha)$ across all $m \ge 3$, $\alpha \in [0, 1]$, and $1 < p \le q$ (recovering Wolff 2007 for $\lambda \in [0, 1]$ and establishing the new $\lambda < 0$ regime).
- **Remains open:** Tractable characterization of $\mathcal{R}(P_{XY})$ for general *asymmetric* discrete bipartite sources, explicit closed-form ribbons for $\mathrm{QSC}(m, \alpha)$ with $m \ge 4$, and the non-uniform minimal-atom conjecture of Cao–Fan–Han–Qiu–Wang (2026) (the uniform-measure one-coordinate reduction across all $m \ge 3$, $\alpha \in [0, 1]$, and $1 < p \le q$ was subsequently formalized in `lean/InfoTheory/Solutions/HypercontractivityRibbonDiscreteOneCoordinate.lean`).
