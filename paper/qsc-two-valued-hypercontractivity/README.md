# Two-Valued Extremality for the Hypercontractivity Ribbon of the $m$-ary Symmetric Channel and a Sharp Operator-Norm Dichotomy

Manuscript resolving the Two-Valued Extremizer Conjecture for the uniform-input $m$-ary symmetric channel $\mathrm{QSC}(m, \alpha)$ formalized in `lean/InfoTheory/Problems/HypercontractivityRibbonDiscrete.lean` (catalog problem `problems/hypercontractivity-ribbon-discrete.md`).

**Plain-language summary:** When a symbol from an alphabet of size m is sent through a noisy channel that either keeps it or replaces it by a uniformly random other symbol, hypercontractivity measures how much the noise smooths out functions of the symbol, and the question is whether checking only functions that take two values is enough to decide when this smoothing inequality holds. The paper shows that it is enough for every alphabet size of at least 3 and every noise level, even though two-valued functions are not always the worst case for the closely related operator-norm problem, where certified three-valued examples exist. The main theorem is kernel-checked in Lean 4; the manuscript itself is AI-generated and unrefereed, and an audit note below records that the positive-correlation half follows from earlier work of Wolff (2007).

## Main Results

1. **Theorem 1 (Complete, Lean 4 Kernel-Verified Resolution of `InfoTheory.Problems.HypercontractivityRibbonDiscrete.Statement`):**
   For every alphabet size $m \ge 3$, every crossover probability $\alpha \in [0, 1]$, and all exponents $1 < p \le q$, the forward hypercontractivity ribbon membership $(p, q) \in \mathcal{R}(\mathrm{QSC}(m, \alpha))$ (both the functional inequality $\|T_\lambda f\|_q \le \|f\|_p$ and Nair's KL-divergence characterization) holds if and only if the bilinear hypercontractivity inequality holds for all two-valued nonnegative functions $f, g : [m] \to \mathbb{R}_{\ge 0}$.
   In the negative-correlation quadrant $\lambda = -\mu \in [-\frac{1}{m-1}, 0)$ with $1 < p < 2 < q$, ribbon membership reduces even further to a **single** extremal two-valued partition ($k = m - 1$ for $1 < p < 1 + \mu, q > 2$; $k = 1$ for $1 + \mu \le p < 2, q > 1 + 1/\mu$).
   **Machine verification:** Formally proved in `lean/InfoTheory/Solutions/HypercontractivityRibbonDiscrete.lean` ($4{,}316$ lines, Lean `v4.36.0` + Mathlib) and certified via `python3 scripts/verify_proof.py --verify hypercontractivity-ribbon-discrete` and `--check-lock` (`leanchecker` + `CheckSolution.lean` at `trustLevel := 0`, standard axioms only: `propext`, `Quot.sound`, `Classical.choice`). The formal proof eliminates all measure theory by replacing $\mathcal{D}_m$ with a compact $7$-dimensional Carathéodory mixture space $\mathcal{K}_m$ (`Mix3`, `Km`, `caratheodory_reduce_3`).

2. **Theorem 2 (Operator-Norm Two-Valued Extremality Outside $\{\lambda < 0,\; 1 < p < 2 < q\}$):**
   Whenever $\lambda \in [0, 1]$ (all $1 < p \le q$) or $\lambda \in [-\frac{1}{m-1}, 0)$ with either $p \ge 2$ or $q \le 2$, the $L^p \to L^q$ operator norm $\|T_\lambda\|_{p \to q}$ is attained by two-valued functions; moreover, for $\alpha \notin \{0, \frac{m-1}{m}\}$ and $p < q$, **every** global maximizer is strictly positive and two-valued.

3. **Theorem 3 (Three-Valued Structure and Certified Operator-Norm Failure for $\lambda < 0,\; 1 < p < 2 < q$):**
   In the exact remaining quadrant $\lambda = -\mu < 0, 1 < p < 2 < q$, every global maximizer of $\|T_{-\mu} f\|_q / \|f\|_p$ is strictly positive and takes at most three distinct values $0 < x_1 < x_2 < x_3$, with the middle value $x_2$ having multiplicity at most $1$. Strict three-valued operator-norm maximizers exist both at $\alpha = 1$ (Case A: $m = 3, \lambda = -1/2, p = 29/20, q = 161/50$) and for strictly positive channels (Case B: $m = 3, \alpha = 14/15, \lambda = -2/5, p = 53/40, q = 2041/500$), certified via 50-digit outward-rounded interval arithmetic.

4. **Theorem 4 (Universal Self-Dual Hypercontractivity at $(1 + \mu, 1 + 1/\mu)$):**
   For every $m \ge 3$ and $\mu \in (0, \frac{1}{m-1}]$, $\|T_{-\mu} f\|_{1+1/\mu} \le \|f\|_{1+\mu}$ holds unconditionally for all $f \ge 0$, proved via weighted AM–GM. The pair $(1 + \mu, 1 + 1/\mu)$ is the unique self-dual point on the spectral line $(q - 1)\mu^2 = p - 1$, certifying the entire rectangle $p \ge 1 + \mu, q \le 1 + 1/\mu$.

5. **Theorem 5 & Corollary 1 (Single-Partition Sufficiency for Positive Correlation & Computable Ribbon):**
   For $\lambda \in (0, 1)$ and $1 < p \le 2 \le q$, testing only $k = m - 1$ suffices to certify $(p, q) \in \mathcal{R}(\mathrm{QSC}(m, \alpha))$. Across all $m \ge 3$ and $\alpha \in [0, 1]$, membership in $\mathcal{R}(\mathrm{QSC}(m, \alpha))$ reduces to a 1-dimensional supremum over $t \in [0, 1]$.

## Adversarial Referee Audit Summary

An independent line-by-line audit of `attempts/hypercontractivity-ribbon-discrete/2026-11-27-gemini-4-neon.md` and `attempts/hypercontractivity-ribbon-discrete/code/certify_results.py` against `lean/InfoTheory/Problems/HypercontractivityRibbonDiscrete.lean` confirmed that **all mathematical claims, boundary cases (including $\alpha \in \{0, 1\}$, `AbsCont Q P`, and $b^* \in \{1, m\}$), measure-theoretic compactness arguments, $[0, 1]$-concavity derivations, and 50-digit interval-arithmetic certifications are valid and match the exact Lean 4 formalization**. The audit incorporated four refinements into this manuscript:

1. **Strengthened Theorem 2 (Case (iii)):** Extended the "every global maximizer is strictly positive and two-valued" conclusion to the negative-correlation regime $1 < p < q \le 2$ via a 3-line Hölder duality pullback $g = (T_\lambda f)^{q-1}$.
2. **Strengthened Theorem 3(a):** Proved strict derivative signs $h'(x_1) > 0, h'(x_2) < 0, h'(x_3) > 0$ whenever three distinct roots exist (ruling out $h(r_1) = c_2$ and $h(r_2) = c_2$).
3. **Independent dependency-free interval verification:** Re-certified both Case A and Case B using the dependency-free nonnegative affine form of $(T_\lambda f)_i(t)$, matching the certified bounds to 15+ digits with fewer interval boxes ($18{,}052$ and $3{,}976$).
4. **Bibliography verification:** Corrected the arXiv identifier of Anantharam–Gohari–Kamath–Nair (2013) from `arXiv:1304.2333` to the verified `arXiv:1304.6133`.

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

## Audit note (2026-11-28)

An independent provenance audit
(`attempts/hypercontractivity-ribbon-discrete/2026-11-28-claude-opus-5-5-faithfulness-audit.md`)
found the following:
- **The two-valued conjecture was posed by the catalog, not the literature.** We found it stated
  nowhere else.
- **The positive-correlation half ($\alpha \le \frac{m-1}{m}$, $\lambda \in [0,1]$) of Theorem 1
  and Theorem 2 is already known.** It follows from Wolff (*Studia Math.* 180, 2007, Thm 3.1),
  whose proof shows that supercritical extremizers of $\lambda I + (1-\lambda)\mathbb{E}$ are
  two-valued on any finite probability space.
- **The Related-work paragraph of `main.tex` should be corrected.** It describes Wolff as giving
  constants "up to universal factors" and calls the earlier results "continuous-time". For
  $\lambda \in (0,1]$, $T_\lambda$ *is* the Potts semigroup at time $-\ln\lambda$.
- **The $m = 3$, $\lambda \ge 0$ ribbon is known in closed form** (Cao–Fan–Han–Qiu–Wang,
  arXiv:2602.17248, 2026).
- **What remains new:** the negative-correlation half ($\lambda < 0$), the AM–GM self-dual point,
  and the dichotomy between operator-norm and ribbon-level extremizers.

## Scope and Limitations

- **Resolves (kernel-verified in Lean 4):** The formalized conjecture `InfoTheory.Problems.HypercontractivityRibbonDiscrete.Statement` for $\mathrm{QSC}(m, \alpha)$ across all $m \ge 3$, $\alpha \in [0, 1]$, and $1 < p \le q$.
- **Remains open:** Tractable characterization of $\mathcal{R}(P_{XY})$ for general *asymmetric* discrete bipartite sources and global single-partition sufficiency in the remaining sub-regimes ($p > 2$ or $q < 2$). Formalizing the companion results beyond `Statement` (full operator-norm maximizer uniqueness for $\|T_\lambda\|_{p\to q} > 1$, positive-correlation single-partition sufficiency, and formal interval verification of the 3-valued witnesses) is straightforward future work.
