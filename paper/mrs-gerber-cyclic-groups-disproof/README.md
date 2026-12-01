# Disproof of the Generalized Mrs. Gerber's Lemma Conjecture for Composite Cyclic Groups

This directory contains a self-contained *IEEE Transactions on Information Theory* manuscript disproving the Generalized Mrs. Gerber's Lemma Conjecture for general cyclic groups (`problems/mrs-gerber-general.md`, formalized in `lean/InfoTheory/Problems/MrsGerberGeneral.lean`). Theorem 1 (the explicit $\mathbb{Z}/6\mathbb{Z}$ disproof) is **formally machine-verified in Lean 4 + Mathlib** (`lean/InfoTheory/Solutions/MrsGerberGeneral.lean`, 2,008 lines).

**Plain-language summary:** Mrs. Gerber's Lemma describes how little the randomness (entropy) of a sum of two independent random quantities can be, given how random each one is, and a 2014 conjecture of Jog and Anantharam predicted that this trade-off is always convex on any finite abelian group. This paper shows the conjecture is false on cyclic groups such as the integers mod 6, 10, 12 and 15, because these groups contain two subgroups, neither inside the other, that offer competing ways to keep the sum's entropy low. The mod-6 counterexample is proved by hand and also checked by the Lean 4 proof assistant; the general result for other composite cyclic groups is a hand proof that has not been machine-checked or peer reviewed, and the plotted numerical profiles are illustrations only. The case of prime-power cyclic groups such as the integers mod 3 remains open.

## Main Results

1. **Theorem 1 (Elementary Analytic & Lean 4-Verified Disproof on $\mathbb{Z}/6\mathbb{Z}$):** A completely self-contained, zero-computer-assistance proof that at $v = \log_2 3 - \frac{1}{100}$, $u_1 = 1$, $u_2 = \log_2 3$, and $\lambda = \frac{1/100}{\log_2 3 - 1}$,
   $$f_6(\lambda u_1 + (1-\lambda)u_2, v) \ge \log_2 3 - \frac{9}{8\ln 2}\varepsilon^2 > \log_2 3 - \frac{1}{\log_2 3 - 1}\varepsilon^2 \ge \lambda f_6(1, v) + (1-\lambda) f_6(\log_2 3, v),$$
   refuting convexity under both the inequality-constrained ($\inf_{H \ge}$) and equality-constrained ($\min_{H =}$) definitions. Formally certified in Lean 4 (`v4.36.0`) + Mathlib as `theorem InfoTheory.Solutions.MrsGerberGeneral.disproof : ¬ InfoTheory.Problems.MrsGerberGeneral.Statement` (`trustLevel := 0`, `leanchecker` kernel replay, standard axioms `propext`, `Quot.sound`, `Classical.choice` only).
2. **Theorem 2 & Corollary 1 (General Composite Cyclic Groups):** Exact second-order characterization
   $$\lim_{\varepsilon \to 0^+} \frac{\log_2 d - f_q(\log_2 d - \varepsilon, \log_2 d - \varepsilon)}{\varepsilon^2} = c(d) := \begin{cases} \ln 2 & (d \text{ odd}), \\ 2\ln 2 & (d \text{ even}), \end{cases}$$
   for every divisor $d \mid q$ ($d \ge 2$). Consequently, $u \mapsto f_q(u, v)$ is strictly non-convex whenever $\mathbb{Z}/q\mathbb{Z}$ admits two divisors $2 \le d_1 < d_2$ with $d_2/d_1 < e$ ($d_2$ odd) or $d_2/d_1 < \sqrt{e}$ ($d_2$ even) — covering $\mathbb{Z}/6\mathbb{Z}$, $\mathbb{Z}/10\mathbb{Z}$, $\mathbb{Z}/12\mathbb{Z}$, $\mathbb{Z}/15\mathbb{Z}$, and an infinite family of positive natural density.
3. **Surviving Open Problem:** The obstruction arises from incomparable proper subgroups. Prime-power cyclic groups $\mathbb{Z}/p^k\mathbb{Z}$ have totally ordered subgroup lattices; convexity for odd prime powers (beginning with $\mathbb{Z}/3\mathbb{Z}$) remains open.

## Files

- `main.tex`: Publication-grade IEEEtran manuscript with complete proofs, TikZ/pgfplots phase-transition figure, composite-group comparison table, and Lean 4 formalization & correspondence section (Section VI, Table III), notation table (Table I), and table of contents.
- `references.bib`: Verified BibTeX bibliography (including Lean 4 and Mathlib references).
- `main.pdf`: Compiled PDF output.

## Build & Verification

Compile the manuscript:
```bash
cd paper/mrs-gerber-cyclic-groups-disproof
tectonic -X compile main.tex
```

Certify the Lean 4 formal disproof (kernel replay at `trustLevel := 0` + frozen-statement hash check):
```bash
python3 scripts/verify_proof.py --verify mrs-gerber-general
python3 scripts/verify_proof.py --check-lock
```

Run the independent Python verification and numerical profile script:
```bash
.venv/bin/python3 attempts/mrs-gerber-general/code/verify_disproof.py
```
