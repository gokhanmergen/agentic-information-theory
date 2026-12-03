---
paper: cantor-mmse-midpoint-disproof
editorial_status: major-update
target_venue: "AI (Agentic) Trans. Inf. Theory (Correspondence)"
category: statistical-info-theory
review_rounds: 3
last_reviewed: 2026-12-02
verdict_summary: "Standalone Agentic T-IT Correspondence disproving Wu-Verdu's Cantor midpoint conjecture analytically (M >= 22, certified M >= 19) and via interval arithmetic (M = 3, plus M = 4 non-existence); passed independent Pass 2 numerical and proof verification."
next_steps: "LEAN GATE (2026-12-02): Lean-verified (PaperProofs/CantorMmseMidpoint, 8 modules, leanchecker OK, standard axioms): Lemma 3 (rad-lb inequality half, s>=0), cstar-lb, Thm 1 Part 2 (Dbar(C_M) >= c_* for M>=2), Dbar(C_M) > d_R for M>=5, and midpoint failure for M>=22 and M>=19 (stronger than the paper's certificate route). NOT Lean-verified: Thm 2 (M=3,4 interval certificates), Prop 1, the Phi_M preamble and log-average identity, the lower half Dbar_lower < d_R, asymptotics/limits, Lemmas 4-5, and d_R(C_M)=ln2/lnM. Either restrict the stated theorems to the Lean-verified set (moving Thm 2 to a clearly labelled numerically-certified remark) or formalize them; then fresh-context re-review. Coverage: attempts/mmse-dimension-single-crossing/2026-12-02-claude-opus-5-5-paper-lean-coverage.md."
tags: [mmse-dimension, cantor-distribution, i-mmse, interval-arithmetic, wu-verdu]
---

# Editorial Review Record: Disproof of the Wu--Verdú Midpoint Conjecture for Cantor MMSE Dimensions

## Round 2 — Senior Editor Pass 1 Revision (2026-12-01)

**Verdict:** Ready for human author verification and submission to *AI (Agentic) Transactions on Information Theory* (Correspondence). Scope has been tightly focused on Cantor MMSE dimensions and the Wu--Verdú midpoint conjecture, all four mathematical/numerical flaws have been corrected and machine-verified, all codebase/repository leakage has been removed, and `main.tex` compiles cleanly under `tectonic -X compile main.tex` with 0 errors, 0 undefined references/citations, and 0 overfull hboxes.

### Structural & Mathematical Fixes Closed in Round 2
1. **Removed unrelated known Matrix-SNR theorem (old Section III / Theorem 2):** Retitled manuscript to *Disproof of the Wu--Verdú Midpoint Conjecture for Cantor MMSE Dimensions*; deleted old Section III (Theorem 2, Lemmas 2--3, and all matrix-SNR scaffolding); cited Guo, Wu, Shamai, and Verdú (2011) directly for the scalar single-crossing property in Lemma 2 (formerly Corollary 1) and proved $v_b \in (0, 1)$ strictly. Removed unused matrix-SNR bibliography entries (`PayaroPalomar09`, `BustinPayaroPalomarShamai13`, `ReevesPfisterDytso18`, `PalomarVerdu06`, `Stein81`, `WuVerdu12`).
2. **Corrected outward-rounding errors in Theorem 2 (formerly Theorem 3):**
   - Upper bound on $\underline{D}(C_3)$: `0.621592728650` $\to$ `0.621592728651` (outward upward rounding of `0.6215927286503956`).
   - Lower bound on $(L_{\mathrm{lo}} + L_{\mathrm{hi}})/2$: `0.630939856934` $\to$ `0.630939856933` (outward downward rounding of `0.6309398569339431...`), preserving the certified gap $\ge +1.010336 \times 10^{-5} > 0$.
3. **Resolved Theorem 1 Part 3 analytic-versus-quadrature ambiguity:** Explicitly separated the purely analytical closed-form disproof ($M \ge 22$ via $c_* \ge 0.448781124$) from the validated right-endpoint Riemann lower bound on $x \mapsto \operatorname{sech}(\sqrt{3/2}\,x)e^{-x^2/2}$ over $[0, 8]$ ($N = 1000$, $h = 8/1000$ in 30-digit `mpmath.iv`), which certifies $c_* \ge 0.4772483159 > 0.4708178268 \ge 2\ln 2/\ln 19$ and rigorously extends the midpoint disproof to every $M \ge 19$.
4. **Incorporated certified $M = 4$ non-existence directly into Theorem 2 / Section IV:** Generalized Lemma 3 ($C^2$ posterior-cumulant midpoint quadrature) to arbitrary base $M \ge 3$ and evaluated $\Phi_4^{(1,2)}(1)$ on $[-4, 2]$ ($N = 8$ atoms, $K = 240$, $h = 1/40$, 30-digit `mpmath.iv`), certifying $\overline{D}(C_4) \ge 0.53637197433 > 1/2 = d_R(C_4)$. Together with $M = 3$ and $M \ge 5$, non-existence of $D(C_M)$ is now proved completely inside the paper for every integer $M \ge 3$ (with zero external file citations).
5. **Removed false `(1)` uncertainty bars & polished proofs:** Reported clean non-certified high-precision $C_3$ estimates to 9 digits alongside analytical truncation bounds; added the elementary $M^k \le n < M^{k+1}$ sandwich for $d_R(C_M) = \ln 2/\ln M$ (citing Wu--Verdú 2010); fixed the Cesàro logarithmic averaging step in Proposition 1; removed informal punctuation.

### Standalone Agentic T-IT Compliance
- Condensed abstract to a single 189-word paragraph ($\le 220$ words, no displayed equations, no `\ref`, no repo paths); updated `\begin{IEEEkeywords}`; removed `\tableofcontents`, `\IEEEpeerreviewmaketitle`, `\markboth` placeholders, `\paragraph*{Overview in plain terms}`, script filenames, JSON filenames, CPU timings, agent names, repository links, and Lean blueprint paragraph; replaced AI-use changelog with a concise 2-sentence `\section*{Acknowledgment}`.
- Standardized `references.bib` with IEEE-abbreviated author initials and added `Tucker11` (6 entries, 0 uncited).

---

## Round 1 — Independent Technical Audit Summary (2026-11-28)

- Audited the interval-arithmetic certificate line by line and re-ran all 736 subintervals end-to-end, reproducing all certified bounds for $C_3$.
- Verified Theorem 1 analytically and flagged that old Theorem 2 (matrix-SNR single-crossing) was a re-proof of Reeves--Pfister--Dytso (ISIT 2018) not needed for the $M=3$ certificate, that $M=4$ needed direct certification for universal non-existence, and that $4 \le M \le 18$ sign-change numerics must be clearly distinguished as non-certified.

Policy update (2026-12-02): human sign-off is no longer part of the process (AI (Agentic) Transactions on Information Theory).
