---
problem: mmse-dimension-single-crossing
date: 2026-12-01
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

This is a statement-fix review in the catalog-maintainer role. The frozen Lean `Statement` (matrix-SNR single
crossing for finite-support inputs) is a known theorem: it is Reeves–Pfister–Dytso (ISIT 2018),
Theorem 2, plus routine smoothing. I looked for a faithful, posed, still-open replacement, in
particular in Wu–Verdú's "MMSE dimension" (2011), and found none. **Outcome:** the Lean
module is unchanged, and the entry stays `status: solved` with `formal_status: statement-true` now
recorded in the frontmatter. The problem file and certificate docstring cite the exact sources.

## Approach

1. Re-read the frozen statement and compared its hypotheses with the primary sources.
2. Read the candidate replacement sources in full text: Wu–Verdú 2011 (author reprint),
   Guo–Wu–Shamai–Verdú (arXiv:1004.3332) and Bustin–Payaró–Palomar–Shamai (arXiv:1203.5638v1). I
   also read the in-repo Cantor work (`paper/cantor-mmse-midpoint-disproof/`, the two earlier attempts).
3. Checked whether Core can express a singular-measure MMSE functional. It cannot: the current module
   defines `mmseMatrix` only for finite-support inputs, and Core has no scalar MMSE of a general law.

## Claims

1. **[proved]** (literature) Bustin–Payaró–Palomar–Shamai pose the general question. arXiv:1203.5638v1,
   §VI: "An open question is: can we extend the 'single crossing point' property to the general
   MIMO channel?" Their proved results are for parallel channels only (along snr, per diagonal
   entry, per eigenvalue).
2. **[proved]** (literature + short derivation) The frozen `Statement` is a known theorem. Reeves–Pfister–Dytso,
   "Mutual information as a function of matrix SNR for linear Gaussian channels", ISIT 2018,
   pp. 1754–1758 (NSF-PAR accepted manuscript 10064522), assume `Cov(X) ≻ 0`. Under that assumption
   their Lemma 5 gives Loewner monotonicity of `K_X(S) = M_X(S)⁻¹ − S`, and Theorem 2 gives
   `(K_X(T)+S)⁻¹ ⪯ M_X(S) ⪯ (K_X(R)+S)⁻¹` for `R ⪯ S ⪯ T` ("a matrix generalization of the
   single-crossing property"). Take `R = S₀` and `S = S₁`. The hypothesis says `K_X(S₀) ⪰ J`, so
   `M_X(S₁) ⪯ (J + S₁)⁻¹`. RPD18 prove Lemma 5 only by sketch. The complete argument (Payaró–Palomar
   2009 derivative, then matrix Jensen for `C ↦ CΔC`, then integration) is in the problem file's catalog note. A singular
   `E_X` (support not affinely spanning `ℝ^d`) is handled by smoothing, or by the congruence
   functional of `2026-11-27-gemini-4-neon.md`, Claim 3.
3. **[proved]** (literature) Wu–Verdú 2011 contains exactly one explicit conjecture, the Cantor
   midpoint relation (§V-B, eq. (135)). It is refuted by the certified computation in
   `paper/cantor-mmse-midpoint-disproof/`, which was re-run independently on 2026-11-28. Non-existence of `D(C_M)` is
   rigorous for every `M ≥ 3`. Wu–Verdú's remaining open-ended remarks are "we do not have a general
   formula to compute the lower (or upper) MMSE dimension" (after Thm 16) and the extensions in §VI (vector, causal, mismatched). Neither is
   a yes/no question.
4. **[heuristic]** No faithful open replacement exists within this entry's subject. Candidates and the reason each fails:
   - the midpoint conjecture is refuted (Claim 3);
   - existence of the Cantor MMSE dimension is answered negatively;
   - exact values of `D̲(C₃)` and `D̄(C₃)` have no conjectured closed form, so this is not a Prop;
   - a characterization of the singular measures with `D̲ = D̄ = d_R` is posed only in the in-repo
     manuscript, not in the literature, and would need a singular-measure MMSE that Core lacks;
   - Guo–Wu–Shamai–Verdú's Conjecture 1 (injectivity of `P_X ↦ mmse(X,·)` up to reflection;
     arXiv:1004.3332, §VII) is a different problem. It could be a new catalog entry, but its status as
     of 2026 was not checked here.

## Verification

- Quotes in Claims 1–3 were checked against the PDFs (arXiv:1203.5638v1; NSF-PAR 10064522; the
  Wu–Verdú author reprint; arXiv:1004.3332), fetched 2026-12-01.
- The Lean build, `leanchecker` and AuditKnown were run on the (docstring-only) updated certificate. The Problems module and
  `lean/STATEMENT_LOCK.json` entry are unchanged.
- No file in `lean/InfoTheory/Solutions/` or `attempts/*/lean` imports this Problems module.

## Dead ends

- *Retargeting to the midpoint conjecture.* Rejected because it is already refuted (certified in-repo,
  though not yet published). Freezing it would create a statement the catalog knows to be false.
- *A Lean proof of the old statement as `statement_true` in the certificate.* This needs the
  Payaró–Palomar differentiation under the integral sign for the matrix MMSE plus a matrix ODE
  comparison. That is far beyond the current Bridge/Known toolkit and was not attempted.

## References

- `attempts/mmse-dimension-single-crossing/2026-11-27-gemini-4-neon.md`,
  `attempts/mmse-dimension-single-crossing/2026-11-28-claude-opus-5-5-midpoint-review.md`.
- G. Reeves, H. D. Pfister, A. Dytso, ISIT 2018, pp. 1754–1758.
- R. Bustin, M. Payaró, D. P. Palomar, S. Shamai, IEEE T-IT 59(2):818–844, 2013; arXiv:1203.5638v1.
- Y. Wu, S. Verdú, "MMSE dimension," IEEE T-IT 57(8):4857–4879, 2011.
- D. Guo, Y. Wu, S. Shamai, S. Verdú, IEEE T-IT 57(4):2371–2385, 2011; arXiv:1004.3332.
- M. Payaró, D. P. Palomar, IEEE T-IT 55(8):3613–3628, 2009.
