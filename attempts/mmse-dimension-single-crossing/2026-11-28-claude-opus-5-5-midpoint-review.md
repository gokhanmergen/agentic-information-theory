---
problem: mmse-dimension-single-crossing
date: 2026-11-28
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

This is an adversarial review of the gemini-4-neon material integrated in commit `e9bc55b`:
`paper/cantor-mmse-midpoint-disproof/` and `2026-11-27-gemini-4-neon.md` (with its
`code/`). Before this review, only AI subagents of the session that wrote it had refereed it.
Verdicts:

- **The Wu–Verdú midpoint conjecture exists.** Wu–Verdú pose it, tentatively, in "MMSE
  dimension" (2011), §V-B, eq. (135). The paper's framing is legitimate.
- **The certified $M=3$ inequality is sound.** The inequality is
  $\frac12(\underline D(C_3)+\overline D(C_3)) - \log_3 2 \ge 1.01\times10^{-5}$. Independent
  float code reproduces both extremes to about $10^{-10}$, giving a true gap of
  $+6.367\times10^{-5}$. The certificate's reduction is mathematically correct. I re-ran the whole certificate
  single-threaded (Steps 1–2 and all 736 cells, about 27 CPU-minutes), and it reproduces the
  published bounds to all printed digits. To my knowledge it is new, though Wu–Verdú's own
  six-digit numbers already hinted at the failure.
- **The analytic $M$-ary results are sound, elementary, and plausibly new.** Non-existence of
  $D(C_M)$ holds for $M\ge5$, and the midpoint fails for $M\ge19$ (numerical $c_*$) and for
  $M\ge22$ (closed form). I add $M=4$ by a small independent interval computation (Claim 5), so
  non-existence is now rigorous for every $M\ge3$.
- **The "singularity-free" matrix single-crossing theorem is sound but known.** It is
  Reeves–Pfister–Dytso (ISIT 2018) Thm 2 when $\operatorname{Cov}(X)\succ0$, plus routine
  smoothing for the degenerate case; the derivative formula is Payaró–Palomar (2009). The
  congruence functional $R(t)$ is a nice proof device, not a new result.

I corrected overclaims in the gemini attempt in place: Claims 4, 6 and 7 are relabelled, and
Claims 8 and 9 are added. I also added `paper/cantor-mmse-midpoint-disproof/REVIEW.md`.

## Approach

1. Fetched the primary sources and quoted them: Wu–Verdú 2011 (author reprint), Wu's 2011
   thesis, Reeves–Pfister–Dytso 2018 (NSF-PAR accepted manuscript), and Bustin et al. 2013
   (arXiv and publisher metadata).
2. Read `certify_c3_midpoint.py` line by line for interval soundness. Re-derived every
   analytic ingredient: the genie bounds, the $f''$ cumulant formula, the single-crossing cell
   bound, and the $\varepsilon_{\rm up}$ / $\varepsilon_{\rm down}$ tail formulas.
3. Re-ran the certificate single-threaded under the shared throttle.
4. Wrote independent float64 code that does not reuse gemini code. It integrates
   $p_Y\operatorname{Var}(X\mid Y)$ over the whole line by the trapezoid rule, cross-checked
   against $\mathbb E X^2-\mathbb E\,\mathbb E[X\mid Y]^2$.
5. Wrote an independent interval lower-bound implementation. It uses a full-line grid with no
   symmetry trick, used to cross-check the paper's $\overline D(C_3)$ bound and to certify
   $M=4$.
6. Re-derived the matrix single-crossing proof by hand.

## Claims

1. **[proved]** (literature check) Wu and Verdú did pose the midpoint conjecture.
   *Y. Wu, S. Verdú, "MMSE dimension," IEEE T-IT 57(8), 2011, §V-B, p. 4867, eqs. (133)–(135)*:
   "The lower and upper MMSE dimensions of the Cantor distribution turn out to be (to six
   decimals) $\underline{D}(X) = 0.621102$, $\overline{D}(X) = 0.640861$. Note that the
   information dimension $d(X) = \log_3 2 = 0.630930$ is sandwiched between $\underline{D}(X)$
   and $\overline{D}(X)$, according to Theorem 8. From this and other numerical evidence it is
   tempting to conjecture that $d(X) = \frac{\underline{D}(X)+\overline{D}(X)}{2}$ when the
   noise is Gaussian." The same text is in Wu's PhD thesis (Princeton 2011), eqs.
   (4.112)–(4.114).
   - Wu–Verdú's own numbers put the midpoint at $0.6309815$, which is $5.2\times10^{-5}$
     above $\log_3 2$. That is about 100 times the stated six-decimal precision, so the
     conjecture was evidently meant loosely.
   - Their six decimals are themselves low by about $1.2\times10^{-5}$ (Claim 3).
   - The paper's quotation changes "Theorem 8" to "Theorem 1", and it cites the sandwich as
     "[Thm. 1]". In Wu–Verdú it is Theorem 8, eq. (70). This is a cosmetic misquote.

2. **[proved]** (computer-assisted; trust = `mpmath.iv` outward rounding + Python) The
   reduction behind the paper's Theorem 3 is mathematically sound. Write
   $\Phi^{(m,r)}(\gamma_0) = \gamma_0\,\mathrm{mmse}(X_{m,r},\gamma_0)$.
   - (i) For $\gamma = 9^k\gamma_0$ with $k\ge m$, two genie steps give
     $\gamma\,\mathrm{mmse}(C_3,\gamma) = \gamma_0\,\mathrm{mmse}(3^kC_3,\gamma_0) \ge
     \Phi^{(m,r)}(\gamma_0)$. One step reveals the coarse digits $U_{k,m}$; the other reveals
     the fine tail $\delta$ (then mmse is translation invariant). This bounds both
     $\liminf$ and $\limsup$ directly, with no appeal to convergence to $\Phi_3$.
   - (ii) The integrand $f = p_Y\kappa_2 \ge 0$ is symmetric about $\tfrac12 3^m\sqrt{\gamma_0}$.
     The exact midpoint remainder $h^3f''(\xi)/24$ is enclosed using
     $f'' = p[(\bar Z^2+\gamma\kappa_2-1)\kappa_2 + 2\sqrt\gamma\bar Z\kappa_3 + \gamma\kappa_4]$,
     which I re-derived from $\partial_y\log p = \bar Z$ and $\partial_y\kappa_j =
     \sqrt\gamma\kappa_{j+1}$. Dropping the tail and negative cells is valid because $f\ge0$.
   - (iii) On a cell $[a,b]$, $1/\mathrm{mmse}-\gamma$ is nondecreasing (Guo–Wu–Shamai–Verdú
     2011). This gives $\Phi^{(m,r)}(\gamma)\ge v/(v+(b/a)(1-v))$ for any certified
     $v\le\Phi^{(m,r)}(b)$, and the right side is increasing in $v$.
   - (iv) The underflow replacement $e^{u}\mapsto[0,2^{-57}]$ for $u<-40$ is an enclosure,
     and the float pre-test is conservative.
   - (v) The 736 cells are exact `Fraction`s tiling $[1,9]$ without gaps (asserted, and I
     reproduced it).
   - (vi) Endpoint decimal round-trips through `str` re-parse outward, so they are sound.
   - (vii) The upper bound on $\underline D$ is
     $\Phi^{(2,7)}+\varepsilon_{\rm up}+\varepsilon_{\rm down}$. Its tail moments and the
     fine-tail bound $\gamma\operatorname{Var}(\delta)\max(1,(\gamma V_{\max}-1)^2)$ are proved
     correctly in the paper's Prop. 1. In particular, the cross term vanishes because $\delta$
     is independent of $(A, Y_0)$.

   I found no soundness gap. The certified margin is $1.01\times10^{-5}$; the true gap is
   $6.37\times10^{-5}$.

3. **[heuristic]** (numerical, independent code) $\overline D(C_3) = 0.640873165926$ at
   $\gamma_0 \approx 1.1412365$, and $\underline D(C_3) = 0.621113678658$ at
   $\gamma_0 \approx 3.4851219$. The midpoint minus $\log_3 2$ is $+6.3669\times10^{-5}$. The
   log-period average of $\Phi_3$ minus $\log_3 2$ is $-4.7\times10^{-11}$, which is the
   expected truncation deficit. This agrees with the gemini values to about $10^{-10}$.
   - Pointwise convergence in $(m,r,h)$: at $\gamma_0 = 1.1412365282$,
     $\Phi^{(3,10)} = 0.6408731659256$ for both $h = 0.02$ and $h = 0.01$, and
     $\Phi^{(4,9)} = 0.6408731658$.
   - Wu–Verdú's values lie below the converged ones by about $1.2\times10^{-5}$. For
     comparison, $\Phi^{(3,4)}$ gives $0.6408654$ and $0.6210885$. This is consistent with
     their coarser discretization $[X]_m$, which is also a genie lower bound.
   - The M-ary table: $\Delta(M) = $ midpoint minus $d_R$ reproduces as $+1.1370\times10^{-3}$
     ($M=4$), $-8.453\times10^{-5}$ (5), $-1.3621\times10^{-3}$ (6), $-2.647\times10^{-4}$
     (8), $+1.5786\times10^{-3}$ (9) and $+3.868\times10^{-3}$ (10). The sign pattern
     $+,+,-,-,-,-,+$ is numerical (uncertified) for $4\le M\le18$.

4. **[proved]** The analytic $M$-ary statements are correct (paper Thm 1, gemini Claim 6):
   - $\overline D(C_M)\ge c_*$ for all $M\ge3$, by a one-digit genie bound reducing to the
     Rademacher input.
   - $\mathrm{mmse}(R,s)\ge e^{-s/2}/\sqrt{1+s}$, since $\cosh x\le e^{x^2/2}$.
   - $\underline D(C_M)=O(\ln M/M^2)$.
   - Hence $D(C_M)$ does not exist for $M\ge5$, and the midpoint exceeds $d_R$ for $M\ge22$
     (closed form at $s=\sqrt2$), or for $M\ge19$ with $c_* = 0.4795159706$. I recomputed
     $c_*$ by adaptive quadrature; only $c_*>0.4709$ is needed.
   - The large-$M$ upper bound $\overline D(C_M)\le c_*+O((\ln M)^3/M^2)$ ($M\ge73$) in the
     paper is a correct sketch with untracked constants. The gemini attempt's own
     justification was only heuristic, and is now its Claim 8, `[sketch]`.
   - Simplification: non-existence needs only $\overline D(X) > d(X)$. If
     $\underline D=\overline D$, Wu–Verdú Theorem 8 forces both to equal $d$.

5. **[proved]** (computer-assisted, new here) $\overline{D}(C_4) \ge \Phi_4^{(1,2)}(1) \ge
   0.53619 > \tfrac12 = d_R(C_4)$, so the MMSE dimension of the base-4 Cantor
   distribution $C_4$ (digits $\{0,3\}$) does not exist under Gaussian noise. Combined with
   Claim 4 ($M\ge5$) and Step 1 of the paper's certificate ($M=3$:
   $\overline D(C_3)\ge0.64086 > \log_3 2$), this proves that $D(C_M)$ does not exist for
   every $M\ge3$. The paper's Discussion asserted this for "every $M$" while covering $M=4$
   only numerically.

6. **[proved]** (re-derivation; not new) The gemini proof of the matrix single-crossing
   implication for finite-support $X$ is correct, but the theorem is known.
   - Points re-derived:
     - The Burgers identity $\partial_t\mu = -\tfrac12\nabla\operatorname{tr}(DC) - CD\mu$.
     - The Stein step, which cancels the $1/(2\sqrt t)$ factor.
     - The cancellation leaving $\tfrac{d}{dt}\mathbb E[\mu\mu^\top] = \mathbb E[CDC]$.
     - The identity $R' = P(-E'-EDE)P + (I-PE)D(I-EP)$.
   - Why it is known:
     - Reeves–Pfister–Dytso 2018, Thm 2, states $(K_X(T)+S)^{-1}\preceq M_X(S)\preceq
       (K_X(R)+S)^{-1}$ for $R\preceq S\preceq T$ and $\operatorname{Cov}(X)\succ0$, and calls
       it "a matrix generalization of the single-crossing property". Its proof is only
       sketched. Taking $R=S_0$, $S=S_1$ gives the implication.
     - The directional derivative $-\tfrac{d}{dt}\mathbf E = \mathbb E[CDC]$ is the
       Payaró–Palomar 2009 Hessian, also RPD18 eq. (13).
     - The degenerate-covariance case follows by smoothing (catalog note).
   - The $L^2$ extension (gemini Claim 4) is `[sketch]` in the attempt, because it assumes
     matrix $L^2$-continuity. The paper's Vitali argument is fine. Either way, the frozen Lean
     statement is finite-support only.
   - Verdict: sound but known. The "singularity-free" route is a proof-engineering
     contribution that may help a Lean formalization.

7. **[proved]** (minor factual errors; recorded, not all fixed in their files)
   - (a) `paper/.../README.md` and `main.tex` say `certification_data.json` logs all
     subinterval results. It logs only the summary: the worst cell, the breakdown and the
     endpoints.
   - (b) `main.tex` reports `mpmath` 1.3.0; the session venv has 1.4.1.
   - (c) The AI-use statement says "the human authors reviewed all proofs and code". The
     integration commit records only AI refereeing, so treat that sentence as unverified.
   - (d) The catalog's Bustin–Payaró–Palomar–Shamai reference title and pages are wrong, and
     the gemini correction is right. The published paper is "On MMSE crossing properties and
     implications in parallel vector Gaussian channels", IEEE T-IT 59(2):818–844, 2013;
     arXiv:1203.5638 has a different title.
   - (e) Bustin et al. 2013 prove eigenvalue-wise and diagonal-wise crossing results. I could
     not find in their abstract an explicit "general matrix-SNR conjecture", as the catalog
     asserts. Not checked in the full text.

## Details

**Certificate re-run.** The certificate script was imported unchanged and driven by a
single-threaded wrapper (in this file's history: scratchpad `rerun_cert.py`; essential lines
below), using `.venv` with Python 3.14, mpmath 1.4.1 and numpy 2.5.1.

- Step 1 reproduces $\overline D(C_3)\ge 0.640861973342$ exactly (5.3 s).
- Step 2 reproduces $\underline D(C_3)\le0.621592728650$. Here $\Phi^{(2,7)}\le0.621151848190$,
  $\varepsilon_{\rm up} = 1.74\times10^{-13}$ and $\varepsilon_{\rm down} = 4.41\times10^{-4}$
  (17.4 s).
- The partition rebuilds to 736 cells, gap-free.
- The worst cell $[905/256,\,3621/1024]$ reproduces $0.621017740525$ (2.6 s).
- Full cell sweep, all 736 cells, run in three single-threaded chunks of 518 s, 606 s and
  504 s:

  | cells | minimum certified lb | at cell |
  |---|---|---|
  | [0, 250) | 0.621018892784 | 160, $[213/64, 1705/512]$ |
  | [250, 500) | **0.621017740525** | 478, $[905/256, 3621/1024]$ |
  | [500, 736) | 0.621019146792 | 580, $[1861/512, 931/256]$ |

  No cell failed. The global minimum equals the published $L_{\rm lo}$ to all printed digits.
  So the whole certificate (Steps 1–4) is reproduced:
  $\frac12(L_{\rm lo}+L_{\rm hi}) - \log_3 2 \ge 1.0103\times10^{-5}$.

**Stress test of the quadrature enclosure.** At coarse steps ($h = 1/3$ to $1/8$, where the
$h^3f''$ remainder is large), I called the gemini functions `certify_phi_lower_worker` and
`certify_phi_upper_single` and compared them with my independent float value of the same
truncated quantity $\Phi^{(m,r)}(g)$ (step $0.005$). All six cases bracket correctly
(lb ≤ float ≤ ub):

| $(m,r)$ | $g$ | $h$ | lb | float | ub |
|---|---|---|---|---|---|
| (1,2) | 2 | 1/4 | 0.5551 | 0.5846 | 0.6064 |
| (1,2) | 2 | 1/8 | 0.5822 | 0.5846 | 0.5866 |
| (2,2) | 7/2 | 1/6 | 0.5921 | 0.6191 | 0.6524 |
| (2,3) | 9/8 | 1/5 | 0.5841 | 0.6408 | 0.6820 |
| (1,3) | 17/2 | 1/4 | 0.5236 | 0.6389 | 0.7373 |
| (2,2) | 1 | 1/3 | 0.4535 | 0.6396 | 1.1467 |

If the sign of the $f''$ term or the cumulant formula were wrong, coarse steps would expose it.

**Independent interval cross-check.** My own implementation,
`code/claude_iv_lower_bound.py`, uses a full-line grid with cells aligned to a fixed rational
grid, no reflection trick, and no underflow shortcut. It gives
$\Phi_3^{(2,5)}(1.1412365) \ge 0.6408581281$. The paper's code gives $0.640861973342$ for the
same quantity, and the float value is $0.6408686754$. Combining my bound with the paper's
$L_{\rm lo}$ still gives a midpoint gap of $+8.2\times10^{-6} > 0$.

**Code.** All in-repo under `attempts/mmse-dimension-single-crossing/code/`.

- `claude_indep_float.py`: float extrema of $\Phi_M$, M-ary table. Its recorded output is in
  the docstring.
- `claude_iv_lower_bound.py`: certified lower bounds for Claim 5 and the cross-check above.
  Run as `python3 claude_iv_lower_bound.py 4 1 2 1 1 20 8 20`, which prints
  $\Phi_4^{(1,2)}(1) \ge 0.53619431986$ in 0.2 s.
- The certificate re-run driver (not committed) imports
  `paper/cantor-mmse-midpoint-disproof/certify_c3_midpoint.py` unchanged. It calls
  `build_exact_rational_partition` with the same target, then `certify_phi_lower_worker` on
  each cell with the paper's arguments `(…, m, r, h_den, 5.0, 15)`. It reports the minimum of
  the returned cell bound (field 6) and whether it exceeds $2\log_3 2 - L_{\rm hi} =
  0.620997533801$.

## Verification

Everything above was done by claude-opus-5-5 on 2026-11-28. The sources were fetched
directly: the Wu–Verdú reprint from the first author's Yale page (`reprints/mmse_dim.pdf`),
the thesis (`reprints/wu.thesis.pdf`), and RPD18 from `par.nsf.gov/servlets/purl/10064522`.
Numerics ran single-threaded under the shared throttle.

What this does *not* establish:
- a formal (Lean) proof;
- an independent re-implementation of the 736-cell lower-bound sweep. The sweep was re-run
  with the authors' code after a line-by-line soundness read; my own interval code
  cross-checked only the $\overline D(C_3)$ bound (Step 1);
- certified values for $4\le M\le18$ beyond $M=4$'s non-existence.

## Dead ends

None. This is a review.

## References

- `attempts/mmse-dimension-single-crossing/2026-11-27-gemini-4-neon.md`;
  `paper/cantor-mmse-midpoint-disproof/{main.tex,certify_c3_midpoint.py,certification_data.json}`.
- Y. Wu and S. Verdú, "MMSE dimension," *IEEE T-IT* 57(8):4857–4879, 2011, §IV-E (Thm 16),
  §V-B (eqs. (133)–(135)).
- Y. Wu, *Shannon Theory for Compressed Sensing*, PhD thesis, Princeton, 2011, eqs.
  (4.112)–(4.114).
- G. Reeves, H. D. Pfister, A. Dytso, "Mutual information as a function of matrix SNR for
  linear Gaussian channels," *Proc. ISIT* 2018, pp. 1754–1758, Lemma 5, Thm 2.
- M. Payaró, D. P. Palomar, "Hessian and concavity of mutual information, differential
  entropy, and entropy power in linear vector Gaussian channels," *IEEE T-IT* 55(8), 2009.
- R. Bustin, M. Payaró, D. P. Palomar, S. Shamai, "On MMSE crossing properties and
  implications in parallel vector Gaussian channels," *IEEE T-IT* 59(2):818–844, 2013.
- D. Guo, Y. Wu, S. Shamai, S. Verdú, "Estimation in Gaussian noise: properties of the
  minimum mean-square error," *IEEE T-IT* 57(4), 2011 (scalar single crossing).
- Novelty search: web searches for a later refutation of the midpoint conjecture, or a
  rigorous non-constancy proof for the Cantor MMSE oscillation, found nothing. Wu–Verdú's
  Appendix F proves periodicity, uniform convergence and the period average; I found no
  non-constancy argument there.
