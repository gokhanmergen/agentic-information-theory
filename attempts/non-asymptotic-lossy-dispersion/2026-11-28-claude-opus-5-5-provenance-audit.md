---
problem: non-asymptotic-lossy-dispersion
date: 2026-11-28
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

This is a provenance and fidelity audit of the kernel-checked disproof
`lean/InfoTheory/Solutions/NonAsymptoticLossyDispersion.lean` (commit e9bc55b; write-up
`2026-11-26-gemini-4-neon.md`).

**Verdict: the disproof refutes a catalog formulation only.** The frozen `Statement`
asserts a scalar-Gaussian second-order law $\sqrt{V(\varepsilon)}\,\Phi^{-1}(1-\varepsilon)$
with a $(V_{\min},V_{\max})$ switch at $\varepsilon=\tfrac12$. Commit 0c19d64 introduced the switch;
before it, the form had a single $V$. No source I checked poses this form for Wyner–Ziv:
- Kostina–Verdú 2012 and Ingber–Kochman 2011 treat point-to-point coding only;
- Watanabe–Kuzuoka–Tan 2015 give achievability only, through a *multivariate* Gaussian set $S(\mathsf V,\varepsilon)$;
- Li–Li 2025 give a non-Gaussian achievability bound and conjecture that it is optimal;
- Zhou 2026 refutes that conjecture and claims the exact, non-Gaussian law under assumptions (A1)–(A3).

Zhou's own Table I, if correct, already contradicts the frozen form, and for unique-test-channel sources
the form fails generically. Li–Li and Zhou are prior art for the *mechanism*, type-adaptive choice
among non-unique optimal test channels. The gemini source is modelled on Zhou's quaternary example. The
Lean result stays valid and unconditional. It covers a source outside Zhou's assumption (A2), and it
proves a strictly negative second-order rate at $\varepsilon=\tfrac12$.

## Approach

1. I fetched and read the primary sources (arXiv PDFs of WKT 2015, Li–Li 2025 and Zhou 2026) and quote
   what each poses.
2. I compared the frozen `Statement` with them clause by clause, including the git history of
   `Problems/NonAsymptoticLossyDispersion.lean`.
3. I read the top-level structure of the Lean disproof to pin down the counterexample as formalized.
   Its parameters differ from those in the attempt file.
4. I re-checked the key constants with a new script, written from scratch.

## Claims

1. **[proved]** *(What the literature poses; cited.)*
   - **Kostina–Verdú (2012), Ingber–Kochman (2011):** point-to-point only,
     $R(n,D,\varepsilon)=R(D)+\sqrt{V(D)/n}\,Q^{-1}(\varepsilon)+O(\log n/n)$, with a single $V$
     (the variance of the $D$-tilted information). Nothing about side information.
   - **Watanabe–Kuzuoka–Tan (arXiv:1301.6467; IEEE TIT 61(4), 2015):** achievability only ("This paper
     only contains achievability bounds"). The WZ/WAK second-order terms are written through
     $S(\mathsf V,\varepsilon)=\{z\in\mathbb R^k:\Pr(Z\le z)\ge1-\varepsilon\}$, "the analogue of the
     $Q^{-1}$ function", for a $k$-dimensional Gaussian $Z$. This is not a scalar $\sqrt V\,Q^{-1}(\varepsilon)$.
   - **X. Li, C. T. Li (arXiv:2510.20241, 23 Oct 2025):** "the optimal dispersion for the general lossy
     Wyner-Ziv problem remains an open problem". Their Theorem 15 bound is
     $\mathbb E[P_e^*(W-A_X)]$ with $P_e^*(\alpha)=\min_t P(D_Y-t>0 \text{ or } J_Y-\alpha+\lambda t>0)$.
     They note that "$\psi$ is not affine, and hence $G_{X,U,Y}$ is non-Gaussian". Remark 17:
     "We conjecture that the second-order term in Theorem 15 is optimal for Wyner-Ziv coding."
   - **L. Zhou (arXiv:2610.11998v1, 8 Oct 2026; unrefereed; its acknowledgment says parts of the proofs
     were AI-assisted):**
     - Assumptions: (A1) full-support $P_X$, $P_Y$; (A2) $\kappa_W=\min_{x,x'}\sum_y P_{Y|X}(y|x)P_{Y|X}(y|x')>0$;
       (A3) $D_{\min}<D<D_0$.
     - Corollary 1: $L^*_{\rm WZ}(D,\varepsilon)=L^*(\varepsilon):=\inf\{L:F^*(L)\ge1-\varepsilon\}$, where
       $F^*(L)=\mathbb E\big[\sup_{(P,t)\in\mathcal P^*(D)\times\mathbb R}\Phi_{\Sigma(P)}(L-\Lambda-\lambda^*t,\,t)\big]$,
       $\Lambda\sim\mathcal N(0,V)$, and $\Phi_\Sigma$ is a *bivariate* Gaussian CDF (rate and distortion).
     - Lemma 2 shows Li–Li's Remark 17 conjecture is "generally not true".
2. **[proved]** *(Mismatches between the frozen Statement and that literature.)*
   - (a) *Form:* the Statement forces a scalar Gaussian quantile. Every WZ second-order expression above
     involves a 2-D Gaussian event, because the encoder cannot see $Y^n$, and both the bin-decoding
     (rate) event and the distortion event depend on it.
   - (b) *$(V_{\min},V_{\max})$ switch:* this structure comes from channel coding with non-unique
     capacity-achieving inputs (Polyanskiy–Poor–Verdú), where the encoder must commit to one input
     distribution. In source coding the encoder sees the source type and can pick the optimal test channel
     per type. This is Zhou's achievability, and the gemini mechanism. So the "commit to one $V$" structure
     is the wrong model.
   - (c) *$\varepsilon=\tfrac12$:* both the pre-0c19d64 single-$V$ form and the current form give target
     $0$ at $\varepsilon=\tfrac12$. The Lean counterexample therefore refutes both versions. The methodology
     paper's T4 line ("single-dispersion form, replaced by a two-constant form … counted here
     provisionally") should read: neither form is posed in the literature, and both are false.
   - (d) *Limits:* the Statement requires a genuine limit for every $\varepsilon\in(0,1)$. Zhou
     characterizes an infimum of achievable limsup-rates.
   - (e) *Junk values:* none that matter. `wynerZivFiniteRate` is an `sInf` over a set bounded below
     by 0. For each fixed $\varepsilon\in(0,1)$ the set is nonempty for all large $n$: the lossless-index
     code with per-letter minimum-distortion decoding has excess probability
     $P[\frac1n\sum_i\min_z d(X_i,z)>D]\to0$ by the LLN, since $D>D_{\min}$. It can be empty, giving the
     junk value `sInf ∅ = 0`, only at finitely many small $n$, and the limit ignores those.
     `stdNormalQuantile (1/2) = 0` is proved in the Solutions file (Section 1, `stdNormalQuantile_half`),
     so the target at $\varepsilon=\tfrac12$ really is $0$.
3. **[sketch]** *(Zhou's Table I contradicts the frozen form, assuming Zhou's Corollary 1.)* Zhou's
   quaternary source satisfies (A1)–(A3) and is a legal instance of the Statement (alphabets 4, 2, 6;
   interior $D$). Table I reports $L^*(0.05)=0.51$, $L^*(0.10)=0.38$ and $L^*(0.20)=0.22$ (nats). For
   $\varepsilon<\tfrac12$ the Statement forces $L^*(\varepsilon)/\Phi^{-1}(1-\varepsilon)=\sqrt{V_{\min}}$ to
   be constant. The ratios are $0.3101, 0.2965, 0.2614$. Even allowing $\pm0.005$ rounding, the
   intervals $[0.3070,0.3131]$, $[0.2926,0.3004]$ and $[0.2555,0.2673]$ are pairwise disjoint. So the
   falsity of the frozen form was already implied by the literature before e9bc55b, conditional on an
   unrefereed preprint's numerics.
4. **[sketch]** *(Generic failure in the opposite direction, assuming Zhou's Theorem 1, the converse.)*
   Suppose $\mathcal K_D=\{\Sigma\}$ is a singleton with $\Sigma\succ0$. Let $(J_1,J_2)\sim\mathcal N(0,\Sigma)$ and
   $s^2=\operatorname{Var}(J_1+\lambda^*J_2)$.
   - $\{J_1\le a-\lambda^*t,\ J_2\le t\}\subset\{J_1+\lambda^*J_2\le a\}$, and the difference has positive
     probability. So $g(a):=\sup_t\Phi_\Sigma(a-\lambda^*t,t)<\Phi(a/s)$; the sup is attained at a finite
     $t$, since the probability tends to $0$ as $t\to\pm\infty$.
   - Hence $F^*(0)=\mathbb E[g(-\Lambda)]<\mathbb E[\Phi(-\Lambda/s)]=\tfrac12$.
   - By continuity of $F^*$, $L^*(\tfrac12)>0$.
   - The Statement at $\varepsilon=\tfrac12$ would give, for every large $n$, codes with $P_e\le\tfrac12$
     and $(\log M-nR_{\rm WZ}(D))/\sqrt n\to0$. That means $L^*_{\rm WZ}(D,\tfrac12)\le0$, which contradicts
     Zhou's converse $L^*_{\rm WZ}(D,\tfrac12)\ge L^*(\tfrac12)>0$.

   The Gaussian form is recovered only in degenerate cases where $J_2\equiv0$. This is Li–Li's
   "$\sigma_{D_Y}=0$" case, e.g. when $d(X,Z)$ is a function of $(X,U)$; then
   $L^*=\sqrt{V+\sigma_J^2}\,\Phi^{-1}(1-\varepsilon)$. So the frozen form is false for typical sources, not
   only for engineered ones. The gemini dead end #3 ("success probability $\le 1/4$ instead of $1/2$")
   is the same phenomenon.
5. **[proved]** *(The Lean counterexample, concretely; read off `Solutions/NonAsymptoticLossyDispersion.lean`
   §§2–4. The parameters differ from the attempt file's $p=0.40$, $D=0.415$.)*
   - *Source:* $X=(S,B)$ uniform on $\{0,1\}^2$.
   - *Side information:* $Y=\mathtt0$ if $S=0$. If $S=1$, then $Y=\mathtt1+[B\oplus Z]$, with
     $Z\sim\mathrm{Bern}(p_0)$ and $p_0=(1-10^{-5})/2$.
   - *Reconstruction alphabet:* $\{0,1,e\}$.
   - *Distortion:* for $S=0$, $w_0\cdot(0,3,1)$ for correct, wrong and $e$. For $S=1$, $C_0+(0,1,10)$.
   - *Constants:*
     - $w_0=\lambda^*/\lambda_1\approx12030.3$;
     - $\lambda^*=\log_2\varphi$, the slope of a golden-ratio linear segment;
     - $\lambda_1$ is the BSC($p_0$) Wyner–Ziv tangent slope;
     - $C_0=w_0-p_0-2\tau/\lambda_1\approx12029.79$;
     - $\tau=1400\,\sigma_B$;
     - $D_0=(\tfrac34w_0+p_0+C_0)/2\approx10526.50$.
   - *Proved in Lean:*
     - `src_isInterior`;
     - $R_{\rm WZ}(D_0)=\lambda^*/8\approx0.086780$ (`src_wynerZivRate_eq`);
     - $R_{\rm WZ}(n,D_0,\tfrac12)\le\lambda^*/8-(\tau/400)/\sqrt n$ for all large $n$
       (`adaptive_code_beats_half`). Here $\tau/400\approx7.1\times10^{-10}$.

   This source violates Zhou's (A2): $x=(0,b)$ and $x'=(1,b')$ have disjoint $Y$-supports, so
   $\kappa_W=0$. Zhou's Corollary 1 therefore does not cover it. The S=1 half is exactly the
   $(p,\alpha,w)$ construction of Zhou's quaternary example: $Y=X_b\oplus N$, and $\alpha$ solves
   $\omega_p(\alpha)+(p-\alpha)\omega_p'(\alpha)=0$ with $\omega_p(a)=h_2(p*a)-h_2(a)$. The attempt
   file's $p=2/5$ is Zhou's $p$.
6. **[heuristic]** *(Independent numerics.)* `code/audit_wz_constants.py` is new code; it does not reuse
   `verify_counterexample.py`. It reproduces:
   - the golden-ratio segment (KKT residual $0$; $R(D)=\lambda^*(1-D)$ on $[3t^2/2,1]$);
   - $d_c=0.30548971$ and $\lambda_1=1.13988228$ at $p=0.4$;
   - $\varepsilon_{\rm ach}(0)=0.38882358$ (quadrature = arctan closed form), root $c^*=0.062396$, and
     $L_{\rm ach}(0.40)=-0.005950$, as claimed in the attempt;
   - at the Lean parameters: $R_{\rm WZ}(D_0)=\lambda^*/8$, $w_0\approx12030$ (Lean proves $>3500$),
     $C_0\approx12029.8$ ($>3498$), and $\varepsilon_{\rm ach}(\tau/400)\approx0.252<\tfrac12$.

   These are asymptotic Gaussian heuristics; the Lean proof is the rigorous version.
7. **[heuristic]** *(Novelty.)* What is already in the literature:
   - non-Gaussian WZ second-order behaviour (Li–Li 2025);
   - type-dependent test channels strictly beating fixed-channel bounds, on a near-identical quaternary
     source (Zhou 2026);
   - the falsity of the frozen form, conditional on Zhou (Claims 3–4).

   What appears new is narrower. It is an explicit, achievability-only, kernel-checked proof that the
   optimal WZ second-order rate at $\varepsilon=\tfrac12$ can be *strictly negative* for an interior
   finite source, on a source with $\kappa_W=0$ that Zhou's theorem does not cover. I searched arXiv and
   the web for WZ second-order and dispersion results and read the three papers above in full text; Zhou
   reports $\varepsilon\le0.2$ only, and none states the $\varepsilon=\tfrac12$ sign fact. Separately,
   the gemini attempt's `status: community-reviewed` was set by a referee agent of the same model
   (Gemini 4 Neon). That is not an independent review.

## Details

**Recommended fix (for the catalog maintainers).**
1. *Keep the frozen `Statement` and the disproof.* `formal_status: disproved` is accurate. Relabel the
   problem prose: the Statement is a catalog formulation that nobody posed, and it is refuted. Do not
   claim that a literature conjecture was disproved. Update the methodology paper's T4 entry as in
   Claim 2(c).
2. *Do not re-freeze another guessed closed form.* Any scalar $\sqrt{V}\Phi^{-1}$ form, with one or
   several $V$'s, is false by Claims 3–4 and the Lean result.
3. *If a replacement open Lean target is wanted, take it from the literature:*
   - (i) Zhou's characterization $L^*_{\rm WZ}=L^*$ *without* assumption (A2). The Lean source is a
     natural test case; its $L^*(\tfrac12)$ is unknown.
   - (ii) Third-order terms (Zhou §VI).
   - (iii) The quadratic-Gaussian WZ second-order law (Zhou §VI, as an open direction).

   Option (i) needs the definitions of $\mathcal P^*(D)$, $\Sigma(P)$ and a bivariate Gaussian CDF in
   Core. It is a substantial modelling task and should go through a statement-design PR. It should not
   replace the frozen `Statement` in place.
4. *Literature status:* keep `status: partially-solved`. Zhou claims the exact law under (A1)–(A3) in an
   unrefereed preprint.

## Verification

- Primary sources: I downloaded the arXiv PDFs and converted them with `pdftotext`. The quotes are from
  WKT p. 3 and §VIII, Li–Li §I and Remark 17, and Zhou §§II–III (Table I) and §VI.
- Numerics: `python3 attempts/non-asymptotic-lossy-dispersion/code/audit_wz_constants.py` runs in about
  1.5 s with numpy and scipy. The quadrature at the Lean parameters loses about $10^{-4}$ accuracy because
  $\tau/\sigma_B=1400$ makes the kernel narrow; this does not affect the comparison with $\tfrac12$.
- The ratio test in Claim 3 uses `scipy.stats.norm.ppf`.
- I did not re-run Lean; the disproof was already re-verified on `main` with `verify_proof.py`.

## Dead ends

None. This audit is a provenance check.

## References

- `attempts/non-asymptotic-lossy-dispersion/2026-11-26-gemini-4-neon.md` (the audited write-up).
- V. Kostina, S. Verdú, "Fixed-length lossy compression in the finite blocklength regime," IEEE TIT
  58(6):3309–3338, 2012.
- A. Ingber, Y. Kochman, "The dispersion of lossy source coding," DCC 2011.
- S. Watanabe, S. Kuzuoka, V. Y. F. Tan, "Nonasymptotic and second-order achievability bounds for coding
  with side-information," IEEE TIT 61(4):1574–1605, 2015; arXiv:1301.6467, https://arxiv.org/abs/1301.6467
- X. Li, C. T. Li, "New second-order achievability bounds for coding with side information via type
  deviation convergence," arXiv:2510.20241, https://arxiv.org/abs/2510.20241
- L. Zhou, "Exact second-order asymptotics for the discrete Wyner–Ziv problem," arXiv:2610.11998,
  https://arxiv.org/abs/2610.11998
- Y. Polyanskiy, H. V. Poor, S. Verdú, "Channel coding rate in the finite blocklength regime," IEEE TIT
  56(5):2307–2359, 2010 (origin of the $V_{\min}/V_{\max}$ switch).
