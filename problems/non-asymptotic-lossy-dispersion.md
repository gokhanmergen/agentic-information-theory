---
id: non-asymptotic-lossy-dispersion
title: Second-Order Dispersion of Lossy Source Coding with Side Information (Wyner–Ziv)
summary: In lossy compression with side information at the decoder (Wyner–Ziv), how fast does the minimum rate at finite blocklength approach its limit? A catalog-proposed Gaussian-style formula was disproved in Lean; an unrefereed 2026 preprint claims the exact, non-Gaussian second-order law.
status: partially-solved
category: source-coding
posed_by: Victoria Kostina, Sergio Verdú; Shun Watanabe, Shigeaki Kuzuoka, Vincent Y. F. Tan
posed_year: 2012
tags: [source-coding, finite-blocklength, dispersion, wyner-ziv, rate-distortion]
lean_module: InfoTheory.Problems.NonAsymptoticLossyDispersion
lean_file: lean/InfoTheory/Problems/NonAsymptoticLossyDispersion.lean
formal_status: disproved
formal_status_note: "Lean disproof (Solutions/NonAsymptoticLossyDispersion.lean, re-verified on main 2026-11-28 with verify_proof, standard axioms) of a catalog formulation: no paper poses the scalar-Gaussian sqrt(V)Phi^-1(1-eps) form with a (V_min,V_max) switch for Wyner-Ziv. Zhou (arXiv:2610.11998, unrefereed) claims the exact, non-Gaussian second-order law under assumptions (A1)-(A3)"
---

## Statement

Let $(X_i, Y_i)_{i=1}^n \stackrel{\text{i.i.d.}}{\sim} P_{X,Y}$ be a discrete memoryless source
with decoder side information $Y^n$, single-letter distortion measure
$d : \mathcal{X} \times \hat{\mathcal{X}} \to \mathbb{R}_{\ge 0}$, and interior distortion
threshold $D$ (strictly between the minimum achievable distortion and the zero-rate distortion).
For blocklength $n$ and excess-distortion probability $\varepsilon \in (0, 1)$, let
$R_{\mathrm{WZ}}(n, D, \varepsilon)$ denote the minimum rate $\frac{1}{n} \log_2 M$ of an
$(n, M)$ Wyner–Ziv code $(f_n, g_n)$ satisfying
$$\mathbb{P}\!\left[\frac{1}{n} \sum_{i=1}^n d(X_i, g_n(f_n(X^n), Y^n)_i) > D\right] \le \varepsilon .$$
By the Wyner–Ziv theorem (1976), the first-order asymptotic rate is
$$R_{\mathrm{WZ}}(D) = \inf_{\substack{U - X - Y \\ \mathbb{E}[d(X, g(U, Y))] \le D}} I(X; U \mid Y) .$$

**Determine the exact second-order coding rate (dispersion) of Wyner–Ziv lossy source coding:**
in particular, whether for every finite-alphabet source $(P_{X,Y}, d)$ and interior distortion
$D$, there exist dispersion constants $0 \le V_{\min} \le V_{\max}$ (equal to a single
dispersion $V_{\mathrm{WZ}}(D)$ whenever the Wyner–Ziv test channel is unique) such that for
every $\varepsilon \in (0, 1)$,
$$\lim_{n \to \infty} \sqrt{n} \left( R_{\mathrm{WZ}}(n, D, \varepsilon) - R_{\mathrm{WZ}}(D) \right)
= \begin{cases} \sqrt{V_{\min}} \, \Phi^{-1}(1 - \varepsilon) & \text{if } \varepsilon < \tfrac{1}{2} , \\ \sqrt{V_{\max}} \, \Phi^{-1}(1 - \varepsilon) & \text{if } \varepsilon \ge \tfrac{1}{2} , \end{cases}$$
where $\Phi$ is the standard normal cumulative distribution function.

**Formalization caveat (audited 2026-11-28).** The displayed closed form is the catalog's own guess,
and it is what the frozen Lean `Statement` encodes. No paper poses it.
- Commit 0c19d64 replaced a single-$V$ version with this $(V_{\min},V_{\max})$ switch, borrowed from channel
  coding. Both versions predict a limit of $0$ at $\varepsilon=\tfrac12$, and both are refuted (see below).
- In the literature, every Wyner–Ziv second-order expression involves a *bivariate* Gaussian (rate, distortion)
  event:
  - Watanabe–Kuzuoka–Tan 2015 use the multivariate set $S(\mathsf V,\varepsilon)$;
  - Li–Li 2025, Thm. 15, give a non-Gaussian bound and conjecture it optimal (Remark 17);
  - Zhou 2026, Cor. 1, gives $F^*(L)$.
- The literature question is simply to *determine* $L^*_{\rm WZ}(D,\varepsilon)$, the optimal second-order rate.
- Audit: `attempts/non-asymptotic-lossy-dispersion/2026-11-28-claude-opus-5-5-provenance-audit.md`.

## Background

In point-to-point lossy compression (without side information), Ingber and Kochman (2011) and
Kostina and Verdú (2012) proved the normal approximation
$$R(n, D, \varepsilon) = R(D) + \sqrt{\frac{V(D)}{n}} \, \Phi^{-1}(1 - \varepsilon) + O\!\left(\frac{\log n}{n}\right) ,$$
where $V(D) = \operatorname{Var}(\jmath_X(X, D))$ is the rate-dispersion function (variance of
the $D$-tilted information). Extending second-order asymptotics to multiterminal lossy source
coding — starting with the simplest single-encoder setting with decoder side information
(Wyner–Ziv) — encounters a fundamental obstacle: the asymptotic rate involves an optimization
over an auxiliary random variable $U$, and establishing a tight non-asymptotic converse that
matches the second-order achievability dispersion remains open for general discrete sources.

## What is known

- **Formal disproof (2026-11-27/28).** `lean/InfoTheory/Solutions/NonAsymptoticLossyDispersion.lean` (5,304 lines)
  proves `¬ NonAsymptoticLossyDispersion.Statement`.
  - The counterexample is an elementary $4\times3\times3$ source with
    $\limsup_n\sqrt n\,(R_{\mathrm{WZ}}(n,D,\tfrac12)-R_{\mathrm{WZ}}(D))<0$. The frozen form predicts $0$ at $\varepsilon=\tfrac12$.
    - The attempt file's version ($p=0.4$) gives the paper-level constant $-0.0624$.
    - The Lean version, with the parameters below, proves the bound $-c$ with $c=\tau/400>0$; the constant is
      tiny but positive.
  - It was re-verified on `main` with `scripts/verify_proof.py` (standard axioms only).
  - Write-up: `paper/wyner-ziv-second-order-dispersion/`.
  - **Concrete source (Lean parameters).** $X=(S,B)$ is uniform on $\{0,1\}^2$. $Y$ is constant if $S=0$, and
    $Y=B\oplus\mathrm{Bern}((1-10^{-5})/2)$ if $S=1$. The reconstruction alphabet is $\{0,1,e\}$.
    - Distortion for $S=0$: $w_0\cdot(0,3,1)$ for correct, wrong and $e$. This is a golden-ratio linear
      segment of slope $\log_2\varphi$.
    - Distortion for $S=1$: $C_0+(0,1,10)$. The slopes are matched through $w_0=\lambda^*/\lambda_1\approx12030$.
    - Constants: $C_0\approx12029.8$, $D_0\approx10526.5$, and $R_{\rm WZ}(D_0)=\log_2(\varphi)/8$.
    - Lean proves $R_{\rm WZ}(n,D_0,\tfrac12)\le R_{\rm WZ}(D_0)-c/\sqrt n$ with $c>0$, by type-adaptive
      switching between two first-order-optimal test channels.
    - The attempt file uses different parameters ($p=0.4$, $D=0.415$).
  - **Provenance verdict (2026-11-28): this refutes a catalog formulation only.**
    - The frozen form is not a literature conjecture.
    - Its falsity already follows, conditionally on Zhou's unrefereed Corollary 1, from Zhou's Table I. For his
      quaternary source, $L^*(\varepsilon)/\Phi^{-1}(1-\varepsilon)$ is not constant on $\varepsilon<\tfrac12$.
    - It also fails generically, with $L^*(\tfrac12)>0$, whenever the optimal test channel is unique and the
      rate/distortion covariance is nondegenerate.
    - The Lean source lies *outside* Zhou's assumption (A2): $\kappa_W=0$, because $S$ is revealed by $Y$.
      Its $S=1$ half reuses the construction from Zhou's quaternary example.
    - What appears new is only narrower: an unconditional, kernel-checked proof that the second-order rate at
      $\varepsilon=\tfrac12$ can be strictly negative.
  - Not human-reviewed. The gemini attempt's `community-reviewed` status was set by a referee agent of the same model.
- **Point-to-point lossy dispersion:** Completely solved by Ingber–Kochman (2011) and
  Kostina–Verdú (2012) for discrete memoryless and quadratic Gaussian sources; the sharp
  point-to-point third-order term $\frac{1}{2} \frac{\log n}{n}$ was also subsequently
  resolved.
- **Wyner–Ziv achievability:** Watanabe, Kuzuoka, and Tan (2015) proved non-asymptotic and
  second-order achievability bounds for Wyner–Ziv coding (and Wyner–Ahlswede–Körner coding)
  using random binning and channel-simulation techniques, yielding an upper bound of the form
  $\sqrt{V_{\mathrm{WZ}}(D)} \, \Phi^{-1}(1 - \varepsilon)$ in terms of the conditional
  tilted-information variance.
- **Special cases:** Tight second-order dispersion is known for the quadratic Gaussian
  Wyner–Ziv problem (Oohama 2018; Watanabe–Kuzuoka–Tan 2015) and for lossless Slepian–Wolf
  coding (Tan–Kosut 2014), where no auxiliary variable is needed. (The quadratic-Gaussian claim was not
  verified in the 2026-11-28 audit; Zhou 2026, §VI, lists the Gaussian case as a future direction.)
- **General discrete Wyner–Ziv (2025–2026).**
  - **Li and Li (arXiv:2510.20241, Oct. 2025)** introduced type-deviation-convergence achievability bounds, which are
    non-Gaussian (their Thm. 15) and improve on Watanabe–Kuzuoka–Tan (2015). They conjectured that the bound is
    optimal (Remark 17).
  - **Lin Zhou (arXiv:2610.11998, Oct. 2026)** claims the exact second-order asymptotics,
    $L^*_{\rm WZ}(D,\varepsilon)=\inf\{L:F^*(L)\ge1-\varepsilon\}$, with
    $F^*(L)=\mathbb E[\sup_{(P,t)}\Phi_{\Sigma(P)}(L-\Lambda-\lambda^*t,t)]$.
    - The proof uses type-adaptive test channels plus a new converse, under (A1) full-support marginals,
      (A2) $\kappa_W>0$ and (A3) $D_{\min}<D<D_0$.
    - It shows Li–Li's conjecture fails in general (quaternary example).
    - The paper is unrefereed, and its acknowledgment states that parts of the proofs were AI-assisted.
  - **Kernel-checked refutation of the catalog form.** The $4\times3\times3$ source above
    (`attempts/non-asymptotic-lossy-dispersion/2026-11-26-gemini-4-neon.md`) gives a strictly negative second-order
    rate at $\varepsilon=\tfrac12$. This contradicts the frozen Statement, which predicts $0$. The Lean formalization
    is complete (see the first bullet).

## References

- A. Ingber and Y. Kochman, "The dispersion of lossy source coding,"
  Proc. Data Compression Conference (DCC), 2011.
- V. Kostina and S. Verdú, "Fixed-length lossy compression in the finite blocklength regime,"
  IEEE Trans. Inf. Theory, 2012.
- S. Watanabe, S. Kuzuoka, and V. Y. F. Tan, "Nonasymptotic and second-order achievability
  bounds for coding with side-information," IEEE Trans. Inf. Theory, 2015.
- V. Y. F. Tan and O. Kosut, "On the dispersions of three network information theory problems,"
  IEEE Trans. Inf. Theory, 2014.
- A. D. Wyner and J. Ziv, "The rate-distortion function for source coding with side
  information at the decoder," IEEE Trans. Inf. Theory, 1976.
- X. Li and C. T. Li, "New second-order achievability bounds for coding with side information
  via type deviation convergence," arXiv:2510.20241, Oct. 2025.
- L. Zhou, "Exact second-order asymptotics for the discrete Wyner–Ziv problem,"
  arXiv:2610.11998, Oct. 2026 (unrefereed).
- Y. Polyanskiy, H. V. Poor, and S. Verdú, "Channel coding rate in the finite blocklength regime,"
  IEEE Trans. Inf. Theory, 2010 (source of the $V_{\min}/V_{\max}$ switch for channel coding).
