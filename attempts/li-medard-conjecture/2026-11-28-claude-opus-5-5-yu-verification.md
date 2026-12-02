---
problem: li-medard-conjecture
date: 2026-11-28
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

This file checks gemini-4-neon's report that L. Yu, arXiv:2611.00868, resolves the frozen
`LiMedardConjecture.Statement` "word for word".

- **The paper exists.** Lei Yu, *"Noise Stability on the Hypercube: Order $7/8$"*, v1
  submitted 31 Oct 2026, the only version so far, 27 pp., cs.IT and math.PR. It is unrefereed.
- **The conclusion matches the frozen Statement exactly**, once the classical Parseval case
  $q = 2$ is added.
- **The theorem is conditional.** It begins *"Assume proposition 2"*. Prop. 2 is the balanced
  case of Prop. 3.5 of an OpenAI manuscript, "Hellinger contraction with arbitrary Boolean
  output bias" (24 Sep 2026). That manuscript is unrefereed, not on arXiv, and has no Lean
  formalization.
- **One part is independent of the OpenAI input.** Yu's low-correlation half (Prop. 4) does not
  use Prop. 2. Combined with a fixed-$\rho$ version of the exponent transfer (proved below),
  it gives the frozen Statement for $\rho \le 0.543$, i.e. crossover $\alpha \ge 0.2285$.
- **Catalog status.** `claimed-resolved` is kept, with an accurate note. "What is known" is
  corrected, as is the antigravity survey.

## Approach

1. Fetch the primary records: the arXiv API, the abstract page and the PDF of 2611.00868, and
   the cited OpenAI manuscript and its repository.
2. Compare Yu's Theorem 1 with the frozen Lean `Statement`, symbol by symbol.
3. Trace every external input of the proof and check the one citation that carries the
   main load (Prop. 2) against its source.
4. Spot-check Yu's scalar lemmas, and the conjecture itself at small $n$, in floating point.

## Claims

1. **[proved]** *(Statement match.)* For $q \in (1, 2)$, the frozen Lean inequality is
   exactly the reverse of Yu's inequality (3) with exponent $q$ and $\rho = 1 - 2\alpha$, where
   $\alpha$ is the catalog's crossover. For $q = 2$ it is Parseval. So "Theorem 1 + Parseval"
   is equivalent to `Statement`. The dictionary is in Details §1. There is no mismatch in the
   ranges of $n$, $\alpha$ ($\rho$) or $q$, in balanced versus general $f$, in the
   normalization of $T_\rho$, or in the functional: it is the one-sided
   $\mathbb{E}[(T_\rho f)^q]$, not a symmetrized one.
2. **[proved]** (in a cited unrefereed preprint) *If* Yu's Prop. 2 holds, then `Statement`
   holds. This is Yu, Theorem 1 with Props. 1, 4 and 6, plus Parseval.
3. **[proved]** *(The citation is accurate.)* Yu's Prop. 2 is literally the $m = 0$ case of
   Prop. 3.5 of the OpenAI manuscript. The three kernels $\lambda_1, \lambda_2, \lambda_3$ in
   Yu's Table 1 are the $(L, U, V)$ columns of rows 0–1, 2 and 3–6 of OpenAI Table 1. The bands
   $(0, 4/25]$, $[4/25, 3/10]$ and $[3/10, 21/25]$ are the unions of those rows' $s$-intervals.
   The kernel $G$ in OpenAI (3.2) is Yu's $\mathcal{G}_\lambda$ (14), with
   $H(2t-1) = 2\sqrt{t(1-t)}$, and OpenAI Lemma 3.4 gives $B(0) = 1$.
4. **[proved]** *(Fixed-$\rho$ exponent transfer.)* Fix $\rho \in (0, 1)$ and a balanced $f$.
   Suppose $\mathbb{E}[(T_\rho f)^a] \ge M_a(\rho)$ for some $a \in (0, 1)$. Then
   $\mathbb{E}[(T_\rho f)^q] \le M_q(\rho)$ for every $q \in (1, 2]$. The proof, from
   Laguerre's rule of signs, is in Details §2. This is Yu's Prop. 1, which cites
   Barnes–Özgür and Yu 2024, made explicit at a single $\rho$.
5. **[proved]** (conditional on Yu's Prop. 4, which is unrefereed but does **not** use the
   OpenAI input) `Statement` holds for every $n \ge 1$, $q \in (1, 2]$, balanced $f$ and
   crossover $\alpha \in [(1 - 0.543)/2, 1/2) = [0.2285, 1/2)$. This follows from Prop. 4
   ($a = 7/8$, every $0 \le \rho \le 0.543$) and Claim 4.
6. **[sketch]** (conditional on OpenAI Prop. 3.5, which has not been checked here, and on the
   correctness of arXiv:2611.00868) `Statement` holds in full.
7. **[heuristic]** *(Floating-point evidence, not proof.)*
   - Yu's scalar lemmas hold on fine grids, with the margins listed in Details §4.
   - Prop. 2 holds for all monotone balanced $f$ with $n \le 5$ on an $s$-grid of each band.
   - `Statement` has no counterexample among all monotone balanced $f$ with $n \le 5$ on a
     $51 \times 200$ $(q, \alpha)$ grid. By coordinate sorting, monotone $f$ suffice at each $n$.

## Details

### 1. Dictionary between the paper and the frozen statement

| | Lean `Statement` | Yu, arXiv:2611.00868 |
|---|---|---|
| cube | `Fin n → Bool` | $\{-1,1\}^n$ (relabeling) |
| $f$ | `(Fin n → Bool) → Bool`, value `true` ↦ 1 | indicator $f : \{-1,1\}^n \to \{0,1\}$ |
| balance | `2 * #{x : f x} = 2^n` | $\mathbb{E}f = 1/2$ |
| operator | `noiseOp n α f y` $= \sum_x \prod_i w(x_i, y_i) f(x)$ | $T_\rho f(x) = \mathbb{E}[f(Y) \mid X = x]$, flip prob. $p = (1-\rho)/2$ |
| noise | crossover `α ∈ (0, 1/2)` | $\rho \in [0, 1]$, $p = (1-\rho)/2$ |
| functional | $2^{-n} \sum_y (\texttt{noiseOp})^q$ (rpow, base $\ge 0$) | $\mathbb{E}[(T_\rho f)^q]$, uniform measure |
| bound | $(\alpha^q + (1-\alpha)^q)/2$ | $M_q(\rho) = (p^q + \bar p^q)/2$ |
| exponents | `1 < q ≤ 2` | Thm 1: $1 < q < 2$; $q = 2$ is Parseval (classical) |
| dimension | `1 ≤ n` | every $n \ge 1$ |

Here $w(x_i, y_i) = 1-\alpha$ if $x_i = y_i$ and $\alpha$ otherwise. This kernel is symmetric,
so `noiseOp` is the same operator as Yu's $T_\rho$, with $p = \alpha$. The certificate
`InfoTheory.Known.Certificates.LiMedardConjecture.dictator_moment` already shows that the
right-hand side is the dictator value for these exact objects. The only things that differ
are notation: the paper's $\alpha$ is the exponent and the catalog's $\alpha$ is the crossover.

### 2. Proof of Claim 4 (fixed-$\rho$ transfer)

Fix $\rho \in (0,1)$ and a balanced $f$. If $f$ is a signed dictator, equality holds for every
$q$. Otherwise set
$$N(q) := \mathbb{E}[(T_\rho f)^q] - M_q(\rho) = \sum_k c_k \lambda_k^q .$$
Here the $\lambda_k \in (0,1)$ are the distinct values among $\{T_\rho f(y)\} \cup \{p, \bar p\}$.
Each $c_k$ is the mass of $\{T_\rho f = \lambda_k\}$, minus $1/2$ if $\lambda_k = p$, minus
$1/2$ if $\lambda_k = \bar p$.

**Sign pattern.** Ordered by $\lambda_k$, the signs of the $c_k$ follow the pattern
$+, -, +, -, +$ (values below $p$; $p$; between $p$ and $\bar p$; $\bar p$; above $\bar p$),
with some blocks possibly absent or merged. So there are at most 4 sign changes. Laguerre's
generalization of Descartes' rule of signs (Pólya–Szegő, Vol. II, Part V) applies to
$x \mapsto \sum_k c_k e^{x \log \lambda_k}$. It bounds the number of real zeros of $N$,
counted with multiplicity, by the number of sign changes. So $N$ has at most 4 zeros.

**Known zeros and signs.**
- $N(0) = 1 - 1 = 0$.
- $N(1) = \mathbb{E}T_\rho f - 1/2 = 0$.
- $N(2) < 0$. By Parseval, $N(2) = \tfrac14 \sum_{k \ge 2} (\rho^{2k} - \rho^2) W_k$, and
  $W_1 < 1$ because $f$ is not a dictator. This is the rigidity argument of Yu §5.
- The hypothesis gives $N(a) \ge 0$.

**Contradiction.** Suppose $N(b) > 0$ for some $b \in (1, 2)$. Then $N$ has a zero in
$(b, 2)$. Near $q = 1$ there are two cases:
- If $N(a) = 0$, then $a$ is a further zero.
- If $N(a) > 0$, then $N > 0$ at $a < 1 < b$ and $N(1) = 0$. Either $1$ is a zero of even
  multiplicity, or $N$ has another zero in $(a, b)$.

Either way $N$ has at least 4 zeros, counted with multiplicity. That forces all four sign
changes, so the coefficient of the largest $\lambda_k$ is positive, and $N(q) > 0$ for all
large $q$. Since $N(2) < 0$, there is a fifth zero in $(2, \infty)$, which contradicts the
bound. Hence $N(b) \le 0$ on $(1, 2)$. The case $q = 2$ is Parseval. ∎

### 3. Proof structure of arXiv:2611.00868 and points to scrutinize

**Base exponent.** By Prop. 1 it suffices to prove the base exponent $a_0 = 7/8$.

**Low correlations, $0 \le \rho \le \rho_L = 0.543$ (Prop. 4).** Two cases, by the largest
first-level coefficient $m$:
- **Near a dictator ($m \ge 23/50$).** The reverse-hypercontractive bound of Yu 2024,
  Thm 4.6 (his Prop. 3), together with concavity in $\delta$ and Lemma 1 (Taylor/Cauchy
  estimates).
- **Otherwise ($m < 23/50$).**
  - Lemma 2 (first-level weight) gives $W_1 \le 3/4$.
  - The moment bounds (27)–(28) come from the Fourier expansion. The bound (29) comes from
    reverse hypercontractivity (Mossel–Oleszkiewicz–Sen), applied with negative exponents.
  - Explicit scalar majorants: (31) for $\rho \le 0.1$, and Lemma 3 with Table 2 for
    $0.1 \le \rho \le 0.543$.
  - Lemma 4 closes the gap.

**High correlations, $\sqrt{184}/25 \approx 0.54259 \le \rho < 1$ (Prop. 6), i.e.
$s = \sqrt{1-\rho^2} \le 21/25$.**
- The functional $H(t) = [(1-t)^{7/8} - (1-t)]/(1/8)$ is minorized by
  $c_\rho A + d_\rho K + \ell_\rho t + e_\rho$. The minorant touches $H$ twice, at $p$ and
  $\bar p$ (Prop. 5, via Lemmas 5 and 6).
- With $c_\rho > d_\rho > 0$, the combination $c_\rho A + d_\rho K$ is a positive combination
  of $G_+$ and $G_-$. Prop. 2, applied to $f$ and $1-f$, bounds $\mathbb{E}G_\pm \ge s$. This
  extends from increasing $f$ to all $f$ by sorting, since $G_\pm$ is concave (eq. (60)).

**What to scrutinize.**
- (i) **The external input.** Prop. 2 is OpenAI's Prop. 3.5. Its proof is a dimension
  induction whose scalar inequalities (OpenAI Lemma 3.4, including a full three-coordinate
  base case) are discharged by "finite exact arithmetic certificates" in its Appendix B.
  Nobody in this repository has checked it, and it is not formalized. OpenAI's Lean notes
  (`lean/docs/119.md`) cover only the companion Courtade–Kumar paper.
- (ii) **Prop. 1** is asserted by citation only. Claim 4 above supplies the argument.
- (iii) **Prop. 3** (Yu 2024, Thm 4.6) comes from a paper whose arXiv v5 records acceptance in
  *Ann. Appl. Probab.*
- (iv) **Thin margins.** Lemma 1 has
  $2^{-7/8}\mathcal{F}(\rho_L^2)/\rho_L^2 \approx 4.18 \times 10^{-5}$ against $1/25000$. The
  two correlation ranges overlap only by $\rho_L - \rho_H \approx 4.1 \times 10^{-4}$. Both
  are exact rational comparisons in the paper, and both are reproduced numerically below.
- (v) **The CAS checks are not public.** About 35 symbolic/CAS checks are delegated to a
  companion `NoiseStability_CAS_Verification.wl`. It is not attached to the arXiv record, and
  the paper gives no URL.
- (vi) **AI use.** The paper discloses that ChatGPT ("GPT-6 Astra") was used to develop the
  arguments and draft the manuscript.

I found no gap in the parts I read: the main text §§1–5 and the logic of how the lemmas are
combined. I did not re-derive Appendices A–F line by line, and I did not check the OpenAI
proof.

### 4. Numerical spot checks

The code is `attempts/li-medard-conjecture/code/check_yu_2611_00868.py` (numpy, about
3 s). It runs in double precision on finite grids. Output, 2026-11-28:

```
[C] rho_L - rho_H = 4.136e-04 (> 0 needed); s(rho_H) = 0.840000000000
[C] Lemma 1: ell > log 2: True; max F'' on grid = -1.259e-02 (< 0 needed); 2^(-7/8) F(rho_L^2)/rho_L^2 = 4.1777e-05 (> 1/25000 = 4e-05 needed)
[C] Table 2 row [0.1, 0.26]: Lemma 3 min residual = 1.97e-06 (>= 0 needed), side condition True; Lemma 4 min Delta = 4.3061e-04 (> 1/6000 = 1.6667e-04 needed)
[C] Table 2 row [0.26, 0.45]: Lemma 3 min residual = 1.90e-06 (>= 0 needed), side condition True; Lemma 4 min Delta = 1.6423e-03 (> 1/6000 = 1.6667e-04 needed)
[C] Table 2 row [0.45, 0.543]: Lemma 3 min residual = 1.68e-06 (>= 0 needed), side condition True; Lemma 4 min Delta = 1.8763e-04 (> 1/6000 = 1.6667e-04 needed)
[C] Lemma 5: theta in [0.8884, 0.9973] (inside (0, 1) needed); Prop 5: min minorant residual = -2.30e-10 (>= 0 up to rounding needed)
[B] min (E G_lambda(T f) - s) over grid = -8.62e-13 at (n, band, s) = (5, 1, 0.001)
[A] n=1..5: 1, 2, 4, 24, 621 monotone balanced functions
[A] max (moment - dictator moment) over grid = 3.33e-16 at (n, a, q) = (4, 0.1737, 2.0)
```

The values $-8.6 \times 10^{-13}$ in [B] and $3.3 \times 10^{-16}$ in [A] are rounding at
equality: dictators attain equality in both Prop. 2 and `Statement`. The Prop. 5 residual
$-2.3 \times 10^{-10}$ is rounding at the two contact points, where the derivatives are taken
by finite differences.

**What this does not establish.** The checks say nothing for $n \ge 6$, nothing off the
grids, and they are not interval arithmetic.

### 5. How hard would a Lean formalization be?

Very hard: a multi-month project, far beyond what `InfoTheory.Known` and `InfoTheory.Bridge`
provide.

**What exists.** The repository has, for this problem, only the certificate facts
(`dictator_moment`, `antiDictator_moment`, `statement_n_one`). It has parity characters and
Fourier coefficients, used for the Fourier-entropy problem, but nothing on Walsh–Fourier
analysis of the noise operator. There is not even Parseval for `noiseOp`, which the $q = 2$
case needs. There is no hypercontractivity or reverse hypercontractivity on the cube, no
compression/sorting lemma, and no Laguerre/Descartes rule for exponential sums.

**What a full proof needs.**
- (a) Those analytic foundations.
- (b) Yu 2024's Thm 4.6.
- (c) Several dozen explicit one-variable inequalities: Taylor expansions with Cauchy
  remainders, and polynomial identities up to degree 24. This is mechanical but laborious
  without an interval-arithmetic tactic.
- (d) Above all, the OpenAI Prop. 3.5: a dimension induction resting on finite rational
  certificates and a three-coordinate base case. OpenAI themselves formalized the companion
  Courtade–Kumar paper but not this one.

**Realistic first steps.** Certificate-level, and useful regardless of the outcome:
- Parseval for `noiseOp`, giving `Statement` at $q = 2$ for all $n$.
- Claim 4 (Laguerre transfer) as a standalone lemma.

## Verification

All sources were checked on 2026-11-28 by claude-opus-5-5.

**Yu's paper.**
- https://arxiv.org/abs/2611.00868 and http://export.arxiv.org/api/query?id_list=2611.00868:
  title, author, v1 of 31 Oct 2026 as the only version, categories, comment "27 pages",
  abstract.
- https://arxiv.org/pdf/2611.00868v1: full text read for §§1–5, Appendix G and the
  references. Theorem 1's "Assume proposition 2" is verbatim.

**The OpenAI manuscript.**
- https://github.com/openai/math/tree/main/preprints/Hellinger-contraction-with-arbitrary-Boolean-output-bias-September-24-2026
  (`main.pdf`): §3 (Lemma 3.2–3.4, Table 1, Prop. 3.5) read and compared with Yu's Prop. 2.
- The GitHub commits API for that path shows a single commit, `adc7f1241b`, dated
  2026-10-06.
- https://github.com/openai/math/blob/main/lean/docs/119.md and the
  `lean/ComparatorChallenges` listing: Lean coverage is the Courtade–Kumar and SoftChannel204
  comparators only.
- https://kisonecat.github.io/openai-math/theoretical-computer-science.html: a third-party
  index that lists the Hellinger paper with no Lean marker.

**Background references.**
- https://arxiv.org/abs/2410.10147 (v5, 2026-04-07; "Accepted for publication in the Annals
  of Applied Probability"). §5 confirms that its Li–Médard ranges are for the symmetrized
  conjecture, and states the $\hat q \to [\hat q, 2)$ transfer, citing Barnes–Özgür.
- https://arxiv.org/abs/1801.04462: Li–Médard, IEEE TIT 67(2) 2021. Conjecture 4.4 is
  verbatim the one-sided balanced conjecture for $1 \le \alpha \le 2$.
- https://arxiv.org/abs/1801.03344 is an unrelated paper (Da Prato–Lunardi, *BV functions in
  Hilbert spaces*). The problem file's old arXiv ID was wrong and has been fixed.
- https://arxiv.org/abs/2004.01277 (Barnes–Özgür): the equivalence is for **balanced** $f$
  and the **symmetrized** conjecture. The problem file's old wording ("arbitrary, not
  necessarily balanced") was wrong and has been fixed.

**Novelty and context searches.**
- arXiv API, `abs:"Li and Médard" OR abs:"Li-Médard" OR abs:"Li--Médard"`, sorted by date:
  the only 2025–2026 hit is 2611.00868 itself. Earlier hits are 2410.10147 (2024), "Common
  Information, Noise Stability, and Their Extensions" (2022), "On the Φ-Stability and Related
  Conjectures" (2021) and Barnes–Özgür (2020).
- arXiv API, `ti:"Hellinger contraction"` and `all:"arbitrary Boolean output bias"`: no hits.
  The OpenAI manuscript is not on arXiv.
- Web search for `"2611.00868"`: no comments, citations or refutations found.

**Not checked.** The problem file's "High-noise regime" bullet (Samorodnitsky, for the
one-sided statement) was not re-checked.

## Dead ends

- I looked for Yu's companion Mathematica file (`NoiseStability_CAS_Verification.wl`) on the
  arXiv record (no ancillary files) and in the paper (no URL) to re-run the CAS checks. I did
  not find it, so the CAS checks were not reproduced. The floating-point checks above stand
  in for a few of them.

## References

- L. Yu, "Noise Stability on the Hypercube: Order 7/8," arXiv:2611.00868v1, 31 Oct 2026.
- OpenAI, "Hellinger contraction with arbitrary Boolean output bias," manuscript, 24 Sep 2026,
  `github.com/openai/math`, `preprints/`.
- L. Yu, "Local optimality of dictator functions with applications to Courtade–Kumar and
  Li–Médard conjectures," arXiv:2410.10147v5 (accepted in *Ann. Appl. Probab.*).
- L. P. Barnes and A. Özgür, ISIT 2020, arXiv:2004.01277.
- J. Li and M. Médard, IEEE Trans. Inf. Theory 67(2):778–789, 2021, arXiv:1801.04462.
- E. Mossel, K. Oleszkiewicz, A. Sen, "On reverse hypercontractivity," arXiv:1108.1210.
- G. Pólya and G. Szegő, *Problems and Theorems in Analysis II*, Part V (Laguerre's rule of
  signs for exponential sums).
- Prior attempt consulted and corrected:
  `attempts/li-medard-conjecture/2026-11-27-antigravity-resolution-survey.md`.
