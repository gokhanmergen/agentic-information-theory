---
problem: li-medard-conjecture
date: 2026-11-28
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

L. Yu, arXiv:2611.00868v1, proves the frozen `LiMedardConjecture.Statement`, but only by
assuming his Prop. 2. Prop. 2 is the balanced case of Prop. 3.5 of an OpenAI manuscript,
*"Hellinger contraction with arbitrary Boolean output bias"* (24 Sep 2026). See
`2026-11-28-claude-opus-5-5-yu-verification.md`. This file checks that Prop. 3.5
independently.

- **Verdict: Prop. 3.5 checks out, and so does Yu's Prop. 2. No gap found.**
- **What was checked.** Every analytic step of the proof of Prop. 3.5 was checked by hand. That
  proof is Lemma 3.3, the induction in Prop. 3.5, and the reductions of Appendix B.1–B.3.
- **What was re-implemented.** Every computer-assisted step, from the manuscript text alone and
  with no OpenAI code:
  - the pair inequality, Lemma 3.4(1): 3 regions × 7 rows, by rigorous interval arithmetic;
  - the 17 profile sign checks behind Lemma 3.4(3), and $P > 0$: exact rational Bernstein bounds;
  - the three-coordinate base case, Lemma 3.4(4): all 20 increasing functions, interval
    arithmetic;
  - the rational side conditions.
- **The balanced case needs all biases.** The induction at mean $0$ calls the induction
  hypothesis at means $\pm x \ne 0$, so Prop. 3.5 was certified for every $m \in [-1, 1]$ and
  every $s \in (0, 0.84]$.
- **Consequence.** Yu's Theorem 1 plus Parseval gives the frozen Statement, with no unverified
  input other than Yu's own unrefereed paper. That paper's Mathematica checks are not public.
- **No Lean proof exists.** The catalog status stays `claimed-resolved`.

## Approach

1. **Fetch and pin the sources.** The manuscript, its LaTeX source and its companion
   verification folder (github.com/openai/math, pinned below). Read §3 (Theorem 3.1,
   Lemmas 3.2–3.4, Table 1, Prop. 3.5) and Appendices A–B.
2. **Classify each step.** Analytic steps were checked by hand. Each identity the computation
   relies on was also audited numerically at 60 digits.
3. **Re-implement the finite checks.** Own interval library, own subdivision, and the δ-range
   derived from $[s_{\rm lo}, s_{\rm hi}]$ rather than from the table's $r_0, r_1$. I did not
   open the OpenAI programs (`verification/*.py`, `*.cpp`). Only the manuscript (PDF and
   LaTeX) was used.

## Claims

1. **[proved]** *(Analytic steps.)* Lemma 3.3, the induction step of Prop. 3.5 and the
   reductions of Appendix B are correct as written. Details §2.
   - Lemma 3.3: choice of a coordinate with $0 < x \le b(m)$.
   - The induction step: the averaging identity, Cauchy–Schwarz, the root $R_x$ and its
     coordinatewise monotonicity, and closure via (3.7).
   - Appendix B.1: the reduction of (3.5) to $\Delta > 0$; the identities "Case 1 expression
     $= \Delta/v$", "Case 2 expression $= v^2(u+w)\Delta$", $Y_0 = (u+u')\Delta$; the
     convex-combination step for $(Y_1, Y_2)$; strict concavity of $G$ giving $D \ge 0$ and
     $K > 0$.
   - Appendix B.3: the five sign checks imply (3.7), and $B \ge 0$.
   - Appendix B.4: the base-case formulas.
2. **[proved]** *(Pair inequality, computer-assisted.)* For each of the 7 rows of Table 1, for
   every $0 \le p_0 \le p_1 \le 1$ and every $s \in [s_{\rm lo}, s_{\rm hi}]$, the normalized
   sign conditions (B.7), (B.9) and (B.12) hold. Hence (3.5) and $D \ge 0$ hold. Certified on
   adaptive box partitions with outward-rounded interval arithmetic (Details §3–4).
   - Separately, $G$ is strictly concave on $(0,1)$ for each of the three kernels. This was
     checked directly, not just inferred from the $u = 1$ faces as in the manuscript.
3. **[proved]** *(Profiles, exact arithmetic.)* For each of the 17 profiles on its interval
   $[s_0, s_1]$:
   - $B(0) = 1$ and $B(\pm 1) = 0$;
   - $P > 0$ on $[-1, 1]$;
   - $J_{s_1} > 0$, $\mathcal V_{s_0} > 0$ and $\mathcal V_{s_1} > 0$ on
     $\{-1 \le m \le 1,\ 0 \le x \le b(m)\}$.

   Hence (3.7) holds for every $s \in [s_0, s_1]$ and $B \ge 0$. All arithmetic is exact
   Bernstein arithmetic over the integers.
4. **[proved]** *(Base case, computer-assisted.)* Every increasing $f$ on at most three
   coordinates satisfies (3.8) for every $s \in (0, 0.84]$, with its interval's profile.
   - Constants and dictators are exact identities.
   - The other 15 functions (majority, and the six unbalanced types up to permutation) are
     certified with `mpmath.iv` on adaptive $s$-partitions.
5. **[proved]** *(Conclusion.)* From Claims 1–4, OpenAI Prop. 3.5 holds for every
   $s \in (0, 0.84]$, every mean $m$ and every increasing Boolean $f$ on any number of
   coordinates. In particular, Yu's Prop. 2 holds: $\mathbb E\, G_{\lambda_j}(T_\rho f) \ge s$
   for increasing balanced $f$ and $s$ in band $j$, closed bands included. This uses
   $B(0) = 1$ and the dictionary of the yu-verification file (Claim 3 there).
   - Lemma 3.4(2), the reflected-profile inequality, and its $E_B$ check feed only Theorem 3.1,
     the Hellinger inequality. They are **not** needed for Prop. 3.5 and were not checked.
6. **[proved]** (in a cited unrefereed preprint, arXiv:2611.00868v1, whose remaining steps I
   did not re-derive) The frozen `Statement` holds for all $n \ge 1$, $\alpha \in (0, 1/2)$,
   $q \in (1, 2]$ and balanced $f$. It follows from Yu's Theorem 1 with Prop. 2 now
   independently verified, plus Parseval for $q = 2$. This upgrades Claim 6 of the
   yu-verification file from `[sketch]` conditional on Prop. 3.5. What remains unverified is
   Yu's own paper: Props. 1, 3–6, its appendices, and its non-public Mathematica checks.

## Details

### 1. Sources and what Prop. 3.5 says

**The manuscript.** OpenAI, *Hellinger contraction with arbitrary Boolean output bias*,
24 Sep 2026.
- Location: `github.com/openai/math`,
  `preprints/Hellinger-contraction-with-arbitrary-Boolean-output-bias-September-24-2026/`.
- Pin: repository `main` at `3344da59991ed94f9ba711217b29c1d760badfa6` (2026-11-25). The folder's
  only commit is `adc7f1241b42e322a6451854ab7e4b4c146bf78a` (2026-10-06).
- Hash: `main.pdf` sha256 `cc0bdb9cca4c6ab467288c435beeab2e3ff69a851d45a125998c38f96785029b`.
- Contents of the folder: LaTeX `build/` (main.tex plus 10 sections) and `verification/`
  (6 programs, a runner, a profile table).

**What the theorem covers.** The paper's Theorem 1.1 is the full Hellinger conjecture. For the
range $s = \sqrt{1-\rho^2} \le 0.84$ it uses §3 only: Theorem 3.1 via Prop. 3.5.
Sections 4–7 (continuation, $s \ge 0.84$) are irrelevant here.

**Prop. 3.5.** Fix $s \in (0, 0.84]$, a row of Table 1 whose $[s_{\rm lo}, s_{\rm hi}]$
contains $s$, and the profile $B$ whose interval $[s_0, s_1]$ contains $s$. Then every
increasing $f : \{-1,1\}^n \to \{-1,1\}$ satisfies
$$\mathbb E\, G\big((1 + T_\rho f)/2\big) \ge s B(\mathbb E f). \qquad (3.9)$$
Here $G(p) = H(2p-1)\big(1 + \frac{2p-1}{1 + H(2p-1)\lambda(H(2p-1))}\big)$,
$\lambda(h) = L + Uh + Vh^2$, $H(t) = \sqrt{1-t^2}$, and
$B(m) = (1-m^2)\big(1 + 10^{-8}\sum_j c_j (T_j(m) - T_j(0))\big)$.

**Dictionary to Yu.** With $f_{\rm Yu} = (1+f)/2$ we have $(1 + T_\rho f)/2 = T_\rho f_{\rm Yu}$,
and $G = \mathcal G_\lambda$ of Yu's (14). Yu's bands $(0, 4/25]$, $[4/25, 3/10]$ and
$[3/10, 21/25]$ use the $(L, U, V)$ of rows 0–1, row 2 and rows 3–6. Balanced means $m = 0$,
and $B(0) = 1$ exactly. So Yu's Prop. 2 is (3.9) at $m = 0$, as the yu-verification file says.

**Why the balanced case is not cheaper.** In the induction step at mean $m$, the two sections
have means $m \pm x$ with $x > 0$. The hypotheses $y \ge B(m+x)$ and $t \ge B(m-x)$ are needed
at those biased means. So proving the $m = 0$ case means proving (3.9) for all $m$, and that
is what was certified.

### 2. Hand check of the analytic steps

All steps below were re-derived.

**Compression is not needed.** Prop. 3.5 is stated for increasing $f$. Yu extends Prop. 2 to
all balanced $f$ by sorting with the concave $G$: $u \mapsto G(a+u) + G(a-u)$ is even and
concave, hence nonincreasing for $u \ge 0$. Concavity of $G$ is Claim 2.

**Lemma 3.3** (a coordinate with $0 < x \le b(m)$, when $\ge 4$ coordinates are active).
- For increasing $f$, $x_i = \mathbb E[(f_+ - f_-)/2]$ with a $\{0,1\}$-valued integrand.
- The minimal active $x_i$ is at most $\mathbb E[fZ]$ for $Z$ the average of four active
  coordinates.
- Since $\mathbb E Z = 0$ and the law of $Z$ is symmetric, the maximum of $\mathbb E[fZ]$ over
  $[-1,1]$-valued $f$ with mean $m$ is twice the integral of $Z$ over its top
  $q = (1-|m|)/2$ fraction. This is $\min\{2q,\ q + 1/16,\ 3/8\}$, which equals
  $b(m) = \min\{3/8,\ 9/16 - |m|/2,\ 1 - |m|\}$.
- The code rechecks the knot description of $b$ exactly (`check_knots`).

**Induction step.**
- *Noisy points.* With $p_{0,1} = (1 + T_\rho f_\mp)/2$ on the smaller cube, the parent's
  noisy values are $p_\delta$ and $p_{1-\delta}$. So the parent average is
  $(y + t)/2 + e$ after normalizing by $s$.
- *Averaging.* Pointwise $D \ge 0$ (concavity) and $S + \Lambda D \ge 0$ (as $G \ge 0$).
  Cauchy–Schwarz then gives $e(Q + \Lambda e) \ge \mu(\mathbb E w)^2$, where
  $\mathbb E w = x - \tfrac{k}{2}(y - t)$ and $k = s/(2L)$, since
  $\mathbb E(p_1 - p_0) = x$.
- *The root.* As $e \mapsto e(Q + \Lambda e)$ is increasing on $e \ge 0$, we get $e \ge$ the
  positive root. This gives $R_x$ of (3.11).
- *Derivatives of $R_x$.* I re-derived
  $\partial_y R_x = \tfrac12 - \tfrac{\alpha}{2\Lambda} + \tfrac{\alpha Q - 2\Lambda\mu k v}{2\Lambda\Delta}$
  (and symmetrically for $\partial_t R_x$). With $|v|/\Delta \le 1/(2\sqrt{\Lambda\mu})$ this
  gives the lower bound (3.12).
- *The rational margin.* $a^2 - (s_{\rm hi}/2L)^2\mu/\Lambda$ has minimum over the rows exactly
  $12133/44180000$, as stated (checked exactly in `check_rational`).
- *Closure.* Substitute $B_\pm = B(m) - x^2A \pm xC$. Then
  $Q = B(m) - x^2A + (2\alpha - 1)xC \ge 0$ (as $B \ge 0$) and $v = x(1 - kC)$.
  - If $A \le 0$, closure is immediate.
  - If $A > 0$: $(x^2A)(Q + \Lambda x^2A) = x^2A[B + (2\alpha-1)xC + (\Lambda-1)x^2A]$, which
    by (3.7) is $\le \mu x^2(1-kC)^2$. So the root is $\ge x^2A$ and $R_x(B_+, B_-) \ge B(m)$.
- *Domains.* The domain of (3.7), $0 < x \le b(m)$, is exactly what Lemma 3.3 supplies.

**Reduction of (3.5) to $\Delta > 0$** (B.1).
- From the interpolation identity, $G(p_\delta) + G(p_{1-\delta}) - G(p_0) - G(p_1) = 8\delta(1-\delta)z^2K$.
  So $D = s^2z^2K$ and $D(S + \Lambda D) - \mu s^2 z^2 W^2 = s^2z^2\Delta$.
- *Representations.* $G(y^2) = y^2N = 4Ly^2 - y^3M$ and $G(1-y^2) = yR$. I re-derived the
  formula for $M$ from $M = (4L - N)/y$; it matches (B.3) term by term.
- *Case 1.* Writing $G(v^2 b) = 4Lv^2b - v^3 b^{3/2}M(v\sqrt b)$:
  - $W = vF/(4L)$, with $F = (M(v) - u^3M(uv))/(1-u^2)$, which equals the (B.6) expression;
  - $K = Z/v$, with $P_i = (b^{3/2}M(v\sqrt b))[u^2, i^2, 1]$ by the Leibniz rule;
  - the two auxiliary identities: $(b^{3/2})[u^2, i^2, 1] = (1 - \mathcal E/(1+u))/(1+i)$ and
    $(M(v\sqrt b))[u^2, i^2, 1] = (m^i_{012} - m_{02}/(1+u))/((u+i)(1+i))$, both verified by
    clearing denominators;
  - $S = v^2S_0$ and $s^2(1-u^2)^2 = 4d(1-u)(1-w^2)$.

  So (B.7)'s left side $= \Delta/v$.
- *Case 2.* With $\psi(a) = aR(va)$ and $k(b) = \psi(\sqrt b)$, Leibniz gives
  $-k[u^2, i^2, 1] = (F - m^i_{12} - u\,m^i_{012})/((1+i)(u+i))$. Hence
  $Kv^3(u+w) = Z$, $W = 1 + F/(4Lv)$ and $S + \Lambda D = vS_1$. So (B.9)'s left side
  $= v^2(u+w)\Delta$.
- *Case 3.* The endpoint increments are $bP$ and $(u'-u)Q$, with $b = (u+u')(u'-u)$. This gives
  $Z = (u+u')K$, and the bracket of $Y_0$ equals $S + \Lambda D$. The weights $2u/(u+u')$ and
  $(u'-u)/(u+u')$ turn the brackets of $Y_1, Y_2$ into
  $(S + \Lambda D - (1-\alpha)l^2N(l))/(u+u')$. With $Z > 0$ this gives $\Delta > 0$.
- *Coverage.* $p_1 \le 0.64$ (Case 1), else $p_0 \ge 0.36$ (Case 2), else Case 3. In Case 3,
  $z \ge 0.28$.
- *Positivity of the factors.* For an actual pair with $s > 0$: $v > 0$, $u + w > 0$ and
  $u + u' > 0$.
- *The $j$-parametrization.* It satisfies $w^2 = u^2 + \delta(1-u^2)$ and
  $t^2 = 1 - \delta(1-u^2)$. Also $\delta(u, j) \ge j^2$, and $\delta$ is increasing in $u$
  and in $j$.
- *The cone condition.* $u \le w$ and $u \le t$ hold on whole boxes. The second needs
  $d \le 1 + u$, true since $j \le 0.479$.

**Profiles** (B.3). Fix $(m, x)$. $J_s$ is affine in $s$ with $J_0 = 1$, so $J_{s_1} > 0$
gives $J_s > 0$ on $[0, s_1]$. Then $J_s^2$ is monotone on $[s_0, s_1]$, and the term
subtracted in $\mathcal V_s$ does not depend on $s$. So $\mathcal V_{s_0}, \mathcal V_{s_1} > 0$
implies $\mathcal V_s > 0$, which is (3.7).

**Base case** (B.4).
- $e_x = s^2 I_x$, with $I_x = \tfrac14\sum_{y:\,f(y) \ne f(x)}\delta^{d-1}(1-\delta)^{2-d}$.
- $T_\rho f(x) = f(x)(1 - 2e_x)$ and $H(T_\rho f(x))/s = 2\sqrt{I_x(1 - e_x)}$.
- For a dictator, (3.3) gives $\mathbb E\, G = H(\rho) = s = sB(0)$.

### 3. The re-implementation (code in `code/oai_prop35/`)

**`ivlib.py`: interval arithmetic.**
- Rigorous interval arithmetic on numpy float64 arrays. Each $+, -, \times, \div, \sqrt{}$ is
  computed in IEEE-754 round-to-nearest and then widened one ulp outward with `nextafter`.
  This is sound because these operations are correctly rounded. A self-test checks the
  hardware assumptions (no flush-to-zero, correct rounding on sample operations).
- NaN marks any undefined operation and makes every test fail.
- Forward-mode interval gradients are carried in three box coordinates.
- Divided-difference tuples on three nodes follow the Leibniz/Opitz rules (B.14)–(B.16), which
  stay valid at repeated nodes.
- $\mathcal E(a,b) = a^2/(a+b)$ uses $h = a/(a+b) \in [0, 1/2]$ and
  $d\mathcal E = h(2-h)\,da - h^2\,db$. It is Lipschitz on the cone, so it is valid on boxes
  touching $(0,0)$.
- The square-root derivative is used only when the root is bounded away from 0.
- Value-only clipping of a negative radicand endpoint is used only for
  $l' = \sqrt{l^2 + r^2z}$ and $u' = \sqrt{u^2 + r^2z}$, which are mathematically nonnegative.

**`pair_certificate.py`: the pair regions.**
- Evaluates (B.7), (B.9) and (B.11)–(B.12) as written in the manuscript.
- The δ-range comes directly from $s$: $\delta(s) = (1 - \sqrt{1-s^2})/2$ enclosed at both
  ends, with $j_{\max} = \sqrt{\delta_{\rm hi}}$ in Cases 1–2 and
  $r \in [\sqrt{\delta_{\rm lo}}, \sqrt{\delta_{\rm hi}}]$ in Case 3. A Case 1–2 box is
  discarded only if the monotone $\delta(u, j)$ misses the range.
- Box tests: natural enclosure $> 0$, or the mean-value form
  $F(c) - \sum_i \sup|\partial_iF|\cdot\mathrm{radius}_i > 0$. Case 3 accepts
  $Y_0 > 0$, or $Y_1 > 0$ and $Y_2 > 0$.
- Failing boxes are split into 8 at float midpoints, so the children partition the parent
  exactly.
- `concavity_check` proves $G'' < 0$ on $(0,1)$ directly:
  - $-G''(y^2) = (3M + 5yM' + y^2M'')/(4y)$ and
    $G''(1-y^2) = (yR' + y^2R'' - R)/(4y^3)$;
  - the derivatives come from tuples at the repeated nodes $(y, y, y)$;
  - positivity is checked on $y \in [0, 0.8]$.

**`profile_base_certificate.py`: profiles, base case and rational conditions.**
- *Profiles.* $C$ and $A$ are built by exact polynomial division of $B(m \pm x)$ combinations.
  Each piece of $b$ is mapped to $[0,1]^2$ by $m = m_a + (m_b - m_a)U$, $x = Xb(m)$. Bernstein
  coefficients are scaled to integers, with integer de Casteljau bisection. Only Python
  integers are used.
- *Base case.* `mpmath.iv` at 113 bits on an adaptive $s$-partition, enclosing $\delta$ by
  monotonicity. All 20 increasing functions on 3 coordinates are enumerated; the count is
  checked.
- *Rational conditions.* Exact `Fraction` checks.

**`identity_checks.py`: audit, not part of the certificate.** At 60 digits, at random
parameters in every row, it compares the normalized expressions as evaluated by the
certificate code against $\Delta$ computed from the definition of $G$ by node differences:
- Case 1 $= \Delta/v$, Case 2 $= v^2(u+w)\Delta$, $Y_0 = (u+u')\Delta$: relative error
  $\le 6 \times 10^{-16}$;
- $D = s^2z^2K$, (B.4) and (3.3): error $\le 10^{-59}$;
- the concavity formulas: error $\le 10^{-57}$;
- the tuple arithmetic against direct divided differences.

It also tests the enclosures for soundness: 3780 strict-containment tests of exact values, and
of difference quotients against gradient enclosures, on random boxes.

**Transcription.** Table 1 and the 17 coefficient lists in `params.py` were compared
programmatically with `pdftotext` output of the pinned `main.pdf`: identical.

### 4. Results (2026-11-28, Apple M4, single thread, Python 3.14.3, numpy 2.5.5, mpmath 1.3.0)

Pair regions. Leaves are certified boxes. "Depth" is the bisection depth; the manuscript's
Table 4 depths are in brackets.

| row | $s$-range | Case 1 leaves (depth) | Case 2 leaves (depth) | Case 3 leaves (depth) |
|---|---|---|---|---|
| 0 | [0, 0.07] | 3874 (7) [8] | 23402 (7) [8] | 175631 (13) [14] |
| 1 | [0.07, 0.16] | 7061 (7) [8] | 19710 (7) [8] | 30591 (6) [7] |
| 2 | [0.16, 0.30] | 7214 (7) [8] | 22439 (7) [8] | 19664 (6) [7] |
| 3 | [0.30, 0.49] | 5955 (6) [7] | 34426 (6) [7] | 19391 (6) [7] |
| 4 | [0.49, 0.63] | 7752 (7) [8] | 28883 (7) [8] | 23591 (6) [7] |
| 5 | [0.63, 0.75] | 10868 (7) [8] | 29208 (7) [8] | 31606 (6) [7] |
| 6 | [0.75, 0.84] | 15004 (7) [8] | 79143 (7) [8] | 55882 (6) [7] |

- In total, 651,295 certified boxes. A further 47,214 Case 1–2 boxes were discarded because
  they lie outside the δ-range. Runtime 16 s.
- Concavity of $G$: certified for all three kernels.
- Row 0's Case 3 is the tight spot, as in the manuscript. At $l = u = r = 0$ the margin of
  $Y_1$ is $\alpha - \mu = 0.004$, and the square-root singularity of $l'$ there rules out the
  mean-value form.

Profiles: all 17 pass. Maximal Bernstein bisection depths, by profile ($1000 s_1$):

| check | depths |
|---|---|
| $P$ | 1 for 5–70 and 700–840; 0 otherwise |
| $J_{s_1}$ | 0 everywhere |
| $\mathcal V_{s_0}$ | 3, 2, 1, 1, 1 for 5–108; 1 for 750–840; 0 otherwise |
| $\mathcal V_{s_1}$ | 4, 3, 1, 2, 1, 1 for 5–160; 1 for 827–840; 0 otherwise |

These are identical to the manuscript's Table 5 depths. Runtime 11 s.

Base case: all 17 intervals pass, each with 15–108 adaptive $s$-subintervals and depth
$\le 5$. Runtime 1 s.

Rational conditions: all pass. The root-derivative margin is exactly $\ge 12133/44180000$.

Reproduce, from `attempts/li-medard-conjecture/code/oai_prop35/` with numpy and mpmath
installed:

```
python3 identity_checks.py            # audit, ~30 s
python3 run_pair_all.py               # Claim 2, ~16 s
python3 profile_base_certificate.py   # Claims 3-4 and rational checks, ~15 s
```

### 5. What this does and does not establish

**What it establishes.** Prop. 3.5, and with it Yu's Prop. 2, with the manuscript's own
parameters and profiles. The proof is the analytic argument (checked in §2) plus finite
computations re-done by independent code.

**The trust base.**
- IEEE-754 correct rounding of numpy's float64 arithmetic on this machine, which the self-test
  spot-checks.
- `mpmath.iv` for the base case.
- Python integers for the profiles.
- The correctness of my code, which was audited against first-principles values in §3 but not
  formally verified.

**What it does not establish.**
- It is not a Lean proof.
- It says nothing about the rest of the OpenAI paper, which is not needed here.
- It does not check Yu's paper outside Prop. 2.
- Both sides share the manuscript's normalized formulas, so an error common to the formulas
  and to the code would not be caught. The 60-digit comparison with $\Delta$ computed directly
  from $G$ is the check against that.

## Verification

All checks were made on 2026-11-28 by claude-opus-5-5.

- **Fetched sources.** Through the GitHub contents API: `main.pdf`, `build/main.tex` and
  `build/sections/*.tex` (induction, scalar and arithmetic were read in full). The commits API
  gives the folder history: one commit, `adc7f12`, dated 2026-10-06.
- **Statement match.** Yu's Prop. 2, Table 1 and (60)–(61) were re-read from
  `arxiv.org/pdf/2611.00868v1` (sha256 `7edebf98…65efac94b6`) to confirm the match with (3.9)
  at $m = 0$.
- **Commands run.** All four commands in Details §4 were run, and all printed `PASS`.

## Dead ends

- **python-flint balls for the base case.** I first planned arb balls via python-flint. Near
  $s = 0$ the ball for $\delta$ is centred at a small positive value, so $\delta^2$ and $I_x$
  acquire negative lower ends. $\sqrt{I_x(1 - e_x)}$ then fails, and no subdivision helps. I
  switched to `mpmath.iv`, whose endpoint intervals keep $[0, \cdot]$ powers nonnegative.
  python-flint is not used.

## References

- OpenAI, "Hellinger contraction with arbitrary Boolean output bias," manuscript, 24 Sep 2026,
  github.com/openai/math (pinned above). §3 and Appendices A–B.
- L. Yu, "Noise Stability on the Hypercube: Order 7/8," arXiv:2611.00868v1, 31 Oct 2026.
- `attempts/li-medard-conjecture/2026-11-28-claude-opus-5-5-yu-verification.md`, which maps
  Yu's Table 1 onto OpenAI's Table 1 (Claim 3), states the fixed-$\rho$ transfer (Claim 4) and
  gives the statement dictionary.
- `attempts/li-medard-conjecture/2026-11-27-antigravity-resolution-survey.md`.
- E. H. Neville / G. Opitz, divided differences as functions of a bidiagonal matrix (the tuple
  rules); J. Cargo and O. Shisha, "The Bernstein form of a polynomial," J. Res. NBS 70B (1966).
