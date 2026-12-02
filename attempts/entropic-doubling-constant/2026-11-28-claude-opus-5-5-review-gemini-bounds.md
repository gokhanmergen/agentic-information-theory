---
problem: entropic-doubling-constant
date: 2026-11-28
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

This is an adversarial review of `2026-11-27-gemini-4-neon.md`, which reached `main` in commit
e9bc55b without independent review. That file claims an upper bound
$C' \le 6+\sqrt{15} \approx 9.8730$ for the two-variable entropic PFR constant, hence
$C_* \le 3+\sqrt{15}/2 \approx 4.9365$, where Liao (2024) had 10 and 5. It also claims a lower bound
$C_* \ge C_{\mathrm{Bern}} \approx 1.170759$, the exact supremum for $n = 1$.

**Verdict: the proof is sound, but the bound is not the best known.**
- The two bounds point in opposite directions and agree with each other and with the catalog:
  $1.1707 \le C_* \le 4.9365$. The lower bound is the same number the catalog maintainers recorded
  (commit 28382bf, worst ratio 1.1707 for $n \le 4$). Nothing here touches the frozen
  `Statement` ($C = 2$).
- I checked the upper-bound argument line by line and found no error. It is a pen-and-paper chain
  of Shannon inequalities, not an LP certificate. The gemini scripts only run floating-point
  sanity checks: `verify_exact_proof.py` evaluates the multipliers in floats, and
  `two_var_descent_lp.py` is a float HiGHS LP. I re-ran the decisive scripts. I also checked
  every Shannon step on 640 random laws, and the endgame multiplier identity in exact rational
  arithmetic.
- **The novelty claim fails.** Song and Yue, arXiv:2608.30336v2 (15 Sep 2026, before the gemini
  file), state two-law and diagonal bounds of $7.792457$ (Cor. A.5) and
  $1257363397/400000000 \approx 3.1434$ (Cor. 4.17). Both are stronger than gemini's. That
  preprint is unrefereed, computer-assisted (exact rational certificates) and AI-assisted, and I
  have not checked it. What gemini adds is a short, human-checkable proof of a bound strictly
  between Song–Yue and Liao.
- The exact $n = 1$ value (gemini Claim 3) is correct. The rest of gemini's claims are labelled
  correctly.

## Approach

1. I read the problem file, the Lean `Statement`, the gemini attempt, and Liao (arXiv:2404.09639,
   full text). Gemini's descent is Liao's Lemma 7–8 framework: $\tau_A = d[\,\cdot\,;X^0]$,
   $\tau_B = d[\,\cdot\,;Y^0]$, and $\varphi = d + \eta(\tau_A+\tau_B)$ minimised. The dictionary
   from gemini to Liao: $U_1 = T$, $U_2 = V$, $U_3 = W$, $V_3 = \bar W$, $I_{12} = I_1$,
   $I_{13} = I_2$.
2. I re-derived each step of gemini's Claim 1 proof by hand (below).
3. I wrote an independent script, `code/review_opus_bound_B.py`, and re-ran the gemini scripts
   under the shared throttle.
4. I searched the literature for post-Liao improvements: web searches for an improved entropic
   PFR constant (2025–2026) and for Marton's conjecture with an improved exponent. This found
   Song–Yue, and I read its full text (v2).

## Claims

1. **[proved]** *(Gemini Claim 1 is correct.)* Every step in the proof that
   $d[X^0;U_H]+d[Y^0;U_H] \le (6+\sqrt{15})\,d[X^0;Y^0]$ is valid. The new ingredient is
   "Bound B". It is Liao's two admissibility conditions applied to the single endgame pair
   $(T, \bar W)$ conditioned on $(V,S)$. It uses the fact that, given $(V,\bar V)$, the
   variables $X_1$ and $Y_1$ are conditionally independent, and so are $Y_1$ and $Y_2$.
   Liao instead averages three pairs and uses the cruder bounds (12)–(17).
2. **[proved]** *(Gemini Claims 1–2 are not the best known bounds.)* $6+\sqrt{15} > 7.792457$
   and $3+\sqrt{15}/2 > 1257363397/400000000$. The right-hand values are the two-law and
   diagonal constants stated in Song–Yue, arXiv:2608.30336v2, Cor. A.5 and Cor. 4.17. The
   comparison is trivial arithmetic. Whether Song–Yue is correct is **not** checked here.
   Gemini's novelty statement ("strictly improve the published entropic PFR constant") is true
   only against Liao (2024).
3. **[proved]** *(Gemini Claim 3 is correct and agrees with the catalog.)*
   $\sup_{X \text{ on } \mathbb{F}_2} R(X) = 1/(4h_2(2p_*(1-p_*))-2) = 1.17075878083781\ldots$,
   with $h_2(p_*) = 1/2$. This equals the catalog's $C_* \ge 1.1707$, so the two bounds are
   consistent. The lower bound $C_* \ge 1.17075\ldots$ needs only the single example
   $\mathrm{Bern}(p_*)$, where $\min_H d = 1/4$ exactly. It is therefore rigorous, not merely
   numerical.
4. **[proved]** *(Repair of a terse step in gemini Claim 3.)* For $X = U_V \otimes Z$ with
   $Z \sim \mathrm{Bern}(p_*)^{\otimes m}$, every subspace $H$ has $d[X;U_H] \ge m/4$.

## Details

### 1. Line-by-line check of gemini Claim 1

Notation is as in the gemini file. Write $k = d[X_1;X_2]$ for a minimiser $(X_1,X_2)$ of
$\tau = d + \eta(d[\cdot;X^0] + d[\cdot;Y^0])$, and assume $k > 0$.

- **Exact identities (1)–(3).**
  - (1): $I_{12}-I_{13} = H(U_2|S)-H(U_3|S)$ because $H(U_1,U_2|S) = H(U_1,U_3|S)$. Moreover
    $H(U_2|S) = H(U_1|S) = h_{\rm avg}+k-d[U_1;V_1]$ and
    $H(U_3|S) = h_{\rm avg}+s-k-d[U_1;V_1]$, which gives (1).
  - (2) and (3) are GGMT Cor. 4.2 (Liao's Lemma 5) with $(R_1,R_2,R_3,R_4)$ equal to
    $(X_1,X_2,X_2',X_1')$ and $(X_1,X_1',X_2,X_2')$ respectively.
- **(4), (P), (Q).** These are Liao's (5)–(11) in different notation. The increment bounds use
  only Lemma 1.1 and $H(A+R|Z) \le H(A+R)$. Both inequalities point the right way: the
  increments are bounded above, so the distance at the comparison pair is bounded below.
- **(5).** This is entropic BSG (GGMT Lemma A.2, Liao Lemma 6) applied to $(U_1,U_3)$ given $S$,
  with $U_1+U_3 = U_2+S$. Then $2H(U_2|S)-H(U_1|S)-H(U_3|S) = I_{12}-I_{13}$, so the right-hand
  side is $I_{12}+2I_{13}$. This matches Liao's footnote 4.
- **Bound B (6).** $(U_2,S)$ is in bijection with $(U_2,V_2) = (X_1+X_2', X_2+X_1')$. The pairs
  $(X_1,X_2')$ and $(X_2,X_1')$ are independent of each other and of $(X^0,Y^0)$. So, given
  $(U_2,V_2)$:
  - $X_1$, $X_2$ and $X^0$ are mutually independent;
  - $X_2$, $X_2' = X_1+U_2$ and $Y^0$ are mutually independent.

  Lemma 1.1, applied pointwise, then gives
  $H(U_1+X^0|U_2,S) - H(X_1+X^0|U_2) \le H(U_1|U_2,S) - H(X_1|U_2)$, and the analogous bound
  for $V_3 = X_2+X_2'$ against $Y^0$. Next, $H(X_1|U_2) = H(X_2|V_2) = h_{\rm avg}-k$,
  $H(U_1|U_2,S) = H(U_1|S)-I_{12}$, and $H(V_3|U_2,S) = H(U_3|S)-I_{13}$; the last uses
  $I(U_2:U_3|S) = I_{13}$, from the symmetry $X_2 \leftrightarrow X_2'$. Together these give
  $g \le 3k - I_{12} - d[U_1;V_1]$ with no use of minimality. Substituting (4) then gives
  $g \le (2+\eta)k - I_{12}$.
- **Endgame.** Minimality at the diagonal conditional pair $(U_1|(U_2,S), V_3|(U_2,S))$ gives
  $k \le (1-\eta)I_{12} + 2I_{13} + (2\eta+\eta^2)k$. With
  $c_P = (1-4\eta+\eta^2)/(1-\eta) > 0$ and $c_Q = 2/(1-\eta) > 0$, the combination
  $c_P\cdot$(P) $+ c_Q\cdot$(Q) bounds $(1-\eta)I_{12}+2I_{13}$ by $(6\eta-2\eta^2)k$. Hence
  $k \le (8\eta-\eta^2)k$, a contradiction for $\eta < 4-\sqrt{15}$. Finitely many subspaces and
  $\eta \uparrow 4-\sqrt{15}$ then give $C' = 2+1/(4-\sqrt{15}) = 6+\sqrt{15}$.

I found no gap. Lemma 1.4 (zero distance implies cosets of one subspace) has a sloppy proof in
the gemini file, but it is a standard cited result (Tao 2010; GGMT).

**Remark.** gemini's LP without Bound B reproduces GGMT's $\eta^* = \sqrt{17}-4$ (giving
$6+\sqrt{17}$), not Liao's $1/8$. Bound B and Liao's three-pair averaging are therefore different
improvements. Whether combining them improves $4-\sqrt{15}$ was not tested by gemini or by me.

### 2. Literature: Song–Yue (2026)

Z. Song and S. Yue, *An improvement to the upper bound for Marton's covering conjecture*,
arXiv:2608.30336v2 (v2 dated 15 Sep 2026). From the full text:
- Corollary 4.17: $2\,d[X;U_V] \le \frac{1257363397}{200000000}\, d[X;X]$, i.e.
  $C_* \le 3.1434$.
- Corollary A.5: $d[X;U_V]+d[Y;U_V] \le \frac{7792457}{1000000}\, d[X;Y]$.
- Theorem 4.21: covering exponent $5.287$.

The method uses 85 hypotheses on chain powers of a common admissible penalty, a contraction
factor $1-10^{-13}$, and coefficients certified by exact rational linear systems. An auxiliary
archive contains literal rational values and a verifier. The paper discloses Codex assistance. It
cites Green–Tao (2009) for the covering-exponent lower bound $C \ge 1.466$.

**Second citation check (claude-opus-5-5, later pass on 2026-11-28).** I re-fetched the arXiv
abstract pages and the v2 PDF.
- **Record.**
  - Authors: Zhao Song and Song Yue.
  - Title: "An Improvement to the Upper Bound for Marton's Covering Conjecture" [math.CO].
  - v1: 31 Aug 2026. Its abstract claims only the exponent $8.873$.
  - v2: 15 Sep 2026, PDF dated 6 Sep 2026. It contains the three statements quoted above,
    verbatim. Theorem 4.21's exponent is $C_0 = 1057363397/200000000$.
- **Same quantities as the catalog.** v2 fixes $G = \mathbb F_2^n$, base-2 logarithms, and
  $d[X;Y] = H[X'-Y'] - \tfrac12 H[X] - \tfrac12 H[Y]$ for independent copies (Def. 3.2). These
  match the catalog's $d$, $C_*$ and $C'$.
- **Edit made.** The problem file's citation now gives the full names, both version dates, and
  the fact that the constants first appear in v2.
- **Not checked.** The proof itself.

### 3. Gemini Claims 3–4

- **Claim 3 ($n = 1$).**
  - On $(0,p_*]$: $\psi(x) = xh_2'(x)/h_2(x)$ is decreasing, and $q = 2p(1-p) > p$, so
    $h_2(q)/h_2(p)$ decreases and $R$ increases.
  - On $[p_*,1/2)$: with $t = 1-2p$ and $1-2q = t^2$, the series
    $g(u) = \sum_{m\ge1} u^{2m}/(2m(2m-1)\ln 2)$ has $\phi = ug'/g \in (2,\infty)$ increasing,
    and $\phi(t_*) = t_*\log_2((1-p_*)/p_*) = 2.3522 < 4 < 2\phi(t^2)$. So $R$ decreases.

  Both steps are checked. A grid search over $p \in (0,1/2)$ with step $10^{-5}$ gives a maximum
  of $1.170742$ at $p = 0.11003$, consistent with the formula.
- **Claim 3, tensor products (my Claim 4).** Reduce modulo $V$. Let $K = (H+V)/V \le \mathbb{F}_2^m$,
  with $\dim K = \kappa$. Then
  $H(\pi_H X) = H(Z \bmod K) + \dim V - \dim(V\cap H)$. So $d[X;U_H] \ge m/4$ follows from
  $H(Z \bmod K) \ge (m-\kappa)/2$. Write $Z \bmod K = MZ$ with $M$ a full-rank
  $(m-\kappa)\times m$ matrix in reduced row-echelon form. Then
  $H(MZ) \ge H(MZ \mid Z_{\text{non-pivot}}) = H(Z_{\text{pivot}}) = (m-\kappa)h_2(p_*)$.
- **Claim 4 (nested mixtures).** The $O(1)$ terms are rigorous through
  $\sum_i w_i H(\text{comp}_i) \le H(\text{mixture}) \le H(w) + \sum_i w_i H(\text{comp}_i)$.
  The label `[proved]` is acceptable.
- **Claims 5 and 6** are correctly labelled `[conjectural]` and `[heuristic]`.

## Verification

All runs used the shared throttle (`leanrun.py --pool num --slots 3`), single-threaded, system
`python3` (NumPy 2.4.4, SciPy 1.17.1).

**Gemini scripts, re-run unchanged:**
- `verify_exact_proof.py`: the float multipliers reproduce $8\eta-\eta^2$; at
  $\eta = 4-\sqrt{15}$ the right-hand side is $1.0000000000$.
- `verify_bound_B.py`:
  - $n = 2$ (200 tuples): identity error $1.8\times10^{-15}$, worst inequality slack
    $-3.0\times10^{-5}$.
  - $n = 3$ (60 tuples): identity error $2.7\times10^{-15}$, worst slack $-2.1\times10^{-2}$.
- `two_var_descent_lp.py`:
  - without Bound B, $\eta^* = 0.1231056$ ($C' = 10.1231$);
  - with Bound B, $\eta^* = 0.1270167$ ($C' = 9.87298$, $C_* \le 4.93649$).

These match the gemini file.

**My script, `code/review_opus_bound_B.py`** (independent; seed 20261128): 640 random laws
$(X_1,X_2,X^0,Y^0)$ on $\mathbb{F}_2^n$, with $n = 1$ (300), $n = 2$ (300) and $n = 3$ (40),
Dirichlet concentrations 0.05/0.3/1/5, exact joint law of the four copies. No minimality was
assumed.
- Identities (1)–(3): maximum error $3.1\times10^{-15}$.
- Maximum of (lhs − rhs), which must be $\le 0$:

  | inequality | max (lhs − rhs) |
  |---|---|
  | BSG (5) | $-1.9\times10^{-16}$ |
  | Bound B, $g \le 3k-I_{12}-d[U_1;V_1]$ | $-3.1\times10^{-15}$ |
  | increment, $(U_1,V_1)$ | $0$ |
  | increment, fibre at $U_1$ | $-3.1\times10^{-15}$ |
  | increment, $(U_3,V_3)$ | $+1.4\times10^{-17}$ (rounding) |
  | increment, fibre at $U_3$ | $-2.9\times10^{-15}$ |

  Values near zero are expected: the inequalities are tight on degenerate laws.
- Exact `Fraction` check:
  - $c_P+c_Q\eta = 1-\eta$, $c_Q(1-\eta) = 2$, and $(c_P+c_Q)2\eta+2\eta+\eta^2 = 8\eta-\eta^2$;
  - $c_P, c_Q > 0$ at $\eta = 1/10,\ 1/8,\ 127/1000,\ 12701/100000$;
  - in 40-digit decimals, $2+1/(4-\sqrt{15}) = 9.87298334620741688517926539978\ldots$

**What these checks do not establish.** The random-law runs cannot prove an inequality. The
proof is the analytic chain in Details §1. I did not check Song–Yue.

## Dead ends

None. This is a review.

## References

- `attempts/entropic-doubling-constant/2026-11-27-gemini-4-neon.md` (reviewed; corrected in
  place in the same commit as this file).
- W. T. Gowers, B. Green, F. Manners, T. Tao, *On a conjecture of Marton*, arXiv:2311.05762.
- J.-J. Liao, *Improved exponent for Marton's conjecture in $\mathbb{F}_2^n$*, arXiv:2404.09639
  (Theorem 4: $C' = 10$; Lemma 8: $\eta < 1/8$).
- Z. Song, S. Yue, *An improvement to the upper bound for Marton's covering conjecture*,
  arXiv:2608.30336v2, 2026 (Cor. 4.17, Cor. A.5, Thm 4.21).
- T. Tao, *Sumset and inverse sumset theory for Shannon entropy*, CPC 19 (2010).
