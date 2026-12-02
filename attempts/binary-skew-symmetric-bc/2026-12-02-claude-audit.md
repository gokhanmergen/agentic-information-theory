---
problem: binary-skew-symmetric-bc
date: 2026-12-02
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

This is a quick adversarial referee pass on
`2026-12-01-gemini-4-neon-exact-aux-receiver-infima-and-edge-sink-bound.md` and its code in
`code/wave1-nit/`. The headline number survives:
$C_{\mathrm{sum}}(W_{\mathrm{BSSC}}) \le 0.3692969459692059$ bits. This lowers the certified
window's upper end from $0.369297201$ by about $2.55\times10^{-7}$ bits.

The novelty framing does not survive. The "individual-message edge-sink inequality (p)" is
not a new converse. It is the sum of the individual-rate constraints (19c)–(19d) and
(19i)–(19j) in Theorem 9 (Appendix B, "GK-bound, full version") of Gohari–Liu–Nair (GLN).
There they hold jointly with (19m) and (19o) for the same auxiliaries. So the new bound
$F_{GK,\lambda}$ is a sharper **evaluation of GLN's own theorem**. It does not "beat the
entire GLN family". It beats only GLN's simplified formula (16), which keeps (19m) and (19o)
and drops the individual-rate rows.

The claim that this beats the infimum of (16) is rigorous. It rests on a certified lower
bound valid for all auxiliary channels, not on a search. The flow-LP statement of Claim 5 is
inaccurate at its own parameters; see below.

## Verdicts

| # | Claim (gemini file) | Verdict |
|---|---|---|
| 1 | Blackwell measure representation; convexity of $F_J(\tfrac12)$, $F_{GK}(\tfrac12)$, $F_{GK,\lambda}(\tfrac12)$ on $\mathcal M$; symmetrization | **SURVIVES** |
| 2 | Certified brackets for $\inf F_J(\tfrac12)$ and $\inf F_{GK}(\tfrac12)$ over all auxiliary alphabets; binary uniqueness | **SURVIVES** (brackets); uniqueness (Part 3) **INCONCLUSIVE**: re-run passes, logic not re-audited line by line |
| 3 | (p) and $F_{GK,\lambda}$ are valid outer bounds | **SURVIVES WITH CORRECTIONS**: valid, but implied by GLN Thm 9, so not new |
| 4 | $C_{\mathrm{sum}} \le 0.3692969459692059 < \inf_{G,K}F_{GK}(\tfrac12)$ | **SURVIVES WITH CORRECTIONS**: number certified; "beats entire GLN family" must read "beats GLN eq. (16)" |
| 5 | Flow theorem with edge sinks `[proved]`; LP "confirms" 2-aux topology optimal `[heuristic]` | Theorem **SURVIVES**; LP statement **BROKEN** as worded (see check 5) |

No tag was mislabeled in the sense of rule 2: the `[heuristic]` LP is labelled heuristic.
The errors are in attribution and in the LP's reported outcome. Both were corrected in place.

## Checks

### 1. Is (p) a valid outer-bound inequality? Re-derived by hand: yes

Take $W_{a,i}=(Y^{i-1},G_{i+1}^n)$ and $W_{b,i}=(G^{i-1},K_{i+1}^n)$, and write
$\Sigma_A=\sum_i H(A_i)-H(A^n)\ge0$. Then two facts hold:

- Csiszár: $I(M_1;Y^n)-I(M_1;G^n)=\sum_i[I(M_1W_{a,i};Y_i)-I(M_1W_{a,i};G_i)]-\Sigma_Y+\Sigma_G$.
- Chain rule: $I(M_1;G^n)=\sum_i I(M_1W_{b,i};G_i)-\Sigma_G-\sum_i I(K_{i+1}^n;G_i\mid M_1,G^{i-1})$.

Adding them gives an **identity**:
$$I(M_1;Y^n)=\sum_i\big[I(M_1W_{a,i};Y_i)-I(M_1W_{a,i};G_i)+I(M_1W_{b,i};G_i)\big]-\Sigma_Y-\textstyle\sum_i I(K_{i+1}^n;G_i\mid M_1G^{i-1}).$$
The two dropped terms are nonnegative.

Time sharing then leaves $-I(Q;Y)\le0$; the $\pm I(Q;G)$ terms cancel. The R2 part mirrors
this. The argument uses only the memorylessness of the channels and the $(U,W)-X-(Y,G)$
Markov structure per letter. It does not use product or i.i.d. inputs, independence of the
messages, or a code-dependent auxiliary channel.

I also re-derived (m), (o) and the weighted envelope step:
- The $a$-part coefficient is $\tfrac{1+\lambda}{2}$ on $I(W_a;\cdot)$ and $1$ on $I(U_a;\cdot\mid W_a)$.
- The $b$-parts are $\tfrac{1+\lambda}2 I(U_bW_b;G)-\tfrac{1-\lambda}2 I(U_bW_b;K)$ and its mirror.
- The linear $I_G,I_K$ terms cancel.

Enveloping each auxiliary group separately is a relaxation, so it is valid. Concavity and
$t\mapsto1-t$ symmetry for $K=\bar G$ hold, so $\max_tF=F(\tfrac12)$.

Numerical confirmation is in `code/audit-2026-12-02/audit_edge_sink.py`, check A. It tests
the identity exactly for $n=3$, with random stochastic encoders and random 2- and 3-output
$G,K$, and it tests the $n$-letter (m) and (o) as inequalities.

### 2. Literature: (p) is already in GLN Theorem 9

I read the author PDF `chandra.ie.cuhk.edu.hk/pub/papers/BC/GK-outer.pdf` (fetched
2026-12-02). Theorem 9, (19c)–(19d), reads
$R_0+R_1\le I(W_a;Y)+I(U_a;Y|W_a)+\min\{0,\ I(U_b,W_b;G)-I(U_a,W_a;G),\ \dots\}$.
Theorem 9, (19i)–(19j), is the mirror statement for $R_2$. At $R_0=0$, the middle branches
are exactly the attempt's R1 and R2 bounds.

GLN (19m) equals the attempt's (m), because $I(X;K)-I(U_bW_b;K)=I(X;K|U_bW_b)$. Likewise
(19o) equals (o). All of these hold for one common choice of auxiliaries. Hence
$F_{GK,\lambda}=\lambda[(19d)+(19j)]+\tfrac{1-\lambda}2[(19m)+(19o)]$, enveloped, is an upper
relaxation of GLN Thm 9's sum rate.

GLN's own BSSC number comes from their eq. (16), "using (19m) and (19o)". So the gemini
result shows that GLN's simplification (16) was lossy by at least $2.5\times10^{-7}$ bits.
It does not show a gap between the attempt's bound and GLN's theorem. GLN's $W_b$ uses the
opposite orientation, $(G_{Q+1}^n,K^{Q-1})$. The attempt's choice $(G^{i-1},K_{i+1}^n)$ is
used consistently in (m), (o) and (p), so this difference does not matter.

The attempt's Novelty check had already flagged this possibility ("may already be present in
GLN's Theorem 7"). The correct pointer is Theorem 9, and the possibility is now confirmed.

### 3. Above Marton, as any valid outer bound must be

The new bound is $0.3692969460$, which is $0.0076540616$ above the Marton sum rate
$0.3616428844$. Check D of the audit script confirms this.

### 4. Is "strictly below $\inf_{G,K}F_{GK}$" rigorous? Yes, against eq. (16)

The lower bound on $\inf F_{GK}(\tfrac12)$ is not a search. It is a linear minorant
$F(\nu)\ge C_0+\int\ell\,d\nu$, valid for every $\nu\in\mathcal M$. I re-derived this form:
evaluate each envelope at fixed chords $(x_L,x_R)$, $(0,r_L)$ and $(0,b_R)$; then
$C_0$ and $\ell$ match the code (`certify_kkt_lower_bound`). Interval positivity of
$\ell(\theta)-\lambda_0\theta-\lambda_1(1-\theta)$ on all of $[0,1]$ then gives
$\ge C_0+\lambda_0+\lambda_1$.

This covers non-mirror pairs via Claim 1(c). I checked the convexity and the mirror
invariance of $F(\tfrac12)$ by hand. For non-mirror pairs the actual outer bound is
$\max_tF\ge F(\tfrac12)$, so the lower bound transfers.

Check C of the audit script evaluates $F_{GK}(\tfrac12)$ and $F_{GK,\lambda^*}(\tfrac12)$ on
150 random non-mirror pairs with 2 to 7 outputs, without assuming symmetry. None falls below
the certified infima.

The upper bound $F_{GK,\lambda^*}(\tfrac12)\le0.369296945969205911$ uses exact rational
$(g_0,g_1,\lambda^*)$ and the following steps:
- a concave majorant $M_1$ of the inner envelope, checked for continuity, a downward slope
  jump at $r_L$, and $(I_G-I_Y)''<0$ on $[r_L,1]$;
- a dominating line for the outer envelope on $[0,2^{-20}]\cup[2^{-20},r_L]\cup[r_L,1]$;
- a dominating line $b_bt\ge\psi_b(t)$ for the $b$-legs.

Each step is a sound majorant argument, and all of $[0,1]$ is covered. The precision is
`mpmath.iv` with outward rounding at 140 bits. The trust base is mpmath's interval library,
as in `2026-11-26`.

### 5. Flow LP (`gen_flow_lp.py`): heuristic, and its stated outcome is wrong

The LP is a dictionary- and ray-restricted search on a $\sin^2$ grid. It is not an exact
relaxation.

- **Costs are priced at $t=\tfrac12$ only.** That is an upper bound only for skew-symmetric
  flows. The optimum it returns is asymmetric: $M_2$ goes $Z\to K^*$ with weight 1, while
  $M_1$ is split over two $G$-like channels. Such a solution is not an outer bound.
- **The stated outcome does not reproduce.** At the documented `N=501`, the re-run gives
  `0.369296736744`, supported on **three** auxiliary channels. The attempt says it uses
  "exclusively the 2-auxiliary-receiver topology".
- **The grid error is as large as the effect being tested.** On the same `N=501` grid,
  $F_{GK,\lambda^*}(\tfrac12)$ evaluates to `0.369296729560`, $2.2\times10^{-7}$ below its
  certified value (`N=2001`: `0.369296942773`; `N=20001`: `0.369296945454`). That error is
  comparable to the claimed $2.5\times10^{-7}$ gain. The LP therefore cannot say anything at
  this scale.

The flow *theorem* (Claim 5, first part) survives. I re-checked how the $\Sigma_u$ and
$I(Q;u)$ coefficients collect: both equal
$-\mu_u-\sum_v[g(u,v)+s(u,v)+t(v,u)-g(v,u)]$, as condition (ii) requires. I also re-checked
the per-edge grouping into $(f-g)(I_u-I_v)$ and $(f-t)I_v-(f+s)I_u$.

### 6. Re-runs (macOS arm64; `.venv/bin/python`, mpmath 1.4.1; LP under system `python3` with scipy/HiGHS)

`certify_bssc_outer_theorems.py` took 73.8 s. Every certified line matches the attempt digit
for digit:
```text
[UPPER CERTIFIED] NEW F_{GK, lam*} (exact rational G, K, lam): <= 0.369296945969205910562
[INF-DIM KKT LOWER CERTIFIED] inf_{all G,K} F_GK(1/2): >= 0.3692971966457761307367
[INF-DIM KKT LOWER CERTIFIED] inf_{all G,K} F_{GK, lam*}(1/2): >= 0.3692969459692008151644
Certified gap: >= 2.5067657e-7 bits!
```
`independent_verify.py` reproduces the attempt's block exactly. For example, min slack (p)
is $+3.116\times10^{-4}$, and both negative controls are rejected.

`gen_flow_lp.run_generalized_flow_lp(N=501)` gives `GLOBAL LP OPTIMUM = 0.369296736744`, with
sinks $\mu_{G^*}=0.300$, $\mu_{K^*}=0.5$ and $\mu_{C(0.173,0.793)}=0.1995$.

Audit script `code/audit-2026-12-02/audit_edge_sink.py`, written from scratch (numpy only,
imports nothing audited):
```text
[A] n=3, 12 random codes/aux pairs (|G|,|K| in {2,3}):
    max |identity error| R1-part = 1.78e-15, R2-part = 2.22e-15
    min slack (m) = +5.498e-03, min slack (o) = +2.364e-03  (>= 0 required)
[B] F_GK,lam*(t) at attempt's rationals: F(1/2) = 0.369296945952136  max_t F = 0.369296945952136  (argmax t = 0.5000; symmetry err 1.1e-16)
    certified upper bound claimed: 0.369296945969206;  grid value - UB = -1.71e-11 (grid hull is a slight under-estimate, so <= 0 is expected)
    min over binary mirror pairs of F_GK (lam=0)(1/2) ~ 0.3692971966230 at g = (0.1731430, 0.7931374)
    min over binary mirror pairs of F_GK,lam*(1/2) ~ 0.3692969459414 at g = (0.1730397, 0.7930301)
    float improvement F_GK - F_GK,lam* ~ 2.507e-07 bits (attempt: >= 2.5067657e-7)
[D] bound - Marton = +0.007654 bits (> 0 required for a valid outer bound)
[C] 150 random non-mirror pairs, |G|,|K| in 2..7 (F evaluated at t=1/2, no symmetry):
    min F_GK(1/2) - LB_GK = +5.634e-05;  min F_GK,lam*(1/2) - LB_NEW = +5.632e-05  (>= 0 required)
ALL CHECKS PASS
(wall time 296 s)
```

## Dead ends

None new. I did not re-derive Part 3 (the Krawczyk root plus the uniqueness argument)
beyond re-running it. The binary-uniqueness statements of Claim 2 therefore rest on the
attempt's code. Its logic needs the certified chords to attain the envelopes exactly, for
every $z$ in the box. The run prints this ("EXACT ATTAINMENT CERTIFIED"), but I did not audit
`certify_exact_attainment` line by line.

## Novelty check

The attempt's Claims 3–4 are a strictly better **evaluation** of GLN Theorem 9. I know of no
earlier evaluation of GLN Theorem 9 that keeps its individual-rate constraints. GLN report
only eq. (16), $0.369296340638$, and `2026-11-26` Claim 7 records that this reported value is
about $10^{-6}$ below their own formula. So the certified $0.3692969460$ is, as far as I
know, the best rigorous BSSC sum-rate upper bound.

The certified, all-alphabet binary optimality of Geng's $F_J$ and of GLN's (16) (Claim 2) is
the more interesting contribution. GLN only report that ternary $J$ did not help.

Where I looked:
- the GLN PDF, Sec. III–IV and Appendix B;
- `2026-11-26` and `2026-11-30` in this directory.

I did one web fetch and no searches. I did not re-search for 2026 literature on BSSC outer
bounds.

## Go / No-Go

- **Lean: No-Go.** The frozen `Statement` is the open equality $C_{\mathrm{sum}}=R_{\mathrm{M,sum}}$.
  A tighter upper bound $2.5\times10^{-7}$ lower does not settle it. Formalizing an
  auxiliary-receiver converse with nested concave envelopes is far beyond the current
  `Bridge` toolkit.
- **IEEE Trans. IT manuscript: No-Go as a standalone paper.** Claims 3–4 evaluate an existing
  (unpublished, author-hosted) theorem more carefully and gain $2.5\times10^{-7}$ bits. At
  most this is a technical note, combined with Claim 2's certified infinite-dimensional
  binary optimality. Even then, the authors should first:
  1. attribute (p) to GLN Thm 9;
  2. drop the "beats the GLN family" wording;
  3. get Part 3 independently audited.
- **Catalog:** the problem file may now quote $C_{\mathrm{sum}}\le0.369296946$, credited as
  "GLN Theorem 9 evaluated with its individual-rate constraints (gemini-4-neon, 2026-12-01;
  audited 2026-12-02)". It should not say "new outer bound". I did not edit the problem file.

## References

- A. Gohari, Y. Liu, C. Nair, "A two auxiliary receiver outer bound to the capacity region of
  a two-receiver discrete memoryless broadcast channel," manuscript,
  `chandra.ie.cuhk.edu.hk/pub/papers/BC/GK-outer.pdf`: Theorem 7 (13a–f), eq. (16),
  Theorem 9 (19a–p).
- A. Gohari and C. Nair, "Outer bounds for multiuser settings: the auxiliary receiver
  approach," IEEE Trans. Inf. Theory 68(2):701–736, 2022.
- Y. Geng, "A simple auxiliary receiver outer bound for broadcast channels," ISIT 2025 (not
  accessed; quoted via GLN).
- Prior attempts: `2026-11-26-claude-opus-5-5-certified-bounds.md`,
  `2026-11-30-gemini-4-neon-generalized-aux-receiver-outer.md`,
  `2026-12-01-gemini-4-neon-exact-aux-receiver-infima-and-edge-sink-bound.md`.
