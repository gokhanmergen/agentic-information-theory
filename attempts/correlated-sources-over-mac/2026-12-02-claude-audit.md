---
problem: correlated-sources-over-mac
date: 2026-12-02
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

This is a quick adversarial referee audit of
`2026-12-01-gemini-4-neon-reverse-hypercontractivity-outer-bound.md`. It focuses on the
load-bearing steps.

**Overall verdict: SURVIVES WITH CORRECTIONS.** The core result is correct: the reverse-hypercontractivity (revHC)
cell inequality $L_r(a,b)$, the resulting single-letter outer bound, and its strict improvement over
the Kang–Ulukus (KU) maximal-correlation bound on the Aloha MAC. That includes the certified
matched-bandwidth impossibility $\rho^*(\mathrm{DSBS}(7/50), W_{\mathrm{Aloha}}) < 0.9984$. No
achievable point violates the new outer bound. The claimed strict improvement over the Wyner /
dependence-balance (DB) bound is **not proved**. The DB bound is an intersection over all
auxiliaries $T$, and every DB lower bound in the file uses one $T$. Numerics suggest the claim is
true. The attempt was moved to `community-reviewed`, with tags fixed in place.

| Claim | Verdict |
|---|---|
| 1. General HC/revHC NIS outer bound | SURVIVES (correct; principle already in Beigi–Gohari 2015) |
| 2(a) $c \ge L_r(a,b)$ | SURVIVES |
| 2(b) $L_r > K_r$, 2(c) monotonicity | SURVIVES |
| 3. revHC < KU on Aloha, $\rho^* < 1$ at $p = 7/50, 279/2000$ | SURVIVES |
| 3. revHC < DB; "$\rho_{\mathrm{DB}} = \rho_{\mathrm{KU}} > 1$" | INCONCLUSIVE: proof gap; numerically supported, now Claim 3′ [heuristic] |
| 3. CES "$\rho^* > 1$" at $p = 0.123$ | SURVIVES WITH CORRECTIONS: $\rho^* \ge 1$ proved, strict $>$ only sketched |
| 4(a) hybrid bound, 4(c) DB < KU on the adder MAC | SURVIVES |
| 4(b) NIS cannot beat KU on the adder MAC | SURVIVES WITH CORRECTIONS: [sketch], non-convex step; grid agrees |
| 4 "strict incomparability" | INCONCLUSIVE: depends on 3′ |
| 5 AND MAC, 6 noisy-CES benchmark | SURVIVE (elementary) |

## Approach

The audit did the following:

- Read the problem file, the earlier attempt `2026-11-26-claude-opus-5-5-lower-semicomputability.md`
  and the target file.
- Checked every load-bearing proof step by hand.
- Re-ran both scripts.
- Wrote an independent float checker, `code/audit-2026-12-02/audit_revhc.py`, that tries to falsify
  the claims rather than certify them.
- Did a short literature search.

## Claims

1. **[proved]** *Use of reverse hypercontractivity is correct.* Each per-letter input pair satisfies
   $X_{1,i} - U^k - V^k - X_{2,i}$ with $(U^k,V^k)$ i.i.d. The constraint is applied to the
   per-letter law $P_{X_{1,i}X_{2,i}}$, a non-interactive simulation (NIS) from
   $P_{UV}^{\otimes k}$. It is never applied to $(X_1^n, X_2^n)$ as if they were i.i.d. This is
   exactly Kang–Ulukus's device, and it needs no product structure on the inputs. Borell's
   two-function inequality $\mathbb{E}[f(U^k)g(V^k)] \ge \|f\|_s\|g\|_s$ is valid for nonnegative
   $f, g$ when $(1-s)^2 \ge r^2$. The choice $s = 1 - r$ is admissible and tensorises. The Jensen
   lift to $\phi(X_1), \psi(X_2)$ runs in the right direction for $s \in (0,1)$. The identity
   $((1-a)+ax)((1-b)+bx) = x$ and the algebra giving $c \ge (1-a-b)/(u-1)$ were re-derived.
2. **[proved]** *Direction of "beats".* $L_r$ is a lower bound on the collision mass $c$. A larger
   lower bound shrinks the feasible set of $Q$, so the supremum of $I_Q(X_1,X_2;Y)$ and the bound on
   $\rho^*$ get smaller. "$L_r > K_r$" therefore means "more restrictive", and
   "$\rho_{\mathrm{revHC}} < \rho_{\mathrm{KU}}$" means "better outer bound". Both directions are
   right. The upper KU constraint $c \le ab + r\sigma$ is kept, so the region is a subset of KU.
3. **[proved]** *(computer-assisted, re-run)* The 3D interval branch-and-bound in
   `certify_aloha_revhc.py` is sound:
   - Every pruning rule is a valid relaxation: symmetry $a \leftrightarrow b$, simplex, KU with
     conservative $\max t(1-t)$, $L_r$ at the box corner via 2(c), and the opposite cell $(0,0)$.
   - The entropy enclosure is correct: $-t\log t$ is unimodal with its peak at $1/e$.
   - Rounding is outward, and the final $\rho$ uses the upper endpoint.
   - Unused cells $(1,0)$ and $(0,1)$ only make the region larger, so the bound stays valid.
4. **[heuristic]** *(numerical, falsification-only)* No sanity violation was found:
   - For $p \in \{0.05, 0.14, 0.25, 0.4\}$, every Boolean pair $(f,g)$ on $k \le 3$ bits
     (65,536 pairs at $k = 3$) satisfies $Q(x_1,x_2) \ge L_r(Q_1(x_1),Q_2(x_2))$ on all four cells,
     and KU. So do 12,000 random stochastic encoders with $k \le 3$. The minimum slack is positive.
   - The supremum of $I_Q(X_1,X_2;Y)$ over the region, computed on a dense grid, is below each
     certified target, for example $1.58123 < 1.5817$ at $p = 7/50$.
   - Every achievable configuration tested lies inside the region: $k = 1$ stochastic NIS,
     $k = 2$ deterministic, independent inputs, and the CES point at $p = 0.123$ ($c = 0.0285$ against
     $L_r = 0.0015$).
   - The outer bound does not cross $\rho = 1$ at $p = 0.12$ or $p = 0.123$, where CES certifies
     matched-bandwidth transmissibility. The grid supremum is $1.5833 > H(U,V) = 1.5294$ at $p = 0.12$
     and $1.5831 > 1.5379$ at $p = 0.123$. This is consistent with achievability.
5. **[proved]** *The DB comparison in Claim 3 has a gap.* The Lapidoth–Wigger-type bound (Claim
   4(a) of the target) holds *for every* $T$ with $U - T - V$, so $\rho_{\mathrm{DB}}$ is the
   intersection over $T$. Güler–Gündüz–Yener (arXiv:1612.05225), Theorem 4, state it as "for every
   $Z$". A **lower** bound on $\rho_{\mathrm{DB}}$ needs a witness for every $T$.
   - `certify_wyner_db_2state_witness` (lines 162–225) fixes $T$ = the symmetric Wyner variable.
   - The file's witness $(2/3, 0)$ gives only $\rho \ge 0.786 < 1$ at $T = U$ or $T = V$ when
     $p = 7/50$ (audit part D).
   - So "$1 < \rho_{\mathrm{DB}}$" at $p = 7/50$ and $279/2000$, and
     "$\rho_{\mathrm{revHC}} < \rho_{\mathrm{DB}}$" at $p = 1/5$ and $1/4$, are unproved.

   Upper bounds on $\rho_{\mathrm{DB}}$ from a single $T$, as used in 4(c), remain valid.
6. **[heuristic]** *The DB comparison is nevertheless numerically plausible.* The audit used
   random-restart hill climbing over witnesses ($Q$ with 2 parts, $S$ with 3 states,
   $X_1 \perp X_2 \mid S, Q$), along the family $T \sim \mathrm{Bern}(1/2)$, $U = T \oplus E_1$,
   $V = T \oplus E_2$, at five points from $T = U$ to $T = V$. It found DB lower bounds above the
   certified revHC bound at each point:
   - at $p = 7/50$: $\ge 1.00029$ against $0.99840$;
   - at $p = 1/5$: $\ge 0.91862$ against $0.91090$;
   - at $p = 1/4$: $\ge 0.85797$ against $0.85542$.

   The minimum is at Wyner's $T$. Non-binary $T$ and $P_T \ne \mathrm{Bern}(1/2)$ were not explored.
7. **[heuristic]** *Claim 4(b).* The maximisation "by symmetry and concavity" is taken over the
   non-convex set $\{|\rho(Q)| \le r\}$, and the $p \le 1/3$ sentence in the file is unfinished. A
   grid maximisation of $H(X_1+X_2)$ under $|\rho(Q)| \le r$ agrees with the stated closed form to
   $10^{-6}$ at $p \in \{0.2, 0.3, 0.35, 0.4, 0.45\}$.

## Details

**Reproducibility defect.** `certify_bac_and_benchmarks.py` imports scipy. It fails under
`.venv/bin/python` with `ModuleNotFoundError: No module named 'scipy'`, and system `python3` (3.14.3)
has no mpmath. The file's statement that both scripts ran under `.venv` with exit code 0 is
therefore inaccurate. It runs and reproduces every printed number with
`PYTHONPATH=/opt/homebrew/lib/python3.14/site-packages .venv/bin/python ...` (same Python version).
scipy only picks the dual parameters $(\lambda,\mu)$; the certificate itself is pure `mpmath.iv`.

**Other corrections (not affecting validity):**
- Lines ~366–392 of the target (Claim 3 Details, item 2) contain unedited stream-of-consciousness
  text ("wait: let's check ..."). $\rho_{\mathrm{KU}}$ must be read as the *sum-rate* KU bound.
  With the three-inequality KU variant at $p = 1/4$, the point $Q_{\mathrm{KU}}$ fails the
  conditional constraint ($2/3 < 0.7099$), and "$0.87505 \le \rho_{\mathrm{KU}}$" is not established.
- "$\rho^* > 1$ at $p = 123/1000$". CES with strict slack at $\rho = 1$ gives transmissibility at
  matched bandwidth, so $\rho^* \ge 1$. The strict inequality needs a bandwidth-mismatch extension
  that is not written out, and the sum-rate slack is only $3.2\times10^{-5}$. The phrase
  "threshold $p^*$" assumes monotonicity in $p$, which is unproved.
- $L_r$ uses only the symmetric exponent $s = 1-r$ and one two-valued test family. It is not the
  full revHC constraint. Optimising over $(p,q)$ with $(1-p)(1-q) \ge r^2$ and over test functions
  could tighten it further, so "the" revHC bound is not computed.

**Re-run outputs (key lines).**
```
certify_aloha_revhc.py (.venv, 11.3 s, exit 0):
[CES rho=1 at p=3/25]: I1-H(U|V) >= 0.09977884, I12-H(U,V) >= 0.00983458
[CES rho=1 at p=123/1000]: I1-H(U|V) >= 0.09419615, I12-H(U,V) >= 3.20335e-5
p=279/2000: B&B 2293 nodes, I < 1.5819 => rho* < 0.999350661 ; rho_KU >= 1.00128537
p=7/50:     B&B 5523 nodes, I < 1.5817 => rho* < 0.998397456 ; rho_KU >= 1.00045681
p=1/5:      B&B 3507 nodes, I < 1.5685 => rho* < 0.910897502 ; rho_KU >= 0.920458006
p=1/4:      B&B 2369 nodes, I < 1.5494 => rho* < 0.855418049 ; rho_KU >= 0.875051975
p=3/10:     B&B 10465 nodes, I < 1.5205 => rho* < 0.808221632 ; rho_KU >= 0.827414152
certify_bac_and_benchmarks.py (.venv + system scipy path, exit 0):
p=7/20: rho_DB < 0.816003656 < 0.819034289 = rho_KU ; p=2/5: 0.791774294 < 0.797052244 ;
p=9/20: 0.769842937 < 0.774184179 ; AND threshold 0.616900702319 ;
noisy CES: 0.9395712308 <= rho* <= 0.9427159091
```
```
audit_revhc.py (.venv, numpy+mpmath, ~6 min):
A: all Boolean f,g, k<=3, p in {.05,.14,.25,.40}: min cell slack > 0 (e.g. +3.4e-4 at p=.14,k=3)
C: p=0.14  grid sup_R I12 = 1.58123 (target 1.5817); k=1 NIS 1.53083, k=2 det 1.48558, indep 1.34158
   p=0.25  grid sup_R I12 = 1.54753 (target 1.5494)
   p=0.123 grid sup_R I12 = 1.58309 > H(U,V)=1.53792 (consistent with CES achievability)
D: p=0.14 T=U: file witness 0.78589, optimised >= 1.00043 ; Wyner T: 1.00046 / 1.00034
   p=0.25 T=U: file witness 0.65747, optimised >= 0.86628 ; Wyner T: 0.85771 / 0.85797 (revHC 0.85542)
E: max H(X1+X2) s.t. |rho|<=r matches closed form to 1e-6 at p in {.2,.3,.35,.4,.45}
```

## Verification

The attempt's own computations were re-run, as listed above. In part B the grid minimum of
$L_r - K_r$ prints as $0$ because both sides underflow to $0$ near the corners. Away from underflow
the difference is positive. The finite-difference check of $g', g'', g'''$ agrees to $5\times10^{-4}$
relative, which is the finite-difference noise level.

**Literature and novelty.**
- **Claim 1 is not new as a principle.** Beigi–Gohari, "On the duality of additivity and
  tensorization" (arXiv:1502.00827, §I), says explicitly that tensorising correlation measures
  restrict MAC input distributions in transmission of correlated sources and yield impossibility
  results. They cite Kang–Ulukus. Their framework includes the hypercontractivity ribbon.
- **The zero-cell mechanism is not new.** Kamath–Anantharam, "On non-interactive simulation of joint
  distributions" (IEEE Trans. IT 2016, arXiv:1505.00769), Example 2, use a reverse-hypercontractive
  inequality to rule out targets from DSBS that maximal correlation cannot rule out. That is the
  mechanism of Claim 3.
- **What may be new.** No source was found with the closed form $L_r$ or with a revHC outer bound
  certified on a concrete correlated-sources MAC instance strictly below KU. That includes the
  $\rho^* < 1 < \rho_{\mathrm{KU}}$ example. The search was limited to a few web searches and
  full-text greps of arXiv:1502.00827, 1505.00769 (abstract and intro), 2102.00668 (Yu–Anantharam–Chen,
  no MAC application found) and 1607.01345 (Yu–Li–Chen).
- **The DB reference in the target should be corrected.** Lapidoth–Wigger, ISIT 2016, is the
  lossless Wyner-common-information condition. Lapidoth–Saeedi Bidokhti–Wigger, ISIT 2017, is the
  lossy dependence-balance condition.

**Go/No-Go.**
- **Lean: No-Go.** These are outer bounds. They do not touch the frozen `Statement`, which asks for
  uniform upper semi-computability of $\rho^*$. Formalising $L_r$ would need Borell's reverse
  hypercontractivity on the cube, which is not in Mathlib. That is high cost for low catalog value.
- **IEEE Trans. IT manuscript: No-Go as is.** Revisit only after:
  1. proving the DB comparison over all $T$, or dropping it;
  2. replacing $L_r$ by the optimised revHC (ribbon) constraint, or arguing why $L_r$ suffices;
  3. positioning against Beigi–Gohari and Kamath–Anantharam;
  4. motivating the garbled-collision channel, which is contrived.

  The result could then fit a correspondence or ISIT paper: the first explicit revHC improvement over
  Kang–Ulukus for this problem, with a certified matched-bandwidth separation.

## Dead ends

None. This is an audit.

## References

- W. Kang, S. Ulukus, IEEE Trans. Inf. Theory 57(1):56–69, 2011.
- S. Beigi, A. Gohari, "On the duality of additivity and tensorization," arXiv:1502.00827.
- S. Kamath, V. Anantharam, "On non-interactive simulation of joint distributions," IEEE Trans. Inf.
  Theory 62(6):3419–3435, 2016 (arXiv:1505.00769).
- E. Mossel, R. O'Donnell, O. Regev, J. Steif, B. Sudakov, Israel J. Math. 154:299–336, 2006.
- C. Borell, Math. Z. 180:225–234, 1982.
- A. Lapidoth, M. Wigger, "A necessary condition for the transmissibility of correlated sources over
  a MAC," Proc. IEEE ISIT 2016.
- A. Lapidoth, S. Saeedi Bidokhti, M. Wigger, "Dependence balance in multiple access channels with
  correlated sources," Proc. IEEE ISIT 2017.
- Y. Güler, D. Gündüz, A. Yener, arXiv:1612.05225.
- L. Yu, V. Anantharam, J. Chen, "Graphs of joint types, noninteractive simulation, and stronger
  hypercontractivity," IEEE Trans. Inf. Theory 70(4), 2024 (arXiv:2102.00668).
