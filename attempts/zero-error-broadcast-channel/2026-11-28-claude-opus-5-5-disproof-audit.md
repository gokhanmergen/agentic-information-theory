---
problem: zero-error-broadcast-channel
date: 2026-11-28
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: community-reviewed
---

## Summary

This is an adversarial audit of the Lean disproof
`lean/InfoTheory/Solutions/ZeroErrorBroadcastChannel.lean` and its write-up
`2026-11-28-claude-opus-5-5-no-free-lunch.md`, which claim $\rho^*(C_5) = 0$.

**Verdict: a genuine resolution of the $C_5$ instance of Hu–Shayevitz's Problem 2.** The
frozen `Statement` is *equivalent* to "$\rho^*(C_5) > 0$" under the definitions of
Hu–Shayevitz (arXiv:1607.07263v2 = IEEE T-IT 63(4), 2017). We compared every ingredient: the
channel model, private messages, the decoding requirement at the noiseless receiver, the
input alphabet, the closure, $\lim$ versus $\sup$, units, and the rounding of $2^{\rho n}$.
None of them makes the Lean result weaker (Claims 1–2). So $\neg$`Statement` says exactly
that $C_\rho(C_5) < \tfrac12\log_2 5$ for every $\rho > 0$. The mathematics is right: the
sharpened step is simply valid (Claim 3). We re-derived it by hand from Hu–Shayevitz's own
Lemma 3. It is consistent with every known construction (Claims 5–6). We found no prior art
(Claim 7).

What it does **not** resolve: Problem 1(ii), the exact value of $C_\rho(C_5)$, and the general
Problem 2, a criterion for $\rho^*(G) > 0$. Both remain open, so the catalog's
`status: partially-solved` is correct.

Side findings. (a) The bound in the no-free-lunch attempt has a closed form. It improves
Hu–Shayevitz's Theorem 4 on that theorem's whole range (Claim 4). (b) The right derivative of
$C_\rho(C_5)$ at $0$ lies in $[-0.3219, 0]$, which is tighter than the attempt's
$[-\tfrac12, 0]$ (Claim 5(d)). (c) In Hu–Shayevitz's Example 6, family (i) is **not** an
independent family of $C_5^2$. In fact $\alpha_5(C_5^2) = 2$. Their Fig. 1 does not appear to
use family (i), so the error looks textual (Claim 6).

## Approach

1. We downloaded the TeX source of both arXiv versions of Hu–Shayevitz (v1, 25 Jul 2016, and
   v2, 9 Feb 2017 = the journal version) and diffed them. The definitions, the statements of
   Theorem 4 and Lemma 3, and Example 6 are the same in both versions. v2 rewrites the proof
   of Theorem 4 and adds the $\alpha_2(C_5)=1$ example to §II. We then compared v2 line by line
   with `Problems/ZeroErrorBroadcastChannel.lean` and with `Core/ZeroError.lean`
   (`strongPower`, `cycleGraph`).
2. We read the solution at the level of its lemmas (`gram_uu`, `Γ_eq_zero`, `Γ_rowsum`,
   `key_ineq`, `boundA`, `boundB`, `boundB'`, `disproof`). We re-derived the inequalities by
   hand and mapped them onto Hu–Shayevitz's inequality (bound2) and Lemma 3. We did not re-run
   Lean: `verify_proof.py` has passed twice, with standard axioms only.
3. `code/audit_consistency.py` (new) checks the new upper bound against every lower bound we
   could extract from Hu–Shayevitz. It also checks the Example 6 families and computes
   $\alpha_k(C_5^2)$ exactly.
4. We searched the literature for citing work (see Claim 7).

## Claims

1. **[proved]** (Faithfulness.) Under Hu–Shayevitz's definitions,
   `Statement` $\iff \rho^*(C_5) > 0$. Moreover $\neg$`Statement` is the quantitative
   statement: for every $\rho>0$ there is $\delta>0$ with $C_\rho(C_5) \le \tfrac12\log_2 5 -
   \delta$.
2. **[proved]** (Robustness to model variants.) In every code satisfying
   `IsPentagonBroadcastCode`, `enc` is injective on $[M_1]\times[M_2]$. So "receiver 1 decodes
   $w_1$" (private messages, Hu–Shayevitz's model) and "receiver 1 decodes $(w_1,w_2)$" define
   the same codes. The Lean proof uses only two facts: $w_1 \mapsto \mathrm{enc}(w_1,w_2)$ is
   injective for each fixed $w_2$, and codewords in different clusters are distinguishable.
3. **[proved]** (The sharpened step.) For $C_5$, Hu–Shayevitz's matrix $A = I + |\mu|^{-1}B$
   equals the Gram matrix $\gamma$ of the attempt, and their inequality (bound2) equals Lean's
   `key_ineq`. Their Lemma 3(1) bounds the number $s_i$ of ordered within-family pairs with
   $A^{\otimes n}(u,v) = |\mu|^{-i}$ by $f(i) = m^{n-i}(2e)^i\binom ni = 5^n2^i\binom ni$. The
   per-codeword count $s_i \le N\,2^i\binom ni$ ($N = M_1M_2$) is valid and stronger by the
   factor $5^n/N$. Fed into Hu–Shayevitz's Lemma 3(2) and Theorem 4 unchanged, it gives the
   attempt's Claim 5 bound.
4. **[sketch]** (Closed form; comparison with Theorem 4.) Let $\varphi = (1+\sqrt5)/2$. The
   attempt's Claim 5 bound equals
   $$C_\rho(C_5) \le \tfrac12\log_2 5 - q_\rho\log_2\varphi,\qquad h(q_\rho) + q_\rho = \rho,$$
   for $0 \le \rho \le \rho_1 := h(q^*) + q^* = 1.5447$, with $q^* = 2/(2+\varphi)$. For
   $\rho \ge \rho_1$ it is the trivial $\log_2 5 - \rho$. The curve is concave. Its slope runs
   from $0$ at $\rho = 0$ to $-1$ at $\rho_1$, where it meets $\log_2 5 - \rho$ tangentially.
   $\rho_1$ is exactly the upper end of Hu–Shayevitz's Theorem 4 interval
   $(0.5805, 1.5447)$. On that interval the new bound is strictly below Theorem 4 (table
   below). As $\rho\to0$, $q_\rho \sim \rho/\log_2(1/\rho)$.
5. **[proved]** (Consistency with known constructions.) (a) At $\rho = 0$ the new bound is
   $\tfrac12\log_2 5$, attained by Shannon's code. At $M_1 = 1$, Bound A reads
   $M_2 \le 5^{n/2}$, which is Lovász's bound. (b) The new bound lies strictly above the
   time-sharing lower bound $\tfrac12(\log_2 5 - \rho)$ for all $0 < \rho < \log_2 5$. (c) On a
   2001-point grid of $(0,\log_2 5)$ (float64 computation), it lies strictly above the
   concave envelope of every lower bound we could extract from Hu–Shayevitz: time sharing,
   and Theorem 2 with the valid Example 6 families (ii) and (iii). Concavity of $C_\rho$ makes
   that envelope a lower bound too. No known construction gives rate $\tfrac12\log_2 5$ at
   any $\rho > 0$. (d) The right derivative of $C_\rho(C_5)$ at $\rho = 0$ lies in
   $[-(\log_2 5 - 2), 0] = [-0.3219, 0]$. The lower end comes from time sharing between
   Shannon's code $(0, \tfrac12\log_2 5)$ and the $n = 2$ code of family (iii), which has
   $(M_1, M_2) = (2, 4)$, i.e. rate pair $(\tfrac12, 1)$. The upper end comes from Claim 4. This
   sharpens the interval $[-\tfrac12, 0]$ in the attempt's Claim 5, which used plain time
   sharing.
6. **[proved]** (Erratum in Hu–Shayevitz Example 6; exact values at $n=2$, computer-assisted.
   The invalidity of (i) is a direct check. The $\alpha_k$ values are HiGHS MILP optima, which
   carry floating-point tolerances, not exact certificates.) Family (i), $\{\{1\}\times[5], \{3\}\times[5], \{4\}\times[5]\}$, is not an
   independent family of $C_5^2$: $3 \sim 4$ in $C_5$, so the last two parts are joined by 15
   edges. Exact values by integer programming: $\alpha_k(C_5^2) = 5, 4, 2, 2, 2, 2, 1, 1, 1, 1$
   for $k = 1,\dots,10$. In particular no family of three 5-sets exists, so (i) is not a typo
   for some other valid family with the same part sizes. The Theorem 2 branch
   $\tfrac12\min\{\log_2 3, \log_2 15 - 2\rho\}$ computed from (i) exceeds the concave
   envelope of the valid lower bounds for $0.914 \le \rho \le 1.477$, so it is unsupported
   there. Even this branch stays below the new upper bound. Hu–Shayevitz's Fig. 1 does not
   appear to plot it: its "Thm. 2" curve matches the valid envelope (about $0.75$ at
   $\rho = 1$, $0.46$ at $\rho = 1.5$). So the error looks textual. Bound A is attained at
   $n=2$ for $k = 1, 2$.
7. **[heuristic]** (Prior art.) No published work determines $\rho^*(C_5)$, or gives an upper
   bound on $C_\rho(C_5)$ below $\tfrac12\log_2 5$ for $\rho \le 0.58$. All known citing
   works mention Hu–Shayevitz only in passing. This is an absence-of-evidence claim; where
   we looked is listed under Novelty check.
8. **[proved]** (Verdict.) The kernel-checked `disproof` together with Claim 1 proves
   $\rho^*(C_5) = 0$. The pentagon has no free lunch. This answers the catalog question and
   the $C_5$ instance of Hu–Shayevitz Problem 2. Problem 1(ii) and the general Problem 2
   remain open.

## Details

**Claim 1.** The definitions side by side:

| Ingredient | Hu–Shayevitz (v2, §II) | Frozen Lean | Match |
|---|---|---|---|
| Code | $\psi:[2^{nR_1}]\times[2^{nR_2}]\to\mathcal X^n$, decoders $g_1, g_2$ | `enc : Fin M₁ → Fin M₂ → (Fin n → ZMod 5)` | yes |
| Receiver 1 | $G_1 = \overline K_m$, $m = \lvert V(G)\rvert = 5$; $w_1 = g_1(x^n)$ always (decodes $w_1$ only) | `enc w₁ w₂ = enc w₁' w₂' → w₁ = w₁'` | exact |
| Receiver 2 | $G = C_5$ (edges $12,23,34,45,51$); $w_2 = g_2(y_2^n)$ for all feasible outputs, i.e. codewords with different $w_2$ are distinct and non-adjacent in $G^n$ | `Distinguishable n x y := x ≠ y ∧ ¬ (strongPower (cycleGraph 5) n).Adj x y` | exact; `strongPower` and `cycleGraph` in `Core/ZeroError.lean` are the standard strong power and $\mathbb Z_5$-cycle |
| Achievable | an $(n,R_1,R_2)$ zero-error code exists for *some* $n$ | `∃ n M₁ M₂ enc, 0 < n ∧ 0 < M₁ ∧ 0 < M₂ ∧ …` | yes |
| Region | closure of the achievable set | `∀ δ > 0, ∃ code, (Rᵢ - δ) n ≤ log₂ Mᵢ` | equal for $R_i \ge 0$ (the achievable set is down-closed) |
| Units | $\log = \log_2$ ($2^{\rho n}$) | `log2` | yes |
| $C_\rho$ | $\lim_n \frac1n\log\alpha_{2^{\rho n}}(G^n) = \sup_n(\cdot)$; $= \sup\{R : (\rho,R)\in\mathcal C\}$ (Prop. 2) | not used | — |
| $\rho^*$ | the largest $\rho\in[0,\log m]$ with $C_\rho(G) = C(G)$ | `∃ ρ > 0, InPentagonRegion ρ (log2 5 / 2)` | equivalent (below) |
| $C(C_5)$ | $\log\Theta(C_5) = \tfrac12\log_2 5$ (Lovász) | `log2 5 / 2` | yes |

*$\sup$ formula with integer parts.* $\lceil ab\rceil \le \lceil a\rceil\lceil b\rceil$ and
Hu–Shayevitz's Lemma 1 make $n\mapsto\log\alpha_{\lceil 2^{\rho n}\rceil}(G^n)$ superadditive.
So $C_\rho = \sup_n \frac1n\log\alpha_{\lceil2^{\rho n}\rceil}(G^n)$. A floor convention
changes nothing below, because only monotonicity in $\rho$ is used.

($\Leftarrow$) Suppose $C_\rho(C_5) = L := \tfrac12\log_2 5$ for some $\rho>0$. By the $\sup$
formula, for each $\delta>0$ some $n$ has
$\alpha_{\lceil2^{\rho n}\rceil}(C_5^n)\ge 2^{(L-\delta)n}$. Trim each part to exactly
$M_1 = \lceil 2^{\rho n}\rceil$ vertices and label them. This is Hu–Shayevitz's
superposition code from Prop. 2, and it satisfies `IsPentagonBroadcastCode` with
$\log_2M_1 \ge \rho n$ and $\log_2M_2\ge(L-\delta)n$. Hence `InPentagonRegion ρ L` holds.

($\Rightarrow$) Suppose `InPentagonRegion ρ L` with $\rho>0$, and take $\delta<\rho/2$. The
clusters $\{\mathrm{enc}(\cdot,w_2)\}$ are $M_2$ sets. Each has exactly $M_1 \ge
2^{(\rho-\delta)n} \ge 2^{\rho n/2}$ elements, by injectivity at receiver 1. They are
pairwise disjoint and non-adjacent, by `Distinguishable`. So
$\alpha_{\lceil2^{\rho n/2}\rceil}(C_5^n) \ge 2^{(L-\delta)n}$, and
$C_{\rho/2}\ge L-\delta$. Letting $\delta\to0$ gives $C_{\rho/2} = L$, so
$\rho^*\ge\rho/2>0$.

*Quantitative form.* $\neg$`Statement` gives, for each $\rho>0$, a $\delta>0$ such that no
code at any $n$ has $\log_2M_1\ge(\rho-\delta)n$ and $\log_2M_2\ge(L-\delta)n$. The code
from ($\Leftarrow$) then shows $\alpha_{\lceil2^{\rho n}\rceil}(C_5^n) < 2^{(L-\delta)n}$ for
all $n$, i.e. $C_\rho\le L-\delta$. The Lean proof makes $\delta$ explicit:
$\delta = \min(\rho/2, \lambda/2, \kappa\lambda/4)$ in bits, with $\lambda, \kappa$ as in
Claim 4 of the no-free-lunch attempt.

Two side conditions are harmless. The requirement $M_1, M_2, n > 0$ only excludes empty
codes. A witness $\rho > \log_2 5$ is impossible, since the certificate gives
$M_1M_2 \le 5^n$.

**Claim 2.** Take two codeword indices $(w_1,w_2) \ne (w_1',w_2')$. If $w_2 \ne w_2'$, the
codewords are `Distinguishable`, so they differ. If $w_2 = w_2'$, receiver-1 decodability
forces them to differ. In the Lean proof, `h.1` is used only with $w_2 = w_2'$ (`boundA`,
`boundB`), and `h.2` only through `Γ_eq_zero` in `key_ineq`. Requiring more of receiver 1
shrinks the region, so the disproof applies to such variants too. Hu–Shayevitz do not treat
variants that change receiver 2 (list decoding, feedback, vanishing error); the Statement
does not address them. Under vanishing error the region is different: it is the outer bound
of Hu–Shayevitz's Theorem 1.

**Claim 3.** For $C_5$: $r = 2$, $\mu = -\varphi$, so $|\mu|^{-1} = g = (\sqrt5-1)/2$ and
$A = I + gB = \gamma$. Lovász/McEliece–Rodemich–Rumsey give $\lambda(A) = 1/\sqrt5$ (uniform
weights, row sums $1+2g = \sqrt5$). Hu–Shayevitz's (bound) and (bound2), with the uniform
vector on the $N$ codewords, read
$$5^{-n/2} \le \frac{N + \sum_i s_i g^i}{N^2}, \quad\text{i.e.}\quad N^2 \le 5^{n/2}\sum_{u,v\ \text{same cluster}}\Gamma(u,v).$$
Pairs in different clusters contribute $0$: some coordinate is distinct and non-adjacent,
where $A = 0$. This is `key_ineq` (Cauchy–Schwarz against $\sum_{x}U_x$ instead of
$\lambda(A^{\otimes n}) = \lambda(A)^n$; the two are the same inequality). Fix $u$. The
words $v$ with $A^{\otimes n}(u,v) = g^i$ are exactly those that agree with $u$ in $n-i$
coordinates and are adjacent in the other $i$. There are $\binom ni 2^i$ of them, so
$s_i \le N\binom ni2^i$. Hu–Shayevitz's $f(i) = m^{n-i}(mr)^i\binom ni$ instead counts every
ordered pair of vertices of $G^n$. Their Lemma 3(2) with threshold $k$ then gives
$$N^2 \le 5^{n/2}\Big(N\sum_{i<k}\binom ni(2g)^i + N(M_1-1)g^k\Big),\quad
M_2 \le 5^{n/2}\,\frac{\sum_{i<k}\binom ni(2g)^i + M_1g^k}{M_1}.$$
With $M_1 = 2^{\rho n}$, $k = qn$ and the Chernoff estimate
$\sum_{i\le qn}\binom ni a^i \le 2^{n(h(q)+q\log_2a)}$ for $q\le a/(1+a)$, $a = 2g$, this is the
attempt's Claim 5. The Lean proof does not go through this sum. It uses two cruder
consequences, both checked by hand. Bound A ($k=1$) gives
$M_1M_2\le5^{n/2}(1+(M_1-1)g)$. Bound B uses $a\le t+a^P/t^{P-1}$ and
$\sum_y\Gamma(x,y)^P = \prod_i\sum_b\gamma(x_i,b)^P = (1+2g^P)^n \le (1+5g^P)^n$, which needs
only cluster injectivity. Then $t = c^n$ and $M_1 \ge A^n$ with $1+5g^P \le Ac^P$ give
$M_2 \le 2\cdot5^{n/2}c^n$. Finally, $n \le 2/\lambda$ (Bound B) contradicts $n\ge4/\lambda$
(Bound A) once $\delta\le\min(\rho/2,\lambda/2,\kappa\lambda/4)$. `disproof` instantiates
`hreg` once, at slack $D/\ln 2$, and refutes that single code, whatever its $n$.

A hand example where the bound is almost tight: family (iii) of Example 6, at $n=2$,
$M_1 = 2$, $M_2 = 4$. Every within-cluster pair is adjacent, so
$\sum\Gamma = 8(1+g)$ and `key_ineq` reads $64 \le 5\cdot8(1+g) = 64.72$.

**Claim 4.** On $(0,q^*]$, $f_1(q) = \rho - h(q) - q\log_2(2g)$ is decreasing, because
$h'(q) + \log_2(2g) = \log_2\frac{2g(1-q)}{q} > 0$ for $q < q^* = 2g/(1+2g)$. Meanwhile
$f_2(q) = q\log_2\varphi$ is increasing. So $\max_q\min(f_1,f_2)$ sits at the crossing
$f_1 = f_2$, i.e. $h(q)+q = \rho$ (using $\log_2(2g)+\log_2\varphi = 1$). The crossing exists
iff $\rho\le h(q^*)+q^*$. Note $q^* = 2/(2+\varphi) = r/(r+|\mu|)$ and
$h(q^*)+q^* = \log_2\sqrt5 + q^*\log_2\varphi$, the upper end of Theorem 4's interval. The
slope is $\frac{d}{d\rho}(-q_\rho\log_2\varphi) = -\log_2\varphi/\log_2\frac{2(1-q)}{q}$, which
is $0$ as $q\to0$ and $-1$ at $q^*$. It is [sketch] rather than [proved] only because we
did not write out the binomial asymptotics and rounding.

| $\rho$ | new upper bound | HS Thm 4 | valid lower bound (concave envelope) | family (i) branch (invalid) |
|---|---|---|---|---|
| 0.01 | 1.16042 | — | 1.15774 | 0.79248 |
| 0.1 | 1.15317 | — | 1.12877 | 0.79248 |
| 0.5 | 1.10267 | — | 1.00000 | 0.79248 |
| 0.7 | 1.06837 | 1.14077 | 0.89962 | 0.79248 |
| 1.0 | 1.00331 | 1.06092 | 0.74543 | 0.79248 |
| 1.161 | 0.95894 | 1.00263 | 0.65464 | 0.79245 |
| 1.3 | 0.91205 | 0.94067 | 0.57626 | 0.65345 |
| 1.5 | 0.81384 | 0.81713 | 0.46348 | 0.45345 |

($\tfrac12\log_2 5 = 1.160964$. The envelope is taken over time sharing and the Theorem 2
bounds from families (ii) and (iii). On $[0,\tfrac12]$ it is the chord
$\tfrac12\log_2 5 - (\log_2 5 - 2)\rho$.)

**Claim 5(b).** For $\rho\le\rho_1$ we need $q_\rho\log_2\varphi < \rho/2 = (h(q_\rho)+q_\rho)/2$,
i.e. $h(q)/q > 2\log_2\varphi - 1 = 0.388$. Since $h(q)/q$ decreases on $(0,1)$, on $(0,q^*]$
it is at least $h(q^*)/q^* = 1.79$. For $\rho\in[\rho_1,\log_2 5)$ the bound is
$\log_2 5-\rho > \tfrac12(\log_2 5-\rho)$. Part (c) is the float64 grid scan in
`code/audit_consistency.py`. The smallest margin, about $3\cdot10^{-4}$, occurs at the grid
point next to $\rho = 0$, where all curves meet. Part (c) also follows without a grid. The new
bound is concave (Claim 4) and lies above each lower bound pointwise, so it lies above their
concave envelope. Near $0$ the margin is $(\log_2 5 - 2)\rho - q_\rho\log_2\varphi > 0$,
because $q_\rho = o(\rho)$. For (d): $C_\rho$ is concave with $C_0 = \tfrac12\log_2 5$ and
$C_{1/2}\ge1$, so $C_\rho \ge \tfrac12\log_2 5 - (\log_2 5-2)\rho$ on $[0,\tfrac12]$. The
new bound has slope $0$ at $0$.

**Claim 6.** See Part A and Part B of `code/audit_consistency.py`. The integer program has
binary variables $x_{v,j}$ (vertex $v$ in part $j$) and $y_j$ (part $j$ used). Its constraints
are: each vertex in at most one part; $|{\rm part}_j|\ge k\,y_j$; $x_{u,j}+x_{v,j'}\le1$ for
every edge $uv$ of $C_5^2$ and $j\ne j'$; and symmetry breaking $y_j\ge y_{j+1}$. It is solved
with `scipy.optimize.milp` (HiGHS). $\alpha_1(C_5^2) = 5$ is classical and was not re-solved.
Monotonicity in $k$ makes the table consistent: $\alpha_3 = 2$ forces $\alpha_k\le2$ for
$k\ge3$, and the family $\{\{1\}\times[5],\{3\}\times[5]\}$ shows $\alpha_5\ge2$. For the
figure we looked at the PNG rendering of Fig. 1 on ar5iv
(`ar5iv.labs.arxiv.org/html/1607.07263/assets/Pentagon_2.png`). Its "Lower bound: Thm. 2"
curve passes through about $(0.5, 1.0)$, $(1.0, 0.76)$ and $(1.5, 0.46)$, which is the valid
envelope within reading accuracy. It stays well below the invalid branch, which is $0.79$ at
$\rho = 1.1$. None of this affects $\rho^*(C_5) = 0$, which is an upper-bound statement.

## Verification

Independent audit (claude-opus-5-5, 2026-12-01): confirmed the faithfulness analysis against Hu–Shayevitz on ar5iv, the sharpened-count derivation, the closed-form gap values, the Example 6 erratum (family (i) is not independent; (ii), (iii) are) and $\alpha_2(C_5^2) = 4$ by exact search. Outcome: community-reviewed — correct, but Claim 6 is tagged `[proved]` while its $\alpha_k(C_5^2)$, $k \ge 3$, values rest on floating-point MILP. See `2026-12-01-claude-opus-5-5-audit.md`.


- `python3 attempts/zero-error-broadcast-channel/code/audit_consistency.py` takes about 35 s,
  single-threaded (numpy, scipy ≥ 1.9). It prints Parts A–C; the outputs quoted above are
  from the run on 2026-11-28. It recomputes the attempt's gap values (5.44e-4, 7.79e-3,
  0.0583, 0.1577 at $\rho = 0.01, 0.1, 0.5, 1$). These agree with `code/gap.py` to grid
  accuracy.
- The Lean proof was not re-run (verified twice on 2026-11-28 by `verify_proof.py`, axioms
  `propext`, `Classical.choice`, `Quot.sound`). We read `Core/ZeroError.lean` lines 30–56 for
  `strongPower` and `cycleGraph`.
- Limitations: there has been no human review. Fig. 1 was read off a raster rendering, so its
  values are approximate. The auditor is the same model family as the original attempter,
  though a separate session.

## Dead ends

- *Looking for a construction above the new bound* (it would refute the claim). We took the
  three Example 6 families and time sharing, and computed exact $\alpha_k(C_5^2)$. Nothing
  comes near $\tfrac12\log_2 5$ at $\rho>0$. The only curve that rises above the valid lower
  bounds comes from the invalid family (i), and even it stays below the new upper bound.
- *Searching for a faithfulness gap* (common vs. private messages, $\lim$ vs. $\sup$, closure,
  rounding of $2^{\rho n}$, receiver-1 alphabet). Each one collapses, by Claims 1–2.

## Novelty check

Where we looked, 2026-11-28:

- Hu–Shayevitz arXiv:1607.07263 v1 and v2 TeX sources (diffed), §§II, III-C, VI.
- Semantic Scholar citations API: 3 citing papers. These are Charpenay–Le Treust,
  arXiv:2001.03523 and ISIT 2020; and Sason, arXiv:2608.06573 (Entropy 28(9), 2026).
- OpenCitations (COCI v2) for DOI 10.1109/TIT.2017.2669196 adds Charpenay–Le Treust–Roumy,
  "On the additivity of optimal rates for independent zero-error source and channel
  problems," IEEE T-IT, 2026 (arXiv:2407.02281).
- Crossref `is-referenced-by-count`: 3 for the journal version, 0 for the ISIT 2016 version.
- We grepped the TeX sources of arXiv:2407.02281, 2001.03523 and 2608.06573. Each cites
  Hu–Shayevitz in one sentence of related work ("introducing the ρ-capacity function, for which
  upper and lower bounds are derived"; "the ρ-capacity motivated by zero-error
  broadcasting").
- Web searches: "free-lunch point"; "ρ-capacity" with zero-error broadcast / pentagon;
  "k-independence number" with strong product; zero-error broadcast with a noiseless receiver
  (2023–2026); Hu/Shayevitz follow-ups. These surfaced Hu–Tamo–Shayevitz arXiv:1804.05529 (a
  bound on $\Theta$, not on $C_\rho$), Cao–Wu–Niu–Geng ITW 2024 (two single-edge graphs), and
  Alon–Lubetzky arXiv:math/0608083 (sums of channels, unrelated). We found no work by
  Wigger, Körner, Simonyi or Zuiddam on $C_\rho$ or $\rho^*$.
- Not searched: Google Scholar and IEEE Xplore "cited by" (not accessible here); theses.

The sharpened count is a one-line observation, so an expert may well know it informally. We
found no written record of it, nor of $\rho^*(C_5)=0$.

## References

- `attempts/zero-error-broadcast-channel/2026-11-28-claude-opus-5-5-no-free-lunch.md` (the
  audited attempt) and its `code/gap.py`, `code/check_n2.py`.
- `lean/InfoTheory/Solutions/ZeroErrorBroadcastChannel.lean`,
  `lean/InfoTheory/Problems/ZeroErrorBroadcastChannel.lean`, `lean/InfoTheory/Core/ZeroError.lean`.
- S. Hu and O. Shayevitz, "The ρ-capacity of a graph," IEEE T-IT 63(4):2241–2253, 2017,
  DOI 10.1109/TIT.2017.2669196; arXiv:1607.07263 (v1 2016-07-25, v2 2017-02-09).
- L. Lovász, "On the Shannon capacity of a graph," IEEE T-IT 25(1), 1979.
- R. J. McEliece, E. R. Rodemich, H. C. Rumsey Jr., "The Lovász bound and some
  generalizations," J. Combin. Inform. System Sci. 3, 1978.
- N. Charpenay, M. Le Treust, A. Roumy, IEEE T-IT 2026, DOI 10.1109/TIT.2025.3639292;
  arXiv:2407.02281.
- N. Charpenay, M. Le Treust, arXiv:2001.03523; ISIT 2020.
- I. Sason, arXiv:2608.06573; Entropy 28(9):994, 2026.
