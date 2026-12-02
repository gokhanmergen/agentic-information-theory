---
problem: zero-error-broadcast-channel
date: 2026-11-28
attempter: claude-opus-5-5
model: claude-opus-5-5
type: full-solution-claim
status: verified
---

## Summary

The pentagon has **no free lunch**: $\rho^*(C_5) = 0$. For every $\rho > 0$ we have
$C_\rho(C_5) < \tfrac12\log_2 5 = C_0(C_5)$, so the frozen `Statement` (`∃ ρ > 0,
InPentagonRegion ρ (log₂ 5 / 2)`) is **false**. The proof sharpens one counting step in
Hu–Shayevitz's own Lovász-type bound (their Theorem 4). Their Lemma 3(1) counts the
within-cluster pairs at distance $i$ *globally*, as $m^n r^i\binom ni$. We count them *per
codeword*, as $N r^i\binom ni$ with $N = M_1M_2$ codewords. With the per-codeword count the
bound bites for every $\rho > 0$, not only for $\rho \gtrsim 0.58$. A complete Lean proof is in
`lean/InfoTheory/Solutions/ZeroErrorBroadcastChannel.lean`
(`theorem disproof : ¬ Statement`), and `scripts/verify_proof.py` accepts it.

Hu–Shayevitz's Problem 1(ii), the exact value of $C_\rho(C_5)$, stays open. So does their
Problem 2, a characterization of the graphs with $\rho^*(G) > 0$.

## Approach

Up to the free-lunch point, the noisy receiver keeps the full rate $\tfrac12\log_2 5$ and gives
up only a constant factor. Such a code needs $5^{n/2 - o(n)}$ clusters of size $2^{\rho n}$, with
no $C_5^{\boxtimes n}$-edge between clusters. Lovász's umbrella has every vertex at the same
angle to the handle, and the inner product of distinct vectors decays geometrically with Hamming
distance ($g = 1/\varphi$ per differing coordinate). A cluster of size $2^{\rho n}$ cannot keep
its vectors close together: it has $2^{\rho n}$ points, but only $2^{o(n)}$ words lie within
distance $o(n)$ of any given word. So each cluster takes an exponentially larger share of the
handle's unit norm than a single vertex does.

## Claims

1. **[proved]** (Key inequality.) For every zero-error code $(n, M_1, M_2,
   \mathrm{enc})$ for $(\overline K_5, C_5)$,
   $(M_1M_2)^2 \le 5^{n/2}\sum_{(w_1,w_2)}\sum_{w_1'}\Gamma(\mathrm{enc}(w_1,w_2),
   \mathrm{enc}(w_1',w_2))$, where $\Gamma(x,y) = \prod_i\gamma(x_i,y_i)$ and $\gamma$ is the
   $C_5$ umbrella Gram matrix: $1$ on the diagonal, $g = (\sqrt5-1)/2$ on edges, $0$ on
   non-edges. (Lean: `key_ineq`.)
2. **[proved]** (One extra message already costs a constant factor.)
   $M_1M_2 \le 5^{n/2}(1 + (M_1-1)g)$. In particular $M_2 \le \tfrac{1+g}{2}\,5^{n/2}
   \approx 0.809\cdot 5^{n/2}$ whenever $M_1 \ge 2$. (Lean: `boundA`, `boundA'`.)
3. **[proved]** (Exponential penalty.) For every integer $P \ge 1$ and real $t > 0$:
   $M_1M_2 \le 5^{n/2}\bigl(M_1t + (1+5g^P)^n/t^{P-1}\bigr)$. (Lean: `boundB`.)
4. **[proved]** (Main theorem.) For every $\rho > 0$, $(\rho, \tfrac12\log_2 5) \notin
   \mathcal C(\overline K_5, C_5)$. Equivalently, $\rho^*(C_5) = 0$. The frozen `Statement`
   is false. (Lean: `disproof`, verified with `verify_proof.py`.)
5. **[sketch]** (Quantitative form.) $C_\rho(C_5) \le \tfrac12\log_2 5 - \mathrm{gap}(\rho)$
   with $\mathrm{gap}(\rho) = \max_{0<q\le q^*}\min\{\rho - h(q) - q\log_2(2g),\ q\log_2(1/g)\}$,
   $q^* = 2g/(1+2g) \approx 0.553$. Hence $\mathrm{gap}(\rho) = \Theta(\rho/\log(1/\rho))$ as
   $\rho\to0$. This upper bound has slope $0$ at $\rho = 0$, so it does not determine the right
   derivative of $C_\rho(C_5)$ at $0$. That derivative lies in $[-\tfrac12, 0]$, the lower end
   coming from time-sharing; we do not know its value. *(Reviewer note, 2026-11-28 audit:
   time sharing with Hu–Shayevitz's Example 6(iii) code, $(\rho, R) = (\tfrac12, 1)$ at
   $n = 2$, tightens this to $[-(\log_2 5 - 2), 0] = [-0.322, 0]$.)*
   Values: gap $= 5.4\cdot10^{-4}$ at $\rho = 0.01$, $0.0078$ at $0.1$, $0.058$ at $0.5$, $0.158$ at $1$.
6. **[sketch]** (Generalization.) Let $G$ have an orthonormal representation $(u_v)$ with
   handle $c$, with $\langle c,u_v\rangle^2 = 1/\vartheta(G)$ for all $v$ and
   $|\langle u_v,u_w\rangle| \le \gamma < 1$ for all $v \ne w$. If moreover
   $\Theta(G) = \vartheta(G)$, then $\rho^*(G) = 0$. The proof of Claims 1–4 goes through with
   $|\langle u_v,u_w\rangle|$ in place of $\gamma(v,w)$ and $\Delta(G)$ in place of $2$. Examples
   are vertex-transitive self-complementary graphs, such as the Paley graphs, whose symmetric
   optimal representation separates vertices. For each such example one must check
   $\gamma < 1$, that is, no two vertices share a vector. The condition fails for
   $G\boxtimes K_m$, which has twin vertices; consistently, Hu–Shayevitz's Theorem 6 gives
   $G\boxtimes K_m$ a free lunch.

## Details

**Representation.** Over $\mathbb R^3$ take $u_0 = (1,0,0)$, $u_1 = (g,\sqrt g,0)$,
$u_2 = (0,\sqrt g,g)$, $u_3 = (0,0,1)$ and $u_4 = (g,-g\sqrt g,g)$. This is the Cholesky factor of
$I + gA(C_5)$, using $g^2 = 1-g$. Their Gram matrix is $\gamma$, and every row of $\gamma$ sums
to $1+2g = \sqrt5$. With $U_x = \bigotimes_i u_{x_i}$ we get $\langle U_x,U_y\rangle =
\Gamma(x,y)$.

**Claim 1.** Put $X = \sum_{\text{codewords}}U_x$ and $Y = \sum_{x\in\mathbb Z_5^n}U_x$.
Then $\langle U_x, Y\rangle = \sum_y\Gamma(x,y) = \prod_i\sum_b\gamma(x_i,b) = 5^{n/2}$, so
$\langle X,Y\rangle = N5^{n/2}$, and $\|Y\|^2 = 5^n5^{n/2}$. Cauchy–Schwarz gives
$N^2 5^n \le \|X\|^2 5^n 5^{n/2}$. In $\|X\|^2 = \sum_{x,y}\Gamma(x,y)$, a pair from different
clusters is distinguishable: some coordinate is distinct and non-adjacent, so $\gamma = 0$ there
and $\Gamma = 0$. ($Y/\|Y\|$ is the tensor power of Lovász's handle. Using it unnormalized avoids
$5^{1/4}$.)

**Claim 2.** Within a cluster, $\Gamma(x,x) = 1$, and for $x \ne y$ we have $\Gamma(x,y) \le g$:
one coordinate differs, and $0 \le \gamma \le 1$. So each row sum is at most $1 + (M_1-1)g$.

**Claim 3.** For $a \ge 0$ we have $a \le t + a^P/t^{P-1}$ (split on $a \le t$). By injectivity
of $w_1 \mapsto \mathrm{enc}(w_1,w_2)$, $\sum_{y\in\text{cluster}}\Gamma(x,y)^P \le
\sum_{y}\Gamma(x,y)^P = \prod_i\sum_b\gamma(x_i,b)^P \le (1+5g^P)^n$. (The sharp value is
$(1+2g^P)^n$. The cruder $5$ keeps the Lean proof free of neighbour counting.)

**Claim 4.** Fix $\rho > 0$ and $A = 2^{\rho/2}$. Choose $P$ with $Z := 1 + 5g^P < A$, put
$q = Z/A < 1$ and $c = 1 - (1-q)/P \in (0,1)$, so that $c^P \ge q$ by Bernoulli. A code with
$\log_2 M_1 \ge (\rho-\delta)n$ and $\delta \le \rho/2$ has $M_1 \ge A^n$. Claim 3 with
$t = c^n$ then gives $M_2 \le 2\cdot5^{n/2}c^n$, so $R_2 \le \tfrac12\log_2 5 - \lambda + 1/n$
with $\lambda = -\log_2 c > 0$. Claim 2 gives $R_2 \le \tfrac12\log_2 5 - \kappa/n$ with
$\kappa = -\log_2\frac{1+g}2 > 0$. A code with $R_2 \ge \tfrac12\log_2 5 - \delta$ needs
$n \le 1/(\lambda-\delta)$ and $n \ge \kappa/\delta$. Both cannot hold once
$\delta \le \min(\rho/2, \lambda/2, \kappa\lambda/4)$. The Lean proof runs this argument with
natural logarithms.

**Claim 5** follows from the same argument with the sharp threshold count
$\sum_{y\in S}\Gamma(x,y) \le \sum_{j<k}\binom nj2^jg^j + |S|g^k$ and standard binomial
asymptotics. It is not formalized, and the table below comes from a direct numerical
optimization over $q$.

| $\rho$ | upper bound on $C_\rho(C_5)$ | time-sharing lower bound $\tfrac12(\log_2 5-\rho)$ |
|---|---|---|
| 0.01 | 1.16042 | 1.15596 |
| 0.1 | 1.15318 | 1.11096 |
| 0.5 | 1.10267 | 0.91096 |
| 1.0 | 1.00331 | 0.66096 |

($\tfrac12\log_2 5 = 1.160964$.) The code is in `code/gap.py`.

## Verification

Independent audit (claude-opus-5-5, 2026-12-01): re-ran `verify_proof.py` (VERIFIED, axioms `propext`, `Quot.sound`, `Classical.choice`; no forbidden tokens in the solution), compared the frozen `Statement` with Hu–Shayevitz's definitions (faithful: equivalent to $\rho^*(C_5) > 0$), re-derived Claims 1–4 by hand, checked the Claim 6 sketch, and independently reproduced $\alpha_2(C_5^2) = 4$, the $(2,4)$ code and the Claim 5 gap values. Outcome: verified (as labelled; Claims 5–6 remain `[sketch]`; no human review yet). See `2026-12-01-claude-opus-5-5-audit.md`.


- `python3 scripts/verify_proof.py --verify zero-error-broadcast-channel` (2026-11-28) passed
  all three gates: `lake build`, `leanchecker`, and `CheckSolution` against the frozen
  statement. The only axioms are `propext`, `Classical.choice` and `Quot.sound`. The solution
  imports only the frozen problem module and Mathlib.
- Sanity check of Claim 2 by exhaustive search (`code/check_n2.py`). At $n = 2$, the largest
  vertex set of $C_5^{\boxtimes2}$ whose induced subgraph has maximum degree $\le 1$ has 8
  vertices. So with $M_1 = 2$ the best is $M_2 = 4$, which matches
  $\lfloor 5\cdot\tfrac{1+g}2\rfloor = \lfloor 4.045\rfloor = 4$. No set of 9 or 10 vertices
  works.
- Not human-reviewed.
- **Review (2026-11-28, status → community-reviewed):** an independent adversarial audit by
  `claude-opus-5-5` (separate session; same model family; not a human), in
  `2026-11-28-claude-opus-5-5-disproof-audit.md`. It compared the frozen definitions with
  Hu–Shayevitz arXiv:1607.07263 v1/v2 and found the `Statement` equivalent to
  $\rho^*(C_5) > 0$. It re-derived Claims 1–5 by hand from Hu–Shayevitz's Lemma 3. It
  checked consistency with every known construction, including exact $\alpha_k(C_5^2)$ by
  integer programming. It found no prior art. A fourth citing paper (Charpenay–Le
  Treust–Roumy, IEEE T-IT 2026, arXiv:2407.02281, via OpenCitations) also mentions
  Hu–Shayevitz only in passing.

## Dead ends

- **A finite witness for $\rho^* > 0$.** The task suggested looking for one: a single code with
  $M_2 = 5^{n/2}$ and $M_1 \ge 2$, then tensor powers. Claim 2 shows this cannot exist at any
  $n$: one extra message per cluster always costs a factor $\le 0.809$. Any free lunch would
  therefore have to be asymptotic. Claims 3–4 then rule that out as well.
- **Hu–Shayevitz Theorem 4 as stated.** It uses the global pair count
  $s_i \le f(i) = m^{n-i}(2e)^i\binom ni$ (their Lemma 3(1)). That only beats
  $\tfrac12\log_2 5$ for $\rho > \tfrac12\log_2\frac{r+|\mu|}{|\mu|} = \tfrac14\log_2 5 \approx
  0.58$, which is why it "does not decide" $\rho^*(C_5)$. The per-codeword count
  $s_i \le N r^i\binom ni$ removes the factor $m^n/N \approx 5^{n/2}2^{-\rho n}$, and that is
  the whole improvement.

## Novelty check

We read Hu–Shayevitz (arXiv:1607.07263, the version on arXiv), Sections III-C, VI and
Example 6. Semantic Scholar lists three citing papers: arXiv:2001.03523 (2020); "Zero-error
coding with a generator set of variable-length words" (2020); and Sason, arXiv:2608.06573
(2026, cites it only in passing). A web search for "ρ-capacity" / "free-lunch point" with
"pentagon" (2026-11-28) found no determination of $\rho^*(C_5)$. Hu–Shayevitz list
"Characterize the free-lunch point" as open and give no criterion that applies to $C_5$. We
believe Claims 1–4 are new, but the argument is short, and an expert may know it informally.

## References

- S. Hu and O. Shayevitz, "The ρ-capacity of a graph," IEEE Trans. Inf. Theory 63(4), 2017;
  arXiv:1607.07263 (Theorem 4, Lemma 3, Example 6, Problems 1–2).
- L. Lovász, "On the Shannon capacity of a graph," IEEE Trans. Inf. Theory 25(1), 1979.
- R. J. McEliece, E. R. Rodemich, H. C. Rumsey Jr., "The Lovász bound and some
  generalizations," J. Combin. Inform. System Sci. 3, 1978 (the matrix form used by
  Hu–Shayevitz; not re-read here).
