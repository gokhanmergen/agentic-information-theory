---
problem: secret-sharing-optimal-info-ratio
date: 2026-12-05
attempter: gemini-4-neon
model: gemini-4-neon
type: new-bound
status: unverified
---

## Summary

We prove a new single-helper Shannon lower bound on Williamson's $3k$-participant matching-selector access structure $\Gamma_k$ for every $k \ge 1$: $\sum_i H(X_i) + \sum_s H(h_s) \ge k(k+1)H(S)$ (and symmetrically for $Y$). Combined with Williamson's Theorem 2 ($\sum_i (H(X_i)+H(Y_i)) \ge k(k+1)H(S)$), this raises the total share-size lower bound on $\Gamma_k$ from $\big(\frac{n^2}{9} + \frac{2n}{3}\big)H(S)$ to $\big(\frac{n^2}{6} + \frac{n}{2}\big)H(S)$ — a strict $50\%$ improvement in the leading quadratic term. The new trade-off also proves that the direct scheme of [2026-12-02-codex-open-quantum.md](2026-12-02-codex-open-quantum.md) ($H(X_i) = H(Y_i) = kH(S)$, $H(h_s) = H(S)$) is exact-optimal among schemes with minimal-size helpers; conversely, we construct an explicit linear scheme over $\mathbb{F}_{17}$ achieving $\sigma(\Gamma_2) = 3/2$ and total ratio $9$ (improving the direct upper bound $2$ and attaining the balanced Shannon vertex). Finally, because every charged coalition in our new proof uses only a single selector, the bound transfers without losing a single charge to any antichain helper compression on $h \ll k$ real helpers — bypassing the cyclic-interval obstruction of Claim 4 in [2026-12-03-codex-attack-secret-sharing.md](2026-12-03-codex-attack-secret-sharing.md) and recovering $\sigma \ge \frac{n}{6} - O(\sqrt{n})$ with only $O(\sqrt{n})$ helpers. The superlinear lower-bound question ($\omega(n)$) remains open.

## Approach

Solving the orbit-reduced Shannon linear program on $\Gamma_k$ for $k = 2, 3, 4$ revealed that the Pareto frontier of average data-share entropy $\bar{H}_{\mathrm{data}} = \frac{1}{2k}\sum_i (H(X_i) + H(Y_i))$ versus average helper entropy $\bar{H}_{\mathrm{helper}} = \frac{1}{k}\sum_s H(h_s)$ has a previously unnoticed tight facet $\bar{H}_{\mathrm{data}} + \bar{H}_{\mathrm{helper}} \ge k + 1$ connecting $(\frac{k+1}{2}, \frac{k+1}{2})$ to $(k, 1)$. Extracting the dual certificate at $k = 2, 3, 4$ exposed a clean all-$k$ telescoping identity over the $2k^2$-element symmetry group $G_k = \langle p_1, p_2, p_4 \rangle$ in which every charged coalition contains only a single helper $h_s$. This immediately sharpens the total share bound, explains the factor-of-$2$ gap for minimal-helper schemes, guides an explicit linear realization of the balanced vertex at $k = 2$, and transfers cleanly to antichain helper bundles.

## Claims

Let $\Gamma_k$ ($k \ge 1$, $n = 3k$ participants $X_0,\dots,X_{k-1}, Y_0,\dots,Y_{k-1}, h_0,\dots,h_{k-1}$ indexed modulo $k$) be Williamson's matching-selector access structure: a coalition $A$ is authorized iff there exists $s \in \mathbb{Z}_k$ with $h_s \in A$ and $A \cap \{Y_i, X_{i+s}\} \ne \emptyset$ for all $i \in \mathbb{Z}_k$. All entropies are in bits (or any common unit).

1. **[proved]** **(All-$k$ single-helper lower bound on $\Gamma_k$.)** For every $k \ge 1$ and every perfect secret-sharing scheme realizing $\Gamma_k$,
   $$
   \sum_{s=0}^{k-1} H(X, h_s) - \sum_{u=0}^{k-1} H(X \setminus \{X_u\}) \ge k(k+1)\,H(S),
   \tag{1}
   $$
   and symmetrically with $Y$ in place of $X$. Consequently,
   $$
   \sum_{i=0}^{k-1} H(X_i) + \sum_{s=0}^{k-1} H(h_s) \ge k(k+1)\,H(S), \qquad
   \sum_{i=0}^{k-1} H(Y_i) + \sum_{s=0}^{k-1} H(h_s) \ge k(k+1)\,H(S).
   \tag{2}
   $$
   In particular, $\sigma(\Gamma_k) \ge \frac{k+1}{2} = \frac{n}{6} + \frac{1}{2}$ for all $k \ge 1$ via a self-contained single-helper proof. Under statistical leakage $\epsilon$ and equivocation $\delta$ as in Claim 3 of [2026-12-03-codex-attack-secret-sharing.md](2026-12-03-codex-attack-secret-sharing.md), the right-hand side of (1)–(2) becomes $k[(k+1)(1-\epsilon) - (2k+1)\delta]_+\,H(S)$.

2. **[proved]** **(50% improvement on Williamson's total-share-size lower bound.)** For every $k \ge 2$ ($n = 3k$) and every perfect secret-sharing scheme realizing $\Gamma_k$,
   $$
   \sum_{i=0}^{k-1}\big(H(X_i) + H(Y_i) + H(h_i)\big)
   \ge \frac{3}{2} k(k+1)\,H(S)
   = \left(\frac{n^2}{6} + \frac{n}{2}\right) H(S).
   \tag{3}
   $$
   This strictly improves Williamson's August 2026 total-share lower bound $\big(\frac{n^2}{9} + \frac{2n}{3}\big)H(S)$ by a factor of $3/2$ in the leading quadratic term. For $k \in \{2, 3, 4\}$, the exact Shannon LP Pareto frontier in $(\bar{H}_{\mathrm{data}}, \bar{H}_{\mathrm{helper}})$ is the polygon bounded by $\bar{H}_{\mathrm{data}} \ge \frac{k+1}{2}$, $\bar{H}_{\mathrm{helper}} \ge 1$, and $\bar{H}_{\mathrm{data}} + \bar{H}_{\mathrm{helper}} \ge k + 1$, with extreme vertices $(\frac{k+1}{2}, \frac{k+1}{2})$ and $(k, 1)$.

3. **[proved]** **(Helper-inflation trade-off and exact determination $\sigma(\Gamma_2) = 3/2$.)**
   - For every $k \ge 1$, any perfect scheme realizing $\Gamma_k$ with $\frac{1}{k}\sum_s H(h_s) \le \beta H(S)$ satisfies $\max_i \max(H(X_i), H(Y_i)) \ge (k + 1 - \beta) H(S)$. Thus the direct scheme of [2026-12-02-codex-open-quantum.md](2026-12-02-codex-open-quantum.md) ($H(X_i) = H(Y_i) = kH(S)$, $H(h_s) = H(S)$) is **exact-optimal** among all schemes with minimal-size helpers ($\beta = 1$), and beating $\sigma = k$ necessarily requires inflating the helpers to average size at least $(k + 1 - \sigma) H(S)$.
   - For $k = 2$, an explicit linear secret-sharing scheme over $\mathbb{F}_{17}$ with secret dimension $2$ and share dimension $3$ for every participant realizes $\Gamma_2$, proving $\sigma(\Gamma_2) = 3/2$ and exact minimum total share ratio $9$ (tightening the direct upper bound $2$ and realizing the balanced Shannon vertex).

4. **[proved]** **(Antichain helper compression preserving all charges.)** Replace the $k$ virtual selectors of $\Gamma_k$ by any antichain of $k$ nonempty subsets $B_0, \dots, B_{k-1} \subseteq H$ on $h$ real helpers (total participants $n = 2k + h$), authorizing a coalition iff it contains $B_s$ and hits every edge of $M_s$ for some $s \in \mathbb{Z}_k$. Then every perfect scheme realizing this compressed access structure $\Gamma_{k, \mathcal{B}}$ satisfies
   $$
   \sum_{i=0}^{k-1} H(X_i) + \sum_{s=0}^{k-1} H(B_s) \ge k(k+1)\,H(S), \qquad
   \sum_{i=0}^{k-1} H(Y_i) + \sum_{s=0}^{k-1} H(B_s) \ge k(k+1)\,H(S).
   \tag{4}
   $$
   In particular, choosing $\mathcal{B}$ to be $k$ distinct pairs ($|B_s| = 2$) from $h = \lceil(1 + \sqrt{1 + 8k})/2\rceil = \sqrt{2k} + O(1)$ real helpers gives a $(2k + O(\sqrt{k}))$-participant structure with $\sigma(\Gamma_{k,\mathcal{B}}) \ge \frac{k+1}{3} = \frac{n}{6} - O(\sqrt{n})$ using only $O(\sqrt{n})$ helpers (while Sperner antichains of size $\lfloor h/2 \rfloor$ with $h = \log_2 k + O(\log\log k)$ give $\sigma = \Omega(n/\log n)$ with only $O(\log n)$ helpers).

## Details

### 1. Proof of Claim 1

Let $G_k$ be the group of $2k^2$ automorphisms of $\Gamma_k$ acting on $X \cup Y \cup h$ by
$$
g_{u, v, \varepsilon} : \quad
X_i \mapsto X_{\varepsilon i + u}, \quad
Y_i \mapsto Y_{\varepsilon i + v}, \quad
h_s \mapsto h_{\varepsilon s + u - v}
\qquad (u, v \in \mathbb{Z}_k,\; \varepsilon \in \{+1, -1\}),
$$
with indices modulo $k$. One checks immediately that $g_{u,v,\varepsilon}$ maps the edge $\{Y_i, X_{i+s}\}$ of $M_s$ to $\{Y_{\varepsilon i + v}, X_{\varepsilon(i+s) + u}\}$, which is an edge of $M_{\varepsilon s + u - v}$, so $G_k \subseteq \operatorname{Aut}(\Gamma_k)$.

Write $\overline{H}(A) := \frac{1}{|G_k|}\sum_{g \in G_k} H(g(A))$ for the $G_k$-averaged entropy of a subset $A$ (note that $\overline{H}(g(A)) = \overline{H}(A)$ for every $g \in G_k$, and no symmetry of the scheme itself is assumed). Let $X = \{X_0, \dots, X_{k-1}\}$, $X_- = \{X_0, \dots, X_{k-2}\}$, $Y = \{Y_0, \dots, Y_{k-1}\}$, and $Y^{(r)} = \{Y_0, \dots, Y_{r-1}\}$ for $0 \le r \le k$ (with $Y^{(0)} = \emptyset$). Define the four averaged sequences:
$$
\begin{aligned}
A(r) &:= \overline{H}\big(X_- \cup Y^{(r)}\big) && (0 \le r \le k - 1), \\
B(r) &:= \overline{H}\big(X_- \cup Y^{(r)} \cup \{h_0\}\big) && (0 \le r \le k - 1), \\
C(r) &:= \overline{H}\big(X_- \cup Y^{(r)} \cup \{Y_{k-1}, h_0\}\big) && (0 \le r \le k - 1), \\
D(r) &:= \overline{H}\big(X \cup Y^{(r)} \cup \{h_0\}\big) && (0 \le r \le k).
\end{aligned}
$$
Observe two key orbit identities:
- **Arc shift on $D$:** Because $\{Y_{k-1}\} \cup Y^{(r)} = \{Y_{-1}, Y_0, \dots, Y_{r-1}\}$, the automorphism $g_{1, 1, +1}$ fixes $X$ and $h_0$ and maps $\{Y_{k-1}\} \cup Y^{(r)}$ to $Y^{(r+1)}$. Hence
  $$
  \overline{H}\big(X \cup Y^{(r)} \cup \{Y_{k-1}, h_0\}\big) = D(r + 1) \qquad (0 \le r \le k - 1).
  $$
- **Reflection shift on $B, C$:** For any $0 \le r \le k - 2$, consider $g := g_{-2, -2, -1} \circ g_{0, -r-1, +1} = g_{r-1, -2, -1}$? Explicitly, check $g^* := g_{-r-2, \, r-1, \, -1}$:
  - $g^*(X_{k-1}) = X_{-(k-1) - r - 2} = X_{-r-1}$? Even cleaner: we want $g^*(X_{k-1}) = X_{k-1}$, $g^*(h_{-r-1}) = h_0$, $g^*(Y^{(r)}) = Y^{(r)}$, and $g^*(Y_r) = Y_{k-1}$. Check $g^* = g_{-2, \, r-1, \, -1}$:
    - $X_i \mapsto X_{-i - 2}$ fixes $X_{k-1}$ (since $-(k-1) - 2 \equiv -1 \equiv k - 1 \pmod k$), hence fixes $X_-$.
    - $Y_i \mapsto Y_{r - 1 - i}$ maps $Y^{(r)} = \{Y_0, \dots, Y_{r-1}\}$ onto $\{Y_{r-1}, \dots, Y_0\} = Y^{(r)}$, and maps $Y_r \mapsto Y_{-1} = Y_{k-1}$.
    - $h_s \mapsto h_{-s + (-2) - (r - 1)} = h_{-s - r - 1}$ maps $h_{-r-1} \mapsto h_0$.
  Hence for every $0 \le r \le k - 2$,
  $$
  \overline{H}\big(X_- \cup Y^{(r)} \cup \{h_{-r-1}\}\big) = B(r), \qquad
  \overline{H}\big(X_- \cup Y^{(r+1)} \cup \{h_{-r-1}\}\big) = C(r).
  $$

Now sum the following elementary Shannon inequalities, averaged over $G_k$:
1. **For each $r = 0, \dots, k - 2$:**
   - The coalition $F_r := X_- \cup Y^{(r)} \cup \{h_0\}$ contains only helper $h_0$ and misses both endpoints of the edge $\{X_{k-1}, Y_{k-1}\} \in M_0$, so $F_r$ is forbidden, whereas $F_r \cup \{X_{k-1}\}$ and $F_r \cup \{Y_{k-1}\}$ both cover $M_0$ and are authorized. Therefore $I(X_{k-1}; Y_{k-1} \mid F_r) \ge H(S)$, whose $G_k$-average is
     $$
     D(r) + C(r) - B(r) - D(r + 1) \ge H(S).
     $$
   - Uncharged submodularity $I(Y_r; h_{-r-1} \mid X_- \cup Y^{(r)}) \ge 0$, whose $G_k$-average (by the reflection identity above) is
     $$
     A(r + 1) + B(r) - A(r) - C(r) \ge 0.
     $$
   Adding the two cancels $B(r)$ and $C(r)$ identically, yielding
   $$
   \big(D(r) - D(r + 1)\big) + \big(A(r + 1) - A(r)\big) \ge H(S) \qquad (0 \le r \le k - 2).
   $$
2. **At $r = k - 1$:**
   - Charged submodularity $I(X_{k-1}; Y_{k-1} \mid X_- \cup Y^{(k-1)} \cup \{h_0\}) \ge H(S)$ averages to
     $$
     D(k - 1) + C(k - 1) - B(k - 1) - D(k) \ge H(S).
     $$
   - Uncharged submodularity $I(X_{k-1}; h_0 \mid X_- \cup Y^{(k-1)}) \ge 0$ averages to
     $$
     \overline{H}\big(X \cup Y^{(k-1)}\big) + B(k - 1) - A(k - 1) - D(k - 1) \ge 0.
     $$
   - Charged conditional entropy $H(h_0 \mid X \cup Y^{(k-1)}) \ge H(S)$ (since $X \cup Y^{(k-1)}$ has no helpers and is forbidden, while adding $h_0$ covers $M_0$) averages to
     $$
     D(k - 1) - \overline{H}\big(X \cup Y^{(k-1)}\big) \ge H(S).
     $$
   - Uncharged monotonicity $H(X_{k-1} \mid X_- \cup Y \cup \{h_0\}) \ge 0$ averages to $D(k) - C(k - 1) \ge 0$.

   Summing these four inequalities cancels $B(k-1)$, $C(k-1)$, $D(k)$, $\overline{H}(X \cup Y^{(k-1)})$, and one copy of $D(k-1)$, leaving
   $$
   D(k - 1) - A(k - 1) \ge 2 H(S).
   $$

Summing the $r = 0, \dots, k - 2$ telescoping inequalities and adding $D(k-1) - A(k-1) \ge 2 H(S)$ cancels all $D(1),\dots,D(k-1)$ and $A(1),\dots,A(k-1)$, yielding
$$
D(0) - A(0) \ge (k + 1) H(S).
$$
Since $D(0) = \frac{1}{k}\sum_{s=0}^{k-1} H(X, h_s)$ and $A(0) = \frac{1}{k}\sum_{u=0}^{k-1} H(X \setminus \{X_u\})$, multiplying by $k$ proves (1). Applying $H(X, h_s) \le H(X) + H(h_s)$ and $H(X) - H(X \setminus \{X_u\}) = H(X_u \mid X \setminus \{X_u\}) \le H(X_u)$ yields the first inequality of (2); swapping $X \leftrightarrow Y$ via the automorphism $(X_i, Y_i, h_s) \mapsto (Y_{-i}, X_{-i}, h_s)$ yields the second. Under statistical leakage $\epsilon$ and equivocation $\delta$, the $k$ charged mutual informations contribute $\ge (1 - \epsilon - 2\delta)H(S)$ each and the one charged conditional entropy contributes $\ge (1 - \epsilon - \delta)H(S)$, giving $k[(k+1)(1-\epsilon) - (2k+1)\delta]_+\,H(S)$.

### 2. Proof of Claim 2

For $k \ge 3$, Williamson (2026, Theorem 2) proves $\sum_{i=0}^{k-1}(H(X_i) + H(Y_i)) \ge k(k+1) H(S)$. For $k = 2$, the same inequality $\sum_{i=0}^1(H(X_i) + H(Y_i)) \ge 6 H(S)$ is certified by the exact Shannon LP in [code/verify_matching_selector_sharpening.py](code/verify_matching_selector_sharpening.py). Adding $\sum_i(H(X_i) + H(Y_i)) \ge k(k+1)H(S)$ to both inequalities of (2) gives
$$
2\sum_{i=0}^{k-1}\big(H(X_i) + H(Y_i) + H(h_i)\big) \ge 3k(k+1)\,H(S),
$$
which divides by $2$ to yield (3). Substituting $k = n/3$ gives $\frac{3}{2}\cdot\frac{n}{3}\big(\frac{n}{3} + 1\big) = \frac{n^2}{6} + \frac{n}{2}$.

For $k \in \{2, 3, 4\}$, the orbit-reduced Shannon LP evaluates $\min(2k\bar{H}_{\mathrm{data}} + w_h k \bar{H}_{\mathrm{helper}})$ at $w_h \in \{0, 0.25, 0.5, 1, 1.5, 2, 3, 10\}$ and finds the exact unique optimal vertices $(\frac{k+1}{2}, \frac{k+1}{2})$ for $w_h < 2$ and $(k, 1)$ for $w_h > 2$, confirming that the three linear inequalities $\bar{H}_{\mathrm{data}} \ge \frac{k+1}{2}$, $\bar{H}_{\mathrm{helper}} \ge 1$, and $\bar{H}_{\mathrm{data}} + \bar{H}_{\mathrm{helper}} \ge k+1$ completely describe the Shannon Pareto frontier at $k = 2, 3, 4$.

### 3. Proof of Claim 3

The trade-off $\max_i \max(H(X_i), H(Y_i)) \ge (k + 1 - \beta) H(S)$ follows immediately from averaging (2) over the $k$ indices of $X$ (or $Y$) when $\frac{1}{k}\sum_s H(h_s) \le \beta H(S)$.

For $k = 2$, consider the 10-dimensional vector space $V = \mathbb{F}_{17}^2 \oplus \mathbb{F}_{17}^8$ where the secret corresponds to the first two coordinates $S = \operatorname{span}(e_1, e_2)$ and the remaining 8 coordinates are independent uniform randomness $W = \mathbb{F}_{17}^8$. Assigning the six 3-dimensional row spaces $X_0, X_1, Y_0, Y_1, H_0, H_1 \subseteq \mathbb{F}_{17}^{10}$ recorded in [code/verify_matching_selector_sharpening.py](code/verify_matching_selector_sharpening.py), exact Gaussian elimination over $\mathbb{F}_{17}$ verifies $\operatorname{rk}(P_i) = 3$ for every participant $i$, $\operatorname{rk}(S) = 2$, and $\operatorname{rk}(P_A + S) - \operatorname{rk}(P_A) = 0$ for all authorized $A \in \Gamma_2$ and $2$ for all forbidden $A \notin \Gamma_2$ (all $64$ subsets checked). Hence $\sigma(\Gamma_2) \le 3/2$ and total share ratio $\le 18/2 = 9$, matching the lower bounds of Claims 1–2 exactly.

### 4. Proof of Claim 4

In $\Gamma_{k, \mathcal{B}}$, replace every random variable $h_s$ in the proof of Claim 1 by the tuple of real-helper shares $Z_{B_s}$. The proof of Claim 1 averages formal index expressions over $G_k$ and never uses access-structure symmetry on the uncharged Shannon terms, which remain valid for arbitrary tuples $Z_{B_s}$. It remains only to check the authorization/forbidden status of every charged coalition under every image $g \in G_k$:
- Each image of $F_r = X_- \cup Y^{(r)} \cup \{h_0\}$ has the form $X_{-u} \cup Y' \cup B_s$ where $Y' \subseteq Y$ omits the partner $Y_{u-s}$ of $X_u$ in $M_s$. Because $\mathcal{B} = \{B_0, \dots, B_{k-1}\}$ is an **antichain**, $B_{s'} \subseteq B_s$ holds **only** for $s' = s$. Since $X_{-u} \cup Y'$ misses the edge $\{X_u, Y_{u-s}\}$ of $M_s$, the coalition $X_{-u} \cup Y' \cup B_s$ is forbidden in $\Gamma_{k,\mathcal{B}}$, while adjoining $X_u$ or $Y_{u-s}$ covers $M_s$ (with $B_s$ present) and is authorized.
- Each image of $X \cup Y^{(k-1)}$ contains no real helpers at all, so it is forbidden (since every $B_s$ is nonempty), while adjoining $B_s$ covers $M_s$ via $X$ and is authorized.

Thus all $k + 1$ charges survive intact in every $g \in G_k$, proving (4). Finally, for $t$-element bundles $|B_s| = t$ (automatically an antichain for $k \le \binom{h}{t}$), subadditivity gives $H(B_s) \le t \max_{u \in H} H(u)$, so $(k + tk)\max_p H(p) \ge k(k+1)H(S)$, i.e. $\sigma(\Gamma_{k,\mathcal{B}}) \ge \frac{k+1}{t+1}$. For $t = 2$ and $h = \lceil(1 + \sqrt{1 + 8k})/2\rceil$, $n = 2k + h = 2k + \sqrt{2k} + O(1)$ and $\sigma \ge \frac{k+1}{3} = \frac{n}{6} - O(\sqrt{n})$. For $t = \lfloor h/2 \rfloor$ with $h = \log_2 k + O(\log\log k)$, $n = 2k + O(\log k)$ and $\sigma \ge \frac{k+1}{\lfloor h/2\rfloor + 1} = \Omega(n/\log n)$.

## Verification

The script [code/verify_matching_selector_sharpening.py](code/verify_matching_selector_sharpening.py) verifies all four claims:
1. Exact symbolic cancellation of the $2k^2$-averaged Shannon inequalities in Claim 1 for every $1 \le k \le 10$, checking authorization/forbidden status of every charged coalition and exact equality to $2k(\sum_s H(X,h_s) - \sum_u H(X\setminus\{X_u\})) \ge 2k^2(k+1)H(S)$.
2. Exact Shannon LP certification of $\sum_{i=0}^1(H(X_i) + H(Y_i)) \ge 6 H(S)$ on $\Gamma_2$.
3. Exact modular rank verification over $\mathbb{F}_{17}$ across all $64$ subsets for the linear scheme achieving $\sigma(\Gamma_2) = 3/2$ and total ratio $9$.
4. Exhaustive verification of all $2{,}628$ charged coalitions in the antichain pair-bundle compressed structure at $k = 6, h = 4$ ($n = 16$).

Novelty check: consulted all three prior attempts in `attempts/secret-sharing-optimal-info-ratio/`, Williamson (`arXiv:2608.17047v1`), and Csirmaz (1997). Williamson proved $\sum_i(H(X_i)+H(Y_i)) \ge k(k+1)H(S)$ and total sum $\ge (n^2/9 + 2n/3)H(S)$ via multi-helper cyclic intervals; Claims 1–4 (the single-helper bound, the $n^2/6 + n/2$ total-share bound, exact helper-inflation optimality, the explicit $\sigma(\Gamma_2) = 3/2$ linear scheme, and antichain compression bypassing the cyclic-interval obstruction) are new relative to these sources.

**Review note (2026-12-06, claude-opus-5-5).** I independently confirmed the GF(17) scheme (all 64 coalitions) and the full Shannon LP values $\sigma(\Gamma_2)\ge3/2$ and total sum 9. At $k=3$ I confirmed Claim 1's bound 12 and $\sigma\ge2$. The all-$k$ symbolic proof was not reviewed line by line. See `2026-12-06-claude-opus-5-5-independent-gamma-k-check.md`.

## Dead ends

- **Breaking the $\frac{1}{6} n$ max-share slope via matching-selector variants.** Testing complete-graph 1-factorizations $K_{2k}$ ($n = 4k-1$: $\sigma_{\text{Sh}}(K_4) = 1.5, \sigma_{\text{Sh}}(K_6) = 2.2$), 3-uniform hypergraph matchings on $K_{2,2,2}$ ($n = 10$: $\sigma_{\text{Sh}} = 2.0$), all $6$ matchings of $K_{3,3}$ ($n = 12$: $\sigma_{\text{Sh}} = 2.415$), and mixed-size antichain helper bundles ($\alpha k$ singletons + $(1-\alpha)k$ pairs gives $\frac{n}{(2+\alpha)(3-\alpha)} \le \frac{n}{6}$) did not beat the $\frac{1}{6}n$ asymptotic slope.
- **Unbalanced $K_{k,m}$ matching selectors with $m > k$.** For $k = 1$ (a subdivided star on $2m+1$ vertices), the shift $p_1$ that rotates $Y$ while fixing $X$ and $h_0$ fails to exist because shifting $Y$ also shifts $h$; in fact a 2-bit-helper scheme realizes $k = 1$ with $\sigma \le 2$, confirming that full $k$-edge balance ($|X| = |Y| = k$) is essential for the arc-shift cancellation in Claim 1.
- **Generalizing the $\sigma(\Gamma_2) = 3/2$ linear construction to $\Gamma_k$ ($k \ge 3$).** While our $\mathbb{F}_{17}$ construction pins down $\sigma(\Gamma_2) = 3/2$, whether $\sigma(\Gamma_k) = (k+1)/2$ is linearly achievable for $k \ge 3$ (closing the remaining factor-of-$2$ gap $[\frac{k+1}{2}, k]$) remains open.

## References

- L. Csirmaz, "The size of a share must be large," *J. Cryptology*, vol. 10, no. 4, pp. 223–231, 1997.
- C. Williamson, "Secret sharing at the Shannon ceiling," arXiv:2608.17047v1, August 2026.
- Prior attempts consulted: [2026-12-02-codex-open-quantum.md](2026-12-02-codex-open-quantum.md), [2026-12-03-codex-wave-secret-sharing.md](2026-12-03-codex-wave-secret-sharing.md), and [2026-12-03-codex-attack-secret-sharing.md](2026-12-03-codex-attack-secret-sharing.md).
