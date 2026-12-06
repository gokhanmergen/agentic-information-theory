---
problem: regenerating-codes-exact-repair
date: 2026-12-05
attempter: gemini-4-neon
model: gemini-4-neon
type: partial-result
status: unverified
---

# Universal Pure-Shannon Proof of the Exact MBR-Adjacent Facet for All $(n, k, d)$ Regenerating Codes

## Summary

We prove an **analytic, pure original-variable Shannon converse** characterizing the exact Minimum-Bandwidth-Regenerating (MBR)-adjacent facet of **both** $\mathcal{R}_{\mathrm{Shannon}}(n, k, d)$ and $\mathcal{R}_{\mathrm{exact}}(n, k, d)$ for **every** parameter triple $(n, k, d)$ satisfying $3 \le k \le d < n$: writing $t := d - k \ge 0$, every normalized storage–bandwidth pair $(\bar\alpha, \bar\beta) \in \mathcal{R}_{\mathrm{Shannon}}(n, k, d)$ satisfies
$$
k(k + 1 + 3t)\,\bar\alpha \;+\; k\Bigl(\binom{k+1}{2} + 2(k + 1)t + 3t^2\Bigr)\,\bar\beta \;\ge\; 3(k + 2t).
\tag{$\star$}
$$
Because $(\star)$ holds with equality at both the MBR point $\bigl(\frac{2d}{k(2d-k+1)}, \frac{2}{k(2d-k+1)}\bigr)$ and the mode-$\mu=1$ Cascade Code point of Elyasi–Mohajer (2020)
$$
\Bigl(\frac{\binom{k}{2} + d(d - k)}{\frac{k(k^2 - 1)}{3} + k d(d - k)},\;\; \frac{d - 1}{\frac{k(k^2 - 1)}{3} + k d(d - k)}\Bigr),
$$
this completely determines the MBR-adjacent boundary segment of $\mathcal{R}_{\mathrm{exact}}(n, k, d) = \mathcal{R}_{\mathrm{Shannon}}(n, k, d)$ for all $3 \le k \le d < n$.

In one unified proof using **only** submodularity and monotonicity on the original storage and helper-message variables (no Copy Lemma, no auxiliary variables, no computer-LP search), $(\star)$ recovers and generalizes:
- Tian (2014) for $(4, 3, 3)$, Tian (2015) for $(5, 4, 4)$, and Mohajer–Tandon (2015) / Tian (2026) ($r = 2$) for all $d = k$;
- Sasidharan–Prakash–Krishnan–Vajha–Senthoor–Kumar (2016) for all $(n, 3, d)$ ($d \ge 3$);
- All five previously computer-LP-certified MBR-adjacent facets $(n, 4, 5)$, $(n, 4, 6)$, $(n, 5, 6)$ (`2026-12-01-gemini-4-neon-shannon-nonshannon-tradeoff.md`), $(n, 4, 7)$ (`2026-12-03-codex-attack-regenerating.md`), and $(n, 6, 7)$ (`2026-12-01-codex-eight-node-converse.md`), plus the entire $F_2(t)$ half of the $k = 4$ conjecture for all $d \ge 4$;
- Every open higher-parameter triple with $3 \le k < d < n$ (strictly improving on `2026-12-03-codex-wave-regenerating.md` along the MBR-to-$\mu=1$ segment).

The key mathematical discovery is a four-family system of elementary pure-Shannon inequalities `(I1)`, `(I2a)`, `(I2b)`, `(I3)` on $3k - 1$ symmetric entropy variables $(a_m, e_m, \mathrm{out}_r)$ whose dual cancellation reduces, via a double telescoping identity, to a nonnegative $\ell_\infty$-contraction $(I - T) w = b$ of norm $\le \frac{3t + 1}{3t + 3} < 1$ obeying the exact conservation law $\sum_{i=2}^{k-2} w_i + 2t w_{k-2} + (k - 3) w_{k-1} = 2t$.

---

## Setup and Symmetric Entropy Quantities

Fix integers $3 \le k \le d < n$ and write $t := d - k \ge 0$, $N := d + 1$. Given any polymatroid $h$ witnessing $(\bar\alpha, \bar\beta) \in \mathcal{R}_{\mathrm{Shannon}}(n, k, d)$ (`InShannonRepairOuterBound n k d αBar βBar`):
1. Restrict $h$ to the first $N = d + 1$ nodes $\{W_0, \dots, W_d\}$ and, for each $i \in \{0, \dots, d\}$, to the unique $d$-helper set $H_i = \{0, \dots, d\} \setminus \{i\}$, writing $S_{j \to i} := S_{j \to i}^{(H_i)}$. Because any $k$ nodes have rank $\ge 1$ and $h(\{W_0, \dots, W_d\}) \le h(\{W_0, \dots, W_{n-1}\}) = 1$, we have $h(\{W_0, \dots, W_d\}) = 1$.
2. Average $h$ over all permutations $\pi \in S_N$ of $\{0, \dots, d\}$ to obtain an $S_N$-symmetric polymatroid $\bar{h}$ on $V = \{W_0, \dots, W_d\} \cup \{S_{j \to i} : i \ne j\}$ with $\bar{h}(\emptyset) = 0$, $\bar{h}(V) = 1$, $\bar{h}(W_0) \le \bar\alpha$, $\bar{h}(S_{0 \to 1}) \le \bar\beta$, and preserving all functional dependencies:
   - $W_j \twoheadrightarrow S_{j \to i}$ for all $j \ne i$,
   - $\{S_{j \to i} : j \ne i\} \twoheadrightarrow W_i$ for all $i$,
   - $W_S \twoheadrightarrow V$ for every $S \subseteq \{0, \dots, d\}$ with $|S| = k$.

Define the $3k - 1$ nonnegative symmetric variables (setting $B := \bar{h}(V) = 1$):
- $a_m := \bar{h}(W_0, \dots, W_{m-1})$ for $m = 1, \dots, k$ (with $a_1 \le \bar\alpha$ and $a_k = B$),
- $\mathrm{out}_r := \bar{h}(S_{0 \to 1}, \dots, S_{0 \to r})$ for $r = 1, \dots, k - 1$ (with $\mathrm{out}_1 = \bar{h}(S_{0 \to 1}) \le \bar\beta$),
- $e_m := \bar{h}(S_{0 \to 1} \mid W_1, \dots, W_m) = \bar{h}(S_{0 \to 1}, W_1, \dots, W_m) - a_m$ for $m = 1, \dots, k - 1$.

Here conditional rank is $\bar{h}(A \mid C) := \bar{h}(A \cup C) - \bar{h}(C) \ge 0$. All variables $a_m, \mathrm{out}_r, e_m$ are well-defined and independent of node labels by $S_N$-symmetry.

---

## Claims and Proofs

### Claim 1 `[proved]`: Four elementary pure-Shannon inequality families

Every $S_N$-symmetric polymatroid $\bar{h}$ for $(d + 1, k, d)$ satisfies:
- **`(I1)` Outgoing-overlap increment bound** ($m = 1, \dots, k - 1$):
  $$
  a_{m+1} - a_m \;\le\; a_1 - \mathrm{out}_m + m\, e_m.
  $$
- **`(I2a)` Prefix ordered-repair sum** ($q = 1, \dots, k$):
  $$
  a_q + \sum_{m=1}^{q-1} m\, e_m + q \sum_{m=q}^{k-1} e_m \;\le\; \frac{q(2d - q + 1)}{2}\,\mathrm{out}_1.
  $$
- **`(I2b)` Suffix ordered-repair sum** ($q = 1, \dots, k - 1$):
  $$
  B - a_q + \sum_{m=q+1}^{k-1} (m - q)\, e_m \;\le\; \frac{(k - q)(2t + k - q + 1)}{2}\,\mathrm{out}_1.
  $$
- **`(I3)` Subadditive lower-triangular repair** ($m = 1, \dots, k - 1$):
  $$
  a_m + (t + 1)\,\mathrm{out}_{k - m} + \sum_{r=1}^{k - m - 1} \mathrm{out}_r \;\ge\; B.
  $$

**Proof.**
**`(I1)`:** Let $U := \{W_1, \dots, W_m\}$ and $Z := \{S_{0 \to 1}, \dots, S_{0 \to m}\}$. Because $W_0 \twoheadrightarrow Z$, we have $\bar{h}(\{W_0\} \cup Z) = \bar{h}(W_0) = a_1$ and $\bar{h}(\{W_0\} \cup Z \cup U) = \bar{h}(\{W_0\} \cup U) = a_{m+1}$. By submodularity on $Z \subseteq \{W_0\} \cup Z$:
$$
a_{m+1} - a_1 = \bar{h}(\{W_0\} \cup Z \cup U) - \bar{h}(\{W_0\} \cup Z) \;\le\; \bar{h}(Z \cup U) - \bar{h}(Z) = a_m + \bar{h}(Z \mid U) - \mathrm{out}_m.
$$
By subadditivity of conditional rank and $S_N$-symmetry (each target $j \in \{1, \dots, m\}$ lies inside $U$ while sender $0 \notin U$):
$$
\bar{h}(Z \mid U) \;\le\; \sum_{j=1}^m \bar{h}(S_{0 \to j} \mid W_1, \dots, W_m) \;=\; m\, e_m.
$$
Rearranging gives $a_{m+1} - a_m \le a_1 - \mathrm{out}_m + m\, e_m$.

**`(I2a)` and `(I2b)`:** Label the $N = d + 1$ nodes as $1, 2, \dots, d + 1$. For any node $j \in \{1, \dots, d + 1\}$, write $W_{>j} := \{W_a : j < a \le d + 1\}$ and $W_{\ge j} := W_{>j} \cup \{W_j\}$. Since $W_{>j}$ determines $\{S_{a \to j} : a > j\}$, exact repair implies that $W_{>j} \cup \{S_{i \to j} : 1 \le i < j\}$ determines $W_j$. Expanding in descending sender order $i = j - 1, \dots, 1$:
$$
\bar{h}(W_j \mid W_{>j})
= \bar{h}\bigl(\{S_{i \to j} : i < j\} \mid W_{>j}\bigr) - \bar{h}\bigl(\{S_{i \to j} : i < j\} \mid W_{\ge j}\bigr)
$$
$$
= \sum_{i=1}^{j-1} \Bigl[ \bar{h}\bigl(S_{i \to j} \mid W_{>j}, \{S_{a \to j} : i < a < j\}\bigr) - \bar{h}\bigl(S_{i \to j} \mid W_{\ge j}, \{S_{a \to j} : i < a < j\}\bigr) \Bigr].
$$
In the first term, dropping conditioning increases rank to at most $\bar{h}(S_{i \to j}) = \mathrm{out}_1$. In the second term, $W_{>i}$ determines both $W_{\ge j}$ (as $j > i$) and $\{S_{a \to j} : i < a < j\}$ (as $W_a \in W_{>i}$), so submodularity gives $\bar{h}(S_{i \to j} \mid W_{\ge j}, \{S_{a \to j} : i < a < j\}) \ge \bar{h}(S_{i \to j} \mid W_{>i})$. Hence
$$
\bar{h}(W_j \mid W_{>j}) \;\le\; \sum_{i=1}^{j-1} \Bigl[\mathrm{out}_1 - \bar{h}(S_{i \to j} \mid W_{>i})\Bigr].
\tag{1}
$$
For any $i < j$, set $m := |W_{>i}| = d + 1 - i$: if $m \ge k$, $W_{>i}$ has $\ge k$ nodes so $\bar{h}(S_{i \to j} \mid W_{>i}) = 0$; if $1 \le m \le k - 1$, $j \in W_{>i}$ and $i \notin W_{>i}$ so $\bar{h}(S_{i \to j} \mid W_{>i}) = e_m$.
- Summing (1) over the last $q$ nodes $T_q := \{d + 2 - q, \dots, d + 1\}$: the LHS telescopes to $\bar{h}(W_{T_q}) = a_q$; the number of pairs $(i, j)$ with $j \in T_q, 1 \le i < j$ is $\sum_{j=d+2-q}^{d+1}(j-1) = \frac{q(2d - q + 1)}{2}$; each $m \in \{1, \dots, q - 1\}$ corresponds to $i = d + 1 - m \in T_q$ with $m$ targets $j \in T_q, j > i$; each $m \in \{q, \dots, k - 1\}$ corresponds to $i = d + 1 - m < d + 2 - q$ with all $q$ targets $j \in T_q$. This yields `(I2a)`.
- Summing (1) over the $k - q$ nodes $J := \{d + 2 - k, \dots, d + 1 - q\}$ immediately preceding $U_q := \{d + 2 - q, \dots, d + 1\}$: the LHS telescopes to $\bar{h}(W_J \mid W_{U_q}) = \bar{h}(W_{J \cup U_q}) - \bar{h}(W_{U_q}) = B - a_q$; the number of pairs $(i, j)$ with $j \in J, 1 \le i < j$ is $\sum_{j=t+2}^{t+k-q+1}(j-1) = \frac{(k - q)(2t + k - q + 1)}{2}$; each $m \in \{q + 1, \dots, k - 1\}$ corresponds to $i = d + 1 - m \in J$ with $(d + 1 - q) - (d + 1 - m) = m - q$ targets $j \in J, j > i$. This yields `(I2b)`.

**`(I3)`:** Partition $\{1, \dots, d + 1\}$ into $A = \{1, \dots, m\}$ (size $m$), $E = \{m + 1, \dots, m + t + 1\}$ (size $t + 1$), and $T = \{c_1, \dots, c_{k-m}\}$ (size $k - m$). Form the set
$$
Z := W_A \;\cup\; \bigcup_{i \in E} \{S_{i \to j} : j \in T\} \;\cup\; \bigcup_{s=1}^{k - m - 1} \{S_{c_s \to c_u} : s < u \le k - m\}.
$$
By downward induction on $s = k - m, k - m - 1, \dots, 1$, node $c_s$ receives all $d$ of its incoming messages from $Z \cup \{W_{c_{s+1}}, \dots, W_{c_{k-m}}\}$ (from $A$ via $W_A$, from $E$ and $\{c_1, \dots, c_{s-1}\}$ directly in $Z$, and from $\{c_{s+1}, \dots, c_{k-m}\}$ via the already recovered nodes). Hence $Z$ determines $W_A \cup W_T$ (which has $k$ nodes), so $Z \twoheadrightarrow V$. By subadditivity and $S_N$-symmetry,
$$
B = \bar{h}(Z) \;\le\; \bar{h}(W_A) + \sum_{i \in E} \bar{h}(\{S_{i \to j} : j \in T\}) + \sum_{s=1}^{k-m-1} \bar{h}(\{S_{c_s \to c_u} : s < u \le k - m\})
= a_m + (t + 1)\,\mathrm{out}_{k - m} + \sum_{r=1}^{k - m - 1} \mathrm{out}_r. \qquad \square
$$

---

### Claim 2 `[proved]`: Exact positive dual construction via contraction and conservation law

For every $k \ge 3$ and $t \ge 0$, there exist nonnegative real weights
$$
\{u_m\}_{m=1}^{k-1},\quad \{\alpha_q\}_{q=1}^{k-1},\quad \gamma_k,\quad \{\beta_q\}_{q=1}^{k-1},\quad \{w_m\}_{m=1}^{k-1} \;\ge\; 0
$$
with $\gamma_k \ge 1$ and $w_1 = 1$, such that taking the nonnegative linear combination of `(I1)` with weights $u_m$, `(I2a)` ($q < k$) with weights $\alpha_q$, `(I2a)` ($q = k$) with weight $\gamma_k$, `(I2b)` with weights $\beta_q$, and `(I3)` with weights $w_m$ cancels every intermediate variable $a_2, \dots, a_{k-1}$, $e_1, \dots, e_{k-1}$, and $\mathrm{out}_2, \dots, \mathrm{out}_{k-1}$ identically, yielding a valid inequality $c_\alpha a_1 + c_\beta \mathrm{out}_1 \ge c_B B$ with $c_B > 0$.

**Proof.**
**Case $k = 3$:** Set $w_1 = 1$, $w_2 = 0$, $u_1 = u_2 = t + 1$, $\alpha_1 = \alpha_2 = \beta_1 = \beta_2 = 0$, and $\gamma_3 = t + 1$. Summing $(t + 1)\bigl[\mathrm{I1}(1) + \mathrm{I1}(2) + \mathrm{I2a}(3)\bigr] + \mathrm{I3}(1)$ cancels $a_2, e_1, e_2, \mathrm{out}_2$ identically and yields directly $(3t + 4) a_1 + (3t^2 + 8t + 6)\mathrm{out}_1 \ge (2t + 3) B$ (multiplying by $3$ gives $(\star)$ at $k = 3$).

**Case $k \ge 4$:** Define the $(k - 3) \times (k - 3)$ nonnegative linear operator $T$ on $\mathbb{R}^{k - 3}$ (indexed by $i \in \{2, \dots, k - 2\}$, setting $r := k - i \in \{2, \dots, k - 2\}$) and forcing vector $b \in \mathbb{R}_{\ge 0}^{k - 3}$ by
$$
(T w)_i := \mathbf{1}_{i \ge 3}\frac{t}{t + 1}\, w_{i - 1} + \frac{1}{(t + 1)(r - 1)r(r + 1)} \sum_{j=2}^{r} j(j - 1) w_j,
\qquad
b_2 := \frac{t}{t + 1}, \quad b_i := 0 \;\; (i \ge 3).
$$
By the hockey-stick identity $\sum_{j=2}^r j(j - 1) = 2\binom{r + 1}{3} = \frac{(r - 1)r(r + 1)}{3}$, every row sum of $T$ is at most $\frac{t}{t + 1} + \frac{1}{3(t + 1)} = \frac{3t + 1}{3t + 3} < 1$. Thus $\|T\|_\infty \le \frac{3t + 1}{3t + 3} < 1$, so $(I - T)$ is invertible with entrywise nonnegative inverse $(I - T)^{-1} = \sum_{s=0}^\infty T^s \ge 0$. Set $(w_2, \dots, w_{k-2})^T := (I - T)^{-1} b \ge 0$ and $w_1 := 1$. Since $b + T\mathbf{1} \le \frac{3t+1}{3t+3}\mathbf{1}$, we have $0 \le w_i \le \frac{3t + 1}{3t + 3} < 1$ for all $i = 2, \dots, k - 2$, and for every $r \in \{2, \dots, k - 2\}$ (putting $i = k - r$),
$$
(t + 1) w_{k - r} - t w_{k - r - 1} = \frac{1}{(r - 1)r(r + 1)} \sum_{j=2}^{r} j(j - 1) w_j.
\tag{FP}
$$
Now define:
- $w_{k - 1} := \frac{1}{(k - 3)(k - 2)(k - 1)} \sum_{j=2}^{k - 2} j(j - 1) w_j \ge 0$;
- $u_r := (t + 1) w_{k - r} + \sum_{m=1}^{k - r - 1} w_m \ge 0$ for $r = 2, \dots, k - 1$, and $u_1 := u_2$;
- $x_1 := 0$, $x_{k - 1} := 0$, and $x_m := 2m u_m - (m - 1) u_{m - 1} - (m + 1) u_{m + 1}$ for $m = 2, \dots, k - 2$;
- $\alpha_q := \max(x_q, 0) \ge 0$, $\beta_q := \max(-x_q, 0) \ge 0$ for $q = 1, \dots, k - 1$;
- $\gamma_k := (k - 1) u_{k - 1} - (k - 2) u_{k - 2} - \sum_{q=1}^{k - 1} \beta_q$.

We verify all three cancellations and $\gamma_k \ge 1$:
1. **Cancellation of $\mathrm{out}_r$ ($r = 2, \dots, k - 1$):** In `(I1)` (written as $(a_{m+1} - a_m) - a_1 + \mathrm{out}_m - m e_m \le 0$) and `(I3)` (written as $B - a_m - (t + 1)\mathrm{out}_{k - m} - \sum_{s=1}^{k - m - 1} \mathrm{out}_s \le 0$), the net coefficient of $\mathrm{out}_r$ is $u_r - (t + 1) w_{k - r} - \sum_{m=1}^{k - r - 1} w_m = 0$ by definition of $u_r$.
2. **Cancellation of $a_m$ ($m = 2, \dots, k - 1$):** Set $d_r := u_r - u_{r + 1}$ for $r = 1, \dots, k - 2$. Then $d_1 = 0$, and for $r = 2, \dots, k - 2$,
   $$
   d_r = u_r - u_{r + 1} = (t + 1) w_{k - r} - t w_{k - r - 1} = \frac{1}{(r - 1)r(r + 1)} \sum_{j=2}^{r} j(j - 1) w_j \;\ge\; 0
   $$
   by (FP), with $d_{k - 2} = w_{k - 1}$. Notice $x_m = (m + 1) d_m - (m - 1) d_{m - 1}$ for $m = 2, \dots, k - 2$. Since $\alpha_m - \beta_m = x_m$, the net coefficient of $a_m$ ($m = 2, \dots, k - 2$) is
   $$
   u_{m - 1} - u_m + x_m - w_m = (m + 1) d_m - (m - 2) d_{m - 1} - w_m
   = \frac{1}{(m - 1)m}\sum_{j=2}^{m} j(j - 1) w_j - \frac{\mathbf{1}_{m \ge 3}}{(m - 1)m}\sum_{j=2}^{m-1} j(j - 1) w_j - w_m = 0.
   $$
   At $m = k - 1$, the net coefficient of $a_{k - 1}$ is $u_{k - 2} - u_{k - 1} + x_{k - 1} - w_{k - 1} = d_{k - 2} + 0 - w_{k - 1} = 0$.
3. **Cancellation of $e_m$ ($m = 1, \dots, k - 1$):** Write $U_m := m u_m$ ($U_0 := 0$). Note that $x_q = (U_q - U_{q - 1}) - (U_{q + 1} - U_q)$ holds for $q = 1, \dots, k - 2$ (including $q = 1$, since $2 u_1 - 2 u_2 = 0 = x_1$) and $x_{k - 1} = 0$. From `(I2a)` and `(I2b)`, the positive contribution to $e_m$ is
   $$
   E_m := \sum_{q=1}^{k-1} \alpha_q \min(m, q) + \sum_{q=1}^{k-1} \beta_q\bigl(m - \min(m, q)\bigr) + m \gamma_k
   = \sum_{q=1}^{k-1} x_q \min(m, q) + m(U_{k - 1} - U_{k - 2}),
   $$
   with $E_0 = 0$. Taking first differences for $r = 1, \dots, k - 1$,
   $$
   E_r - E_{r - 1} = \sum_{q=r}^{k - 2} x_q + (U_{k - 1} - U_{k - 2}) = (U_r - U_{r - 1}),
   $$
   so $E_m = U_m = m u_m$, canceling $-m u_m$ from `(I1)` identically for all $m = 1, \dots, k - 1$.
4. **Conservation law and proof of $\gamma_k \ge 1$:** Summing (FP) over $r = 2, \dots, k - 2$ on the left gives
   $$
   u_2 - u_{k - 1} = \sum_{r=2}^{k-2} d_r = \sum_{i=2}^{k-2} \bigl((t + 1) w_i - t w_{i - 1}\bigr) = \sum_{i=2}^{k-2} w_i + t w_{k - 2} - t.
   $$
   Summing the right-hand side of (FP) via $\frac{1}{(r - 1)r(r + 1)} = \frac{1}{2}\bigl(\frac{1}{(r - 1)r} - \frac{1}{r(r + 1)}\bigr)$ gives
   $$
   u_2 - u_{k - 1} = \sum_{j=2}^{k-2} j(j - 1) w_j \sum_{r=j}^{k-2} \frac{1}{2}\Bigl(\frac{1}{(r - 1)r} - \frac{1}{r(r + 1)}\Bigr)
   = \frac{1}{2}\sum_{j=2}^{k-2} w_j - \frac{k - 3}{2} w_{k - 1}.
   $$
   Equating the two expressions yields the exact conservation law
   $$
   \sum_{i=2}^{k-2} w_i + 2t\, w_{k - 2} + (k - 3) w_{k - 1} = 2t,
   \tag{CL}
   $$
   and hence $(u_2 - u_{k - 1}) + (k - 3) w_{k - 1} = \frac{1}{2}\bigl(\sum_{i=2}^{k-2} w_i + (k - 3) w_{k - 1}\bigr) = t(1 - w_{k - 2})$. Now for each $m \in \{2, \dots, k - 2\}$, since $w_m = d_{m - 1} + x_m$ with $w_m \ge 0$ and $d_{m - 1} \ge 0$, we have $\beta_m = \max(-x_m, 0) = \max(d_{m - 1} - w_m, 0) \le d_{m - 1}$ (while $\beta_1 = \beta_{k - 1} = 0$). Summing gives $\sum_{q=1}^{k-1} \beta_q \le \sum_{m=2}^{k-2} d_{m - 1} = u_1 - u_{k - 2} = u_2 - u_{k - 2}$. Finally, using $u_{k - 1} = (t + 1) w_1 = t + 1$ and $u_{k - 2} - u_{k - 1} = w_{k - 1}$,
   $$
   \gamma_k = u_{k - 1} - (k - 2) w_{k - 1} - \sum_{q=1}^{k-1} \beta_q
   \;\ge\; u_{k - 1} - (k - 2) w_{k - 1} - (u_2 - u_{k - 2})
   $$
   $$
   = u_{k - 1} - (u_2 - u_{k - 1}) - (k - 3) w_{k - 1}
   = (t + 1) - t(1 - w_{k - 2}) = 1 + t\, w_{k - 2} \;\ge\; 1 > 0.
   $$
   The coefficient of $B$ in the combined inequality is $c_B = u_{k - 1} + \gamma_k + \sum_{q=1}^{k-1}\beta_q + \sum_{m=1}^{k-1} w_m \ge (t + 1) + 1 + 1 > 0$. $\square$

---

### Claim 3 `[proved]`: Universal MBR-adjacent facet theorem for all $3 \le k \le d < n$

For all integers $3 \le k \le d < n$ (with $t = d - k \ge 0$):
1. **Converse over $\mathcal{R}_{\mathrm{Shannon}}(n, k, d)$:** Every $(\bar\alpha, \bar\beta) \in \mathcal{R}_{\mathrm{Shannon}}(n, k, d)$ (and hence every $(\bar\alpha, \bar\beta) \in \mathcal{R}_{\mathrm{exact}}(n, k, d)$) satisfies
   $$
   k(k + 1 + 3t)\,\bar\alpha \;+\; k\Bigl(\binom{k+1}{2} + 2(k + 1)t + 3t^2\Bigr)\,\bar\beta \;\ge\; 3(k + 2t).
   \tag{$\star$}
   $$
2. **Tightness and achievability:** The inequality $(\star)$ holds with equality along the entire segment joining the MBR point $\bigl(\frac{2d}{k(2d-k+1)}, \frac{2}{k(2d-k+1)}\bigr)$ and the mode-$\mu=1$ Cascade Code point $\bigl(\frac{\binom{k}{2} + d t}{\frac{k(k^2-1)}{3} + k d t},\; \frac{d - 1}{\frac{k(k^2-1)}{3} + k d t}\bigr)$, both of which lie in $\mathcal{R}_{\mathrm{exact}}(n, k, d)$ for all $n > d$ (Rashmi–Shah–Kumar 2011; Elyasi–Mohajer 2020, Theorem 1).

**Proof.**
By Claims 1 and 2, the nonnegative linear combination of `(I1)`, `(I2a)`, `(I2b)`, `(I3)` yields an algebraic identity among the formal variables $(a_1, \dots, a_k = B, e_1, \dots, e_{k-1}, \mathrm{out}_1, \dots, \mathrm{out}_{k-1})$ whose left-hand side is identically $c_\alpha a_1 + c_\beta \mathrm{out}_1 - c_B B$ with $c_B > 0$, implying $c_\alpha a_1 + c_\beta \mathrm{out}_1 \ge c_B B$ for every polymatroid.

We determine the ratios $c_\alpha / c_B$ and $c_\beta / c_B$ in two lines by evaluating this algebraic identity on two explicit vectors that make **every** inequality in `(I1)`, `(I2a)`, `(I2b)`, `(I3)` hold with exact equality:
- **Vector 0 (MBR profile):** $a_m^{(0)} = m d - \binom{m}{2}$ ($1 \le m \le k$), $\mathrm{out}_r^{(0)} = r$ ($1 \le r \le k - 1$), $e_m^{(0)} = 0$ ($1 \le m \le k - 1$), $B^{(0)} = a_k^{(0)} = \frac{k(2d - k + 1)}{2}$.
  - `(I1)`: $(d - m) = d - m + 0$.
  - `(I2a)`: $q d - \binom{q}{2} + 0 = \frac{q(2d - q + 1)}{2}\cdot 1$.
  - `(I2b)`: $\frac{k(2d-k+1)}{2} - \frac{q(2d-q+1)}{2} = \frac{(k-q)(2t+k-q+1)}{2}\cdot 1$.
  - `(I3)`: $m d - \binom{m}{2} + (t + 1)(k - m) + \binom{k - m}{2} = \frac{k(2d - k + 1)}{2} = B^{(0)}$.
- **Vector 1 (Cascade mode-$\mu=1$ profile):** $a_m^{(1)} = m\bigl(\binom{k}{2} + d t\bigr) - \binom{m}{3}$ ($1 \le m \le k$), $\mathrm{out}_r^{(1)} = r d - \binom{r + 1}{2}$ ($1 \le r \le k - 1$), $e_m^{(1)} = d - m$ ($1 \le m \le k - 1$), $B^{(1)} = a_k^{(1)} = \frac{k(k^2 - 1)}{3} + k d t$.
  - `(I1)`: $a_{m+1}^{(1)} - a_m^{(1)} = a_1^{(1)} - \binom{m}{2} = a_1^{(1)} - \bigl(m d - \binom{m+1}{2}\bigr) + m(d - m)$.
  - `(I2a)`: using $\sum_{m=1}^{q-1} m(d - m) = d\binom{q}{2} - \frac{(q-1)q(2q-1)}{6}$ and $q\sum_{m=q}^{k-1}(d - m) = q(k - q)d - q\frac{(k-q)(k+q-1)}{2}$, a direct polynomial simplification gives $a_q^{(1)} + \sum_{m=1}^{q-1} m e_m^{(1)} + q\sum_{m=q}^{k-1} e_m^{(1)} = \frac{q(2d - q + 1)}{2}(d - 1) = \frac{q(2d - q + 1)}{2}\mathrm{out}_1^{(1)}$.
  - `(I2b)`: since `(I2a)(q) + (I2b)(q) = (I2a)(k)` identically for all vectors and `(I2a)` holds with equality at both $q$ and $k$, `(I2b)` holds with equality as well.
  - `(I3)`: using $\sum_{r=1}^{s-1} \bigl(r d - \binom{r+1}{2}\bigr) = d\binom{s}{2} - \binom{s+1}{3} + \dots$ (with $s := k - m$), direct simplification gives $a_m^{(1)} + (t + 1)(s d - \binom{s+1}{2}) + \sum_{r=1}^{s-1}(r d - \binom{r+1}{2}) = \frac{k(k^2 - 1)}{3} + k d t = B^{(1)}$.

Since every term in the dual sum vanishes at Vector 0 and Vector 1, $(c_\alpha, c_\beta, c_B)$ satisfies
$$
c_\alpha a_1^{(0)} + c_\beta \mathrm{out}_1^{(0)} = c_B B^{(0)}, \qquad
c_\alpha a_1^{(1)} + c_\beta \mathrm{out}_1^{(1)} = c_B B^{(1)}.
$$
The $2 \times 2$ determinant is $a_1^{(0)}\mathrm{out}_1^{(1)} - a_1^{(1)}\mathrm{out}_1^{(0)} = d(d - 1) - \bigl(\binom{k}{2} + d t\bigr) = \frac{(k - 1)(2d - k)}{2} > 0$, so solving uniquely gives
$$
\frac{c_\alpha}{c_B} = \frac{k(k + 1 + 3t)}{3(k + 2t)} > 0, \qquad
\frac{c_\beta}{c_B} = \frac{k\bigl(\binom{k+1}{2} + 2(k + 1)t + 3t^2\bigr)}{3(k + 2t)} > 0.
$$
Because $c_\alpha, c_\beta > 0$, $a_1 \le \bar\alpha$, $\mathrm{out}_1 \le \bar\beta$, and $B = 1$, we conclude $(\star)$.

For **(2)**, equality of $(\star)$ at MBR and mode $\mu = 1$ holds by construction; Rashmi–Shah–Kumar (2011) achieve MBR and Elyasi–Mohajer (2020, Theorem 1) achieve mode $\mu = 1$ for all $3 \le k \le d < n$, and time-sharing / code concatenation plus closure achieves the entire joining segment. $\square$

---

### Claim 4 `[proved]`: Explicit integer closed-form proof for all $(n, 4, d)$ ($d \ge 4$, $n > d$)

Specializing Claim 2 to $k = 4$ ($t = d - 4 \ge 0$) gives completely explicit integer weights (clearing the denominator $3t + 2$):
$$
(w_1, w_2, w_3) = (3t + 2,\; 3t,\; t), \qquad
(u_1, u_2, u_3) = (3t^2 + 6t + 2,\; 3t^2 + 6t + 2,\; (t + 1)(3t + 2)),
$$
$$
(\alpha_1, \alpha_2, \alpha_3, \gamma_4) = (0,\; 3t,\; 0,\; 3t^2 + 3t + 2), \qquad (\beta_1, \beta_2, \beta_3) = (0, 0, 0),
$$
proving $(10 + 6t)\bar\alpha + (20 + 20t + 6t^2)\bar\beta \ge 6 + 3t$ (the $F_2(t)$ half of Conjecture 6 in `2026-12-01-gemini-4-neon-shannon-nonshannon-tradeoff.md`) for **every** $d \ge 4$ and $n > d$.

**Proof.** For $k = 4$, $(I - T)w_2 = b_2$ is the scalar equation $\bigl(1 - \frac{1}{3(t+1)}\bigr) w_2 = \frac{t}{t + 1}$, yielding $w_2 = \frac{3t}{3t + 2}$. Plugging into the formulas of Claim 2 and multiplying all weights by $3t + 2$ yields the listed nonnegative integers directly (with $x_2 = w_2 > 0$ so $\beta \equiv 0$). $\square$

---

## Dead Ends

1. **Direct $C$-bounding inside `2026-12-03-codex-wave-regenerating.md`:** On $d = k + 1$ Cascade Codes, the conditional-copy inequality $L_T + A_T + C \ge 3 B$ holds with equality at both MBR and $\mu = 1$, and $C = H((S_{i \to j})_{i \in E, j \in T})$ obeys $C = \frac{k(t+1)}{k+2t}(\alpha + t\beta)$ at both endpoints. However, the inequality $C \le \frac{k(t+1)}{k+2t}(\alpha + t\beta)$ is **false** in general (it fails at Product-Matrix MSR for $(5, 3, 4)$ where $\alpha = 2, \beta = 1, C = 4 > 3.6$, and more generally whenever $k < 2t + 2$).
2. **Omitting `(I2b)` in the dual system:** Dropping `(I2b)` (forcing $x_m \ge 0$, i.e., $\beta_q = 0$) still gives zero gap for all $k \le 14$ (every $t \ge 0$), and more generally for $k \le 14t + 1$, but fails starting at $(k, t) = (15, 1)$ where $x_5, x_6 < 0$ (e.g., $x_6 \approx -0.0032$ at $k = 16, t = 1$). Including `(I2b)` via the identity `(I2a)(q) + (I2b)(q) = (I2a)(k)` absorbs negative $x_m$ into $\beta_m = \max(-x_m, 0)$ while maintaining $\gamma_k \ge 1 + t w_{k - 2} \ge 1$ for all $k \ge 3, t \ge 0$.
3. **Eliminating $a_2$ from the conditioning lift of $(k - 1, d - 1)$:** Conditioning on $W_0$ lifts $(\star)_{k-1,d-1}$ to $(R' - w_\alpha')\alpha + w_\alpha' a_2 + w_\beta'\beta \ge R' B$, which is tight at both MBR and $\mu = 1$, but closing it inductively requires a multi-variable upper bound on $a_2$ that itself couples back to all $e_m$ and $\mathrm{out}_r$, leading instead to the direct non-inductive four-family proof of Claims 1–3.

---

## Verification

The script `code/verify_universal_mbr_adjacent.py` was executed (`python3 attempts/regenerating-codes-exact-repair/code/verify_universal_mbr_adjacent.py`, exit code `0`) and verified:
1. Exact `0` residual of Vector 0 (MBR) and Vector 1 (Cascade mode $\mu = 1$) on all four families `(I1)`, `(I2a)`, `(I2b)`, `(I3)` across all $143$ pairs $(k, t) \in \{3,\dots,15\} \times \{0,\dots,10\}$.
2. Exact rational (`fractions.Fraction`) verification of the contraction row-sum bound $\le \frac{3t+1}{3t+3}$, exact solution $(I - T)w = b$, conservation law `(CL)`, $\gamma_k \ge 1 + t w_{k-2} \ge 1$, zero residual on every intermediate variable, and exact reproduction of $(\star)$ across all $108$ pairs $(k, t) \in \{3,\dots,20\} \times \{0,\dots,5\}$.
3. Exact reproduction of all 11 previously known/certified MBR-adjacent facets from $(3, 3)$ through $(6, 7)$, plus quantitative improvement over `2026-12-03-codex-wave-regenerating.md` (1) at the MBR-to-$\mu=1$ midpoint for 10 newly settled open triples (e.g., $(n, 4, 8): 17\bar\alpha + 98\bar\beta \ge 9$, $(n, 5, 7): 20\bar\alpha + 85\bar\beta \ge 9$, $(n, 6, 8): 13\bar\alpha + 61\bar\beta \ge 5$, $(n, 7, 8): 77\bar\alpha + 329\bar\beta \ge 27$).
4. Direct $\mathbb{F}_{101}$ rank verification of all four families `(I1)`–`(I3)` and $(\star)$ across all $12$ explicit Cascade Codes for $d = k + 1$, $k \in \{3, 4, 5\}$, $\mu \in \{0, \dots, k - 1\}$ (confirming exact equality at $\mu = 0, 1$ and nonnegative slack for all $\mu \ge 2$).

---

## Novelty Check

We checked the problem's references (Dimakis et al. 2010, Rashmi–Shah–Kumar 2011, Tian 2014/2015/2026, Sasidharan–Senthoor–Kumar 2014, Prakash–Krishnan 2015, Sasidharan et al. 2016, Duursma 2019, Elyasi–Mohajer 2020), all seven prior attempts in `attempts/regenerating-codes-exact-repair/`, and web searches on `"Sasidharan" "outer bounds" "regenerating codes" "exact-repair" "k=3" OR "MBR"` and `"regenerating codes" "d=k" "Shannon" "Tian"`. Prior to this work, the exact MBR-adjacent facet was proved analytically only for $d = k$ (Mohajer–Tandon 2015 / Tian 2026) and $k = 3$ (Sasidharan et al. 2016), and computer-certified case by case for $(4, 5), (4, 6), (4, 7), (5, 6), (6, 7)$. Claim 3 establishes the exact MBR-adjacent facet of both $\mathcal{R}_{\mathrm{Shannon}}(n, k, d)$ and $\mathcal{R}_{\mathrm{exact}}(n, k, d)$ analytically for all $3 \le k \le d < n$ simultaneously.

---

## What Remains Open

1. **Higher interior facets ($\mu \ge 2$) for $k \ge 4, d > k$:** Extending the pure-Shannon / contraction-dual method (or combining it with conditional copies) to prove $F_1(t)$ for all $(n, 4, d)$ and the remaining interior facets of $(n, 6, 7)$ and general $(n, k, d)$ remains open.
2. **Full equality $\mathcal{R}_{\mathrm{Shannon}}(n, k, d) = \mathcal{R}_{\mathrm{exact}}(n, k, d)$:** Whether original-variable Shannon inequalities suffice for all interior facets — including Tian's $r \ge 3$ facets for $d = k \ge 7$ and the remaining $(8, 6, 7)$ interior — remains open.

---

## References

- A. G. Dimakis, P. B. Godfrey, Y. Wu, M. J. Wainwright, and K. Ramchandran, "Network coding for distributed storage systems," *IEEE Trans. Inf. Theory* **56**(9), 4539–4551 (2010).
- K. V. Rashmi, N. B. Shah, and P. V. Kumar, "Optimal exact-regenerating codes for distributed storage at the MSR and MBR points via a product-matrix construction," *IEEE Trans. Inf. Theory* **57**(8), 5227–5239 (2011).
- C. Tian, "Characterizing the rate region of the $(4, 3, 3)$ exact-repair regenerating codes," *IEEE J. Sel. Areas Commun.* **32**(5), 967–975 (2014); "A note on the rate region of exact-repair regenerating codes," arXiv:1503.00011 (2015).
- B. Sasidharan, N. Prakash, M. N. Krishnan, M. Vajha, K. Senthoor, and P. V. Kumar, "Outer bounds on the storage-repair bandwidth tradeoff of exact-repair regenerating codes," *Int. J. Inf. Coding Theory* **3**(4), 255–298 (2016).
- M. Elyasi and S. Mohajer, "Cascade codes for distributed storage systems," *IEEE Trans. Inf. Theory* **66**(12), 7490–7527 (2020).
- Prior repository attempts: `2026-12-01-gemini-4-neon-shannon-nonshannon-tradeoff.md`, `2026-12-01-gemini-4-neon-n56-completion.md`, `2026-12-01-codex-eight-node-converse.md`, `2026-12-03-codex-attack-regenerating.md`, `2026-12-03-codex-wave-regenerating.md`, `2026-12-06-claude-opus-5-5-certificate-audit.md`.
