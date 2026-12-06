---
problem: insertion-deletion-channel
date: 2026-12-05
attempter: gemini-4-neon
model: gemini-4-neon
type: partial-result
status: unverified
---

## Summary

We determine the exact first-order capacity expansion of Gallager's two-parameter binary insertion–deletion channel $C_{\mathrm{IDS}}(p_d, p_i)$ uniformly as $a := p_d + p_i \downarrow 0$ across all mixtures of deletions and $2$-bit random replacements:
$$
C_{\mathrm{IDS}}(p_d, p_i) \ =\ 1 - H(p_d,\, 1 - p_d - p_i,\, p_i) + (c_D - 1)(p_d + p_i) + O\big(a^{3/2} \log_2(1/a)\big),
$$
where $c_D = \sum_{m=1}^\infty m\, 2^{-(m+1)} \log_2 m \approx 1.28853128$ (so $1 + \log_2 e - c_D \approx 1.15416377$, recovering Kanoria–Montanari's deletion constant at $p_i = 0$ and showing that Gallager's $2$-bit random replacement has the **exact same** single-edit compatibility law $\Pr(M = m) = m\, 2^{-(m+1)}$ and linear constant $c_I = c_D$). This closes the $O(a)$ gap left open in `2026-12-05-codex-scheduled.md`. As a direct consequence, we prove strict joint convexity of $C_{\mathrm{IDS}}$ near the noiseless vertex along **every** pair of distinct rays $\mathbf{v} \neq \mathbf{w}$ in $\mathbb{R}_{\ge 0}^2$ — including chords parallel to the hypotenuse ($p_d + p_i = a$) and all interior chords — with exact leading Jensen gap $\varepsilon\,\mathrm{JS}_\lambda^{\mathrm{unnorm}}(\mathbf{v}, \mathbf{w}) > 0$ (extending `2026-12-05-codex-scheduled.md`, which only treated chords anchored at the origin with $\lambda \le 1/128$). Global joint convexity on the full simplex $\Delta$ remains open.

## Approach

Previous attempt `2026-12-05-codex-scheduled.md` proved $1 - C_{\mathrm{IDS}}(p_d, p_i) = a\log_2(1/a) + O(a)$ uniformly in $(p_d, p_i)$ via a recursive dyadic partition, noting in its Dead Ends that the finite dyadic overhead leaves the $O(a)$ coefficient undetermined. Here we bypass dyadic partitions entirely by working directly from the exact universal upper bound
$$
I_P(X^N; Y) \ \le\ H(S) + N\big(1 - H_3(p_d, 1-a, p_i) - a\big) + H_P(E^N \mid X^N, Y)
$$
(which holds for every input law $P$ on $\{0, 1\}^N$, with equality when $X^N$ is i.i.d. uniform). To upper-bound $H_P(E^N \mid X^N, Y)$ to precision $a\, c_D + O(a^{3/2}\log_2(1/a))$ for **arbitrary** input distributions $P$:
1. We show that under uniform input $Q$, an isolated Gallager $2$-bit replacement has the **identical** compatibility-count distribution $\Pr_Q(M_I = m) = m\, 2^{-(m+1)}$ as an isolated deletion.
2. Any near-capacity input must have entropy deficit $\delta = 1 - H_P(X^N)/N \le 2 a \log_2(1/a)$. Revealing a sparse side-information vector $Z = (Z_1, Z_2)$ of crowded edits (within distance $4W$) and locally degenerate edits (long constant runs or period-$2$ runs in a $(3W+1)$-bit window, with $W = \lceil 6 \log_2(1/a) \rceil$) costs only $H(Z) = O(N a^2 \log_2^2(1/a))$ bits (via Chernoff–Gibbs bounds on window probabilities and an offset-partition entropy-deficit average, requiring no stationarity assumption).
3. Given $(X^N, Y, Z)$, a deterministic left-to-right parser uniquely recovers the exact type ($D$ vs. $I$) and local $(2W+1)$-window of every unrevealed edit, bounding $H_P(E^N \mid X^N, Y, Z)$ by a sum of local $\mathbb{E}_{P^*}[\log_2 M_{\mathrm{loc}}(j)]$.
4. Applying the Gibbs variational inequality at optimal temperature $\beta = \Theta(\sqrt{a}\log_2(1/a))$ transfers each window expectation from $P$ to uniform $Q$ with total error $O(a^{3/2}\log_2(1/a))$.

All entropies and logarithms are base $2$ unless indicated by $\ln$. Write $a := p_d + p_i$, $H_3(p_d, 1-a, p_i) := -p_d\log_2 p_d - (1-a)\log_2(1-a) - p_i\log_2 p_i$, and $c_D := \sum_{m=1}^\infty m\, 2^{-(m+1)} \log_2 m \approx 1.28853128$.

## Claims

1. **[proved]** *(Identical Single-Edit Compatibility Law for Deletions and Gallager Replacements)* Consider an infinite i.i.d. uniform binary string $X \in \{0, 1\}^{\mathbb{Z}}$ subjected to a single edit at position $0$: either a deletion ($D$) or a Gallager replacement ($I$) by two independent uniform bits $(B_1, B_2) \in \{0, 1\}^2$. Let $M_D$ (resp. $M_I$) be the number of positions $k \in \mathbb{Z}$ at which a single deletion (resp. single replacement) could produce the same output string from $X$. Then the compatible positions form a contiguous interval containing $0$, and $M_D$ and $M_I$ have the **exact same distribution**:
   $$
   \Pr(M_D = m) \ =\ \Pr(M_I = m) \ =\ m\, 2^{-(m+1)} \qquad \forall m \ge 1.
   $$
   Consequently $\mathbb{E}[\log_2 M_D] = \mathbb{E}[\log_2 M_I] = c_D \approx 1.28853128$.

2. **[proved]** *(Exact Uniform First-Order Expansion of $C_{\mathrm{IDS}}(p_d, p_i)$ near $(0, 0)$)* Uniformly over all $(p_d, p_i) \in \Delta$ with $a = p_d + p_i \in (0, 1/64]$,
   $$
   1 - H_3(p_d, 1-a, p_i) + (c_D - 1)\, a - O\big(a^{3/2}\sqrt{\log_2(1/a)}\big)
   \ \le\ C_{\mathrm{IDS}}(p_d, p_i)
   \ \le\ 1 - H_3(p_d, 1-a, p_i) + (c_D - 1)\, a + O\big(a^{3/2}\log_2(1/a)\big).
   $$
   Writing $p_d = (1 - \theta)a$ and $p_i = \theta a$ ($\theta \in [0, 1]$), this expands uniformly in $\theta$ as
   $$
   C_{\mathrm{IDS}}\big((1-\theta)a,\, \theta a\big) \ =\ 1 - a \log_2\frac{1}{a} - \big(1 + \log_2 e - c_D + h_2(\theta)\big)\, a + O\big(a^{3/2}\log_2(1/a)\big),
   $$
   with $1 + \log_2 e - c_D \approx 1.15416377$. In particular, i.i.d. uniform inputs are optimal up to $O(a^{3/2}\log_2(1/a))$ across the entire low-noise corner of the simplex.

3. **[proved]** *(Strict Joint Convexity Along Every Pair of Distinct Rays Near $(0, 0)$)* Let $\mathbf{v} = (v_d, v_i)$ and $\mathbf{w} = (w_d, w_i)$ be any two distinct vectors in $\mathbb{R}_{\ge 0}^2$, let $\lambda \in (0, 1)$, and set $\bar{\mathbf{v}} := \lambda \mathbf{v} + (1 - \lambda)\mathbf{w}$. Then as $\varepsilon \downarrow 0$,
   $$
   \lambda\, C_{\mathrm{IDS}}(\varepsilon \mathbf{v}) + (1 - \lambda)\, C_{\mathrm{IDS}}(\varepsilon \mathbf{w}) - C_{\mathrm{IDS}}(\varepsilon \bar{\mathbf{v}})
   \ =\ \varepsilon\,\mathrm{JS}_\lambda^{\mathrm{unnorm}}(\mathbf{v}, \mathbf{w}) + O\big(\varepsilon^{3/2}\log_2(1/\varepsilon)\big),
   $$
   where the unnormalized Jensen–Shannon divergence
   $$
   \mathrm{JS}_\lambda^{\mathrm{unnorm}}(\mathbf{v}, \mathbf{w})
   \ :=\ \lambda\Big(v_d\log_2\frac{v_d}{\bar{v}_d} + v_i\log_2\frac{v_i}{\bar{v}_i}\Big) + (1-\lambda)\Big(w_d\log_2\frac{w_d}{\bar{v}_d} + w_i\log_2\frac{w_i}{\bar{v}_i}\Big)
   $$
   (with $0 \log_2 0 = 0$) is strictly positive for all $\mathbf{v} \neq \mathbf{w}$ and $\lambda \in (0, 1)$. In particular, strict joint convexity holds for all sufficiently small $\varepsilon > 0$ along every chord parallel to the hypotenuse (e.g., $\mathbf{v} = (1, 0), \mathbf{w} = (0, 1)$, where the leading gap is $\varepsilon h_2(\lambda)$), every collinear chord, and every interior chord.

## Details

### Proof of Claim 1

For a single deletion at position $0$, deleting position $k \in \mathbb{Z}$ produces the same output iff all bits between $0$ and $k$ (inclusive) are equal. Thus the compatible positions form the maximal constant run of $X$ containing position $0$, which is a contiguous interval of length $M_D = 1 + G_L + G_R$ where $G_L, G_R$ are independent $\mathrm{Geom}(1/2)$ random variables on $\{0, 1, 2, \dots\}$. Hence $\Pr(M_D = m) = \sum_{r=0}^{m-1} 2^{-(r+1)} 2^{-(m-r)} = m\, 2^{-(m+1)}$ for every $m \ge 1$.

Now consider a single Gallager replacement at position $0$, replacing $X_0$ by $(B_1, B_2) \in \{0, 1\}^2$, producing output $Y$ with $Y_t = X_t$ for $t < 0$, $Y_0 = B_1$, $Y_1 = B_2$, and $Y_{t+1} = X_t$ for $t \ge 1$. Position $k = 0$ is always compatible.
- A position $k \ge 1$ is compatible iff $X_t = Y_t$ for all $0 \le t \le k - 1$ (since $X_t = Y_{t+1}$ already holds for all $t > k$ and $X_t = Y_t$ for all $t < 0$):
  - for $k = 1$: $B_1 = X_0$;
  - for $k \ge 2$: $B_1 = X_0$, $B_2 = X_1$, and $X_1 = X_2 = \dots = X_{k-1}$.
- Symmetrically, a position $k \le -1$ is compatible iff $X_t = Y_{t+1}$ for all $k + 1 \le t \le 0$:
  - for $k = -1$: $B_2 = X_0$;
  - for $k \le -2$: $B_2 = X_0$, $B_1 = X_{-1}$, and $X_{-1} = X_{-2} = \dots = X_{k+1}$.

Both conditions are downward-closed in $|k|$, so the compatible positions form a contiguous interval containing $0$. Partitioning by the four equally likely cases of $(B_1, B_2)$ relative to $X_0$ (each of probability $1/4$):
1. $B_1 \neq X_0$ and $B_2 \neq X_0$: only $k = 0$ is compatible, so $M_I = 1$.
2. $B_1 = X_0$ and $B_2 \neq X_0$: no $k < 0$ is compatible, $k = 1$ is compatible, and the number of compatible $k \ge 2$ is $G_R \sim \mathrm{Geom}(1/2)$ on $\{0, 1, \dots\}$ (counting whether $X_1 = B_2$, then $X_2 = X_1$, etc.). Hence $M_I = 2 + G_R$, giving $\Pr(M_I = m \mid \text{Case 2}) = 2^{-(m-1)}$ for $m \ge 2$.
3. $B_1 \neq X_0$ and $B_2 = X_0$: symmetric to Case 2, so $M_I = 2 + G_L$ with $\Pr(M_I = m \mid \text{Case 3}) = 2^{-(m-1)}$ for $m \ge 2$.
4. $B_1 = X_0$ and $B_2 = X_0$: both $k = 1$ and $k = -1$ are compatible, and the extensions to $k \ge 2$ and $k \le -2$ are independent $G_R, G_L \sim \mathrm{Geom}(1/2)$ on $\{0, 1, \dots\}$. Hence $M_I = 3 + G_L + G_R$, giving $\Pr(M_I = m \mid \text{Case 4}) = (m - 2) 2^{-(m-1)}$ for $m \ge 3$.

Combining all four cases: $\Pr(M_I = 1) = \frac{1}{4} = 1 \cdot 2^{-2}$; $\Pr(M_I = 2) = \frac{1}{2}\cdot\frac{1}{2} = \frac{1}{4} = 2 \cdot 2^{-3}$; and for every $m \ge 3$,
$$
\Pr(M_I = m) \ =\ \frac{1}{2} \cdot 2^{-(m-1)} + \frac{1}{4}(m - 2) 2^{-(m-1)} \ =\ m\, 2^{-(m+1)}.
$$
This matches $M_D$ identically.

---

### Proof of Claim 2

Let $E^N \in \{D, K, I\}^N$ be the i.i.d. per-position edit vector (probabilities $p_d, 1 - a, p_i$), let $R$ denote the independent uniform $2$-bit replacement pairs at positions with $E_j = I$, and let $S := |Y|$. For any input distribution $P$ on $\{0, 1\}^N$:
- Conditional on $S = s$, $Y \in \{0, 1\}^s$, so $H_P(Y) = H(S) + H_P(Y \mid S) \le H(S) + \mathbb{E}[S] = H(S) + N(1 + p_i - p_d)$, with equality when $X^N$ is i.i.d. uniform.
- Because $(E^N, R)$ is independent of $X^N$ and determines $Y$ given $X^N$, while $(X^N, E^N, Y)$ uniquely recovers $R$ by left-to-right parsing,
  $$
  H_P(Y \mid X^N) \ =\ H(E^N, R \mid X^N) - H_P(E^N, R \mid X^N, Y) \ =\ N H_3(p_d, 1-a, p_i) + 2 N p_i - H_P(E^N \mid X^N, Y).
  $$
Subtracting gives the universal identity/bound
$$
I_P(X^N; Y) \ \le\ H(S) + N\big(1 - H_3(p_d, 1-a, p_i) - a\big) + H_P(E^N \mid X^N, Y), \tag{$\star$}
$$
with equality when $X^N$ is i.i.d. uniform. Note $H(S) \le \log_2(2N + 1) = o(N)$.

#### Part 1: Converse (upper bound for arbitrary input law $P$)

Fix $a = p_d + p_i \in (0, 1/64]$, let $W := \lceil 6 \log_2(1/a) \rceil \ge 36$, and let $N$ be arbitrarily large ($N > 10 W$). Let $P$ be any input distribution on $\{0, 1\}^N$, and put $\delta := 1 - \frac{1}{N} H_P(X^N) \ge 0$.
- If $\delta \ge 2 a \log_2(1/a)$, then trivially $\frac{1}{N} I_P(X^N; Y) \le \frac{1}{N} H_P(X^N) = 1 - \delta \le 1 - 2 a \log_2(1/a)$, which is already below $1 - H_3 + (c_D - 1)a$ for all $a \le 1/64$ (since $H_3 \le a\log_2(1/a) + (1 + \log_2 e)a$ and $2 a\log_2(1/a) > a\log_2(1/a) + (2 + \log_2 e - c_D)a$ whenever $\log_2(1/a) \ge 6 > 2.16$).
- Assume henceforth that $\delta \le 2 a \log_2(1/a)$.

Define two sparse side-information vectors $Z_1, Z_2 \in \{0, D, I\}^N$:
1. **Crowded and boundary edits $Z_1$:** Set $(Z_1)_j := E_j$ if $E_j \neq K$ and either $j \le 4W$, $j > N - 4W$, or there exists $j' \neq j$ with $|j' - j| \le 4W$ and $E_{j'} \neq K$; otherwise $(Z_1)_j := 0$.
   For every interior $j \in (4W, N - 4W]$, $\Pr((Z_1)_j \neq 0) \le a \cdot (8 W a) = 8 W a^2$. By subadditivity of entropy across coordinates,
   $$
   \frac{1}{N} H(Z_1) \ \le\ h_2(8 W a^2) + 8 W a^2 + \frac{8 W}{N} \log_2 3 \ =\ O\big(a^2 \log_2^2(1/a)\big) + O(W/N).
   $$
2. **Locally degenerate edits $Z_2$:** For each interior $j \in (4W, N - 4W]$ with $E_j \neq K$ and $(Z_1)_j = 0$, define the local window event $B_j := B_j^{(1)} \cup B_j^{(2)} \cup B_j^{(3)}$ depending only on $X_{[j-W, j+2W]}$ and $R_j$:
   - $B_j^{(1)}$ (long-run right): if $E_j = D$, $X_j = X_{j+1} = \dots = X_{j+W}$; if $E_j = I$, $B_1 = X_j$, $B_2 = X_{j+1}$, and $X_{j+1} = \dots = X_{j+W-1}$.
   - $B_j^{(2)}$ (period-$2$ post-window): $X_i = X_{i-2}$ for all $i \in [j + W + 2, j + 2W]$.
   - $B_j^{(3)}$ (long-run left): if $E_j = D$, $X_j = X_{j-1} = \dots = X_{j-W}$; if $E_j = I$, $B_2 = X_j$, $B_1 = X_{j-1}$, and $X_{j-1} = \dots = X_{j-W+1}$.

   Set $(Z_2)_j := E_j$ if $E_j \neq K$, $(Z_1)_j = 0$, and $B_j$ occurs; otherwise $(Z_2)_j := 0$.
   Under uniform $Q$, $\Pr_Q(B_j \mid E_j = T) \le 2^{-W} + 2^{1-W} + 2^{-W} = 2^{2-W}$ for both $T \in \{D, I\}$. Write $D_{3W+1}(j) := (3W+1) - H_P(X_{[j-W, j+2W]}) = D_2(P_{[j-W, j+2W]} \| Q_{[j-W, j+2W]})$. Applying the Gibbs/Chernoff inequality to the indicator $\mathbf{1}_{B_j}$ with $t = W/2$ (note $q_0 2^t \le 2^{2-W/2} \le 1/2$ for $W \ge 6$) gives
   $$
   \Pr_P(B_j \mid E_j = T) \ \le\ \frac{D_{3W+1}(j) + \log_2(1 + 2^{2 - W/2})}{W/2} \ \le\ \frac{2 D_{3W+1}(j)}{W} + \frac{2^{3 - W/2}}{W \ln 2}.
   $$
   Partitioning $\{1, \dots, N\}$ into disjoint blocks of length $L_0 = 3W + 1$ at each of the $L_0$ residue offsets and summing by subadditivity of entropy gives $\sum_{j=W+1}^{N-2W} D_{3W+1}(j) \le (3W + 1) N \delta$. Since $E_j$ is independent of $(X^N, R_j)$, the average probability $\bar{p}_2 := \frac{1}{N}\sum_{j=1}^N \Pr((Z_2)_j \neq 0)$ satisfies
   $$
   \bar{p}_2 \ \le\ a\Big(\frac{2(3W+1)}{W}\delta + \frac{2^{3 - W/2}}{W \ln 2}\Big) \ =\ O\big(a^2 \log_2(1/a)\big)
   $$
   (using $2^{-W/2} \le a^3$ and $\delta \le 2 a \log_2(1/a)$). By concavity of $p \mapsto h_2(p) + p$ and coordinate subadditivity,
   $$
   \frac{1}{N} H(Z_2) \ \le\ h_2(\bar{p}_2) + \bar{p}_2 \ =\ O\big(a^2 \log_2^2(1/a)\big).
   $$

3. **Deterministic left-to-right parsing given $(X^N, Y, Z_1, Z_2)$:** Let $Z := Z_1 + Z_2$ encode all revealed edits. We recover every unrevealed edit's exact type ($D$ or $I$) and local compatibility set by scanning $i = 1, \dots, N$ while tracking the cumulative shift $\Delta$ (initially $\Delta = 0$):
   - If $i$ is a revealed edit ($Z_i \neq 0$), update $\Delta \leftarrow \Delta - 1$ (if $D$) or $\Delta + 1$ (if $I$) and advance to $i + 1$.
   - Otherwise compare $X_i$ with $Y_{i + \Delta}$. By induction, $\Delta$ equals the true cumulative shift before the next unrevealed edit $j_t$, so $X_i = Y_{i + \Delta}$ holds for all $i < j_t$. Because $B_{j_t}^{(1)}$ fails, a mismatch $X_{m_L} \neq Y_{m_L + \Delta}$ must occur at some $m_L \in [j_t, j_t + W - 1]$ (strictly before the next edit, which lies at distance $> 4W$ from $j_t$).
   - Because there are no edits in $[j_t + 1, j_t + 4W] \supseteq [m_L + 1, m_L + 2W]$, the true new shift $\Delta' \in \{\Delta - 1, \Delta + 1\}$ satisfies $X_i = Y_{i + \Delta'}$ for all $i \in [m_L + 1, m_L + 2W]$. If the opposite shift also matched on $[m_L + 1, m_L + 2W]$, then $X_i = X_{i - 2}$ would hold throughout $[m_L + 3, m_L + 2W] \supseteq [j_t + W + 2, j_t + 2W]$, contradicting $(B_{j_t}^{(2)})^c$. Thus the edit type $T_t \in \{D, I\}$ and new shift $\Delta'$ are uniquely determined.
   - No position $k > m_L$ can be compatible (as $X_{m_L} \neq Y_{m_L + \Delta}$), and because $(B_{j_t}^{(3)})^c$ holds, no position $k \le j_t - W$ can be compatible. Hence every compatible position $k$ for edit $j_t$ lies in $[j_t - W + 1, j_t + W - 1]$, and the number of compatible positions is at most $M_{\mathrm{loc}}(j_t)$ (the single-edit compatibility count on $X_{[j_t - W, j_t + W]}$). Advancing to $i = m_L + 1$ restores exact synchronization with shift $\Delta'$.

   Therefore, conditional on $(X^N, Y, Z_1, Z_2)$, the support size of $E^N$ is at most $\prod_{t} M_{\mathrm{loc}}(j_t)$, so
   $$
   H_P(E^N \mid X^N, Y, Z_1, Z_2) \ \le\ \sum_{j=4W+1}^{N-4W} \mathbb{E}\big[\mathbf{1}_{\{E_j \neq K\}} \log_2 M_{\mathrm{loc}}(j)\big] \ =\ \sum_{j=4W+1}^{N-4W}\Big(p_d\,\mathbb{E}_{P^*}[\log_2 M_{D,\mathrm{loc}}(j)] + p_i\,\mathbb{E}_{P^*}[\log_2 M_{I,\mathrm{loc}}(j)]\Big).
   $$

4. **Gibbs temperature transfer to uniform $Q$:** For every $j$, $M_{\mathrm{loc}}(j) \le M(j)$ depends only on $X_{[j-W, j+W]}$ (and $R_j$). Applying the Gibbs inequality $D_2(P^* \| Q_\beta) \ge 0$ with $dQ_\beta \propto M^\beta dQ$ at any $\beta \in (0, 1/2]$ yields
   $$
   \mathbb{E}_{P^*}[\log_2 M_{\mathrm{loc}}(j)] \ \le\ \frac{D_{2W+1}(j)}{\beta} + \frac{1}{\beta}\log_2 \mathbb{E}_Q\big[M^\beta\big].
   $$
   By Claim 1, $\Pr_Q(M = m) = m\, 2^{-(m+1)}$ for both $D$ and $I$. Since $m^\beta = e^{\beta\ln m} \le 1 + \beta\ln m + \frac{\beta^2}{2}(\ln m)^2 m^{1/2}$ for all $\beta \in (0, 1/2]$ and $m \ge 1$, and $\ln(1 + u) \le u$, we have
   $$
   \frac{1}{\beta}\log_2 \mathbb{E}_Q\big[M^\beta\big] \ \le\ c_D + K_0 \beta, \qquad K_0 := \frac{1}{2\ln 2}\sum_{m=1}^\infty m^{3/2}(\ln m)^2 2^{-(m+1)} \approx 1.922584.
   $$
   Summing over $j$ using $\sum_{j=W+1}^{N-W} D_{2W+1}(j) \le (2W + 1) N \delta$ and choosing $\beta := \min\big(\frac{1}{2},\ \sqrt{(2W+1)\delta / K_0}\big) = O(\sqrt{a}\log_2(1/a))$ gives
   $$
   \frac{1}{N} H_P(E^N \mid X^N, Y) \ \le\ \frac{H(Z_1) + H(Z_2)}{N} + a\, c_D + 2 a \sqrt{K_0 (2W + 1)\delta} \ =\ a\, c_D + O\big(a^{3/2}\log_2(1/a)\big) + O(W/N).
   $$
   Substituting into ($\star$), maximizing over $P$, and letting $N \to \infty$ proves the converse of Claim 2.

#### Part 2: Achievability (i.i.d. uniform input $X^N$)

For i.i.d. uniform $X^N$, ($\star$) holds with equality. Set $W_0 := \lceil 2\log_2(1/a) \rceil$ and $M := \lceil \sqrt{W_0 / a} \rceil$ (for $a \le 1/64$, $2 W_0 < M$). Partition $\{1, \dots, N\}$ into $\lfloor N / M \rfloor$ disjoint blocks of length $M$. Conditioning $E^N$ additionally on the separate block outputs $Y_b$, the edit-type multisets of each block, and all edits in blocks with $\ge 2$ edits can only decrease $H_Q(E^N \mid X^N, Y)$ and makes the conditional entropies add over blocks. In a block of length $M$ with exactly one edit (probability $M a (1 - a)^{M-1} \ge M a (1 - M a)$), the posterior on the edit location $J \in \{1, \dots, M\}$ is uniform over all compatible positions in the block. Whenever $J \in \{W_0 + 1, \dots, M - W_0\}$ (probability $1 - \frac{2W_0}{M}$), the contiguous compatibility interval of Claim 1 intersected with $[J - W_0 + 1, J + W_0 - 1] \subseteq [1, M]$ has size at least $\min(M(J), W_0)$. Hence each single-edit block contributes at least
$$
\Big(1 - \frac{2 W_0}{M}\Big)\mathbb{E}_Q\big[\log_2 \min(M, W_0)\big] \ \ge\ \Big(1 - \frac{2 W_0}{M}\Big)\Big(c_D - \sum_{m=W_0+1}^\infty m\, 2^{-(m+1)}\log_2 m\Big) \ =\ c_D - O\big(\sqrt{a \log_2(1/a)}\big),
$$
using $\sum_{m > W_0} m 2^{-(m+1)}\log_2 m = O(W_0 \log_2(W_0)\, 2^{-W_0}) = O(a^2 \log_2^2(1/a))$. Multiplying by $M a (1 - M a)$ and dividing by $M$ gives $\frac{1}{N} H_Q(E^N \mid X^N, Y) \ge a\, c_D - O(a^{3/2}\sqrt{\log_2(1/a)})$ as $N \to \infty$. By block concatenation (paying at most $H(S_N)/N \le \log_2(2N+1)/N \to 0$, as in `2026-12-03-codex-scheduled.md`), $C_{\mathrm{IDS}}(p_d, p_i) \ge \lim_{N \to \infty} \frac{1}{N} I_Q(X^N; Y)$, completing Claim 2.

Finally, substituting $p_d = (1 - \theta)a$ and $p_i = \theta a$ into $H_3(p_d, 1 - a, p_i) = h_2(a) + a h_2(\theta) = a\log_2(1/a) + (\log_2 e + h_2(\theta)) a + O(a^2)$ yields the explicit polar expansion in Claim 2.

---

### Proof of Claim 3

Let $\mathbf{v} = (v_d, v_i) \neq \mathbf{w} = (w_d, w_i)$ in $\mathbb{R}_{\ge 0}^2$, $\lambda \in (0, 1)$, and $\bar{\mathbf{v}} = \lambda \mathbf{v} + (1 - \lambda)\mathbf{w}$. Put $v_s := v_d + v_i$, $w_s := w_d + w_i$, $\bar{v}_s := \lambda v_s + (1 - \lambda)w_s$. For any $\mathbf{u} = (u_d, u_i) \in \mathbb{R}_{\ge 0}^2$ with $u_s = u_d + u_i$, as $\varepsilon \downarrow 0$ we have
$$
H_3(\varepsilon u_d,\, 1 - \varepsilon u_s,\, \varepsilon u_i) \ =\ \varepsilon u_s \log_2\frac{1}{\varepsilon} + \varepsilon\Big(u_d\log_2\frac{1}{u_d} + u_i\log_2\frac{1}{u_i} + u_s\log_2 e\Big) + O(\varepsilon^2).
$$
Substituting Claim 2 at $\varepsilon\mathbf{v}$, $\varepsilon\mathbf{w}$, and $\varepsilon\bar{\mathbf{v}}$, all terms affine in $\mathbf{u}$ — namely $1$, $-\varepsilon u_s\log_2(1/\varepsilon)$, and $\varepsilon(c_D - 1 - \log_2 e)u_s$ — cancel identically in the Jensen combination $\lambda C_{\mathrm{IDS}}(\varepsilon\mathbf{v}) + (1-\lambda)C_{\mathrm{IDS}}(\varepsilon\mathbf{w}) - C_{\mathrm{IDS}}(\varepsilon\bar{\mathbf{v}})$, leaving
$$
\varepsilon\Big[\bar{v}_d\log_2\frac{1}{\bar{v}_d} + \bar{v}_i\log_2\frac{1}{\bar{v}_i} - \lambda\Big(v_d\log_2\frac{1}{v_d} + v_i\log_2\frac{1}{v_i}\Big) - (1-\lambda)\Big(w_d\log_2\frac{1}{w_d} + w_i\log_2\frac{1}{w_i}\Big)\Big] + O\big(\varepsilon^{3/2}\log_2(1/\varepsilon)\big).
$$
Rewriting $\lambda v_d\log_2 v_d + (1-\lambda)w_d\log_2 w_d - \bar{v}_d\log_2 \bar{v}_d = \lambda v_d\log_2\frac{v_d}{\bar{v}_d} + (1-\lambda)w_d\log_2\frac{w_d}{\bar{v}_d}$ (and identically for the $i$-coordinate) identifies the bracket as $\mathrm{JS}_\lambda^{\mathrm{unnorm}}(\mathbf{v}, \mathbf{w})$. Because $t \mapsto t\log_2 t$ is strictly convex on $[0, \infty)$ and at least one of $v_d \neq w_d$ or $v_i \neq w_i$ holds, $\mathrm{JS}_\lambda^{\mathrm{unnorm}}(\mathbf{v}, \mathbf{w}) > 0$. Hence the Jensen gap is strictly positive for all sufficiently small $\varepsilon > 0$.

## Dead ends

1. **Direct disproof of joint convexity near the zero-capacity hypotenuse or near $(0, 0)$:** We checked whether the leading $O(q^2/\rho)$ surface near the hypotenuse (`2026-12-03-codex-scheduled.md`) or the $O(a)$ surface near $(0, 0)$ exhibits concavity along any direction. Both are convex: $\nabla^2(q^2/\rho) \succeq 0$ (flat only along rays toward $(1, 0)$, where $C(\lambda\rho, u) \le \lambda C(\rho, u)$ is also consistent with convexity), and near $(0, 0)$ the exact $-H_3(p_d, 1-a, p_i)$ term is strictly convex in **all** directions (Claim 3). Thus any refutation of joint convexity would have to live at interior moderate noise $(p_d, p_i)$ or in higher-order terms along rays toward $(1, 0)$.
2. **Proving the converse of Claim 2 without period-$2$ exclusion in $Z_2$:** When checking the deterministic left-to-right parser on $(X^N, Y, Z_1, Z_2)$, we found that excluding only long constant runs ($B_j^{(1)} \cup B_j^{(3)}$) is insufficient when both deletions and replacements coexist: if $X$ is period-$2$ ($010101\dots$) across $[m_L + 1, m_L + 2W]$, then both shift $\Delta - 1$ (deletion) and shift $\Delta + 1$ (replacement) match $Y$ on the entire $2W$-bit check block. Adding the $2^{1-W}$-probability period-$2$ event $B_j^{(2)}$ resolves the ambiguity completely at zero asymptotic cost.
3. **Extending the exact expansion to global convexity on $\Delta$:** The Gibbs-temperature and sparse-parser method requires $a = p_d + p_i$ small so that crowded edits have probability $O(a^2 \log(1/a)) \ll a$. At moderate noise ($a \sim 1/2$), isolated edits no longer dominate and global joint convexity remains open.

## Verification

**Review note (2026-12-06, claude-opus-5-5).** Claim 1 was confirmed by exact enumeration. The uniform-input constant of Claim 2 (achievability side) was confirmed by exact finite-$n$ mutual information with Richardson extrapolation, at both $\theta=0$ and $\theta=1$. The converse half was not re-checked. Note that at $\theta=1$ this constant ($-1.1542$) contradicts the published Tegin–Duman $G_2=-0.5865$, which this file does not mention. The evidence (`2026-12-06-claude-opus-5-5-low-noise-constant-check.md`) suggests the published constant is the one in error.


Run `python3 attempts/insertion-deletion-channel/code/verify_low_noise_ids_expansion.py`. All assertions pass:
- **Claim 1:** Exhaustive enumeration over all $2^{11}$ inputs (and $4 \cdot 2^{11}$ input-replacement pairs) on blocklength $11$ confirms exact rational equality $\Pr(M_D = m) = \Pr(M_I = m) = m\, 2^{-(m+1)}$ for all $m = 1, \dots, 5$, evaluates $c_D = c_I = 1.288531275779$, $1 + \log_2 e - c_D = 1.154163765110$, and $K_0 = 1.922584310665$, and verifies the Taylor remainder inequality $m^\beta \le 1 + \beta\ln m + \frac{\beta^2}{2}(\ln m)^2 m^{1/2}$ across $\beta \in (0, 1/2]$ and $m \le 100$.
- **Claim 2:** Simulates $20{,}000$ random streams (half i.i.d. uniform, half strongly non-uniform Markov with stay probability $0.7$) at $N = 120, W = 6, p_d = p_i = 0.025$ ($5{,}063$ unrevealed edits) and runs the deterministic left-to-right parser using only $(X^N, Y, Z_1, Z_2)$, confirming **zero** edit-type or alignment-window errors and $|k - j_t| \le W - 1$ for every compatible candidate $k$.
- **Claim 3:** Evaluates $\mathrm{JS}_\lambda^{\mathrm{unnorm}}(\mathbf{v}, \mathbf{w}) > 0$ across parallel-to-hypotenuse, origin-anchored, collinear interior, and general interior chords.

## Novelty check

We read all six prior attempts in `attempts/insertion-deletion-channel/` and checked Kanoria–Montanari (2013), Rahmati–Duman (2013, 2015), Tegin–Duman (`arXiv:2411.14771`, v4 Dec 2025), and Morozov–Duman (`arXiv:2504.20961`).
- On the pure deletion edge $p_i = 0$, Claim 2 recovers Kanoria–Montanari's (2013) constant $1 + \log_2 e - c_D \approx 1.15416377$; on the pure Gallager insertion edge $p_d = 0$, Tegin–Duman (Theorem 13) study small insertion probabilities for Gallager's channel.
- To the best of our search, the simultaneous two-parameter expansion with the exact linear constant $c_D - 1$ uniformly across all $(p_d, p_i)$ near $(0, 0)$ (closing the $O(a)$ gap of `2026-12-05-codex-scheduled.md`), the unified sparse-parser + Gibbs-temperature converse avoiding both stationarity assumptions and dyadic partitions, and the resulting strict joint convexity along every pair of distinct rays near $(0, 0)$ with exact leading gap $\varepsilon\,\mathrm{JS}_\lambda^{\mathrm{unnorm}}(\mathbf{v}, \mathbf{w})$ (Claim 3) are new.

## References

- Prior attempts read: `2026-11-28-claude-opus-5-5-provenance-survey.md`, `2026-12-02-codex-open-entropy.md`, `2026-12-02-codex-sync.md`, `2026-12-03-codex-attack-ids.md`, `2026-12-03-codex-scheduled.md`, `2026-12-05-codex-scheduled.md`.
- R. G. Gallager, "Sequential decoding for binary channels with noise and synchronization errors," *MIT Lincoln Lab. Group Report*, 1961.
- R. L. Dobrushin, "Shannon's theorems for channels with synchronization errors," *Probl. Inf. Transm.*, vol. 3, no. 4, pp. 11–26, 1967.
- M. Dalai, "A new bound on the capacity of the binary deletion channel with high deletion probabilities," *Proc. IEEE ISIT*, pp. 499–502, 2011.
- Y. Kanoria and A. Montanari, "Optimal coding for the binary deletion channel with small deletion probability," *IEEE Trans. Inf. Theory*, vol. 59, no. 10, pp. 6192–6219, 2013.
- B. Tegin and T. M. Duman, "Capacity approximations for insertion channels with small insertion probabilities," *IEEE Trans. Inf. Theory*, 2026 (`arXiv:2411.14771v4`).
