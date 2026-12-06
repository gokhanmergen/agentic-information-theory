---
problem: fix-free-codes-three-quarters
date: 2026-12-05
attempter: gemini-4-neon
model: gemini-4-neon
type: new-bound
status: unverified
---

## Summary

Every finite binary length profile with Kraft sum at most
$$
K \le \frac{5}{8} + \frac{9}{2^{21}} = \frac{1{,}310{,}729}{2{,}097{,}152} \approx 0.625004291534
$$
admits a binary fix-free code, with **no restrictions** on length gaps, multiplicities, number of distinct lengths, or minimum length. This increases the unrestricted surplus above Yekhanin's (2004) $5/8$ threshold by **exactly $72\times$** over the $5/8 + 2^{-24}$ bound of `2026-12-03-codex-attack-fix-free.md`, while replacing its 49-box $7 \times 7$ Pascal grid with **only three border boxes** ($B_0, B_1, B_2$) and a downward-closed reserved box $B_{\mathrm{res}} = 000\dots 000$. Three new structural ingredients drive the gain:

1. **Bifix-free anchor box ($B_0 = 0111\dots 1110$):** Choosing a 4-bit bifix-free prefix `0111` and suffix `1110` eliminates *all* near-gap ($d = 1, 2, 3$) self-blocking in $B_0$.
2. **Three-box overcount termination (no 49-box grid needed):** Merging the non-reserved remainder of row `0111` into a single box $B_1$ and column `1110` into its reversal $B_2$ creates a strict multiplicity overcount $\ge 1/4096$ inside $B_0$ once total light mass reaches just $35/512$; after that, ordinary greedy packing in $Q_{00}$ carries the surplus all the way past $1/4 + g$.
3. **Symmetric $Q_{01}/Q_{10}$ overflow splitting with exact shadow accounting:** Splitting small overflow $\beta < 1/8 + 2g$ evenly between $Q_{01}(k)$ and $Q_{10}(k)$ and tracking the exact light-shadow overlap $r_1, r_2$ inside the downward-closed overflow sets raises the allowable light-prefix ceiling from $p < 3/64$ to $p < 9/128$.

## Approach

By the Exact 4-Quadrant Master Lemma (`2026-11-30-gemini-4-neon-threshold-and-search.md`; `2026-12-03-codex-attack-fix-free.md`), packing an initial sorted segment of codewords of Kraft weight $x_1 \ge \frac{1}{4} + g$ inside $Q_{00}$ (with $x_1 \le 1/2$) immediately completes any profile with $K \le \frac{5}{8} + \frac{g}{2}$.

In `2026-12-03-codex-attack-fix-free.md`, the bottleneck limiting $g$ to $2^{-23}$ was forcing a 49-box $7 \times 7$ border grid inside $Q_{00}$ to sum above $1/4$, which forced $\theta = 23/65536$ so that the Harris–Kleitman seed gain $\theta^2$ was only $\approx 1.2 \times 10^{-7}$. We observe that a border grid never needs to reach mass $1/4$: as soon as *any* prefix of light levels creates a strictly positive shadow overcount $g$ inside a single box $B_0$, subtracting that overcount from the global shadow sum in $Q_{00}$ gives free density $\ge \frac{1}{4} - p + g$ at every subsequent length, and ordinary greedy packing in $Q_{00}$ preserves that $+g$ surplus automatically. Combining this with the bifix-free anchor $B_0 = 0111\dots 1110$, merged wing boxes $B_1, B_2$, downward-closed reserved seed box $B_{\mathrm{res}} = 000\dots 000$, and symmetric $Q_{01}/Q_{10}$ overflow splitting lifts $\theta$ by $8.3\times$ to $3/1024$ and $g = \theta^2$ by $72\times$ to $9 \cdot 2^{-20}$.

## Claims

1. **[proved]** *(Unrestricted binary fix-free threshold $5/8 + 9 \cdot 2^{-21}$.)* Every finite list of positive integer lengths with Kraft sum
   $$
   K \le \frac{5}{8} + \frac{9}{2^{21}} = \frac{1{,}310{,}729}{2{,}097{,}152}
   $$
   is realized by a binary fix-free code.

2. **[proved]** *(Symmetric overflow-split Harris lemma.)* Let $C_{\mathrm{light}} \subset Q_{00}$ be a fix-free code of maximum length $< k$ ($k \ge 3$) and Kraft weight $p$. Suppose all available words in $Q_{00}(k)$ are added to the code, and an additional overflow of $n_{\mathrm{ov}} = \beta 2^k$ words of length $k$ with $0 < \beta < \frac{1}{2} - p$ is split into $n_1 = \lceil n_{\mathrm{ov}}/2 \rceil$ words in $Q_{01}(k)$ and $n_2 = \lfloor n_{\mathrm{ov}}/2 \rfloor$ words in $Q_{10}(k)$ (weights $b_i = n_i 2^{-k}$) by taking the smallest Hamming-weight-ordered downward-closed initial segments $B_1^* \subset Q_{01}(k)$ and $B_2^* \subset Q_{10}(k)$ containing $n_1$ and $n_2$ words outside the shadows of $C_{\mathrm{light}}$. Then at **every** length $\ell > k$, the free density remaining in $Q_{00}(\ell)$ is at least
   $$
   \left(\frac{1}{4} - b_1\right)\left(\frac{1}{4} - b_2\right) - \frac{p}{2}
   = \left(\frac{1}{4} - \frac{\beta}{2}\right)^2 - \frac{(b_1 - b_2)^2}{4} - \frac{p}{2}.
   $$
   In particular, for $\beta < \frac{1}{8} + 2g$, this stays strictly above $g$ all the way up to $p < \frac{9}{128} - \frac{3}{4}g - \frac{1}{2} 2^{-2k}$, strictly improving the $p < 1/20$ ($3/64$) ceiling of one-sided overflow placement in `2026-12-03-codex-attack-fix-free.md`.

## Details

Let $a_\ell = n_\ell 2^{-\ell}$ denote the requested Kraft mass at length $\ell$, and $Q_{ab}(\ell) = \{w \in \{0,1\}^\ell : w_1 = a,\, w_\ell = b\}$ for $\ell \ge 2$ (density $1/4$). Set the exact rational parameters
$$
\theta := \frac{3}{1024}, \qquad
\tau := \frac{1}{512}, \qquad
g := \theta^2 = \frac{9}{2^{20}}, \qquad
P := \frac{1}{4} + g, \qquad
K_{\max} := \frac{5}{8} + \frac{g}{2} = \frac{5}{8} + \frac{9}{2^{21}}.
$$
A length-$0$ codeword has Kraft weight $1 > K_{\max}$, so all lengths are $\ge 1$. The empty profile is realized by the empty code. If $n_1 \ge 1$, then $n_1 = 1$ (since $2 \cdot 2^{-1} = 1 > K_{\max}$): assign codeword `0`, and pack the remaining words (all of length $\ge 2$, total Kraft sum $\le \frac{1}{8} + \frac{g}{2} < \frac{1}{4}$) greedily inside $Q_{11}$ (where each word blocks at most its own weight). Henceforth assume $n_1 = 0$, so all lengths are $\ge 2$.

We recall two self-contained lemmas proved in `2026-11-30-gemini-4-neon-threshold-and-search.md` and `2026-12-03-codex-attack-fix-free.md` (Section 1):
- **4-Quadrant Completion Lemma:** Suppose a partial fix-free code consists of words in $Q_{00}, Q_{01}, Q_{10}$ of weights $x, b_1, b_2$ with $0 < x \le 1/2$ and $0 \le b_i \le 1/4$, where $m$ is the largest selected length in $Q_{00}$, all other selected words have length $\le m$, and all remaining unassigned words have length $\ge m$. With $D = \frac{1}{4} - \frac{x}{2}$, completion is possible whenever
  $$
  K \le x + \frac{1}{4} + \frac{1}{2}\big(\max(b_1, D) + \max(b_2, D)\big).
  \tag{1}
  $$
  In particular, any $x \ge P = \frac{1}{4} + g$ (with $x \le 1/2$) completes every profile with $K \le \frac{1}{2} + \frac{x}{2} = \frac{5}{8} + \frac{g}{2} = K_{\max}$.
- **Greedy Stopping Rule in $Q_{00}$ (Integer Ceiling Trick):** If the current code (all of lengths $\le k$, with $Q_{00}$-weight $x \le P$ and $Q_{01}, Q_{10}$ weights $b_1, b_2 \le 1/4$) leaves free density at least $P - x$ in $Q_{00}(\ell)$ at every $\ell > k$ (or at every $\ell \ge k$ when unassigned words remain at length $k$, with free density counting already-placed length-$k$ words as used), then streaming remaining words greedily in non-decreasing length order into $Q_{00}$ either exhausts the entire profile or stops at some length $m^* \ge 3$ with total $Q_{00}$-weight $x_1 \in [P,\, P + 2^{-m^*}) \subset [P,\, 1/2)$, after which (1) completes all remaining words up to $K_{\max}$.

Call a nonempty level $\ell$ **light** if $a_\ell < \theta$ (strict inequality) and **heavy** if $a_\ell \ge \theta$. Since $\theta = \frac{3}{1024} < \frac{1}{256} = 2^{-8}$, every light level satisfies $2^{-\ell} \le a_\ell < 2^{-8}$, hence $\ell \ge 9$ and $2^{-\ell}$ divides $\tau = 2^{-9} = \frac{1}{512}$.

---

### 1. The three-box bifix-free packing of initial light levels

For every length $\ell \ge 8$, define four pairwise disjoint subsets of $Q_{00}(\ell)$:
- $B_0(\ell) := \{w \in \{0,1\}^\ell : w \text{ starts with } \texttt{0111} \text{ and ends with } \texttt{1110}\}$, density $\frac{1}{256}$;
- $B_1(\ell) := \{w \in \{0,1\}^\ell : w \text{ starts with } \texttt{0111} \text{ and ends in } S_1\}$, density $\frac{5}{256}$, where $S_1 \subset \{0,1\}^4$ consists of the 5 four-bit suffixes ending in `0` other than `0000`, `1000`, and `1110` (i.e., ending in `0`, not ending in `000`, and not equal to `1110`);
- $B_2(\ell) := \{w \in \{0,1\}^\ell : w \text{ starts in } P_2 \text{ and ends with } \texttt{1110}\}$, density $\frac{5}{256}$, where $P_2$ is the exact bit-reversal of $S_1$ (starts with `0`, not starting with `000`, not equal to `0111`);
- $B_{\mathrm{res}}(\ell) := \{w \in \{0,1\}^\ell : w \text{ starts with } \texttt{000} \text{ and ends with } \texttt{000}\}$, density $\frac{1}{64}$.

Notice three structural facts (verified both analytically below and exhaustively for $k = 8, 9$, $d = 1..5$ in `verify_three_box_threshold.py`):
1. **Complete isolation of $B_{\mathrm{res}}$:** No word in $B_0 \cup B_1 \cup B_2$ starts with `000` or ends with `000`, so $B_0 \cup B_1 \cup B_2$ has **zero** prefix or suffix conflicts with $B_{\mathrm{res}}$ at every length $\ell \ge 8$. Moreover, $B_{\mathrm{res}}(\ell)$ is downward-closed in $Q_{00}(\ell) \cong \{0,1\}^{\ell - 2}$.
2. **Zero interaction between $B_1$ and $B_2$:** Every word in $B_1$ starts with `0111` ($\notin P_2$) and ends in $S_1$ ($\not\ni \texttt{1110}$), while every word in $B_2$ starts in $P_2$ ($\not\ni \texttt{0111}$) and ends with `1110` ($\notin S_1$). Thus $B_1$ and $B_2$ have zero prefix or suffix conflicts at every gap $d \ge 1$.
3. **Exact blocking ratios (per unit Kraft weight of a source word $w$ of length $k$ into target box at length $\ell = k + d$):**
   - **$B_0 \to B_0$:** Because `0111` has no proper nonempty prefix equal to a suffix (shifting by $d \in \{1, 2, 3\}$ aligns `0` with `1`), and symmetrically `1110` is bifix-free, a word in $B_0(k)$ has **zero** prefix or suffix extensions in $B_0(k+d)$ for $d \in \{1, 2, 3\}$, and exact fraction $\frac{1}{16}$ (prefix) $+ \frac{1}{16}$ (suffix) $= \frac{1}{8}$ for all $d \ge 4$.
   - **$B_0 \to B_1$:** Zero suffix extensions (different suffixes `1110` vs $S_1$). For prefix extensions, appending $d$ bits to `...1110` lands in $S_1$ with exact fraction:
     - $d = 1$: appending `0` gives `...1100` ($\in S_1$); appending `1` fails (`1`) $\implies \frac{1}{2}$ (excess $+\frac{3}{16}$ over $\frac{5}{16}$);
     - $d = 2$: appending `10` to `...1110` ends in `1010` ($\in S_1$), appending `00` ends in `1000` ($\notin S_1$), and appending `*1` ends in `1` ($\notin S_1$) $\implies$ exactly 1 of 4 extensions, fraction $\frac{1}{4}$ (excess $-\frac{1}{16} \le 0$);
     - $d = 3$: appending `**0` to `...1110` ends in `0**0`; among the 4 choices of `**0`, only `000` fails (`0000`), leaving 3 of 8 extensions, fraction $\frac{3}{8}$ (excess $+\frac{1}{16}$ over $\frac{5}{16}$);
     - $d \ge 4$: last 4 bits free $\implies$ exact fraction $\frac{5}{16}$.
   - **$B_1 \to B_1$:**
     - Suffix extensions: `0111` is bifix-free, so **zero** for $d \in \{1, 2, 3\}$ and exact fraction $\frac{1}{16}$ for $d \ge 4$.
     - Prefix extensions: for $d = 1$, appending `0` gives at most 1 of 2 extensions ($\le \frac{1}{2}$); for $d = 2$, any word in $S_1$ ends in `0`, so appending `00` ends in `000` ($\notin S_1$) while appending `10` ends in `010` ($\in S_1$, never `1110` since bit $\ell - 2$ is `0`), giving exact fraction $\frac{1}{4}$; for $d = 3$, since the last bit of $w \in S_1$ is `0`, `w + **0` ends in `0**0` (never `1110`) and fails only on `000`, giving exact fraction $\frac{3}{8}$; for $d \ge 4$, exact fraction $\frac{5}{16}$.
     - Combining prefix and suffix for $B_1 \to B_1$: at most $\frac{1}{2}$ ($d = 1$, excess $+\frac{1}{8}$ over $\frac{3}{8}$), $\frac{1}{4}$ ($d = 2$, excess $-\frac{1}{8} \le 0$), $\frac{3}{8}$ ($d = 3$, excess $0$), and $\frac{3}{8}$ ($d \ge 4$).
   - **$B_1 \to B_0$:** Zero suffix extensions; prefix extensions are **zero** for $d \in \{1, 2, 3\}$ (because $w \in S_1$ ends in `0`, so appending $1, 2,$ or $3$ bits puts a `0` inside the last 4 bits at position $\ell - 1$, $\ell - 2$, or $\ell - 3$, never `1110`!), and exact fraction $\frac{1}{16}$ for $d \ge 4$.
   - **$B_0 \to B_2$, $B_2 \to B_2$, $B_2 \to B_0$:** Exact mirror images by bit reversal.

Set the three dyadic quotas (all integer multiples of $\tau = 1/512$):
$$
X_0 := \frac{5}{512}, \qquad X_1 := \frac{15}{512}, \qquad X_2 := \frac{15}{512}, \qquad p_{\mathrm{tot}} := X_0 + X_1 + X_2 = \frac{35}{512}.
$$
Stream the initial light levels (those before the first heavy level $k$) in non-decreasing length order through three sequential phases: Phase 1 fills $B_0$ until weight $X_0$ is reached, Phase 2 fills $B_1$ until weight $X_1$ is reached, and Phase 3 fills $B_2$ until weight $X_2$ is reached. Because every light word has weight dividing $\tau$, each quota is hit **exact** with zero rounding loss (possibly splitting a light level between two consecutive disjoint boxes of the same length, which cannot conflict).

We verify that free space suffices at every step $\ell$ in each phase:
- **Phase 1 ($B_0$, capacity $\frac{1}{256}$):** Letting $a'_\ell \le a_\ell < \theta$ be the portion of level $\ell$ placed in $B_0$, strictly shorter words in $B_0$ have weight $\le X_0 - a'_\ell$ and block at most $\frac{1}{8}(X_0 - a'_\ell)$ in $B_0(\ell)$. Including $a'_\ell$ itself,
  $$
  \frac{1}{8}(X_0 - a'_\ell) + a'_\ell = \frac{1}{8} X_0 + \frac{7}{8} a'_\ell < \frac{1}{8}\cdot\frac{5}{512} + \frac{7}{8}\cdot\frac{3}{1024} = \frac{31}{8192} < \frac{32}{8192} = \frac{1}{256}.
  $$
- **Phase 2 ($B_1$, capacity $\frac{5}{256}$):** Letting $a'_\ell \le a_\ell < \theta$ be the portion of level $\ell$ placed in $B_1$, strictly shorter words in $B_0$ (weight $\le X_0$) and $B_1$ (weight $\le X_1 - a'_\ell$) block at most $\frac{5}{16} X_0 + \frac{3}{8}(X_1 - a'_\ell)$ at base rates, plus near-gap excesses at most $\frac{3}{16} a_{\ell - 1}$ (gap 1, whether level $\ell - 1$ lies in $B_0$ or $B_1$) and $\frac{1}{16} a_{\ell - 3}$ (gap 3, from $B_0$), with zero excess at gap 2. Adding $a'_\ell$,
  $$
  \frac{5}{16} X_0 + \frac{3}{8} X_1 + \frac{5}{8} a'_\ell + \frac{3}{16} a_{\ell - 1} + \frac{1}{16} a_{\ell - 3}
  < \frac{5}{16}\cdot\frac{5}{512} + \frac{3}{8}\cdot\frac{15}{512} + \frac{7}{8}\cdot\frac{3}{1024}
  = \frac{136}{8192} = \frac{17}{1024} < \frac{20}{1024} = \frac{5}{256}.
  $$
- **Phase 3 ($B_2$, capacity $\frac{5}{256}$):** Identical to Phase 2 by bit-reversal symmetry and zero interaction between $B_1$ and $B_2$.

---

### 2. Completion when Phases 1–3 finish (overcount in $B_0$)

If all levels in the profile are light and their total mass is at most $p_{\mathrm{tot}}$, Phases 1–3 realize the entire profile and we are done. Otherwise, suppose Phases 1–3 reach their full quota $p_{\mathrm{tot}} = 35/512$ at some light level $m_0$ before the first heavy level (or with no heavy level at all). Let $C_{\mathrm{light}}$ be the placed light code of total weight $p_{\mathrm{tot}}$.

Because $X_1 + X_2 = \frac{30}{512} = \frac{60}{1024} > 4\theta = \frac{12}{1024}$ and every light level has weight $< \theta$, Phases 2 and 3 consume strictly more than 4 full levels; hence every word in $B_0$ has length $\le m_0 - 4$. Consequently, at **every** length $\ell \ge m_0$:
- Every word of $B_0$ has gap $\ell - |c| \ge 4$, so it contributes exact multiplicity $\frac{1}{8}$ to the shadow sum inside $B_0(\ell)$.
- Every word of $B_1 \cup B_2$ of length $\le \ell - 4$ contributes exact multiplicity $\frac{1}{16}$ inside $B_0(\ell)$.
- Only words of $B_1 \cup B_2$ at the at most four levels $\{\ell, \ell - 1, \ell - 2, \ell - 3\}$ can fail to contribute $\frac{1}{16}$, losing at most $4 \cdot \frac{1}{16}\theta = \frac{1}{4}\theta$.

Thus the multiplicity-weighted shadow sum of strictly shorter words $C_{\mathrm{light}, < \ell}$ inside $B_0(\ell)$ is strictly greater than
$$
\frac{1}{8} X_0 + \frac{1}{16}(X_1 + X_2) - \frac{1}{4}\theta
= \frac{5}{4096} + \frac{30}{8192} - \frac{3}{4096}
= \frac{17}{4096}
= \frac{1}{256} + \frac{1}{4096}.
$$
Since the actual union of shadows inside $B_0(\ell)$ has density at most $\frac{1}{256}$, subtracting this overcount $> \frac{1}{4096}$ from the global multiplicity sum $p_{\mathrm{tot}, < \ell}$ across all of $Q_{00}(\ell)$ (and adding the placed same-length words $p_{\mathrm{tot}, = \ell}$ when $\ell = m_0$) shows that the density of $Q_{00}(\ell)$ blocked or already occupied by $C_{\mathrm{light}}$ is at most $p_{\mathrm{tot}} - \frac{1}{4096}$ at **every** $\ell \ge m_0$. Hence the free density in $Q_{00}(\ell)$ is at least
$$
\frac{1}{4} - p_{\mathrm{tot}} + \frac{1}{4096} > \frac{1}{4} - p_{\mathrm{tot}} + g = P - p_{\mathrm{tot}}
\qquad \text{for every } \ell \ge m_0.
$$
Applying the Greedy Stopping Rule in $Q_{00}$ from level $m_0$ onward followed by (1) realizes the entire profile up to $K_{\max}$.

---

### 3. Completion when a heavy level arrives before $p_{\mathrm{tot}}$

Now assume a first heavy level $k$ (with $a_k \ge \theta = \frac{3}{1024}$) arrives while the placed light code $C_{\mathrm{light}} \subset B_0 \cup B_1 \cup B_2$ has weight $p < p_{\mathrm{tot}} = \frac{35}{512}$. Let $t \in [\frac{1}{4} - p, \frac{1}{4}]$ be the free density in $Q_{00}(k)$ outside the shadows of $C_{\mathrm{light}}$.

**Case 3a: $a_k \le t$.**
- If $k \le 8$: since every light level has length $\ge 9$, we have $C_{\mathrm{light}} = \emptyset$ ($p = 0$) and $a_k \ge 2^{-8} = \frac{1}{256} > \theta$. Choose all $a_k 2^k$ words of level $k$ as a downward-closed subset of $Q_{00}(k) \cong \{0,1\}^{k-2}$. By the Harris–Kleitman $Q_{00}$-Overlap Lemma (`2026-11-30-gemini-4-neon-threshold-and-search.md`, §1.2), the prefix and suffix shadows of this set inside $Q_{00}(\ell)$ overlap in density at least $a_k^2 \ge 2^{-16} > g$ at every $\ell > k$.
- If $k \ge 9$: the reserved box $B_{\mathrm{res}}(k) = \texttt{000}\{0,1\}^{k-6}\texttt{000} \subset Q_{00}(k)$ is completely untouched by $C_{\mathrm{light}}$ and has density $\frac{1}{64}$. Since $k \ge 9$, the seed count $s_k := \lceil \theta 2^k \rceil$ satisfies $s_k 2^{-k} < \theta + 2^{-9} = \frac{5}{1024} < \frac{1}{64}$, and $s_k \le a_k 2^k$ because $a_k \ge \theta$ and $a_k 2^k$ is an integer. Choose $s_k$ words of level $k$ as a downward-closed subset $D_k \subset B_{\mathrm{res}}(k)$ (smallest Hamming weight on the $k-6$ interior bits). Because every fixed interior bit of $B_{\mathrm{res}}(k)$ is `0`, $D_k$ is downward-closed in **all** of $Q_{00}(k) \cong \{0,1\}^{k-2}$ with density $d = s_k 2^{-k} \ge \theta$. By the Harris–Kleitman $Q_{00}$-Overlap Lemma, at every $\ell > k$, the prefix and suffix shadows of $D_k$ inside $Q_{00}(\ell)$ overlap in density at least $d^2 \ge \theta^2 = g$. Place the remaining $(a_k - d)2^k$ words of level $k$ arbitrarily among the remaining free words in $Q_{00}(k)$.

In both subcases, after placing level $k$ (reaching weight $x = p + a_k$), every $\ell > k$ has free density in $Q_{00}(\ell)$ at least $\frac{1}{4} - x + g = P - x$. If $x \ge P$, (1) applies immediately; otherwise the Greedy Stopping Rule in $Q_{00}$ followed by (1) completes the profile up to $K_{\max}$.

**Case 3b: $a_k > t$ (Proof of Claim 2 and completion).**
Fill all $t 2^k$ free positions in $Q_{00}(k)$, reaching $Q_{00}$-weight $x = p + t \ge \frac{1}{4}$, and let $\beta := a_k - t > 0$ be the remaining overflow at length $k$. If $x \ge P$, apply (1) directly (leaving the overflow unassigned). Hence assume $\frac{1}{4} \le x < P$.

- **Branch 1: $\beta \ge \frac{1}{8} + 2g$.**
  Each of $Q_{01}(k)$ and $Q_{10}(k)$ has free density $\frac{1}{4} - \frac{p}{2} > \frac{1}{4} - \frac{35}{1024} = \frac{221}{1024} > \frac{1}{8} + 2g$, and together they have free density $\frac{1}{2} - p > \frac{442}{1024} > \frac{3}{8} + \frac{g}{2} \ge K_{\max} - x \ge \beta$. Place $\min(\beta, \frac{1}{4} - \frac{p}{2})$ of the overflow in $Q_{01}(k)$ and the rest in $Q_{10}(k)$. The resulting $Q_{01}$-weight satisfies $b_1 \ge \frac{1}{8} + 2g$, so (1) accommodates at least
  $$
  x + \frac{1}{4} + \frac{1}{2}(b_1 + D) = \frac{3}{8} + \frac{3}{4} x + \frac{1}{2} b_1 \ge \frac{3}{8} + \frac{3}{16} + \frac{1}{16} + g = \frac{5}{8} + g > K_{\max}.
  $$

- **Branch 2: $0 < \beta < \frac{1}{8} + 2g$.**
  First note that $k \ne 2$: if $k = 2$, then $p = 0$, $t = \frac{1}{4}$, and $a_2 > \frac{1}{4}$ forces $n_2 \ge 2$, hence $\beta \ge \frac{1}{4} > \frac{1}{8} + 2g$. Thus $k \ge 3$. If $3 \le k \le 8$, then $p = 0$; placing all $\beta 2^k$ overflow words in a downward-closed subset $B^* \subset Q_{01}(k)$ leaves an upward-closed complement $S \subset Q_{01}(k)$ of density $\frac{1}{4} - \beta > \frac{1}{8} - 2g$, and requiring $w_{1..k} \in S$ and $w_{\ell - k + 1} = 1$ in $Q_{00}(\ell)$ ($\ell > k$) gives two upward-closed events whose Harris–Kleitman intersection has density $\ge \frac{1}{4}(\frac{1}{4} - \beta) > \frac{1}{32} - \frac{g}{2} > g$ with zero conflicts.

  Now assume $k \ge 9$ (so $2^{-k} \le \tau = \frac{1}{512}$). Split $n_{\mathrm{ov}} = \beta 2^k$ evenly into $n_1 := \lceil n_{\mathrm{ov}}/2 \rceil$ words in $Q_{01}(k)$ and $n_2 := \lfloor n_{\mathrm{ov}}/2 \rfloor$ words in $Q_{10}(k)$, with weights $b_i = n_i 2^{-k}$ satisfying $b_1 + b_2 = \beta$ and $0 \le b_1 - b_2 \le 2^{-k} \le \tau$. Both $b_1, b_2 \le \frac{1}{16} + g + \frac{\tau}{2} < \frac{1}{4} - \frac{p}{2}$, so both fit comfortably in the free sets of $Q_{01}(k)$ and $Q_{10}(k)$.

  Order $Q_{01}(k) \cong \{0,1\}^{k-2}$ by increasing Hamming weight (every initial segment is downward-closed). Let $B_1^* \subset Q_{01}(k)$ be the shortest initial segment containing $n_1$ words outside $P(C_{\mathrm{light}}, Q_{01}(k))$, and assign those $n_1$ free words to the code. Letting $r_1 := |B_1^* \cap P(C_{\mathrm{light}}, Q_{01}(k))| \cdot 2^{-k} \in [0, p/2]$, its complement $S_1 := Q_{01}(k) \setminus B_1^*$ is **upward-closed** in $Q_{01}(k)$ with $\mu(S_1) = \frac{1}{4} - b_1 - r_1$ and $\mu(S_1 \cap P(C_{\mathrm{light}}, Q_{01}(k))) = \frac{p}{2} - r_1$. Perform the exact mirror selection in $Q_{10}(k)$, yielding an upward-closed set $S_2 := Q_{10}(k) \setminus B_2^*$ with $\mu(S_2) = \frac{1}{4} - b_2 - r_2$ and $\mu(S_2 \cap S(C_{\mathrm{light}}, Q_{10}(k))) = \frac{p}{2} - r_2$ for some $r_2 \in [0, p/2]$.

  For every future length $\ell > k$, define the protected set
  $$
  W(\ell) := \big\{ w \in Q_{00}(\ell) : w_{1..k} \in S_1 \text{ and } w_{\ell - k + 1..\ell} \in S_2 \big\}.
  $$
  Under $Q_{00}(\ell) \cong \{0,1\}^{\ell - 2}$, the event $w_{1..k} \in S_1$ requires $w_k = 1$ and $(w_2, \dots, w_{k-1}) \in S_1$ (upward-closed, conditional density $2\mu(S_1)$ inside $Q_{00}(\ell)$ since bit $\ell$ is outside $\{1,\dots,k\}$), and the event $w_{\ell - k + 1..\ell} \in S_2$ requires $w_{\ell - k + 1} = 1$ and $(w_{\ell - k + 2}, \dots, w_{\ell - 1}) \in S_2$ (upward-closed, conditional density $2\mu(S_2)$ inside $Q_{00}(\ell)$ since bit $1$ is outside $\{\ell - k + 1, \dots, \ell\}$). Both events are well-defined on $\{2, \dots, \ell - 1\}$ for every $\ell \ge k + 1$ (including $\ell = k + 1$, where $2 < k < k + 1$). By the Harris–Kleitman inequality on $\{0,1\}^{\ell - 2}$,
  $$
  \mu(W(\ell)) \ge \frac{1}{4}\big(2\mu(S_1)\big)\big(2\mu(S_2)\big) = \left(\frac{1}{4} - b_1 - r_1\right)\left(\frac{1}{4} - b_2 - r_2\right).
  $$
  No length-$k$ word in $Q_{00}(k)$ can be a prefix ($w_k = 1$) or suffix ($w_{\ell - k + 1} = 1$) of $w \in W(\ell)$; no overflow word in $B_1^* \subset Q_{01}(k)$ can be a prefix ($w_{1..k} \in S_1$) or suffix ($w_\ell = 0$); and no overflow word in $B_2^* \subset Q_{10}(k)$ can be a prefix ($w_1 = 0$) or suffix ($w_{\ell - k + 1..\ell} \in S_2$). The only remaining blockers of $W(\ell)$ are prefixes of $C_{\mathrm{light}}$ landing in $S_1 \cap P(C_{\mathrm{light}}, Q_{01}(k))$ (whose extension to $Q_{00}(\ell)$ fixes $w_\ell = 0$, giving density $\le \frac{1}{2}(\frac{p}{2} - r_1) = \frac{p}{4} - \frac{r_1}{2}$) and suffixes of $C_{\mathrm{light}}$ landing in $S_2 \cap S(C_{\mathrm{light}}, Q_{10}(k))$ (density $\le \frac{p}{4} - \frac{r_2}{2}$). Therefore the unblocked density in $Q_{00}(\ell)$ is at least
  $$
  F(r_1, r_2) := \left(\frac{1}{4} - b_1 - r_1\right)\left(\frac{1}{4} - b_2 - r_2\right) - \left(\frac{p}{4} - \frac{r_1}{2}\right) - \left(\frac{p}{4} - \frac{r_2}{2}\right).
  $$
  On $[0, p/2]^2$, both partial derivatives are strictly positive: $\frac{\partial F}{\partial r_1} = \frac{1}{4} + b_2 + r_2 > 0$ and $\frac{\partial F}{\partial r_2} = \frac{1}{4} + b_1 + r_1 > 0$. Thus $F(r_1, r_2) \ge F(0, 0)$ identically, proving Claim 2! Plugging in $\beta < \frac{1}{8} + 2g$, $|b_1 - b_2| \le \tau = \frac{1}{512}$, and $p < \frac{35}{512}$ gives
  $$
  F(0, 0) > \left(\frac{3}{16} - g\right)^2 - \frac{\tau^2}{4} - \frac{35}{1024}
  = \frac{1}{1024} - \frac{3}{8}g + g^2 - 2^{-20} > 9.72 \times 10^{-4} > g.
  $$
  Applying the Greedy Stopping Rule in $Q_{00}$ (from starting weight $x \ge 1/4$, with $b_1, b_2 \le 1/4$ already placed at length $k < m^*$) reaches $x_1 \in [P, 1/2)$ or exhausts the profile, and (1) completes all remaining words up to $K_{\max}$. $\square$

## Verification

Run `python3 attempts/fix-free-codes-three-quarters/code/verify_three_box_threshold.py` from the repository root. The script exits with status 0 and checks:
- **Part 1 (exact `Fraction` arithmetic):** All parameter bounds, Phase 1 slack ($+1/8192$), Phase 2/3 slack ($+3/1024$), $B_0$ overcount ($\ge 1/4096 = 28.4\,g$), $B_{\mathrm{res}}$ seed fit ($\theta + \tau = 5/1024 < 1/64$), small-$k$ ($k \le 8$) branch, Branch 1 overflow completion, and Branch 2 free density ($> 9.72 \times 10^{-4} = 113.3\,g$).
- **Part 2 (exhaustive string-level audit):** Verifies disjointness, exact densities, complete isolation of $B_{\mathrm{res}}$, and exact worst-case prefix/suffix blocking ratios across every single word in $B_0, B_1, B_2, B_{\mathrm{res}}$ at $k = 8, 9$ for all gaps $d = 1, 2, 3, 4, 5$.
- **Part 3 (concrete end-to-end Subcase 4b check):** Builds an actual fix-free code with $C_{\mathrm{light}}$ at length $9$, fills $Q_{00}(10)$ and splits overflow $\beta = 1/8$ between $Q_{01}(10)$ and $Q_{10}(10)$, and directly counts unblocked words in $W(\ell)$ at $\ell = 11, 12, 13$, confirming actual free density $\approx 0.0342$ exceeds the theoretical lower bound $7/512 \approx 0.0137$.

**Novelty check:** We read all eight prior repository attempts and checked Yekhanin (2004), Kukorelly–Zeger (2005), Khosravifard–Halabian–Gulliver (2010), Congero–Zeger (2023), and Gao–Shan (2026). Yekhanin's $5/8$ is the strongest published unrestricted constant, and `2026-12-03-codex-attack-fix-free.md` gave the first unrestricted binary improvement $5/8 + 2^{-24}$ via a 49-box grid. Our three-box bifix-free overcount termination and symmetric $Q_{01}/Q_{10}$ overflow splitting simplify the proof dramatically and improve the unrestricted surplus above $5/8$ by $72\times$ to $5/8 + 9 \cdot 2^{-21}$.

## Dead ends

1. **Upward-closed reserved box $011\dots 110$ with 2-bit anchor $B_0 = 00\dots 00$:** Initially appealing because $2$-bit borders give $\theta = 1/128$ and $\theta^2 = 2^{-14}$, this failed on a subtle monotonicity clash: in $Q_{00}(\ell)$, prefix blocking requires bit $w_k = 0$ (**downward**-closed), which clashes with an upward-closed seed $0111\dots 110$ at $\ell = k + 1$ (where $w_2 = 1$ collides with $w_{\ell - k + 1} = 0$). Flipping the bit labels so $B_{\mathrm{res}} = 000\dots 000$ is downward-closed resolved the clash completely and unexpectedly yielded a **bifix-free** anchor $B_0 = 0111\dots 1110$ with zero gap-$1,2,3$ self-blocking.
2. **2-bit anchor $B_0 = 01\dots 10$ ($c = 1/16$) or 3-bit anchor $B_0 = 011\dots 110$ ($c = 1/64$):** With $c = 1/16$, Phases 1–3 require total light mass $p_{\mathrm{tot}} \approx 0.164$, exceeding the $p < 9/128$ ceiling of Claim 2's symmetric overflow split; with $c = 1/64$, $X_0 \approx 1/16$ leaves too little room under $p < 9/128$ for $B_1 \cup B_2$ to create positive overcount at $\theta > 3/1024$. Pushing $g$ toward $1/1000$ or approaching $3/4$ unconditionally will require breaking the $p < 9/128$ overflow barrier (or bypassing single-quadrant $Q_{00}$ completion entirely).

## References

- Earlier attempts `2026-11-30-gemini-4-neon-threshold-and-search.md`, `2026-12-02-codex-open-codes.md`, `2026-12-02-codex-scheduled.md`, `2026-12-03-codex-wave-fix-free.md`, `2026-12-03-codex-attack-fix-free.md`, `2026-12-03-codex-next-fix-free.md`, `2026-12-04-codex-scheduled.md`, and `2026-12-05-codex-scheduled.md`.
- R. Ahlswede, B. Balkenhol, and L. Khachatrian, "Some properties of fix-free codes," *Proc. 1st INTAS Int. Sem. Coding Theory and Combinatorics*, pp. 20–33, 1996.
- S. Yekhanin, "Improved upper bound for the redundancy of fix-free codes," *IEEE Trans. Inf. Theory* **50**(11), 2815–2818, 2004.
- Z. Kukorelly and K. Zeger, "Sufficient conditions for existence of binary fix-free codes," *IEEE Trans. Inf. Theory* **51**(10), 3433–3444, 2005.
- S. Congero and K. Zeger, "The 3/4 conjecture for fix-free codes with at most three distinct codeword lengths," *IEEE Trans. Inf. Theory* **69**(3), 1452–1485, 2023.
- W. Gao and Z. Shan, "The 3/4 conjecture for $q$-ary fix-free codes with at most three distinct codeword lengths," arXiv:2609.18237, 2026.
