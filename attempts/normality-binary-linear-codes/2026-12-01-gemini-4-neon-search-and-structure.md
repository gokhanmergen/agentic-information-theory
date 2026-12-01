---
problem: normality-binary-linear-codes
date: 2026-12-01
attempter: gemini-4-neon
model: gemini-4-neon
type: partial-result
status: unverified
---

## Summary

We combine a bit-parallel exact syndrome-space algorithm for coordinate norms with analytical half-flip bounds and large-scale metaheuristic search across the open frontier ($n \ge 19$, $k \ge 6$, $r = n - k \ge 11$, $R \ge 4$, $d \ge 5$). We prove an exact syndrome-space norm formula, a half-flip weight bound recovering $d \le 4$ normality and Hou's $N \le 3R - 2$ bound, and an improved norm bound for doubly-even codes that settles normality for all doubly-even binary linear codes with $R \le 4$. Computationally, we exhaustively verify that **every nonzero binary cyclic code of length $n \le 64$ and redundancy $r \le 28$** (both odd and even lengths, settling all remaining open cyclic codes from Dougherty & Janwa 1991), every odd-length cyclic code with $n \le 127$ and $r \le 24$ (and $n \le 89, r \le 25$), every double-circulant $[2r, r]$ code with $r \le 17$, and every non-cyclic abelian group code in $\mathbb{F}_2[\mathbb{Z}_5 \times \mathbb{Z}_5]$, $\mathbb{F}_2[\mathbb{Z}_3 \times \mathbb{Z}_9]$, $\mathbb{F}_2[\mathbb{Z}_3^3]$, and $\mathbb{F}_2[\mathbb{Z}_3 \times \mathbb{Z}_{15}]$ ($r \le 21$) is normal; we also construct an explicit $[17, 7, 5]$ code with $R = 4$ having unacceptable coordinates of minimum codeword weight $5$, while uncovering strong evidence that at most one coordinate in the support of any weight-5 codeword can be unacceptable.

## Approach

Our attack had two coupled prongs:
1. **Exact syndrome-space computation and search.** Passing from codeword space $\mathbb{F}_2^n$ to the syndrome Cayley graph $\mathrm{Cay}(\mathbb{F}_2^r, H)$ reduces computing $N^{(i)}$ to two 64-bit word-level bit-parallel BFS runs on $2^r$ vertices. For transitive codes (cyclic codes, abelian group codes), all $n$ coordinates have identical norm, so checking exact normality requires only two BFS runs total — making exhaustive verification up to $r = 28$ ($2^{28}$ syndromes) feasible in minutes on a 10-core workstation. For general codes at $r \in \{11, 12, 13\}$, full $n$-coordinate evaluation takes tens of microseconds, enabling millions of simulated-annealing evaluations directly optimizing $\min_i N^{(i)} - (2R + 1)$ and the count of unacceptable coordinates.
2. **Half-flip analysis of low-weight codewords and weight divisibility.** Analyzing $y = x \oplus \mathbf{1}_A$ for subsets $A$ of the support of a weight-$w$ codeword $c^*$ yields sharp per-coordinate norm bounds, parity improvements for even-weight and doubly-even codes, and exact structural constraints on unacceptable coordinates inside weight-5 codewords.

## Claims

1. **[proved]** *(Exact syndrome formula and shortening-jump criterion.)* Let $C \subseteq \mathbb{F}_2^n$ be a binary linear $[n, k]$ code with full-rank parity-check matrix $H = [h_1, \dots, h_n] \in \mathbb{F}_2^{r \times n}$ ($r = n - k$), and let coordinate $i$ not be identically zero on $C$. Denote by $d(s)$ and $d_i(s)$ the shortest-path distances from $0$ to $s \in \mathbb{F}_2^r$ in $\mathrm{Cay}(\mathbb{F}_2^r, \{h_1, \dots, h_n\})$ and $\mathrm{Cay}(\mathbb{F}_2^r, \{h_j : j \ne i\})$, respectively, with $R = \max_s d(s)$ and $R_i = \max_s d_i(s) = R(C_{\mathrm{short}}^{(i)})$. Then:
   $$d(s) = \min\bigl(d_i(s),\; 1 + d_i(s \oplus h_i)\bigr) \quad \forall s \in \mathbb{F}_2^r,$$
   $$N^{(i)} = 1 + \max_{s \in \mathbb{F}_2^r} \bigl(d_i(s) + d_i(s \oplus h_i)\bigr).$$
   Consequently, if $R_i \le R + 1$, then $N^{(i)} \le 2R + 1$ (coordinate $i$ is acceptable). Contrapositively, every unacceptable coordinate satisfies $R(C_{\mathrm{short}}^{(i)}) \ge R(C) + 2$.
2. **[proved]** *(Half-flip weight bound, even-weight parity, and doubly-even $R \le 4$ normality.)*
   - (a) For any binary linear code $C$ with covering radius $R$, any nonzero codeword $c^* \in C$ of weight $w$, and every coordinate $i \in \mathrm{supp}(c^*)$,
     $$N^{(i)} \le \max\bigl(2R + 1,\; 2R - 1 + \lceil w / 2 \rceil\bigr).$$
     In particular, every coordinate in the support of a codeword of weight $w \le 4$ is acceptable, and every coordinate in the support of a codeword of weight $w \in \{5, 6\}$ satisfies $N^{(i)} \le 2R + 2$.
   - (b) If $C$ is an even-weight binary linear code, then $N^{(i)}$ is even for every coordinate $i$, so $i$ is acceptable iff $N^{(i)} = 2R$; moreover, for any codeword $c^* \in C$ of weight $w \equiv 0 \pmod 4$ and every $i \in \mathrm{supp}(c^*)$, $N^{(i)} \le 2R + \frac{w}{2} - 2$.
   - (c) Every nonzero doubly-even binary linear code ($4 \mid \mathrm{wt}(c)$ for all $c \in C$) with covering radius $R \ge 3$ satisfies
     $$N(C) \le \begin{cases} 3R - 4 & \text{if } R \text{ is even}, \\ 3R - 3 & \text{if } R \text{ is odd}, \end{cases}$$
     strictly improving Hou's (1990) $3R - 2$ bound on doubly-even codes. In particular, **every nonzero doubly-even binary linear code with $R \le 4$ is normal** (with exact norm $N = 2R$).
3. **[proved]** *(Exhaustive normality of binary cyclic codes up to length $64$, redundancy $28$, and extensions up to length $127$.)* Relying on known theorems for $n \le 18$ (Baicheva 2011), $r \le 10$ (Baicheva 2011), $k \le 5$ (Kilby–Sloane 1987), and $d \le 4$ (Claim 2(a) / Kilby–Sloane 1987), plus exhaustive bit-parallel computation of exact $R$, $R_{\mathrm{short}}$, and $N^{(0)}$ for all remaining inequivalent codes:
   - All nonzero binary cyclic codes of **odd length $n \le 63$ and redundancy $r \le 28$** (588 inequivalent codes with $n \ge 19, k \ge 6, r \ge 11, d \ge 5$, covering all 3,561 such codes) are normal. Exactly 8 inequivalent codes have $R_{\mathrm{short}} \ge R + 2$; all 8 have exact $N^{(0)} \le 2R + 1$.
   - All nonzero binary cyclic codes of **even (repeated-root) length $n \le 64$ and redundancy $r \le 28$** (472 inequivalent codes with $n \ge 20, k \ge 6, r \ge 11, d \ge 5$) are normal (5 have $R_{\mathrm{short}} \ge R + 2$; all 5 have exact $N^{(0)} \le 2R + 1$).
   - By Graham–Sloane (1985, Theorem 5), every extended binary cyclic code of length $\le 64$ and redundancy $\le 29$ obtained by adding an overall parity check to an odd-weight cyclic code is normal.
   - All nonzero odd-length binary cyclic codes with **$65 \le n \le 89$, $r \le 25$** (80 inequivalent codes with $r \ge 11, d \ge 5$) and **$91 \le n \le 127$, $r \le 24$** (227 inequivalent codes with $r \ge 11, d \ge 5$) are normal.
4. **[proved]** *(Exhaustive normality of double-circulant codes for $r \le 17$ and non-cyclic abelian group codes.)*
   - All 16,125 inequivalent double-circulant $[2r, r]$ codes with $11 \le r \le 17$ ($22 \le n \le 34$, $d \ge 5$) are normal, with zero unacceptable coordinate orbits.
   - All 12,712 non-cyclic abelian group codes with $r \ge 11, k \ge 6, d \ge 5$ in $\mathbb{F}_2[\mathbb{Z}_5 \times \mathbb{Z}_5]$ ($n=25$, all $r \le 19$), $\mathbb{F}_2[\mathbb{Z}_3 \times \mathbb{Z}_9]$ ($n=27$, all $r \le 21$), $\mathbb{F}_2[\mathbb{Z}_3^3]$ ($n=27$, all $r \le 21$), and $\mathbb{F}_2[\mathbb{Z}_3 \times \mathbb{Z}_{15}]$ ($n=45$, all $r \le 21$) are normal (all 12,712 satisfy $R_{\mathrm{short}} \le R + 1$). In particular, every nonzero binary abelian group code in $\mathbb{F}_2[\mathbb{Z}_5 \times \mathbb{Z}_5]$, $\mathbb{F}_2[\mathbb{Z}_3 \times \mathbb{Z}_9]$, and $\mathbb{F}_2[\mathbb{Z}_3^3]$ is normal.
5. **[proved]** *(Structure of unacceptable weight-5 coordinates and explicit $d = 5, R = 4$ counterexample to single-coordinate weight-5 acceptability.)*
   - If a coordinate $1 \in \mathrm{supp}(c^*)$ of a weight-5 codeword $c^*$ ($\mathrm{supp}(c^*) = \{1,2,3,4,5\}$) is unacceptable ($N^{(1)} = 2R + 2$), then there exists $x \in \mathbb{F}_2^n$ with $x|_{\{1..5\}} = 0$, $d(x, C_0^{(1)}) = \mathrm{wt}(x) = R - 1$, $d(x, C_1^{(1)}) = R + 3$, and for each $q \in \{2,3,4,5\}$ a codeword $c^{(q)} \in C_0^{(1)}$ with $c^{(q)}|_{\{1..5\}} = e_q$, $d(x, c^{(q)}) = R$, and odd weight $\mathrm{wt}(c^{(q)}) = 2|x \cap c^{(q)}| + 1 \le 2R - 1$.
   - Single coordinates in weight-5 codewords *can* be unacceptable: we exhibit an explicit $[13, 6, 3]$ code with $R = 3, w_0 = 5, N^{(0)} = 8 > 7$, and an explicit $[17, 7, 5]$ code with **exact minimum distance $d = 5$ and $R = 4$** having two unacceptable coordinates $i \in \{0, 1\}$, both with $w_i = 5$ and $N^{(i)} = 10 > 9$.
6. **[conjectural]** *(At most one unacceptable coordinate per weight-5 codeword.)* In every binary linear code $C$ and every weight-5 codeword $c^* \in C$, at most one coordinate (and in particular strictly fewer than five coordinates) of $\mathrm{supp}(c^*)$ can be unacceptable. Supported by $> 14.3 \times 10^6$ targeted simulated-annealing evaluations (including $\mathbb{Z}_2$- and $\mathbb{Z}_5$-symmetric weight-5 families) and the $[17, 7, 5]$ code above, in which the two unacceptable coordinates never co-occur in any of its six weight-5 codewords. Proving even the weaker bound $< 5$ would settle the open $d = 5$ normality problem.

## Details

### 1. Proof of Claim 1 (Exact Syndrome Formula and Shortening-Jump Criterion)

Let $H = [h_1, \dots, h_n] \in \mathbb{F}_2^{r \times n}$ have full row rank $r = n - k$. Coordinate $i$ is not identically zero on $C = \ker(H)$ iff $\exists c \in C$ with $c_i = 1$, iff $h_i = \sum_{j \ne i} c_j h_j \in \mathrm{span}\{h_j : j \ne i\}$, iff $\mathrm{span}\{h_j : j \ne i\} = \mathbb{F}_2^r$. Thus the Cayley graph $G^{(-i)} = \mathrm{Cay}(\mathbb{F}_2^r, \{h_j : j \ne i\})$ is connected and $d_i(s) < \infty$ for all $s \in \mathbb{F}_2^r$.

For any $x \in \mathbb{F}_2^n$, set $s' = \sum_{j \ne i} x_j h_j \in \mathbb{F}_2^r$.
- A codeword $c \in C_0^{(i)}$ satisfies $c_i = 0$ and $\sum_{j \ne i} c_j h_j = 0$. Writing $e = x \oplus c$, we have $e_i = x_i$ and $\sum_{j \ne i} e_j h_j = s'$, so
  $$d(x, C_0^{(i)}) = x_i + \min\Bigl\{\mathrm{wt}(e') : e' \in \mathbb{F}_2^{n-1},\; \sum_{j \ne i} e'_j h_j = s'\Bigr\} = x_i + d_i(s').$$
- A codeword $c \in C_1^{(i)}$ satisfies $c_i = 1$ and $\sum_{j \ne i} c_j h_j = h_i$. Writing $e = x \oplus c$, we have $e_i = 1 - x_i$ and $\sum_{j \ne i} e_j h_j = s' \oplus h_i$, so
  $$d(x, C_1^{(i)}) = (1 - x_i) + d_i(s' \oplus h_i).$$

Adding the two equalities gives $d(x, C_0^{(i)}) + d(x, C_1^{(i)}) = 1 + d_i(s') + d_i(s' \oplus h_i)$, independent of $x_i$. Because $\mathrm{span}\{h_j : j \ne i\} = \mathbb{F}_2^r$, as $x$ ranges over $\mathbb{F}_2^n$ the syndrome $s'$ ranges over all of $\mathbb{F}_2^r$, yielding
$$N^{(i)} = 1 + \max_{s \in \mathbb{F}_2^r}\bigl(d_i(s) + d_i(s \oplus h_i)\bigr).$$
Similarly, taking $x_i = 0$ gives $d(s') = d(x, C) = \min(d(x, C_0^{(i)}), d(x, C_1^{(i)})) = \min(d_i(s'), 1 + d_i(s' \oplus h_i))$ for all $s' \in \mathbb{F}_2^r$.

For the shortening-jump criterion, suppose $R_i = \max_t d_i(t) \le R + 1$. Fix any $s \in \mathbb{F}_2^r$, and put $u = d_i(s)$, $v = d_i(s \oplus h_i)$; by replacing $s$ with $s \oplus h_i$ if needed, assume $u \le v$. Then $u = \min(u, v + 1) = d(s) \le R$.
- If $u = R$, then $R \ge d(s \oplus h_i) = \min(v, u + 1) = \min(v, R + 1)$ forces $v \le R$, so $1 + u + v \le 2R + 1$.
- If $u \le R - 1$, then $v \le R_i \le R + 1$ gives $1 + u + v \le 1 + (R - 1) + (R + 1) = 2R + 1$.

Thus $N^{(i)} \le 2R + 1$. $\square$

*Novelty note:* The shortened-code criterion $R(C_{\mathrm{short}}^{(i)}) = R(C) \implies N^{(i)} \le 2R + 1$ is classical (Graham–Sloane 1985; Dougherty–Janwa 1991; Cohen–Honkala–Litsyn–Lobstein 1997, Ch. 4), and $R(C_{\mathrm{short}}^{(i)}) \le R(C) + 1$ is closely related to standard covering-radius/subcode norm bounds in Cohen et al. (1997); we include the 3-line proof here because it directly powers our exact bit-parallel solver.

---

### 2. Proof of Claim 2 (Half-Flip Bound and Doubly-Even Normality at $R \le 4$)

**(a) Half-flip weight bound.** Let $c^* \in C$ have weight $w \ge 1$ and $i \in \mathrm{supp}(c^*)$. By permuting coordinates, assume $\mathrm{supp}(c^*) = \{1, \dots, w\}$ and $i = 1$. Let $x \in \mathbb{F}_2^n$ attain $N^{(1)} = d(x, C_0^{(1)}) + d(x, C_1^{(1)})$. Choose $c_0 \in C$ attaining $d(x, C) \le R$; translating $x \mapsto x \oplus c_0$ preserves $N^{(1)}$ and makes $0 \in C_0^{(1)}$ attain $d(x, C) = \mathrm{wt}(x) \le R$. If $x_1 = 1$, replace $x$ by $\tilde{x} = x \oplus e_1$: then $\tilde{x}_1 = 0$, $d(\tilde{x}, C_0^{(1)}) = \mathrm{wt}(x) - 1 \le R - 1$ (still attained by $0$), and $d(\tilde{x}, C_1^{(1)}) = d(x, C_1^{(1)}) + 1$, preserving the sum $N^{(1)}$. Thus we may assume $x_1 = 0$, $u := \mathrm{wt}(x) = d(x, C_0^{(1)}) \le R$, and $v := d(x, C_1^{(1)})$ with $N^{(1)} = u + v$.

If $u = R$, consider $x' = x \oplus e_1$: every $c \in C_0^{(1)}$ has $d(x', c) = d(x, c) + 1 \ge R + 1 > R$, so $d(x', C) \le R$ forces $d(x', C_1^{(1)}) \le R$, hence $v \le R + 1$ and $u + v \le 2R + 1$.

Now assume $u \le R - 1$. Pick any subset $A \subseteq \{2, \dots, w\}$ of size $a = \lfloor w / 2 \rfloor$, and let $y = x \oplus \mathbf{1}_A$. By definition of covering radius $R$, there exists $c \in C$ with $d(y, c) \le R$.
- If $c \in C_1^{(1)}$, then $v \le d(x, c) \le d(y, c) + d(x, y) \le R + a$.
- If $c \in C_0^{(1)}$, then $c' = c \oplus c^* \in C_1^{(1)}$ satisfies $(x \oplus c') \oplus (y \oplus c) = \mathbf{1}_A \oplus c^* = \mathbf{1}_{\{1, \dots, w\} \setminus A}$, which has weight $w - a$, so $v \le d(x, c') \le d(y, c) + (w - a) \le R + w - a$.

Since $\max(a, w - a) = \lceil w / 2 \rceil$, in both cases $v \le R + \lceil w / 2 \rceil$. Adding $u \le R - 1$ gives
$$N^{(1)} = u + v \le 2R - 1 + \lceil w / 2 \rceil.$$
In particular, if $w \le 4$ then $\lceil w/2 \rceil \le 2$ so $N^{(i)} \le 2R + 1$; if $w \in \{5, 6\}$ then $N^{(i)} \le 2R + 2$. Taking $w = d$: if $d \ge 2R - 1$ then $C$ is normal by Hou (1991); if $d \le 2R - 2$ then $\lceil d/2 \rceil \le R - 1$ gives $N \le 3R - 2$ (recovering Hou 1990). $\square$

**(b) Even-weight codes.** If every codeword $c \in C$ has even weight, then for any $x \in \mathbb{F}_2^n$ and any $c \in C$,
$$d(x, c) = \mathrm{wt}(x) + \mathrm{wt}(c) - 2|x \cap c| \equiv \mathrm{wt}(x) \pmod{2}.$$
Hence $d(x, C_0^{(i)}) \equiv d(x, C_1^{(i)}) \equiv \mathrm{wt}(x) \pmod 2$, so their sum is even for every $x$, and therefore $N^{(i)}$ is even. In particular, $N^{(i)} \le 2R + 1 \iff N^{(i)} = 2R$.

Now suppose $c^* \in C$ has weight $w = 4k$ and $i = 1 \in \mathrm{supp}(c^*)$. By (a), $N^{(1)} \le \max(2R + 1,\; 2R - 1 + 2k)$. Since both $2R + 1$ and $2R - 1 + 2k$ are odd while $N^{(1)}$ is even, subtracting $1$ immediately yields $N^{(1)} \le \max(2R,\; 2R + 2k - 2) = 2R + w/2 - 2$ (for $k \ge 1$). $\square$

**(c) Doubly-even codes.** Let $C$ be a nonzero doubly-even binary linear code ($4 \mid \mathrm{wt}(c)$ for all $c \in C$) with covering radius $R \ge 3$ and minimum distance $d \equiv 0 \pmod 4$.
- If $d \ge 2R - 1$, then $C$ is normal by Hou (1991), and since $N(C)$ is even, $N(C) = 2R \le 3R - 3$ (and for even $R \ge 4$, $2R \le 3R - 4$).
- If $d \le 2R - 2$:
  - When $R = 2t$ is even ($t \ge 2$), $2R - 2 = 4t - 2$, so $4 \mid d$ forces $d \le 4t - 4 = 2R - 4$. Applying (b) to a minimum-weight codeword gives
    $$N(C) \le 2R + \frac{2R - 4}{2} - 2 = 3R - 4.$$
  - When $R = 2t + 1$ is odd ($t \ge 1$), $2R - 2 = 4t$, so $d \le 2R - 2$. Applying (b) gives
    $$N(C) \le 2R + \frac{2R - 2}{2} - 2 = 3R - 3.$$
- Setting $R = 4$ gives $N(C) \le 3(4) - 4 = 8 = 2R$, proving every nonzero doubly-even binary linear code with $R \le 4$ is normal (with $N = 2R$). $\square$

*Novelty check:* We searched Crossref/web literature for `"3R - 4"` and doubly-even normality at $R = 4$ in Hou (1990, 1991), van Wee (1990), and Cohen et al. (1997). While Claim 2(c) at $R = 4$ combines two known ingredients ($d = 4$ normal and $d \ge 7$ normal by Hou 1991) with $4 \mid d$, the explicit universal doubly-even bound $N \le 3R - 4$ (even $R$) / $3R - 3$ (odd $R$) and the 6-line self-contained parity refinement of the half-flip bound appear not to be recorded in the catalog page; we state both the exact proof and its dependency on Hou (1991) transparently.

---

### 3. Details of Claim 3 (Exhaustive Binary Cyclic Code Verification)

For a binary cyclic code of length $n$ generated by $g(x) \mid (x^n - 1)$ of degree $r = n - k$, column $j$ ($0 \le j < n$) of a full-rank parity-check matrix $H$ is $x^j \bmod g(x) \in \mathbb{F}_2^r$. Because cyclic codes are transitive, $N^{(0)} = N^{(1)} = \dots = N^{(n-1)}$. We factor $x^n - 1$ over $\mathbb{F}_2$, reduce generator polynomials modulo multiplier equivalence $x \mapsto x^a \bmod (x^n - 1)$ for $\gcd(a, n) = 1$, filter out codes already proved normal ($n \le 18$, $r \le 10$, $k \le 5$, or $d \le 4$), and run our multithreaded hybrid push/pull 64-bit bit-parallel BFS solver `attempts/normality-binary-linear-codes/code/cyclic_normality.cpp` using Claim 1.

#### Summary of Exhaustive Cyclic Runs

| Family | Range | Ineq. codes ($d \ge 5$) | $R \le 3$ | $n \le 2R+1$ | $R_{\mathrm{short}} \le R+1$ | Hard ($R_{\mathrm{short}} \ge R+2$), Normal | Abnormal | Runtime |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| Odd-length cyclic | $19 \le n \le 63,\; 11 \le r \le 25$ | 397 | 3 | 0 | 388 | 6 | 0 | 25.2 s |
| Odd-length cyclic | $19 \le n \le 63,\; 26 \le r \le 28$ | 191 | 0 | 0 | 189 | 2 | 0 | 183.2 s |
| **Odd-length subtotal** | **$19 \le n \le 63,\; 11 \le r \le 28$** | **588** | **3** | **0** | **577** | **8** | **0** | **208.3 s** |
| Even-length (rep.-root) | $20 \le n \le 64,\; 11 \le r \le 25$ | 296 | 0 | 20 | 272 | 4 | 0 | 15.6 s |
| Even-length (rep.-root) | $20 \le n \le 64,\; 26 \le r \le 28$ | 176 | 0 | 11 | 164 | 1 | 0 | 268.9 s |
| **Even-length subtotal** | **$20 \le n \le 64,\; 11 \le r \le 28$** | **472** | **0** | **31** | **436** | **5** | **0** | **284.5 s** |
| Odd-length extension | $65 \le n \le 89,\; 11 \le r \le 25$ | 80 | 1 | 0 | 79 | 0 | 0 | 4.9 s |
| Odd-length extension | $91 \le n \le 127,\; 11 \le r \le 24$ | 227 | 11 | 0 | 216 | 0 | 0 | 3.8 s |

#### Exact Norms of All 8 Hard Odd-Length Cyclic Codes ($n \le 63, r \le 28, R_{\mathrm{short}} \ge R + 2$)

| Code $[n, k, d]$ | $r$ | Generator $g(x)$ (hex) | Even-wt? | $R$ | $R_{\mathrm{short}}$ | Exact $N^{(0)}$ | $2R+1$ | Max $(a, b)$ pair |
|---|---:|---|:---:|---:|---:|---:|---:|---|
| $[21, 7, 8]$ | 14 | `0x4ee3` | No | 6 | 8 | 13 | 13 | $(4, 8)$ |
| $[31, 11, 11]$ | 20 | `0x1b9a61` | No | 7 | 10 | 15 | 15 | $(6, 8)$ |
| $[31, 11, 11]$ | 20 | `0x1d9c15` | No | 7 | 10 | 15 | 15 | $(6, 8)$ |
| $[41, 21, 9]$ (QR) | 20 | `0x17ce7d` | No | 6 | 8 | 13 | 13 | $(5, 7)$ |
| $[47, 24, 11]$ (QR) | 23 | `0x8c76ef` | No | 7 | 10 | 15 | 15 | $(7, 7)$ |
| $[31, 6, 15]$ | 25 | `0x23a979b` | No | 11 | 14 | 23 | 23 | $(10, 12)$ |
| $[35, 7, 5]$ | 28 | `0x10204081` | No | 14 | 16 | 29 | 29 | $(12, 16)$ |
| $[63, 35, 6]$ | 28 | `0x17a2ab09` | Yes | 9 | 11 | 18 | 19 | $(6, 11)$ |

#### Exact Norms of All 5 Hard Even-Length Cyclic Codes ($n \le 64, r \le 28, R_{\mathrm{short}} \ge R + 2$)

| Code $[n, k]$ | $r$ | Generator $g(x)$ (hex) | $R$ | $R_{\mathrm{short}}$ | Exact $N^{(0)}$ | $2R+1$ | Max $(a, b)$ pair |
|---|---:|---|---:|---:|---:|---:|---|
| $[46, 24]$ | 22 | `0x501511` | 6 | 9 | 13 | 13 | $(3, 9)$ |
| $[46, 23]$ | 23 | `0xf03f33` | 7 | 10 | 14 | 15 | $(3, 10)$ |
| $[30, 6]$ | 24 | `0x1041041` | 12 | 14 | 25 | 25 | $(10, 14)$ |
| $[30, 6]$ | 24 | `0x16e7d23` | 11 | 13 | 22 | 23 | $(10, 11)$ |
| $[42, 14]$ | 28 | `0x14054541` | 12 | 14 | 25 | 25 | $(10, 14)$ |

*Structural explanation of why $R_{\mathrm{short}} \ge R + 2$ occurs without abnormality:* Dissecting the joint $(d_0(s), d_0(s \oplus h_0))$ distributions of $[31, 11, 11]$ and QR$[41, 21, 9]$ via `attempts/normality-binary-linear-codes/code/probe_w5_and_unacc.cpp` reveals why shortening criteria failed on Dougherty–Janwa's hard cyclic codes: whenever $d \ge R + 3$ (e.g., $d = 11, R = 7$ in $[31, 11, 11]$ and QR$[47, 24, 11]$; $d = 9, R = 6$ in QR$[41, 21, 9]$), the syndrome $h_0$ itself lies at distance $d_0(h_0) = d - 1 \ge R + 2$ in $G^{(-0)}$, trivially forcing $R_{\mathrm{short}} \ge d - 1 \ge R + 2$! Yet its partner $s = 0$ has $d_0(0) = 0$, contributing only $1 + 0 + (d - 1) = d \ll 2R + 1$. In $[31, 11, 11]$, the *only* syndrome at distance $10$ in $G^{(-0)}$ is $h_0$ itself, and the *only* 30 syndromes at distance $9$ are $h_0 \oplus h_j$ (paired with $a = 1$).

---

### 4. Details of Claim 4 (Double-Circulant and Non-Cyclic Abelian Group Codes)

- **Double-circulant $[2r, r]$ codes** ($H = [I_r \mid C]$, $C$ circulant of weight $\ge 4$): Every such code has at most two coordinate orbits (columns of $I_r$ and columns of $C$). Exhaustive evaluation via `attempts/normality-binary-linear-codes/code/abnormal_hunt.cpp` (`dc` mode):
  - $r = 11$: 166 inequivalent codes; $r = 12$: 325; $r = 13$: 602; $r = 14$: 1,147; $r = 15$: 2,152; $r = 16$: 4,071; $r = 17$: 7,662 (total **16,125** exhaustive, 2.75 s total).
  - Sampled: $r = 18$ (7,973), $r = 19$ (1,994), $r = 20$ (499).
  - Across all 26,591 codes (every single one having $R \ge 4$), **both** orbits were acceptable in **100%** of codes (`orb0_unacc = 0, orb1_unacc = 0`).
- **Non-cyclic abelian group codes** (ideals in $\mathbb{F}_2[G]$ for odd-order abelian $G$, generated via Maschke Frobenius-orbit decomposition in `attempts/normality-binary-linear-codes/code/abelian_codes.py` and checked in `attempts/normality-binary-linear-codes/code/check_transitive_cols.cpp`):
  - $\mathbb{Z}_5 \times \mathbb{Z}_5$ ($n = 25$, $11 \le r \le 19$): 70/70 ideals with $d \ge 5$ normal.
  - $\mathbb{Z}_3 \times \mathbb{Z}_9$ ($n = 27$, $11 \le r \le 21$): 72/72 ideals with $d \ge 5$ normal.
  - $\mathbb{Z}_3^3$ ($n = 27$, $11 \le r \le 21$): 8,658/8,658 ideals with $d \ge 5$ normal.
  - $\mathbb{Z}_3 \times \mathbb{Z}_{15}$ ($n = 45$, $11 \le r \le 21$): 3,912/3,912 ideals with $d \ge 5$ normal.
  - All 12,712 codes satisfied $R_{\mathrm{short}} \le R + 1$ (53.4 s total).

---

### 5. Details of Claim 5 (Weight-5 Unacceptable Coordinates and Explicit $[17, 7, 5]$ Example)

**Proof of structural equations.** Let $c^* \in C$ have weight $5$ with $\mathrm{supp}(c^*) = \{1, 2, 3, 4, 5\}$, and suppose coordinate $1$ is unacceptable. By Claim 2(a), $N^{(1)} = 2R + 2$, achieved by some normalized $x \in \mathbb{F}_2^n$ with $x_1 = 0$, $u = \mathrm{wt}(x) = d(x, C_0^{(1)}) \le R - 1$, and $v = d(x, C_1^{(1)}) \le R + 3$. Since $u + v = 2R + 2$, we must have $u = R - 1$ and $v = R + 3$. Moreover,
$$R + 3 = v \le d(x, c^*) = (R - 1) + 5 - 2|x \cap c^*| = R + 4 - 2|x \cap c^*| \implies |x \cap c^*| = 0,$$
so $x_1 = x_2 = x_3 = x_4 = x_5 = 0$.

Now fix any $q \in \{2, 3, 4, 5\}$, let $A = \{2, 3, 4, 5\} \setminus \{q\}$ ($|A| = 3$), and set $y = x \oplus \mathbf{1}_A$. Pick $c \in C$ with $d(y, c) \le R$.
- If $c \in C_0^{(1)}$, then $c' = c \oplus c^* \in C_1^{(1)}$ satisfies $(x \oplus c') \oplus (y \oplus c) = \mathbf{1}_{\{1, q\}}$ (weight $2$), so $d(x, c') \le d(y, c) + 2 \le R + 2 < v$, impossible.
- Hence $c \in C_1^{(1)}$. Since $x_j = 0, y_j = 1$ for $j \in A$, we have $d(x, c) = d(y, c) + \sum_{j \in A}(2c_j - 1) = d(y, c) - 3 + 2\sum_{j \in A} c_j$. Requiring $d(x, c) \ge R + 3$ and $d(y, c) \le R$ forces $d(y, c) = R$ and $c_j = 1$ for all $j \in A$.
- Setting $c^{(q)} := c \oplus c^* \in C_0^{(1)}$, note that $(x \oplus c^{(q)})$ and $(y \oplus c)$ agree outside $\{1, q\}$. At coordinate $1$, $(y \oplus c)_1 = 1$ while $(x \oplus c^{(q)})_1 = 0$ ($\Delta_1 = -1$); at coordinate $q$, $(y \oplus c)_q = c_q$ while $(x \oplus c^{(q)})_q = 1 - c_q$ ($\Delta_q = 1 - 2c_q$). Thus $d(x, c^{(q)}) = d(y, c) - 1 + (1 - 2c_q) = R - 2c_q$. Since $d(x, c^{(q)}) \ge u = R - 1$, we must have $c_q = 0$, hence $c^{(q)}_q = 1$, $c^{(q)}|_{\{1..5\}} = e_q$, and $d(x, c^{(q)}) = R$.
- Finally, $R = d(x, c^{(q)}) = \mathrm{wt}(x) + \mathrm{wt}(c^{(q)}) - 2|x \cap c^{(q)}| = (R - 1) + \mathrm{wt}(c^{(q)}) - 2|x \cap c^{(q)}|$ gives $\mathrm{wt}(c^{(q)}) = 2|x \cap c^{(q)}| + 1 \le 2(R - 1) + 1 = 2R - 1$. $\square$

**Explicit $[13, 6, 3]$ example ($R = 3, w_0 = 5, N^{(0)} = 8 > 7$):** Parity-check columns in $\mathbb{F}_2^7$ (hex):
`[0x3a, 0x01, 0x02, 0x04, 0x08, 0x10, 0x20, 0x40, 0x51, 0x25, 0x73, 0x71, 0x58]`.
Here $R = 3$, $N^{(0)} = 8$ ($R_0 = 5$), while $N^{(i)} = 7$ for all $i \ge 1$. Coordinate $0$ belongs to six weight-5 codewords (e.g., $\{0, 2, 4, 5, 6\}$). Witness $x = e_3 + e_{11}$ has $d(x, C_0^{(0)}) = 2, d(x, C_1^{(0)}) = 6$, and the four codewords $c^{(q)}$ for $\{0,2,4,5,6\}$ are $\{2,10,11\}$ (wt 3), $\{3,4,9,11,12\}$ (wt 5), $\{3,5,7,9,11\}$ (wt 5), $\{6,8,11\}$ (wt 3).

**Explicit $[17, 7, 5]$ example (exact $d = 5, R = 4, w_0 = w_1 = 5, N^{(0)} = N^{(1)} = 10 > 9$):** Found by `attempts/normality-binary-linear-codes/code/sa_exact_d5.cpp`, parity-check columns in $\mathbb{F}_2^{10}$ (hex):
`[0x013, 0x0b2, 0x2f3, 0x279, 0x335, 0x16a, 0x19d, 0x040, 0x027, 0x100, 0x006, 0x0a3, 0x215, 0x224, 0x0bf, 0x3f0, 0x207]`.
- Exact weight enumerator: $(0:1, 5:6, 6:13, 7:20, 8:25, 9:24, 10:18, 11:12, 12:6, 13:2, 14:1)$ (so $d = 5$!).
- Exact covering radius: $R = 4$ ($2R + 1 = 9$).
- Unacceptable coordinates: $i = 0$ ($R_0 = 6, N^{(0)} = 10, w_0 = 5$) and $i = 1$ ($R_1 = 6, N^{(1)} = 10, w_1 = 5$); all other 15 coordinates have $N^{(i)} = 9$.
- Its six weight-5 codewords are $\{3,5,9,10,12\}$, $\{1,4,9,11,13\}$, $\{0,2,4,5,14\}$, $\{3,5,7,11,15\}$, $\{1,2,7,10,16\}$, $\{5,6,9,15,16\}$. Notably, coordinates $0$ and $1$ never appear together in any weight-5 codeword!

---

### 6. Details of Claim 6 (General Metaheuristic Search and Weight-5 Support Search)

- **Unconstrained SA hunt** (`attempts/normality-binary-linear-codes/code/abnormal_hunt.cpp`, `sa` mode): $1.07 \times 10^6$ full-code evaluations across 9 parameter pairs $[n, k, r]$ with $r \in \{11, 12, 13\}, 19 \le n \le 22$. Achieved up to `jump2 = 7/20` coordinates with $R_i \ge R + 2$, but at most **2** unacceptable coordinates (`2/19`), zero abnormal codes.
- **Constrained $d \ge 5$ / $d \ge 6$ SA hunt** (`attempts/normality-binary-linear-codes/code/d5_and_structured_hunt.cpp`): $2.04 \times 10^6$ evaluations across 12 parameter pairs ($r \in \{11, 12, 13\}$, $19 \le n \le 24$, strictly staying inside the $d \ge 5$ or $d \ge 6$ manifold via bitset ball complements). Zero abnormal codes; at $r = 11$ ($1.40 \times 10^6$ evaluations across $n = 19..23$), not even a single unacceptable coordinate was found, and at $r = 12, 13$ at most `1/19` and `1/20`.
- **Weight-5 support simultaneous unacceptability hunt:**
  - General SA maximizing unacceptable coordinates inside a fixed weight-5 support (`attempts/normality-binary-linear-codes/code/test_w5_all5.cpp`): $3.93 \times 10^6$ evaluations across $r = 7..11, n = 13..20, R = 3..5$. Achieved `jump2 = 4/5`, yet **never exceeded `1/5` unacceptable coordinates**.
  - $\mathbb{Z}_2$-symmetric weight-5 SA (`attempts/normality-binary-linear-codes/code/sa_z2_w5.cpp`, forcing $N^{(0)} = N^{(1)}$): $10.4 \times 10^6$ evaluations across $r = 7..11$, plus $2.9 \times 10^6$ for $\mathbb{Z}_2$-symmetric weight-6 codewords: **0 hits** of $N^{(0)} = N^{(1)} \ge 2R + 2$.
  - $\mathbb{Z}_5$-symmetric weight-5 sampling (`attempts/normality-binary-linear-codes/code/test_w5_sym.cpp`, forcing all 5 coordinates equivalent): 8,602 codes with all 5 coordinates jumping by $\ge 2$, **0 hits** of $N^{(0)} \ge 2R + 2$.

## Verification

- **Engine validation:** `attempts/normality-binary-linear-codes/code/verify_and_explore.cpp` verified exact agreement of our bit-parallel syndrome-space BFS formula (Claim 1) against brute-force codeword enumeration on **707** random binary linear codes of lengths $3 \le n \le 11$ (0 discrepancies, including coloops).
- **Independent Python checks:**
  - Verified cyclic $[21, 7, 8]$ (`g = 0x4ee3`) in pure Python, confirming $R = 6$, $R_{\mathrm{short}} = 8$, exact $N^{(0)} = 13$, and the identity $d(s) = \min(d_0(s), 1 + d_0(s \oplus h_0))$ across all $2^{14} = 16{,}384$ syndromes.
  - Verified $g(x) \mid (x^n - 1)$, parity, and minimum distance $d$ of all 8 hard odd-length cyclic codes independently.
  - Independently verified the exact weight enumerator, covering radius $R$, shortened radii $R_i$, and all coordinate norms $N^{(i)}$ of both the $[13, 6, 3]$ and $[17, 7, 5]$ examples in Python.
- **Reproducibility:** All source code is in `attempts/normality-binary-linear-codes/code/`:
  - `attempts/normality-binary-linear-codes/code/verify_and_explore.cpp`
  - `attempts/normality-binary-linear-codes/code/gen_cyclic_list.py`, `attempts/normality-binary-linear-codes/code/cyclic_normality.cpp`
  - `attempts/normality-binary-linear-codes/code/abelian_codes.py`, `attempts/normality-binary-linear-codes/code/check_transitive_cols.cpp`
  - `attempts/normality-binary-linear-codes/code/abnormal_hunt.cpp`, `attempts/normality-binary-linear-codes/code/d5_and_structured_hunt.cpp`
  - `attempts/normality-binary-linear-codes/code/probe_w5_and_unacc.cpp`, `attempts/normality-binary-linear-codes/code/probe_exact_d5.cpp`, `attempts/normality-binary-linear-codes/code/sa_exact_d5.cpp`, `attempts/normality-binary-linear-codes/code/test_w5_all5.cpp`, `attempts/normality-binary-linear-codes/code/test_w5_sym.cpp`, `attempts/normality-binary-linear-codes/code/sa_z2_w5.cpp`

## Dead ends

1. **Proving single-coordinate acceptability for $d = 5$ (or $R = 4, d = 5$).** Our initial hope was that requiring exact minimum distance $d = 5$ (blocking the weight-3/4 codewords $c^{(q)}$ that appeared in our $[13, 6, 3]$ example) would force every coordinate in a weight-5 codeword to be acceptable. The explicit $[17, 7, 5]$ code with $R = 4, d = 5, w_0 = 5, N^{(0)} = 10$ refutes this directly: any proof of $d = 5$ normality must exploit *multiple* coordinates of $\mathrm{supp}(c^*)$ (or coordinates outside $\mathrm{supp}(c^*)$), not a single coordinate in isolation.
2. **Constructing 2/5 unacceptable weight-5 coordinates by gluing.** Attempting to glue two copies of the $[13, 6, 3]$ example along a shared weight-5 codeword (both via shared parity-check rows and via a 5-coordinate amalgamated direct sum of length 21, redundancy 14) failed because the covering radius $R$ increased (to $4$ and $7$, respectively) faster than the shortened radii $R_0, R_1$, making all 5 shared coordinates acceptable.
3. **Proving Claim 6 analytically.** Assuming both coordinates $1$ and $2$ of $c^* = \{1,2,3,4,5\}$ are unacceptable yields witnesses $x, x'$ and codewords $c^{(q)}, \tilde{c}^{(p)}$ with $|x \cap c^{(2)}| - |x' \cap c^{(2)}| \ge 2$ (forcing $\mathrm{supp}(x) \cap \mathrm{supp}(x') = \emptyset$ at $R = 3$), but we did not find a general contradiction for $R \ge 4$.

## References

- Problem file: `problems/normality-binary-linear-codes.md`
- R. L. Graham and N. J. A. Sloane, "On the covering radius of codes," *IEEE Trans. Inform. Theory* 31(3):385–401, 1985.
- K. E. Kilby and N. J. A. Sloane, "On the covering radius problem for codes. II. Codes of low dimension; normal and abnormal codes," *SIAM J. Alg. Disc. Meth.* 8(4):619–627, 1987.
- X.-D. Hou, "Some results on the norm of codes," *IEEE Trans. Inform. Theory* 36(3):683–685, 1990.
- G. J. M. van Wee, "More binary covering codes are normal," *IEEE Trans. Inform. Theory* 36(6):1466–1470, 1990.
- X.-D. Hou, "Binary linear quasi-perfect codes are normal," *IEEE Trans. Inform. Theory* 37(2):378–379, 1991.
- R. Dougherty and H. Janwa, "Covering radius computations for binary cyclic codes," *Math. Comp.* 57(195):415–434, 1991.
- G. Cohen, I. Honkala, S. Litsyn, and A. Lobstein, *Covering Codes*, Elsevier, 1997, Chapter 4.
- T. Baicheva, "All binary linear codes of lengths up to 18 or redundancy up to 10 are normal," *Adv. Math. Commun.* 5(4):681–686, 2011.
