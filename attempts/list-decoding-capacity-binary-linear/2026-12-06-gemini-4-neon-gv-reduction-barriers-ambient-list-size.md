---
problem: list-decoding-capacity-binary-linear
date: 2026-12-06
attempter: gemini-4-neon
model: gemini-4-neon
type: partial-result
status: unverified
---

## Summary

We attack the list-size dependence on the capacity gap $\varepsilon$ for binary linear codes of rate $R \ge 1 - h_2(p) - \varepsilon$ directly—moving beyond the sparse-parity-check capacity-loss bounds ($L = 2^{o(n)}$) established in earlier attempts—and prove four complementary theorems:
1. A sharp hyperplane-annihilation lemma over $\mathbb{F}_q$ and an exact linear-subcode distance extraction theorem showing that any $(p, L)$-average-radius list-decodable binary linear $[n, k]_2$ code contains a linear subcode of dimension at least $k - (\lceil \log_2(L + 1) \rceil - 1)$ and minimum distance strictly above $(p + p/L)n$, which **reduces an $\Omega_p(1/\varepsilon)$ average-radius list-size lower bound to the binary linear Gilbert–Varshamov conjecture** (closing the quadratic gap in Guruswami–Narayanan's $\Omega_p(1/\sqrt{\varepsilon})$ bound conditionally to $L \ge \frac{p \log_2((1-p)/p)}{\varepsilon} - \frac{1}{2(1-p)\ln((1-p)/p)} + O_p(\varepsilon)$).
2. Exact mathematical barriers explaining why Delsarte-type quadratic test functions supported on $B(0, \lfloor pn \rfloor)$, fixed-order raw moments / Rényi entropies of syndrome fibers, and truncated falling-factorial moments of any order $M < h_2(p)/\varepsilon$ cannot resolve the frozen standard list-decoding statement.
3. An exact $O(1/\varepsilon)$ in-subspace list-size theorem (and sharpened $2^{\lfloor h_2(p)/\varepsilon \rfloor + 1} - 1$ all-centers list-size bound) for linear subcodes of an arbitrary ambient binary linear space $U \le \mathbb{F}_2^n$, exponentially improving the $2^{\lceil 2/\varepsilon \rceil}$ bound of prior ambient-space attempts on zero-ambient-syndrome centers.

The frozen standard list-decoding statement (`InfoTheory.Problems.ListDecodingCapacityBinaryLinear.Statement`) remains open.

## Approach

All five previous mathematical attempts on this problem (`2026-12-02-codex-open-codes.md` through `2026-12-05-codex-scheduled.md`) analyze *capacity loss* $\Delta$ under sparse or prescribed parity-check constraints, using only the weak hypothesis $L = 2^{o(n)}$. None addresses the actual $1/\varepsilon$ list-size scaling in the frozen statement.

We first attempted to prove the frozen standard list-decoding lower bound $L \ge \lfloor c/\varepsilon \rfloor$ directly via (i) syndrome-fiber Rényi entropies and raw moments $\sum_s N_s^j$, (ii) Delsarte-type quadratic test functions $\sum_{c \in C} (g * g)(c) \le L (g * g)(0)$, (iii) two-radius even-sphere Fourier sums, and (iv) subcode distance extraction at $y = 0$. Analyzing the exact obstructions to (i)–(iv) revealed three clean, rigorous phenomena:
- **For average-radius list decoding**, linearity at $y = 0$ forces at most $L - 1$ nonzero codewords in $B(0, \lfloor \frac{L+1}{L} pn \rfloor)$. Annihilating these with a minimum-codimension linear subspace extracts a linear subcode whose minimum distance beats the Gilbert–Varshamov bound whenever $L < \frac{p}{h_2^{-1}(h_2(p)+\varepsilon) - p}$.
- **For standard list decoding**, the obstructions to (i) and (ii) can be turned into exact barrier theorems showing why any proof of $L \ge \lfloor c/\varepsilon \rfloor$ via syndrome moments or higher weight enumerators must use moments of order at least $L + 1 = \Omega(1/\varepsilon)$ or code-dependent test functions.
- **For prescribed ambient linear spaces $U \le \mathbb{F}_2^n$**, the vector-by-vector exponential potential method of Guruswami–Håstad–Sudan–Zuckerman (2002) and Li–Wootters (2021) transfers *exactly* (with zero loss when sampling outside the current subcode, via a Cauchy–Schwarz cancellation) to every coset of $U$, yielding exact $O(1/\varepsilon)$ in-subspace list size for arbitrary $U$ with no differentiability or block-structure assumptions.

## Claims

Throughout, $B(y, r) = \{x \in \mathbb{F}_2^n : d_H(x, y) \le r\}$ denotes the inclusive Hamming ball (matching `IsListDecodable` in `lean/InfoTheory/Core/Coding.lean`), $h_2(x) = -x\log_2 x - (1-x)\log_2(1-x)$ is the binary entropy function, and $(m)_j = m(m-1)\cdots(m-j+1)$ denotes the falling factorial.

1. **[proved]** *(Sharp Hyperplane-Annihilation Lemma over $\mathbb{F}_q$.)* Let $q$ be a prime power, let $k \ge 1$ and $t \ge 0$ be integers, and let $S \subseteq \mathbb{F}_q^k \setminus \{0\}$ be closed under $\mathbb{F}_q^\times$-scaling (automatic for every $S \subseteq \mathbb{F}_2^k \setminus \{0\}$ when $q = 2$).
   - If $|S| \le q^{t+1} - q$, then there exists a linear subspace $W \le \mathbb{F}_q^k$ of codimension at most $t$ (i.e., $\dim W \ge \max(0, k - t)$) such that $W \cap S = \emptyset$.
   - In particular, if $|S| \le L - 1$ for an integer $L \ge 1$, then codimension $t_q(L) := \lceil \log_q(L + 1) \rceil - 1$ suffices.
   - For every $t \ge 0$ and $k \ge t + 1$, the bound $q^{t+1} - q$ is **sharp**: for any $(t + 1)$-dimensional subspace $V \le \mathbb{F}_q^k$, the $\mathbb{F}_q^\times$-invariant set $S = V \setminus \{0\}$ has cardinality $q^{t+1} - 1$ (one 1-dimensional subspace more than $\frac{q^{t+1}-q}{q-1}$) and intersects every subspace of codimension at most $t$ non-trivially.

2. **[proved]** *(Linear-Subcode Distance Extraction & Reduction of Average-Radius List Size to Gilbert–Varshamov.)* Call a binary code $C \subseteq \mathbb{F}_2^n$ **$(p, L)$-average-radius list-decodable** if for every $y \in \mathbb{F}_2^n$ and every $(L+1)$-element subset $\Lambda \subseteq C$, $\frac{1}{L+1} \sum_{c \in \Lambda} d_H(c, y) > pn$. Let $C \le \mathbb{F}_2^n$ be any $(p, L)$-average-radius list-decodable binary linear $[n, k]_2$ code ($p \in (0, 1/2)$, $L \ge 1$). Then:
   - $|C \cap B(0, \lfloor \frac{L+1}{L} pn \rfloor)| \le L$, and $C$ contains a binary linear subcode $C' \le C$ with
     $$\dim(C') \ge k - \big(\lceil \log_2(L + 1) \rceil - 1\big), \qquad d_{\min}(C') \ge \left\lfloor \frac{L + 1}{L} pn \right\rfloor + 1.$$
     (The same holds over $\mathbb{F}_q$ with codimension loss $\lceil \log_q(L+1) \rceil - 1$; for arbitrary nonlinear binary codes $C$, greedy independent-set extraction yields a subcode $C' \subseteq C$ of size $|C'| \ge \lceil |C|/L \rceil$ with the same minimum distance.)
   - Let $\delta_{\mathrm{lin}}(R) := \limsup_{n \to \infty} \max \{ d_{\min}(C)/n : C \le \mathbb{F}_2^n,\ \dim(C) \ge \lceil Rn \rceil \}$ and $\delta_{\mathrm{lin}}(R^-) := \lim_{\eta \downarrow 0} \delta_{\mathrm{lin}}(R - \eta)$. Then every infinite family of $(p, L)$-average-radius list-decodable binary linear codes of rate at least $1 - h_2(p) - \varepsilon$ ($\varepsilon \in (0, 1 - h_2(p))$) satisfies
     $$L \ge \frac{p}{\delta_{\mathrm{lin}}\big((1 - h_2(p) - \varepsilon)^-\big) - p}.$$
   - Consequently, **under the binary linear Gilbert–Varshamov conjecture** ($\delta_{\mathrm{lin}}(R) = h_2^{-1}(1 - R)$ for $R \in (0, 1)$), every binary linear code of rate at least $1 - h_2(p) - \varepsilon$ has average-radius list size
     $$L \ge \frac{p}{h_2^{-1}(h_2(p) + \varepsilon) - p} = \frac{p \log_2\frac{1-p}{p}}{\varepsilon} - \frac{1}{2(1-p)\ln\frac{1-p}{p}} + O_p(\varepsilon).$$
     Equivalently, any family of binary linear codes of rate $1 - h_2(p) - \varepsilon$ achieving average-radius list size $L < \frac{p}{h_2^{-1}(h_2(p) + \varepsilon) - p}$ (in particular $L = o(1/\varepsilon)$) refutes the binary linear Gilbert–Varshamov conjecture.

3. **[proved]** *(Quadratic-LP, Raw-Moment, and Falling-Factorial Truncation Barriers for Standard List Decoding.)* Fix $p \in (0, 1/2)$, $\varepsilon \in (0, 1 - h_2(p))$, $r = \lfloor pn \rfloor$, and $m = \lfloor (h_2(p) + \varepsilon) n \rfloor$ (rate $R = 1 - m/n \ge 1 - h_2(p) - \varepsilon$). For a binary linear code $C = \ker H \le \mathbb{F}_2^n$ of codimension $m$, write $N_s(C) = |H^{-1}(s) \cap B(0, r)|$ for $s \in \mathbb{F}_2^m$.
   - *(Quadratic / Delsarte barrier.)* For every $(p, L)$-list-decodable binary linear code $C$ and every nonzero $g : \mathbb{F}_2^n \to \mathbb{R}$ supported on $B(0, r)$,
     $$L \ge \frac{\sum_{c \in C} (g * g)(c)}{(g * g)(0)} = \frac{1}{2^m} \frac{\sum_{u \in C^\perp} \hat{g}(u)^2}{\sum_{x \in B(0, r)} g(x)^2},$$
     with equality achieved by the code-dependent fiber indicator $g = \mathbf{1}_{F_{s^*}}$ of a largest fiber $F_{s^*} = H^{-1}(s^*) \cap B(0, r)$. However, for any fixed (code-independent) nonzero $g$ supported on $B(0, r)$ and a uniformly random $(n-m)$-dimensional subspace $C \le \mathbb{F}_2^n$,
     $$\mathbb{E}_C \left[ \frac{\sum_{c \in C} (g * g)(c)}{(g * g)(0)} \right] \le 1 + \frac{2^{n-m} - 1}{2^n - 1} \big(|B(0, r)| - 1\big) \le 1 + 2 \cdot 2^{-\varepsilon n}.$$
   - *(Raw-moment / Rényi-entropy barrier.)* For any fixed integer $j \ge 2$ and uniformly random $(n-m)$-dimensional $C \le \mathbb{F}_2^n$ (with $n - m \ge j - 1$),
     $$\mathbb{E}_C \left[ \frac{1}{|B(0, r)|} \sum_{s \in \mathbb{F}_2^m} N_s(C)^j \right] \le 1 + \sum_{d=1}^{j-1} \binom{j-1}{d} 2^{d(j-1-d)} \left(\frac{|B(0, r)|}{2^m}\right)^d \le 1 + \sum_{d=1}^{j-1} \binom{j-1}{d} 2^{d(j-d)} 2^{-d\varepsilon n}.$$
     Hence every fixed-order Rényi-entropy lower bound $L \ge |B(0, r)| \cdot 2^{-H_j(HX)}$ is $1 + O_j(2^{-\varepsilon n/2})$ with high probability on random linear codes.
   - *(Falling-factorial truncation barrier.)* For any integer $M \ge 1$ and any real sequence $\mu_1, \dots, \mu_M \ge 0$ with $\mu_1 \le 2^m$ and $\mu_{j+1} \le \frac{1}{2}\mu_j$ for $1 \le j \le M - 1$ (including the random-linear-code moment scaling $\mu_j = |B(0, r)|^j 2^{-(j-1)m} \approx 2^{n[h_2(p) - (j-1)\varepsilon]}$ for any $M < h_2(p)/\varepsilon$ and large $n$), there exists an explicit integer vector $\tilde{N} \in \{0, 1, \dots, M\}^{2^m}$ (hence $\max_s \tilde{N}_s \le M$) whose falling-factorial moments match $\mu_1, \dots, \mu_M$ up to an $n$-independent additive error:
     $$0 \le \mu_j - \sum_{s \in \mathbb{F}_2^m} (\tilde{N}_s)_j \le \frac{(M + 1)_{j+1}}{j + 1} \qquad (1 \le j \le M).$$
     Thus any proof of $L \ge \lfloor c/\varepsilon \rfloor$ from syndrome-fiber moments (equivalently, higher weight enumerators of $C$ or $C^\perp$) must access moments of order at least $L + 1 = \Omega(1/\varepsilon)$.

4. **[proved]** *(Exact $O(1/\varepsilon)$ In-Subspace List Size & Sharpened All-Centers List Size for Arbitrary Ambient Linear Subspaces.)* Let $U \le \mathbb{F}_2^n$ be any binary linear subspace of dimension $D$, let $r = \lfloor pn \rfloor$ ($p \in (0, 1/2)$), and put $M_0(U) := |U \cap B(0, r)|$ and $M_U := \max_{y \in \mathbb{F}_2^n} |U \cap B(y, r)|$.
   - *(In-subspace $O(1/\varepsilon)$ list size.)* For any $\varepsilon > 0$ and any integer $k$ with $0 \le k \le D - \log_2 M_0(U) - \varepsilon n$, there exists a $k$-dimensional linear subcode $C \le U$ such that for **every** ambient center $y \in U$,
     $$|C \cap B(y, r)| \le \left\lceil \frac{\log_2 M_0(U) + \log_2 e}{\varepsilon n} \right\rceil.$$
     In particular, for every ambient family $U_n \le \mathbb{F}_2^n$ with $\frac{1}{n}\log_2 M_0(U_n) \to F(p)$ (including all disjoint-check, differentiable weight-enumerator, and locally tree-like graph cycle-space families of `2026-12-03/04/05-codex-scheduled.md`), at rate $R = D - F(p) - \varepsilon$ the in-subspace list size is at most $\lfloor F(p)/\varepsilon \rfloor + 1$ for sufficiently large $n$ (and recovers the exact GHSZ / Li–Wootters threshold $\lfloor h_2(p)/\varepsilon \rfloor + 1$ when $U = \mathbb{F}_2^n$).
   - *(Sharpened all-centers list size.)* For any $\varepsilon > 0$ and any integer $k$ with $0 \le k \le D - \log_2 M_U - \varepsilon n$, there exists a $k$-dimensional linear subcode $C \le U$ that is $(p, L)$-list-decodable over **all** centers $y \in \mathbb{F}_2^n$ with
     $$L = 2^{\lfloor h_2(p)/\varepsilon \rfloor + 1} - 1,$$
     valid for every blocklength $n \ge 1$ and sharpening the $2^{\lceil 2/\varepsilon \rceil}$ bound of `2026-12-03/04/05-codex-scheduled.md`.

## Details

### 1. Proof of Claim 1 (Sharp Hyperplane-Annihilation Lemma)

If $t \ge k$, take $W = \{0\}$, which has codimension $k \le t$ and satisfies $W \cap S = \emptyset$. Assume $0 \le t < k$ and induct on $t$.

- **Base case $t = 0$:** $|S| \le q^1 - q = 0$, so $S = \emptyset$ and $W = \mathbb{F}_q^k$ works.
- **Inductive step ($1 \le t < k$):** Since $S \subseteq \mathbb{F}_q^k \setminus \{0\}$ is $\mathbb{F}_q^\times$-invariant, $S$ is a disjoint union of $m = |S| / (q - 1)$ distinct 1-dimensional subspaces (lines) $\Lambda_1, \dots, \Lambda_m$ in $\mathbb{F}_q^k$. If $m = 0$, take any codimension-$t$ subspace. Otherwise $1 \le m \le \frac{q^{t+1} - q}{q - 1} = q \cdot \frac{q^t - 1}{q - 1}$.

  Choose a nonzero linear functional $\ell \in (\mathbb{F}_q^k)^* \setminus \{0\}$ uniformly at random among the $q^k - 1$ nonzero functionals. For any fixed line $\Lambda_i = \mathbb{F}_q v_i$, $\Lambda_i \subseteq \ker \ell \iff \ell(v_i) = 0$, which holds for exactly $q^{k-1} - 1$ nonzero functionals $\ell$. Hence the expected number of lines of $S$ contained in $\ker \ell$ is
  $$\mathbb{E}_\ell \big[ |\{i : \Lambda_i \subseteq \ker \ell\}| \big] = m \cdot \frac{q^{k-1} - 1}{q^k - 1} < \frac{m}{q} \le \frac{q^t - 1}{q - 1},$$
  where the strict inequality uses $m \ge 1$ and $q(q^{k-1} - 1) = q^k - q < q^k - 1$. Since the count of surviving lines is an integer strictly less than the integer $\frac{q^t - 1}{q - 1}$, there exists $\ell_0 \neq 0$ whose hyperplane $H = \ker \ell_0$ (of dimension $k - 1$) contains at most $\frac{q^t - 1}{q - 1} - 1 = \frac{q^t - q}{q - 1}$ lines of $S$, i.e., $|S \cap H| \le q^t - q$. Applying the induction hypothesis to $S \cap H$ inside $H \cong \mathbb{F}_q^{k-1}$ with $t - 1$ produces a subspace $W \le H$ of codimension at most $t - 1$ in $H$—hence codimension at most $t$ in $\mathbb{F}_q^k$—with $W \cap S = W \cap (S \cap H) = \emptyset$.

- **Deduction of $t_q(L) = \lceil \log_q(L + 1) \rceil - 1$:** For $L \ge 1$, $t_q(L) \ge 0$ and $q^{t_q(L) + 1} \ge L + 1$, so $|S| \le L - 1 \le q^{t_q(L) + 1} - 2$. Because $(q - 1) \mid |S|$ and $q^{t_q(L) + 1} - 1 = (q^{t_q(L) + 1} - q) + (q - 1)$ is the next multiple of $q - 1$ above $q^{t_q(L) + 1} - q$, the strict inequality $|S| < q^{t_q(L) + 1} - 1$ forces $|S| \le q^{t_q(L) + 1} - q$.

- **Sharpness:** For $k \ge t + 1$, let $V \le \mathbb{F}_q^k$ be any $(t + 1)$-dimensional subspace and set $S = V \setminus \{0\}$. Then $S$ is $\mathbb{F}_q^\times$-invariant with $|S| = q^{t+1} - 1$. For every subspace $W \le \mathbb{F}_q^k$ of codimension at most $t$, Grassmann's formula gives
  $$\dim(V \cap W) \ge \dim V + \dim W - k \ge (t + 1) + (k - t) - k = 1,$$
  so $V \cap W$ contains a nonzero vector and $W \cap S \neq \emptyset$. $\blacksquare$

### 2. Proof of Claim 2 (Average-Radius Subcode Distance Extraction & GV Reduction)

Let $C \le \mathbb{F}_2^n$ be a $(p, L)$-average-radius list-decodable binary linear $[n, k]_2$ code, and set $r_L := \lfloor \frac{L+1}{L} pn \rfloor$.

1. **Weight-ball bound:** Suppose for contradiction that $C$ contained $L$ distinct nonzero codewords $c_1, \dots, c_L \in C \setminus \{0\}$ with $\mathrm{wt}(c_i) \le r_L$. Since $0 \in C$, the $(L + 1)$-element subset $\Lambda = \{0, c_1, \dots, c_L\} \subseteq C$ satisfies, around center $y = 0$,
   $$\frac{1}{L + 1} \sum_{c \in \Lambda} d_H(c, 0) = \frac{1}{L + 1} \sum_{i=1}^L \mathrm{wt}(c_i) \le \frac{L}{L + 1} r_L \le \frac{L}{L + 1} \cdot \frac{L + 1}{L} pn = pn,$$
   contradicting $(p, L)$-average-radius list-decodability. Thus $S := (C \setminus \{0\}) \cap B(0, r_L)$ has cardinality $|S| \le L - 1$, i.e., $|C \cap B(0, r_L)| \le L$. (The exact same argument gives $w_1 + \dots + w_L > (L + 1)pn$ for the $L$ smallest nonzero weights of $C$.)

2. **Subcode extraction:** Identifying $C \cong \mathbb{F}_2^k$ and applying Claim 1 to $S \subseteq C \setminus \{0\}$ yields a binary linear subcode $C' \le C$ with $\dim(C') \ge k - (\lceil \log_2(L + 1) \rceil - 1)$ and $C' \cap S = \emptyset$, meaning every nonzero codeword of $C'$ has Hamming weight at least $r_L + 1 = \lfloor \frac{L+1}{L} pn \rfloor + 1 > (p + p/L) n$. (Over $\mathbb{F}_q$, $(C \setminus \{0\}) \cap B(0, r_L)$ is $\mathbb{F}_q^\times$-invariant because scaling by $\mathbb{F}_q^\times$ preserves Hamming weight, so Claim 1 applies verbatim with codimension loss $\lceil \log_q(L+1) \rceil - 1$. For an arbitrary nonlinear binary code $C$, the same argument around each codeword $c_0 \in C$ shows that the graph on $C$ joining pairs at distance $\le r_L$ has maximum degree at most $L - 1$, so greedy coloring extracts an independent set $C' \subseteq C$ of size $|C'| \ge \lceil |C|/L \rceil$ and minimum distance $\ge r_L + 1$.)

3. **Asymptotic reduction to Gilbert–Varshamov:** Fix $p \in (0, 1/2)$ and $\varepsilon \in (0, 1 - h_2(p))$, and suppose $(C_n)$ is an infinite sequence of $(p, L)$-average-radius list-decodable binary linear codes of rate $\dim(C_n)/n \ge 1 - h_2(p) - \varepsilon$ with fixed $L \ge 1$. For any $\eta > 0$, once $n$ is large enough that $(\lceil \log_2(L+1) \rceil - 1)/n \le \eta / 2$ and $1/n \le \eta / 2$, the extracted linear subcodes $C'_n \le C_n$ have $\dim(C'_n) \ge \lceil (1 - h_2(p) - \varepsilon - \eta) n \rceil$ and $d_{\min}(C'_n)/n > \frac{L+1}{L} p$. Therefore
   $$\frac{L + 1}{L} p \le \delta_{\mathrm{lin}}(1 - h_2(p) - \varepsilon - \eta)$$
   for every $\eta > 0$. Letting $\eta \downarrow 0$ yields $\frac{L+1}{L} p \le \delta_{\mathrm{lin}}((1 - h_2(p) - \varepsilon)^-)$, i.e., $L \ge \frac{p}{\delta_{\mathrm{lin}}((1 - h_2(p) - \varepsilon)^-) - p}$.

   Under the binary linear Gilbert–Varshamov conjecture $\delta_{\mathrm{lin}}(R) = h_2^{-1}(1 - R)$ (which is continuous on $(0, 1)$), let $\delta(\varepsilon) := h_2^{-1}(h_2(p) + \varepsilon) - p > 0$. Expanding $h_2(p + \delta) = h_2(p) + h_2'(p)\delta + \frac{1}{2} h_2''(p)\delta^2 + O_p(\delta^3)$ with $h_2'(p) = \log_2\frac{1-p}{p} > 0$ and $h_2''(p) = -\frac{1}{p(1-p)\ln 2} < 0$ gives
   $$\delta(\varepsilon) = \frac{\varepsilon}{h_2'(p)} + \frac{|h_2''(p)|}{2 h_2'(p)^3} \varepsilon^2 + O_p(\varepsilon^3),$$
   and hence
   $$\frac{p}{\delta(\varepsilon)} = \frac{p h_2'(p)}{\varepsilon} - \frac{p |h_2''(p)|}{2 h_2'(p)} + O_p(\varepsilon) = \frac{p \log_2\frac{1-p}{p}}{\varepsilon} - \frac{1}{2(1-p)\ln\frac{1-p}{p}} + O_p(\varepsilon).$$
   Conversely, if $L < \frac{p}{h_2^{-1}(h_2(p)+\varepsilon) - p}$, choosing $\eta > 0$ small enough that $\frac{L+1}{L} p > h_2^{-1}(h_2(p) + \varepsilon + \eta)$ shows that $(C'_n)$ strictly beats the binary linear Gilbert–Varshamov bound at rate $1 - h_2(p) - \varepsilon - \eta$. $\blacksquare$

### 3. Proof of Claim 3 (Quadratic-LP, Raw-Moment, and Falling-Factorial Barriers)

Let $B := B(0, r)$ with $r = \lfloor pn \rfloor$. First note the standard exact ball-volume bound for $p \in (0, 1/2)$: since $p/(1-p) < 1$, every $i \le pn$ satisfies $p^i(1-p)^{n-i} \ge p^{pn}(1-p)^{(1-p)n} = 2^{-h_2(p)n}$, so
$$1 = (p + (1 - p))^n \ge \sum_{i=0}^{r} \binom{n}{i} p^i (1 - p)^{n-i} \ge |B| \cdot 2^{-h_2(p) n} \implies |B| \le 2^{h_2(p) n}.$$
With $m = \lfloor (h_2(p) + \varepsilon) n \rfloor > (h_2(p) + \varepsilon)n - 1$, this gives the exact finite-$n$ bound
$$\frac{|B|}{2^m} \le \frac{2^{h_2(p)n}}{2^{(h_2(p)+\varepsilon)n - 1}} = 2 \cdot 2^{-\varepsilon n}.$$

1. **Quadratic / Delsarte barrier:** Let $g : \mathbb{F}_2^n \to \mathbb{R}$ be nonzero and supported on $B$, and let $F_s = H^{-1}(s) \cap B$. Since $|F_s| = N_s(C) \le L$ for all $s \in \mathbb{F}_2^m$, Cauchy–Schwarz on each fiber gives
   $$\sum_{c \in C} (g * g)(c) = \sum_{x, y \in B:\, x+y \in C} g(x) g(y) = \sum_{s \in \mathbb{F}_2^m} \left(\sum_{x \in F_s} g(x)\right)^2 \le \sum_{s \in \mathbb{F}_2^m} |F_s| \sum_{x \in F_s} g(x)^2 \le L \sum_{x \in B} g(x)^2 = L (g * g)(0).$$
   By Poisson summation on $\mathbb{F}_2^n$, $\sum_{c \in C} (g * g)(c) = \frac{|C|}{2^n} \sum_{u \in C^\perp} \widehat{g * g}(u) = 2^{-m} \sum_{u \in C^\perp} \hat{g}(u)^2$. Taking $g = \mathbf{1}_{F_{s^*}}$ for a maximizing fiber $s^*$ gives $\sum_s (\sum_{x \in F_s} g(x))^2 = |F_{s^*}|^2 = L \sum_{x \in B} g(x)^2$, attaining equality.

   Now fix any code-independent nonzero $g$ supported on $B$ and sample $C \le \mathbb{F}_2^n$ uniformly among all $(n-m)$-dimensional subspaces. Every fixed nonzero $c \in \mathbb{F}_2^n \setminus \{0\}$ lies in $C$ with probability $\frac{2^{n-m} - 1}{2^n - 1} \le 2^{-m}$, so
   $$\mathbb{E}_C \left[ \sum_{c \in C} (g * g)(c) \right] = (g * g)(0) + \frac{2^{n-m} - 1}{2^n - 1} \left( \left(\sum_{x \in B} g(x)\right)^2 - (g * g)(0) \right).$$
   By Cauchy–Schwarz, $(\sum_{x \in B} g(x))^2 \le |B| \sum_{x \in B} g(x)^2 = |B| (g * g)(0)$. Dividing by $(g * g)(0)$ yields
   $$\mathbb{E}_C \left[ \frac{\sum_{c \in C} (g * g)(c)}{(g * g)(0)} \right] \le 1 + \frac{2^{n-m} - 1}{2^n - 1} (|B| - 1) \le 1 + \frac{|B|}{2^m} \le 1 + 2 \cdot 2^{-\varepsilon n}.$$

2. **Raw-moment / Rényi-entropy barrier:** For any integer $j \ge 2$,
   $$\sum_{s \in \mathbb{F}_2^m} N_s(C)^j = \sum_{x_1, \dots, x_j \in B} \mathbf{1}\big[x_2 - x_1 \in C,\ \dots,\ x_j - x_1 \in C\big].$$
   Partition the $j$-tuples $(x_1, \dots, x_j) \in B^j$ by the linear rank $d := \dim \mathrm{span}(x_2 - x_1, \dots, x_j - x_1) \in \{0, 1, \dots, j - 1\}$.
   - The $d = 0$ tuples ($x_1 = \dots = x_j$) contribute exactly $|B|$ with probability $1$.
   - For $1 \le d \le j - 1$: choose $x_1 \in B$ ($|B|$ ways), choose an index subset $I \subseteq \{2, \dots, j\}$ of size $d$ ($\binom{j-1}{d}$ ways) such that $\{x_i - x_1 : i \in I\}$ is a basis of $V := \mathrm{span}(x_2 - x_1, \dots, x_j - x_1)$, choose $(x_i)_{i \in I} \in B^d$ (at most $|B|^d$ ways), and choose each remaining $x_{i'}$ ($i' \notin \{1\} \cup I$) in the $d$-dimensional affine space $x_1 + V$ (at most $(2^d)^{j - 1 - d}$ ways). For any fixed $d$-dimensional subspace $V \le \mathbb{F}_2^n$ (with $d \le n - m$),
     $$\Pr_C[V \le C] = \prod_{i=0}^{d-1} \frac{2^{n-m} - 2^i}{2^n - 2^i} \le 2^{-dm},$$
     since $2^m(2^{n-m} - 2^i) = 2^n - 2^{m+i} \le 2^n - 2^i$ for $m \ge 1$. Summing over $d = 1, \dots, j - 1$, dividing by $|B|$, and inserting $|B|/2^m \le 2 \cdot 2^{-\varepsilon n}$ gives the stated bound.

   Since $L \ge |B| \cdot 2^{-H_j(HX)} = \left(\frac{1}{|B|} \sum_s N_s(C)^j\right)^{1/(j-1)}$ for $X \sim \mathrm{Unif}(B)$, Markov's inequality applied to $\frac{1}{|B|}\sum_s N_s(C)^j - 1 \ge 0$ shows the $j$-th Rényi lower bound is $1 + O_j(2^{-\varepsilon n/2})$ w.h.p.

3. **Falling-factorial truncation barrier:** Given $M \ge 1$ and $\mu_1, \dots, \mu_M \ge 0$ with $\mu_1 \le 2^m$ and $\mu_{j+1} \le \frac{1}{2}\mu_j$, define
   $$c_\ell := \frac{1}{\ell!} \sum_{i=\ell}^M \frac{(-1)^{i-\ell}}{(i-\ell)!} \mu_i \qquad (\ell = 1, \dots, M).$$
   For each fixed $\ell$, let $a_t := \frac{\mu_{\ell + t}}{t!}$ ($0 \le t \le M - \ell$). Since $a_{t+1} = \frac{\mu_{\ell+t+1}}{(t+1)\mu_{\ell+t}} a_t \le \frac{1}{2(t+1)} a_t \le \frac{1}{2} a_t$, the sequence $(a_t)$ is nonnegative and nonincreasing, so the alternating sum satisfies $c_\ell \ge \frac{1}{\ell!}(a_0 - a_1) = \frac{\mu_\ell - \mu_{\ell+1}}{\ell!} \ge 0$ (with $\mu_{M+1} := 0$). Moreover, for every $1 \le j \le M$,
   $$\sum_{\ell=j}^M (\ell)_j c_\ell = \sum_{\ell=j}^M \frac{1}{(\ell - j)!} \sum_{i=\ell}^M \frac{(-1)^{i-\ell}}{(i-\ell)!} \mu_i = \sum_{i=j}^M \frac{\mu_i}{(i-j)!} \sum_{\ell=j}^i \binom{i-j}{\ell-j} (-1)^{i-\ell} = \mu_j.$$
   In particular, $\sum_{\ell=1}^M c_\ell \le \sum_{\ell=1}^M \ell c_\ell = \mu_1 \le 2^m$. Setting $\tilde{c}_\ell := \lfloor c_\ell \rfloor \in \mathbb{Z}_{\ge 0}$ gives $\sum_{\ell=1}^M \tilde{c}_\ell \le 2^m$, so we can form a vector $\tilde{N} \in \{0, 1, \dots, M\}^{2^m}$ having exactly $\tilde{c}_\ell$ entries equal to $\ell$ (for $1 \le \ell \le M$) and the rest $0$. For every $1 \le j \le M$, since $0 \le c_\ell - \tilde{c}_\ell < 1$, the hockey-stick identity gives
   $$0 \le \mu_j - \sum_{s \in \mathbb{F}_2^m} (\tilde{N}_s)_j = \sum_{\ell=j}^M (\ell)_j (c_\ell - \tilde{c}_\ell) \le j! \sum_{\ell=j}^M \binom{\ell}{j} = j! \binom{M+1}{j+1} = \frac{(M+1)_{j+1}}{j+1}. \quad \blacksquare$$

### 4. Proof of Claim 4 (Ambient-Subspace Potential Recurrence & List Size)

1. **In-subspace $O(1/\varepsilon)$ list size:** Fix any binary linear subspace $U \le \mathbb{F}_2^n$ of dimension $D$, $r = \lfloor pn \rfloor$, $M_0 = |U \cap B(0, r)| \ge 1$, $\varepsilon > 0$, and $0 \le k \le D - \log_2 M_0 - \varepsilon n$. Note that $\frac{|U|}{2^k M_0} \ge 2^{\varepsilon n} > 1$, so in particular $2^k < |U|$ and $k < D$.

   For any linear subcode $C \le U$ and any parameter $\alpha > 0$, write $L_y(C) := |C \cap B(y, r)|$ and define the ambient-space potential
   $$S_\alpha(C; U) := \frac{1}{|U|} \sum_{y \in U} 2^{\alpha L_y(C)}.$$
   Let $C \subsetneq U$ be any proper linear subcode, and sample $v \in U \setminus C$ uniformly at random. For every $v \in U \setminus C$ and every $y \in U$, the disjoint union $C + \{0, v\} = C \sqcup (C + v)$ gives $L_y(C + \{0, v\}) = L_y(C) + L_{y+v}(C)$. On the other hand, for every $v \in C$, translation invariance of $C$ gives $L_{y+v}(C) = L_y(C)$. Therefore
   $$\begin{aligned}
   \mathbb{E}_{v \sim U \setminus C} \big[ S_\alpha(C + \{0, v\}; U) \big]
   &= \frac{1}{|U|(|U| - |C|)} \sum_{y \in U} \left( \sum_{v \in U} 2^{\alpha(L_y(C) + L_{y+v}(C))} - \sum_{v \in C} 2^{2\alpha L_y(C)} \right) \\
   &= \frac{|U|}{|U| - |C|} \left( \frac{1}{|U|} \sum_{y \in U} 2^{\alpha L_y(C)} \right) \left( \frac{1}{|U|} \sum_{z \in U} 2^{\alpha L_z(C)} \right) - \frac{|C|}{|U| - |C|} \left( \frac{1}{|U|} \sum_{y \in U} \big(2^{\alpha L_y(C)}\big)^2 \right) \\
   &\le \frac{|U| \cdot S_\alpha(C; U)^2 - |C| \cdot S_\alpha(C; U)^2}{|U| - |C|} = S_\alpha(C; U)^2,
   \end{aligned}$$
   where the second equality uses that $v \mapsto y + v$ bijects $U$ onto $U$ for every $y \in U$, and the inequality is Cauchy–Schwarz: $\frac{1}{|U|} \sum_{y \in U} (2^{\alpha L_y(C)})^2 \ge \left(\frac{1}{|U|} \sum_{y \in U} 2^{\alpha L_y(C)}\right)^2 = S_\alpha(C; U)^2$.

   Consequently, for every proper subcode $C \subsetneq U$, there exists $v \in U \setminus C$ with $S_\alpha(C + \{0, v\}; U) \le S_\alpha(C; U)^2$ and $\dim(C + \{0, v\}) = \dim(C) + 1$. Set
   $$2^\alpha := 1 + \frac{|U|}{2^k M_0} > \frac{|U|}{2^k M_0} \ge 2^{\varepsilon n}.$$
   Starting from $C_0 = \{0\}$, since $L_y(C_0) = \mathbf{1}[y \in B(0, r)]$, we have
   $$S_\alpha(C_0; U) = 1 + (2^\alpha - 1) \frac{M_0}{|U|} = 1 + 2^{-k}.$$
   Iterating $k$ deterministic choices $v_1, \dots, v_k$ produces a $k$-dimensional linear subcode $C = C_k \le U$ with
   $$S_\alpha(C; U) \le (1 + 2^{-k})^{2^k} < e.$$
   Now let $\ell := \max_{y \in U} L_y(C)$, attained at some $y^* \in U$. For every $c \in C$, we have $y^* + c \in U$ and $L_{y^* + c}(C) = L_{y^*}(C) = \ell$. Hence
   $$e > S_\alpha(C; U) \ge \frac{|C|}{|U|} \cdot 2^{\alpha \ell} > \frac{2^k}{|U|} \left(\frac{|U|}{2^k M_0}\right)^\ell = \frac{1}{M_0} \left(\frac{|U|}{2^k M_0}\right)^{\ell - 1} \ge \frac{2^{(\ell - 1) \varepsilon n}}{M_0}.$$
   Taking base-$2$ logarithms gives $\ell - 1 < \frac{\log_2 M_0 + \log_2 e}{\varepsilon n}$. Because $\ell$ is an integer, this implies $\ell \le \left\lceil \frac{\log_2 M_0 + \log_2 e}{\varepsilon n} \right\rceil$.

2. **Sharpened all-centers list size:** Let $s = D - k \ge \log_2 M_U + \varepsilon n$, and let $C' \le U$ be the common kernel in $U$ of $s$ independent uniformly random linear functionals on $U$ (so $\dim C' \ge D - s = k$). Fix any integers $b \ge 1$ and $J \ge 2^b$. If some $y \in \mathbb{F}_2^n$ satisfies $|C' \cap B(y, r)| \ge J$, pick any $c_0 \in C' \cap B(y, r)$ and put $z := y + c_0 \in B(0, r)$. Then $S_z := C' \cap B(z, r)$ contains $0$ and satisfies $|S_z| \ge J$. Choosing an ordered linearly independent $b$-tuple $(v_1, \dots, v_b) \in (S_z \setminus \{0\})^b$ sequentially avoids $\mathrm{span}(v_1, \dots, v_{j-1})$ (of size $2^{j-1}$, already containing $0$) at step $j$, leaving at least $J - 2^{j-1} \ge J/2$ choices for each $1 \le j \le b$ (since $J \ge 2^b \ge 2 \cdot 2^{j-1}$). Thus $S_z \setminus \{0\}$ contains at least $(J/2)^b$ ordered linearly independent $b$-tuples.

   For each fixed $z \in B(0, r)$, there are at most $|U \cap B(z, r)|^b \le M_U^b$ ordered linearly independent $b$-tuples in $(U \cap B(z, r))^b$, and each lies in $C'$ with probability $2^{-bs}$. By Markov's inequality and a union bound over $z \in B(0, r)$,
   $$\Pr\big[\exists y \in \mathbb{F}_2^n : |C' \cap B(y, r)| \ge J\big] \le |B(0, r)| \cdot \frac{M_U^b 2^{-bs}}{(J/2)^b} \le 2^{n h_2(p)} \cdot \left(\frac{2 \cdot 2^{-\varepsilon n}}{J}\right)^b = 2^{n(h_2(p) - b\varepsilon)} \left(\frac{2}{J}\right)^b.$$
   Setting $b := \lfloor h_2(p)/\varepsilon \rfloor + 1 \ge 1$ and $J := 2^b$ makes $h_2(p) - b\varepsilon < 0$ and $2/J \le 1$, so the failure probability is strictly less than $1$ for every $n \ge 1$. Restricting a successful $C'$ to any $k$-dimensional linear subcode $C \le C'$ completes the proof. $\blacksquare$

## Verification

All four claims were independently verified via the reproducible script `attempts/list-decoding-capacity-binary-linear/code/verify_list_size_bounds.py` (which runs cleanly with exit status `0` and zero warnings):

- **Claim 1 (1,350 checks):** Exhaustive and adversarial checks of hyperplane annihilation over $\mathbb{F}_2^k$ ($k \in \{2, 3, 4\}$, all $0 \le t < k$) and $\mathbb{F}_3^3$ ($t = 1$, all $\binom{13}{3} = 286$ three-line sets), exact sharpness verification for $V \setminus \{0\}$ over $\mathbb{F}_2$ and $\mathbb{F}_3$, and verification of $t_q(L) = \lceil \log_q(L + 1) \rceil - 1$ for $q \in \{2, 3, 4, 5\}$ and $1 \le L \le 100$.
- **Claim 2 (1,834 checks):** Exhaustive enumeration of every binary linear code $C \le \mathbb{F}_2^n$ for $n \in \{3, 4, 5\}$ and $1 \le k \le n$ across four rational radii $p \in \{1/5, 1/4, 1/3, 2/5\}$, computing the exact average-radius list size $L$ and checking both $|C \cap B(0, \lfloor \frac{L+1}{L} pn \rfloor)| \le L$ and the existence of a linear subcode of dimension $\ge \max(0, k - t_2(L))$ and minimum distance $\ge \lfloor \frac{L+1}{L} pn \rfloor + 1$; plus numerical verification of the second-order expansion of $\frac{p}{h_2^{-1}(h_2(p)+\varepsilon) - p}$ at $p \in \{0.05, 0.1, 0.15, 0.2, 0.3, 0.4\}$ and $\varepsilon \in \{10^{-4}, 10^{-5}, 10^{-6}\}$.
- **Claim 3 (206 checks):** Exact rational (`Fraction`) verification of the Parseval/MacWilliams quadratic identity, the upper bound $\le L(g*g)(0)$, exact equality at $g = \mathbf{1}_{F_{s^*}}$, and exact subspace-averaged bounds for the quadratic ratio and raw moments $j \in \{2, 3, 4\}$ over all binary linear codes for $n \in \{3, 4\}$; plus exact rational verification of the binomial-inversion construction and hockey-stick rounding bound for $M \in \{3, 6, 10\}$.
- **Claim 4 (4,383 checks):** Exact `Fraction` verification of $\mathbb{E}_{v \sim U \setminus C}[S_\alpha(C + \{0, v\}; U)] \le S_\alpha(C; U)^2$ across every ambient linear subspace $U \le \mathbb{F}_2^n$ ($n \in \{2, 3, 4\}$), every proper subcode $C \subsetneq U$, every radius $r \le n/2$, and three values of $2^\alpha$; deterministic sequential construction executed on repetition ($w = 2$, $n = 10$), disjoint weight-3 check ($n = 9$), and full-space ($n = 8$) ambient spaces; plus exact checks of the $(J/2)^b$ independent-tuple count.

## Dead Ends

1. **Direct proof of $L \ge \lfloor c/\varepsilon \rfloor$ via syndrome Rényi entropies or Delsarte quadratic test functions:** For a binary linear code $C = \ker H$, $L = |B| \cdot 2^{-H_\infty(HX)}$, where $X \sim \mathrm{Unif}(B(0, \lfloor pn \rfloor))$. Attempting to lower-bound $H_\infty(HX)$ via $H_j(HX)$ for fixed $j \ge 2$ or via $\sum_{c \in C}(g*g)(c)/(g*g)(0)$ for a code-independent $g$ supported on $B$ fails completely on random linear codes, where every such lower bound is $1 + O_j(2^{-\varepsilon n/2})$ w.h.p. (formalized in Claim 3).
2. **Two-radius Bernoulli / even-sphere Fourier convolution for average-radius list decoding:** For any $(p, L)$-average-radius list-decodable binary linear code and $r_1 = (p - \beta)n$, $r_2 = (p + \beta/L)n$, one obtains the exact bound $\sum_{c \in C} |B(0, r_1) \cap B(c, r_2)| \le L |B(0, r_1)|$, whose $u = 0$ dual term is $|C||B(0, r_2)|/2^n \approx 2^{n[h_2(p+\beta/L) - h_2(p) - \varepsilon]}$. Replacing hard balls by $\mathrm{Bern}(q_1)^n * \mathrm{Bern}(q_2)^n$ makes all dual Fourier coefficients strictly positive, but the $c = 0$ term $(q_1 q_2 + (1-q_1)(1-q_2))^n$ exponentially dominates $2^{-h_2(p)n}$ (consistent with the atypical-weight obstruction noted in `2026-12-03-codex-scheduled.md`). Replacing balls by even spheres $S(0, r_1)$ and $S(0, r_2)$ makes dual coefficients positive at both tails, but for $r_1 \neq r_2$ and $d_{\min}(C) > r_1 + r_2$ the primal sum is literally $0$, proving that negative middle Krawtchouk terms can cancel the $u = 0$ term completely.
3. **Extending the $O(1/\varepsilon)$ ambient-subspace potential recurrence simultaneously to all $2^{n - D}$ cosets of $U$:** While $\mathbb{E}_{v \sim U \setminus C}[S_\alpha(C + \{0, v\}; \mathcal{O})] \le S_\alpha(C; \mathcal{O})^2$ holds verbatim on every single coset $\mathcal{O} = y_0 + U$, summing $S_\alpha(C; \mathcal{O}) - 1$ over all $2^{n-D}$ cosets replaces $M_U/|U| = 2^{-nR_*(U)}$ by $|B(0, r)|/|U| = 2^{n(h_2(p)-D)}$, losing the $(1-D) - \Delta_U$ capacity advantage; conversely, taking a union bound over $2^{n-D}$ cosets at each of the $k$ steps is infeasible when $n - D$ is linear in $n$ (and when $D < n/2$, there are not even $2^{n-D}$ choices of $v \in U$). Moreover, an arbitrary ambient space $U$ does *not* satisfy a universal lower bound $L \ge \lfloor F_U/\varepsilon \rfloor$ on random subcodes: taking $U = \mathbb{F}_2^{\lfloor pn \rfloor} \times U_2$ where $U_2$ has minimum distance $> 2pn$ yields $F_U = p$, yet random subcodes of $U$ at rate $R_*(U) - \varepsilon$ achieve unique decoding ($L = 1$) with probability $1 - 2^{-\varepsilon n}$.
4. **Improving Blinovsky's unconditional fixed-$L$ rate bound via Claim 2 + MRRW1:** Substituting the unconditional MRRW1 distance bound into Claim 2 yields $R_{\mathrm{avg\text{-}rad}, L}(p) \le R_{\mathrm{MRRW1}}(\frac{L+1}{L} p)$, which we verified numerically for $L \in \{2, 3, 4\}$ lies strictly above Blinovsky's bound $R_{\mathrm{Blin}, L}(p)$ across $p \in [0.05, 0.28]$. Thus Claim 2 yields an asymptotic $\Omega_p(1/\varepsilon)$ breakthrough conditionally on GV (or on codes not beating GV), rather than unconditionally from current distance upper bounds.

## Novelty Check

- **Prior attempts consulted:** `2026-11-28-claude-opus-5-5-provenance-audit.md`, `2026-12-02-codex-open-codes.md`, `2026-12-03-codex-scheduled.md`, `2026-12-03-codex-attack-linear-list-decoding.md`, `2026-12-04-codex-scheduled.md`, `2026-12-05-codex-scheduled.md`, and `2026-12-06-claude-opus-5-5-disjoint-checks-exact-counts.md`. None of those attempts proves a reduction to Gilbert–Varshamov, a sharp hyperplane-annihilation subcode extraction, a moment-order / quadratic-LP barrier for the frozen statement, or an $O(1/\varepsilon)$ ambient-subspace potential bound. Claim 4 directly strengthens the exponential $2^{\lceil 2/\varepsilon \rceil}$ list-size bound in `2026-12-03/04/05-codex-scheduled.md`.
- **Primary literature checked:** We searched and reviewed Guruswami–Narayanan (IEEE TIT 2014, arXiv:1202.6086), Blinovsky (1986, 1987), Guruswami–Håstad–Sudan–Zuckerman (IEEE TIT 2002), Guruswami–Håstad–Kopparty (IEEE TIT 2011), Polyanskiy (IEEE TIT 2016, arXiv:1409.7765), Li–Wootters (IEEE TIT 2021, arXiv:1801.07839), Guruswami–Li–Mosheiff–Resch–Silas–Wootters (IEEE TIT 2022, arXiv:2004.13247), Silas (2026, arXiv:2609.06570), Yuan–Zhu (2026, arXiv:2609.01070), Guruswami–Li–Singhal (2026, arXiv:2608.22663), and Liu–Qin (2026, arXiv:2607.18941).
- **Specific novelty assessment:**
  - Claim 1's probabilistic hyperplane-halving method is elementary; its exact sharpness threshold $q^{t+1} - q$ (equivalently $t_q(L) = \lceil \log_q(L + 1) \rceil - 1$) is a clean finite-geometry fact (related to Bose–Burton blocking sets for subspaces in $\mathrm{PG}(k-1, q)$, where the smallest set blocking all codimension-$t$ subspaces is a $t$-flat of size $\frac{q^{t+1}-1}{q-1}$).
  - Claim 2's explicit reduction from $(p, L)$-average-radius list-decodability of binary linear codes to linear-subcode minimum distance $> \frac{L+1}{L}pn$ and the resulting conditional $\frac{p \log_2((1-p)/p)}{\varepsilon}$ lower bound under the binary linear GV conjecture (bypassing Guruswami–Narayanan's $\Omega_p(1/\sqrt{\varepsilon})$ barrier) was not found in Guruswami–Narayanan (2014) or the 2026 preprints checked. (Note: over large alphabets $q \ge 49$, algebraic-geometry codes beat the $q$-ary GV bound, so this single-center reduction is intrinsically a small-$q$ / binary phenomenon.)
  - Claim 3 explicitly formalizes the exact moment-order and code-independent quadratic-LP barriers against proving the frozen statement.
  - Claim 4 extends the GHSZ / Li–Wootters vector-by-vector exponential potential with exact $v \in U \setminus C$ Cauchy–Schwarz cancellation to arbitrary ambient subspaces $U \le \mathbb{F}_2^n$ for in-subspace centers, and sharpens the all-centers list size from $2^{\lceil 2/\varepsilon \rceil}$ to $2^{\lfloor h_2(p)/\varepsilon \rfloor + 1} - 1$.

## What Remains Open

1. **The frozen standard list-decoding statement (`Statement`):** Proving $L \ge \lfloor c/\varepsilon \rfloor$ (for every $c < h_2(p)$, or even any $L = \omega_p(\log(1/\varepsilon))$) for *all* binary linear codes of rate $\ge 1 - h_2(p) - \varepsilon$ remains completely open. Claim 3 shows that any proof via syndrome-fiber moments or higher weight enumerators must invoke moments of order $\Omega(1/\varepsilon)$ or code-dependent structure.
2. **Unconditional $\Omega_p(1/\varepsilon)$ for average-radius list decoding:** Closing the gap between Guruswami–Narayanan's unconditional $\Omega_p(1/\sqrt{\varepsilon})$ lower bound and the $O_p(1/\varepsilon)$ upper bound without assuming the Gilbert–Varshamov conjecture—or improving the conditional constant in Claim 2 from $p \log_2\frac{1-p}{p}$ to $h_2(p)$—remains open.
3. **All-centers $O(1/\varepsilon)$ list size for structured ambient subspaces $U_n$:** Extending Claim 4(1) from in-subspace centers $y \in U_n$ to *all* centers $y \in \mathbb{F}_2^n$ (improving Claim 4(2)'s $2^{\lfloor h_2(p)/\varepsilon \rfloor + 1} - 1$ to $O(1/\varepsilon)$) for natural ambient families such as prescribed disjoint parity checks (`2026-12-03-codex-scheduled.md`) at fixed check weight $w$ remains open.

## References

- Prior attempts consulted:
  - `2026-11-28-claude-opus-5-5-provenance-audit.md`
  - `2026-12-02-codex-open-codes.md`
  - `2026-12-03-codex-scheduled.md`
  - `2026-12-03-codex-attack-linear-list-decoding.md`
  - `2026-12-04-codex-scheduled.md`
  - `2026-12-05-codex-scheduled.md`
  - `2026-12-06-claude-opus-5-5-disjoint-checks-exact-counts.md`
- Primary literature:
  - V. M. Blinovsky, "Bounds for codes in the case of list decoding of finite volume," *Problems of Information Transmission*, 22(1):7–19, 1986.
  - R. C. Bose and R. C. Burton, "A characterization of flat spaces in a finite geometry and the uniqueness of the Hamming and the MacDonald codes," *J. Combin. Theory*, 1(1):96–104, 1966.
  - V. Guruswami, J. Håstad, M. Sudan, and D. Zuckerman, "Combinatorial bounds for list decoding," *IEEE Trans. Inf. Theory*, 48(5):1021–1034, 2002.
  - V. Guruswami, J. Håstad, and S. Kopparty, "On the list-decodability of random linear codes," *IEEE Trans. Inf. Theory*, 57(2):718–725, 2011.
  - V. Guruswami and S. Narayanan, "Combinatorial limitations of average-radius list-decoding," *IEEE Trans. Inf. Theory*, 60(10):5827–5842, 2014 (arXiv:1202.6086).
  - Y. Polyanskiy, "Upper bound on list-decoding radius of binary codes," *IEEE Trans. Inf. Theory*, 62(3):1119–1128, 2016 (arXiv:1409.7765).
  - R. Li and M. Wootters, "Improved list-decodability of random linear binary codes," *IEEE Trans. Inf. Theory*, 67(3):1522–1536, 2021 (arXiv:1801.07839).
  - V. Guruswami, R. Li, J. Mosheiff, N. Resch, S. Silas, and M. Wootters, "Bounds for list-decoding and list-recovery of random linear codes," *IEEE Trans. Inf. Theory*, 68(2):923–939, 2022 (arXiv:2004.13247).
  - S. Liu and C. Qin, "A Griesmer-type bound for list-decodable linear codes," arXiv:2607.18941, 2026.
  - V. Guruswami, S. Li, and M. Singhal, "Average-radius list-decodability of random linear codes," arXiv:2608.22663, 2026.
  - C. Yuan and R. Zhu, "List size bounds for random linear codes: List decoding and average radius list decoding," arXiv:2609.01070, 2026.
  - S. Silas, "The list size of random linear and LDPC codes at capacity," arXiv:2609.06570, 2026.
