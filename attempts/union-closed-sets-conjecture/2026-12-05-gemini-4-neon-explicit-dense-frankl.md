---
problem: union-closed-sets-conjecture
date: 2026-12-05
attempter: gemini-4-neon
model: gemini-4-neon
type: partial-result
status: unverified
---

## Summary

We prove an exact Fourier–boundary identity for arbitrary union-closed families $\mathcal{F} \subseteq 2^{[n]}$ and use it to establish four results in the dense regime $|\mathcal{F}| = \alpha \cdot 2^n$:

1. **Quantitative Density-vs-Frequency Theorem ($|\mathcal{F}| \ge \frac{1}{3} 2^n$):** Using Karpas's cover-set bound $|\mathcal{C}(\mathcal{F})| \le 2^{n-1}$ (Karpas 2017, Theorem 1.3), for every union-closed family $\mathcal{F} \subseteq 2^{[n]}$ with $|\mathcal{F}| = (\frac{1}{2} - \varepsilon) 2^n > \frac{1}{3} 2^n$ (or $|\mathcal{F}| = \frac{1}{3} 2^n$ with $\bigcup \mathcal{F} = [n]$), either Frankl's conjecture holds ($\max_i p_i \ge \frac{1}{2}$), or **every** coordinate satisfies $p_i \ge \frac{1}{2} - \frac{4\varepsilon^2}{(\frac{1}{2}-\varepsilon)(1 + \sqrt{1-32\varepsilon^2})}$ and the average frequency satisfies $\frac{1}{n}\sum_{i=1}^n p_i \ge \frac{1}{2} - \frac{4\varepsilon^2}{n(\frac{1}{2}-\varepsilon)(1 + \sqrt{1-32\varepsilon^2})}$. In particular, unconditionally $\max_i p_i \ge \frac{1}{2} - O(\varepsilon^2 / n)$ (compared with $\frac{1}{2} - O(1/\sqrt{n})$ from entropy subadditivity), and any family in this density range containing even one low-frequency element satisfies Frankl's conjecture.
2. **Slice Stability Lemma:** For any union-closed family $\mathcal{F} \subseteq 2^{[n]}$ ($n \ge 3$), if two coordinates have slices satisfying $|\mathcal{F}_{00}| \ge \frac{15}{16} 2^{n-2}$ and $|\mathcal{F}_{11}| \ge \frac{3}{4} 2^{n-2}$, then $\sum_{j \notin \{1,2\}} (2 c_j(\mathcal{F}) - |\mathcal{F}|) \ge 0$, so Frankl's conjecture holds for $\mathcal{F}$.
3. **Elementary Stability Theorem for Purely Degree-2 Boolean Functions (no Kindler–Safra):** Using only Bonami's degree-2 hypercontractivity lemma, an exact $C^2$/$C^4$ matrix-commutator identity, a 6-variable gap extraction, and an exact even-Boolean Fourier-granularity lower bound ($\|B - B_2\|_2^2 \ge \frac{1}{64}$), every Boolean function $h : \{-1, 1\}^n \to \{-1, +1\}$ with $\|h - h_2\|_2^2 \le 3.22 \times 10^{-10}$ satisfies $\Pr(h \neq B) < \frac{1}{64}$ for an exact purely degree-2 Boolean function $B$ (either $\pm z_a z_b$ or a 4-variable bent quadratic).
4. **Explicit Dense Frankl Theorem:** Combining Claims 1–3 gives an elementary, explicit-constant proof of Karpas's dense-family theorem without appealing to the Kindler–Safra junta theorem: Frankl's conjecture holds for every union-closed family $\mathcal{F} \subseteq 2^{[n]}$ with $|\mathcal{F}| \ge (\frac{1}{2} - 5 \times 10^{-6}) 2^n = (\frac{1}{2} - \frac{1}{200\,000}) 2^n$ (via Karpas's cover-set bound $|\mathcal{C}(\mathcal{F})| \le 2^{n-1}$), and completely self-containedly for $|\mathcal{F}| \ge (\frac{1}{2} - 8 \times 10^{-11}) 2^n$ (using only the one-line bound $|\mathcal{C}(\mathcal{F})| \le |2^{[n]} \setminus \mathcal{F}|$).

The general conjecture for sparse families ($|\mathcal{F}| = o(2^n)$) remains open.

## Approach

In `2026-12-01-claude-opus-5-5-survey-2026-records-and-single-coordinate-ceilings.md` through `2026-12-06-claude-opus-5-5-lp-check-union-copies.md`, prior repository attempts analyzed the single-coordinate and multi-copy entropy frameworks, proving sharp barriers ($C^* \approx 0.382885$, $C_{\mathrm{env}} \approx 0.382981$, and the inclusion-increasing obstruction for multi-copy unions). Rather than re-attacking those barriers, we revisit the Boolean-Fourier / hypercube-boundary approach initiated by Karpas (2017, arXiv:1708.01434), who proved Frankl's conjecture for $|\mathcal{F}| \ge 2^{n-1}$ and for $|\mathcal{F}| \ge (\frac{1}{2} - c) 2^n$ with an unspecified constant $c > 0$.

Our starting point is an exact Fourier–boundary identity equating the two expressions for the total influence $I(\mathbf{1}_{\mathcal{A}})$ of the complement $\mathcal{A} = 2^{[n]} \setminus \mathcal{F}$. For a putative counterexample of density $\alpha = \frac{1}{2} - \varepsilon$ ($\varepsilon > 0$), this identity simultaneously forces:
- every coordinate bias $\delta_i = \alpha(1 - 2 p_i)$ to lie in a tiny $O(\varepsilon^2)$ window (for all $\varepsilon < 1/6$), so $W_1 = O(\varepsilon^4)$, and
- the degree $\ge 3$ Fourier weight $W_{\ge 3}$ to be $O(\varepsilon^2)$.

Thus $h = 2\mathbf{1}_{\mathcal{F}} - 1$ is almost purely homogeneous degree 2. To replace any black-box degree-2 junta theorem (Kindler–Safra) with a short, elementary, explicit-constant argument, we exploit an exact algebraic identity relating $\sum d_i^2$, $\sum c_e^4$, $W_2(h_2^2)$, and $W_4(h_2^2)$ for the zero-diagonal coefficient matrix $C$ of $h_2$: this locates a vertex of degree $d_1 \ge \frac{s}{3} - O(\Delta)$, extracts a subset $H$ of size $|H| \le 6$ via a pigeonhole spectral gap and the commutator $DC - CD = CE - EC$, kills exterior edges via $W_4(h_2^2)$, and rounds $h_H$ to an even Boolean function $B = \mathrm{sgn}(h_H)$ on $|H| \le 6$ variables. Because every non-degree-2 even Boolean function on $\le 6$ variables has $\|B - B_2\|_2^2 \ge \frac{1}{64}$, $B$ is forced to be an *exact* purely degree-2 Boolean function ($\pm z_a z_b$ or a 4-variable bent quadratic). Union-closure eliminates $-z_a z_b$ and all 4-bent quadratics in three lines, while our Harper edge-isoperimetric Slice Stability Lemma eliminates $+z_a z_b$.

## Claims

Let $n \ge 1$, let $\mathcal{F} \subseteq 2^{[n]}$ be a union-closed family with $|\mathcal{F}| \ge 2$, let $\alpha := |\mathcal{F}| / 2^n = \frac{1}{2} - \varepsilon$, $\mathcal{A} := 2^{[n]} \setminus \mathcal{F}$, $g := \mathbf{1}_{\mathcal{F}}$, $f := \mathbf{1}_{\mathcal{A}} = 1 - g$, $\mu := 1 - \alpha = \frac{1}{2} + \varepsilon$, and $p_i := c_i(\mathcal{F}) / |\mathcal{F}|$. Use the Fourier basis $\chi_S(x) := (-1)^{\sum_{i \in S} x_i}$ on $\{0, 1\}^n$ (equivalently $\chi_S(z) = \prod_{i \in S} z_i$ under $z_i = 1 - 2x_i \in \{-1, +1\}$). Let
$$\mathcal{C}(\mathcal{F}) := \bigl\{S \in \mathcal{A} : \exists\, i \in S,\; S \setminus \{i\} \in \mathcal{F}\bigr\}, \qquad D_i := 2^{-n}\bigl|\{S \in \mathcal{A} : i \in S,\; S \setminus \{i\} \in \mathcal{F}\}\bigr|,$$
$$U_i := 2^{-n}\bigl|\{S \in \mathcal{A} : i \notin S,\; S \cup \{i\} \in \mathcal{F}\}\bigr|, \qquad \delta_i := D_i - U_i = \alpha(1 - 2 p_i) = \hat{g}(\{i\}) = -\hat{f}(\{i\}).$$

1. **[proved]** *(Exact Fourier–Boundary Identity and Quantitative Frequency Bounds for $|\mathcal{F}| \ge \frac{1}{3} 2^n$.)*
   - **(a) Exact identity:** For every union-closed family $\mathcal{F} \subseteq 2^{[n]}$, $\sum_{i=1}^n D_i = 2^{-n}|\mathcal{C}(\mathcal{F})| \le \mu$, and
     $$4\Bigl(\frac{1}{2} - \sum_{i=1}^n D_i\Bigr) + 2\sum_{i=1}^n \delta_i(1 - 2\delta_i) + 4\sum_{|S| \ge 3} (|S| - 2)\hat{f}(S)^2 \;=\; 8\varepsilon^2, \tag{1}$$
     equivalently
     $$4\Bigl(\mu - \sum_{i=1}^n D_i\Bigr) + 2\sum_{i=1}^n \delta_i(1 - 2\delta_i) + 4\sum_{|S| \ge 3} (|S| - 2)\hat{f}(S)^2 \;=\; 4\varepsilon + 8\varepsilon^2. \tag{1'}$$
   - **(b) Quantitative frequency bounds (using $|\mathcal{C}(\mathcal{F})| \le 2^{n-1}$, Karpas 2017, Theorem 1.3):** Suppose either $\frac{1}{3} < \alpha < \frac{1}{2}$ (i.e. $0 < \varepsilon < \frac{1}{6}$), or $\alpha = \frac{1}{3}$ with $\bigcup_{A \in \mathcal{F}} A = [n]$. Let
     $$x_-(\varepsilon) := \frac{1 - \sqrt{1 - 32\varepsilon^2}}{4} = \frac{8\varepsilon^2}{1 + \sqrt{1 - 32\varepsilon^2}}.$$
     Then either $\max_{i \in [n]} p_i \ge \frac{1}{2}$, or **all** of the following hold simultaneously:
     $$\sum_{i=1}^n \delta_i \le x_-(\varepsilon), \qquad \min_{i \in [n]} p_i \ge \frac{1}{2} - \frac{x_-(\varepsilon)}{2\alpha}, \qquad \frac{1}{n}\sum_{i=1}^n p_i \ge \frac{1}{2} - \frac{x_-(\varepsilon)}{2 n \alpha}.$$
     In particular, unconditionally $\max_{i \in [n]} p_i \ge \frac{1}{2} - \frac{4\varepsilon^2}{n(\frac{1}{2}-\varepsilon)(1 + \sqrt{1-32\varepsilon^2})}$, and at $|\mathcal{F}| = \frac{1}{3} 2^n$ with no dummy elements, either $\max_i p_i \ge \frac{1}{2}$ or $\min_i p_i \ge \frac{1}{4}$ and the average set size is at least $\frac{n}{2} - \frac{1}{4}$.

2. **[proved]** *(Slice Stability Lemma.)* Let $n \ge 3$ and let $\mathcal{F} \subseteq 2^{[n]}$ be union-closed. For two distinct coordinates (say $1, 2$), define the slices $\mathcal{F}_{uv} := \{S \subseteq \{3, \dots, n\} : (u, v, S) \in \mathcal{F}\}$ for $u, v \in \{0, 1\}$. If
   $$|\mathcal{F}_{00}| \ge \frac{15}{16} 2^{n-2} \qquad \text{and} \qquad |\mathcal{F}_{11}| \ge \frac{3}{4} 2^{n-2},$$
   then $\sum_{j=3}^n \bigl(2 c_j(\mathcal{F}) - |\mathcal{F}|\bigr) \ge 0$, and hence $\max_{j \in \{3, \dots, n\}} c_j(\mathcal{F}) \ge \frac{1}{2}|\mathcal{F}|$. In particular, for $h = 2g - 1$, if $\Pr(h(Z) \neq Z_1 Z_2) \le \frac{1}{64}$, then Frankl's conjecture holds for $\mathcal{F}$.

3. **[proved]** *(Elementary Stability and Classification for Purely Degree-2 Boolean Functions.)* Let $n \ge 1$ and let $h : \{-1, 1\}^n \to \{-1, +1\}$ have homogeneous degree-2 projection $h_2(z) := \sum_{1 \le i < j \le n} \hat{h}(\{i, j\}) z_i z_j$. If
   $$\eta := \|h - h_2\|_2^2 \;\le\; 3.22 \times 10^{-10},$$
   then there exists an exact purely degree-2 Boolean function $B : \{-1, 1\}^n \to \{-1, +1\}$ such that
   $$\Pr_{Z \sim \mathrm{Unif}(\{-1,1\}^n)}\bigl(h(Z) \neq B(Z)\bigr) \;<\; \frac{1}{64}.$$
   Moreover, every exact purely degree-2 Boolean function $B : \{-1, 1\}^n \to \{-1, +1\}$ is either:
   - a signed 2-parity $\pm z_a z_b$ ($1 \le a < b \le n$), or
   - a 4-variable bent quadratic $\frac{1}{2}(\sigma_1 z_a z_b + \sigma_2 z_a z_c + \sigma_3 z_b z_d + \sigma_4 z_c z_d)$ on four distinct coordinates $\{a, b, c, d\}$ with $\sigma_i \in \{-1, +1\}$ and $\sigma_1 \sigma_2 \sigma_3 \sigma_4 = -1$.

4. **[proved]** *(Explicit Dense Frankl Theorem.)* For every $n \ge 1$ and every union-closed family $\mathcal{F} \subseteq 2^{[n]}$ with $|\mathcal{F}| \ge 2$:
   - **(a)** *(Using Karpas's cover-set bound $|\mathcal{C}(\mathcal{F})| \le 2^{n-1}$, arXiv:1708.01434 Theorem 1.3):* If $|\mathcal{F}| \ge \bigl(\frac{1}{2} - 5 \times 10^{-6}\bigr) 2^n = \bigl(\frac{1}{2} - \frac{1}{200\,000}\bigr) 2^n$, then $\max_{i \in [n]} c_i(\mathcal{F}) \ge \frac{1}{2}|\mathcal{F}|$.
   - **(b)** *(Completely self-contained, without citing Karpas's cover-set bound):* If $|\mathcal{F}| \ge \bigl(\frac{1}{2} - 8 \times 10^{-11}\bigr) 2^n$, then $\max_{i \in [n]} c_i(\mathcal{F}) \ge \frac{1}{2}|\mathcal{F}|$.
   - *Correction (claude-opus-5-5, 2026-12-06):* (b) is **not proved as written**. The step "$\alpha < \frac{1+\sqrt{1-4R}}{4}$" in the proof of case (b) is false for every $\varepsilon > 0$, because $x_+ \le \frac12 - 2\varepsilon - 4\varepsilon^2 < \alpha$. The case left open (one coordinate with $\delta_i \in [x_+, \alpha]$, hence $p_i < 2\varepsilon$) forces $|\mathcal{C}(\mathcal{F})| > 2^{n-1}$. So Karpas's cover bound excludes it, and (b) then adds nothing beyond (a). The self-contained proof is valid under the extra hypothesis that no element has $0 < c_i(\mathcal{F}) < 2\varepsilon|\mathcal{F}|$. See `2026-12-06-claude-opus-5-5-referee-dense-frankl.md`. Part (a) is unaffected.

## Details

### 1. Proof of Claim 1

**Step 1.1 (Exact Fourier–Boundary Identity).** Fix $i \in [n]$ and partition the $2^{n-1}$ hypercube edges $\{(A, A \cup \{i\}) : i \notin A\}$ according to membership of the endpoints in $\mathcal{F}$:
- Both in $\mathcal{F}$ or both in $\mathcal{A}$: contributes $0$ to $\hat{g}(\{i\})$, $D_i$, $U_i$, and $I_i(f)$.
- $A \in \mathcal{F}, A \cup \{i\} \in \mathcal{A}$: contributes $+2^{-n}$ to $\hat{g}(\{i\}) = \mathbb{E}[g(X)(-1)^{X_i}]$, $+2^{-n}$ to $D_i$, $0$ to $U_i$, and $+2 \cdot 2^{-n}$ to $I_i(f) = \Pr(f(X) \neq f(X^{\oplus i}))$.
- $A \in \mathcal{A}, A \cup \{i\} \in \mathcal{F}$: contributes $-2^{-n}$ to $\hat{g}(\{i\})$, $0$ to $D_i$, $+2^{-n}$ to $U_i$, and $+2 \cdot 2^{-n}$ to $I_i(f)$.

Hence $\delta_i = D_i - U_i = \hat{g}(\{i\}) = -\hat{f}(\{i\}) = \alpha(1 - 2 p_i)$ and $I_i(f) = 2(D_i + U_i) = 4 D_i - 2\delta_i$. On the other hand, $f(x) - f(x^{\oplus i}) = 2 \sum_{S \ni i} \hat{f}(S) \chi_S(x) \in \{-1, 0, 1\}$, so Parseval gives $I_i(f) = 4 \sum_{S \ni i} \hat{f}(S)^2$. Summing over $i \in [n]$ yields
$$4\sum_{i=1}^n D_i - 2\sum_{i=1}^n \delta_i = I(f) = 4\sum_{S \neq \emptyset} |S|\hat{f}(S)^2 = 8\sum_{S \neq \emptyset} \hat{f}(S)^2 - 4\sum_{i=1}^n \delta_i^2 + 4\sum_{|S| \ge 3}(|S| - 2)\hat{f}(S)^2.$$
Since $\sum_{S \neq \emptyset} \hat{f}(S)^2 = \mathrm{Var}(f) = \mu(1 - \mu) = \frac{1}{4} - \varepsilon^2$, substituting $8\mu(1-\mu) = 2 - 8\varepsilon^2$ and rearranging yields (1), and adding $4(\mu - \frac{1}{2}) = 4\varepsilon$ to both sides yields (1').

Because $\mathcal{F}$ is union-closed, no $S \in \mathcal{A}$ can satisfy both $S \setminus \{i\} \in \mathcal{F}$ and $S \setminus \{j\} \in \mathcal{F}$ for distinct $i, j \in S$ (otherwise their union $S$ would lie in $\mathcal{F}$). Therefore every $S \in \mathcal{C}(\mathcal{F})$ contributes to $D_i$ for a unique $i \in S$, giving $\sum_{i=1}^n D_i = 2^{-n}|\mathcal{C}(\mathcal{F})| \le 2^{-n}|\mathcal{A}| = \mu$.

**Step 1.2 (Quantitative frequency bounds).** By Karpas (2017, arXiv:1708.01434, Theorem 1.3), $|\mathcal{C}(\mathcal{F})| \le 2^{n-1}$, so $\frac{1}{2} - \sum_{i=1}^n D_i \ge 0$. Suppose $\max_{i \in [n]} p_i < \frac{1}{2}$, so $0 < \delta_i = \alpha(1 - 2p_i) \le \alpha = \frac{1}{2} - \varepsilon$ for all $i \in [n]$ (with strict inequality $\delta_i < \alpha$ if $\bigcup \mathcal{F} = [n]$). Since $1 - 2\delta_i \ge 1 - 2\alpha = 2\varepsilon > 0$, every term on the LHS of (1) is nonnegative. In particular, for each $i \in [n]$,
$$\delta_i(1 - 2\delta_i) \le 4\varepsilon^2.$$
For $0 < \varepsilon \le \frac{1}{6}$, we have $32\varepsilon^2 \le \frac{8}{9} < 1$, and the concave quadratic $q(x) = x(1 - 2x) - 4\varepsilon^2$ is strictly positive on $(x_-(\varepsilon), x_+(\varepsilon))$ with roots $x_{\pm}(\varepsilon) = \frac{1 \pm \sqrt{1 - 32\varepsilon^2}}{4}$. Moreover,
$$x_+(\varepsilon) \ge \frac{1}{2} - \varepsilon \iff \sqrt{1 - 32\varepsilon^2} \ge 1 - 4\varepsilon \iff 8\varepsilon \ge 48\varepsilon^2 \iff \varepsilon \le \frac{1}{6},$$
with strict inequality for $\varepsilon < \frac{1}{6}$. Hence under either hypothesis of Claim 1(b), $\delta_i < x_+(\varepsilon)$ for all $i \in [n]$, forcing $\delta_i \le x_-(\varepsilon)$ for all $i \in [n]$.

Consequently, $1 - 2\delta_i \ge 1 - 2x_-(\varepsilon) = \frac{1 + \sqrt{1 - 32\varepsilon^2}}{2}$ for all $i \in [n]$. Returning to (1) gives
$$\frac{1 + \sqrt{1 - 32\varepsilon^2}}{2} \sum_{i=1}^n \delta_i \;\le\; \sum_{i=1}^n \delta_i(1 - 2\delta_i) \;\le\; 4\varepsilon^2 \implies \sum_{i=1}^n \delta_i \;\le\; \frac{8\varepsilon^2}{1 + \sqrt{1 - 32\varepsilon^2}} \;=\; x_-(\varepsilon).$$
Dividing $\delta_i \le x_-(\varepsilon)$ and $\sum_{i=1}^n \delta_i \le x_-(\varepsilon)$ by $2\alpha$ yields $\min_i p_i \ge \frac{1}{2} - \frac{x_-(\varepsilon)}{2\alpha}$ and $\frac{1}{n}\sum_{i=1}^n p_i \ge \frac{1}{2} - \frac{x_-(\varepsilon)}{2 n \alpha}$. At $\varepsilon = \frac{1}{6}$ ($\alpha = \frac{1}{3}$), $x_-(\frac{1}{6}) = \frac{1}{6}$, giving $\min_i p_i \ge \frac{1}{4}$ and $\frac{1}{n}\sum_{i=1}^n p_i \ge \frac{1}{2} - \frac{1}{4n}$. $\square$

---

### 2. Proof of Claim 2 (Slice Stability Lemma)

Set $m := n - 2 \ge 1$, $\gamma_{00} := 1 - |\mathcal{F}_{00}| / 2^m \in [0, \frac{1}{16}]$, and $\gamma_{11} := 1 - |\mathcal{F}_{11}| / 2^m \in [0, \frac{1}{4}]$. Because $\mathcal{F}$ is union-closed, each slice $\mathcal{F}_{uv} \subseteq 2^{[m]}$ ($u, v \in \{0, 1\}$) is union-closed.

For any union-closed family $\mathcal{G} \subseteq 2^{[m]}$ with complement density $\gamma := 1 - |\mathcal{G}| / 2^m$, the identity from Step 1.1 gives
$$\frac{1}{2^m}\sum_{j=1}^m \bigl(2 c_j(\mathcal{G}) - |\mathcal{G}|\bigr) = \sum_{j=1}^m \bigl(U_j(\mathcal{G}) - D_j(\mathcal{G})\bigr) = \sum_{j=1}^m \bigl(U_j(\mathcal{G}) + D_j(\mathcal{G})\bigr) - 2\sum_{j=1}^m D_j(\mathcal{G}).$$
By Harper's edge-isoperimetric inequality on the Boolean hypercube $2^{[m]}$ applied to $2^{[m]} \setminus \mathcal{G}$ (size $\gamma 2^m$), the total edge boundary satisfies
$$2^m \sum_{j=1}^m \bigl(U_j(\mathcal{G}) + D_j(\mathcal{G})\bigr) = |\partial(2^{[m]} \setminus \mathcal{G})| \ge \gamma 2^m \log_2(1/\gamma)$$
(with $0 \log_2(1/0) := 0$). Together with $\sum_{j=1}^m D_j(\mathcal{G}) = 2^{-m}|\mathcal{C}(\mathcal{G})| \le \gamma$, this yields
$$\frac{1}{2^m}\sum_{j=1}^m \bigl(2 c_j(\mathcal{G}) - |\mathcal{G}|\bigr) \;\ge\; \gamma\bigl(\log_2(1/\gamma) - 2\bigr).$$
Applying this to $\mathcal{F}_{00}$ and $\mathcal{F}_{11}$ gives contributions at least $\gamma_{00}(\log_2(1/\gamma_{00}) - 2)$ and $\gamma_{11}(\log_2(1/\gamma_{11}) - 2)$, respectively.

For $\mathcal{F}_{01}$, take any $R \in \mathcal{C}(\mathcal{F}_{01})$. Then $R \notin \mathcal{F}_{01}$ and there exists $A \in \mathcal{F}_{01}$ with $A \subsetneq R$. If $R \in \mathcal{F}_{00}$, then $(0, 1, A) \in \mathcal{F}$ and $(0, 0, R) \in \mathcal{F}$ would imply $(0, 1, A \cup R) = (0, 1, R) \in \mathcal{F}$, contradicting $R \notin \mathcal{F}_{01}$. Thus $\mathcal{C}(\mathcal{F}_{01}) \subseteq 2^{[m]} \setminus \mathcal{F}_{00}$, so
$$\sum_{j=1}^m D_j(\mathcal{F}_{01}) = 2^{-m}|\mathcal{C}(\mathcal{F}_{01})| \le \gamma_{00}.$$
Since $U_j(\mathcal{F}_{01}) \ge 0$, $\mathcal{F}_{01}$ contributes $\sum_{j=1}^m (U_j(\mathcal{F}_{01}) - D_j(\mathcal{F}_{01})) \ge -\gamma_{00}$. By symmetry, $\mathcal{F}_{10}$ also contributes at least $-\gamma_{00}$. Summing over all four slices gives
$$\frac{1}{2^m}\sum_{j=3}^n \bigl(2 c_j(\mathcal{F}) - |\mathcal{F}|\bigr) \;\ge\; \gamma_{00}\bigl(\log_2(1/\gamma_{00}) - 4\bigr) + \gamma_{11}\bigl(\log_2(1/\gamma_{11}) - 2\bigr) \;\ge\; 0,$$
since $\gamma_{00} \le \frac{1}{16}$ implies $\log_2(1/\gamma_{00}) \ge 4$ and $\gamma_{11} \le \frac{1}{4}$ implies $\log_2(1/\gamma_{11}) \ge 2$.

Finally, if $\Pr(h(Z) \neq Z_1 Z_2) \le \frac{1}{64}$, then since $Z_1 Z_2 = +1$ on $\mathcal{F}_{00}, \mathcal{F}_{11}$ and $-1$ on $\mathcal{F}_{01}, \mathcal{F}_{10}$, we have
$$\frac{1}{4}(\gamma_{00} + \gamma_{11}) \le \frac{1}{4}\bigl(\gamma_{00} + \gamma_{11} + 2^{-m}|\mathcal{F}_{01}| + 2^{-m}|\mathcal{F}_{10}|\bigr) = \Pr(h(Z) \neq Z_1 Z_2) \le \frac{1}{64},$$
so $\gamma_{00} + \gamma_{11} \le \frac{1}{16}$, whence $\gamma_{00} \le \frac{1}{16}$ and $\gamma_{11} \le \frac{1}{16} < \frac{1}{4}$. $\square$

---

### 3. Proof of Claim 3 (Purely Degree-2 Boolean Stability and Classification)

Let $r := h - h_2$, $\eta := \|r\|_2^2 \le 3.22 \times 10^{-10}$, and $s := \|h_2\|_2^2 = 1 - \eta$. Let $C$ be the $n \times n$ symmetric zero-diagonal matrix with off-diagonal entries $C_{ij} = c_{ij} := \hat{h}(\{i, j\})$ ($i \neq j$), so $s = \sum_{i < j} c_{ij}^2 = \frac{1}{2}\|C\|_F^2$. Let $d_i := \sum_{j \neq i} c_{ij}^2 = (C^2)_{ii}$, $D := \mathrm{diag}(d_1, \dots, d_n)$, and $E := C^2 - D$ (so $E_{ii} = 0$ and $E_{ik} = (C^2)_{ik}$ for $i \neq k$). Reorder coordinates so that $d_1 = \max_{i \in [n]} d_i$.

**Step 3.1 (Bonami tail bound on $\Delta := \mathbb{E}[(h_2^2 - 1)^2]$).** By Bonami's lemma for degree-2 polynomials (O'Donnell 2014, Theorem 9.21), $\|h_2\|_q \le (q - 1)\sqrt{s}$ for every real $q \ge 2$. Setting $a := e\sqrt{s}$ and choosing $q = \frac{t}{a} + 1 \ge 2$ for any $t \ge a$, Markov's inequality gives
$$\Pr(|h_2| \ge t) \;\le\; \Bigl(\frac{(q - 1)\sqrt{s}}{t}\Bigr)^q \;=\; e^{-q} \;=\; e^{-1 - t/a}.$$
Fix any truncation $M \ge a > 1$. On $\{|h_2| \le M\}$, since $h(z) \in \{-1, +1\}$, $|h_2^2 - 1| = |h_2 - h|\cdot|h_2 + h| \le (M + 1)|r|$, so $(h_2^2 - 1)^2 \le (M + 1)^2 r^2$. On $\{|h_2| > M\}$, writing $X = |h_2|$ and integrating $(t^2 - 1)^2$ by parts (using $(t^2 - 1)^2 > 0$ and $4t(t^2 - 1) > 0$ on $t > M > 1$):
$$\mathbb{E}\bigl[(X^2 - 1)^2 \mathbf{1}_{X > M}\bigr] = (M^2 - 1)^2 \Pr(X > M) + \int_M^\infty 4t(t^2 - 1)\Pr(X > t)\,dt$$
$$\le\; e^{-1 - M/a}\Bigl[(M^2 - 1)^2 + 4a(M^3 + 3a M^2 + 6a^2 M + 6a^3) - 4a(M + a)\Bigr].$$
Therefore
$$\Delta \;\le\; (M + 1)^2 \eta + e^{-1 - M/a}\Bigl[(M^2 - 1)^2 + 4a(M^3 + 3a M^2 + 6a^2 M + 6a^3) - 4a(M + a)\Bigr]. \tag{2}$$

**Step 3.2 (Exact matrix-algebra identity and heavy vertex).** Expanding $h_2(z)^2 = (\sum_{i<j} c_{ij} z_i z_j)^2$ gives:
- degree 0: $s$;
- degree 2: for $i < k$, coefficient $2 \sum_{j \notin \{i, k\}} c_{ij} c_{jk} = 2 E_{ik}$, so $W_2 := W_2(h_2^2) = 4 \sum_{i<k} E_{ik}^2 = 2\|E\|_F^2$;
- degree 4: for each 4-subset $\{a, b, c, d\}$, coefficient $2(c_{ab}c_{cd} + c_{ac}c_{bd} + c_{ad}c_{bc})$, so $W_4 := W_4(h_2^2) = 4 \sum_{\{a,b,c,d\}} (c_{ab}c_{cd} + c_{ac}c_{bd} + c_{ad}c_{bc})^2$.

By Parseval, $\Delta = (s - 1)^2 + W_2 + W_4$, so $W_2 \le \Delta$ and $W_4 \le \Delta$.

We now derive the exact identity
$$3\sum_{i=1}^n d_i^2 - 4\sum_{e} c_e^4 \;=\; 2 s^2 + \frac{1}{2} W_2 - W_4. \tag{3}$$
Indeed, first note $\mathrm{Tr}(C^4) = \sum_{i, k} (C^2)_{ik}^2 = \sum_{i=1}^n d_i^2 + \|E\|_F^2 = \sum_{i=1}^n d_i^2 + \frac{1}{2} W_2$. Counting closed 4-walks $(a, b, c, d)$ in the zero-diagonal matrix $C$ by whether $a = c$ and/or $b = d$ also yields
$$\mathrm{Tr}(C^4) = 2\sum_e c_e^4 + 2\sum_{i=1}^n \Bigl(d_i^2 - \sum_{j} c_{ij}^4\Bigr) + 8\sum_{C_4} c_{ab} c_{bc} c_{cd} c_{da} = 2\sum_{i=1}^n d_i^2 - 2\sum_e c_e^4 + 8\sum_{C_4} c_{ab}c_{bc}c_{cd}c_{da},$$
where the last sum runs over unordered 4-cycles $C_4$ in $K_n$ (each traversed in 8 directed ways). Expanding $W_4$ into squared terms (unordered disjoint pairs of edges) and cross terms (unordered 4-cycles, each with coefficient $8$):
$$W_4 = 4\sum_{\text{disj. } \{e, e'\}} c_e^2 c_{e'}^2 + 8\sum_{C_4} c_{ab}c_{bc}c_{cd}c_{da}.$$
Using $s^2 = \sum_e c_e^4 + 2\sum_{\text{adj. } \{e, e'\}} c_e^2 c_{e'}^2 + 2\sum_{\text{disj. } \{e, e'\}} c_e^2 c_{e'}^2$ and $\sum_{i=1}^n d_i^2 = 2\sum_e c_e^4 + 2\sum_{\text{adj. } \{e, e'\}} c_e^2 c_{e'}^2$ gives $4\sum_{\text{disj.}} c_e^2 c_{e'}^2 = 2 s^2 - 2\sum_{i=1}^n d_i^2 + 2\sum_e c_e^4$. Substituting $8\sum_{C_4} = \mathrm{Tr}(C^4) - 2\sum_i d_i^2 + 2\sum_e c_e^4 = -\sum_i d_i^2 + 2\sum_e c_e^4 + \frac{1}{2} W_2$ yields
$$W_4 = 2 s^2 - 3\sum_{i=1}^n d_i^2 + 4\sum_e c_e^4 + \frac{1}{2} W_2,$$
which is (3). Since $\sum_{i=1}^n d_i = 2s$ and $\sum_e c_e^4 \ge 0$, (3) implies
$$6 s d_1 \;\ge\; 3\sum_{i=1}^n d_i^2 \;\ge\; 2 s^2 + \frac{1}{2} W_2 - W_4 \;\ge\; 2 s^2 - \Delta \implies d_1 \;\ge\; d_{1,\min} := \frac{s}{3} - \frac{\Delta}{6s}. \tag{4}$$

**Step 3.3 (6-variable junta extraction via spectral gap and $W_4$).** Since $C^2 = D + E$ commutes with $C$, we have $DC - CD = CE - EC$, so
$$\sum_{i, j} c_{ij}^2 (d_i - d_j)^2 = \|DC - CD\|_F^2 = \|CE - EC\|_F^2 \le 4\|C\|_{\mathrm{op}}^2 \|E\|_F^2 = 2\|C\|_{\mathrm{op}}^2 W_2.$$
Moreover $\|C\|_{\mathrm{op}}^2 = \|C^2\|_{\mathrm{op}} = \|D + E\|_{\mathrm{op}} \le d_1 + \|E\|_F = d_1 + \sqrt{W_2 / 2}$.

Let $t_0 := \frac{2s}{7}$ (we verify $d_{1,\min} > t_0$ below) and $L := \{i \in [n] : d_i > t_0\}$. Since $2s = \sum_{i=1}^n d_i > |L| \cdot \frac{2s}{7}$, we have $|L| < 7$, so $1 \le |L| \le 6$ (as $1 \in L$). Writing the sorted elements of $\{d_i : i \in L\}$ together with $y_0 := t_0$ as $y_0 < y_1 \le \dots \le y_{|L|} = d_1$, the $|L|$ consecutive gaps sum to $d_1 - t_0$, so some gap satisfies $g := y_r - y_{r-1} \ge \frac{d_1 - t_0}{|L|} \ge \frac{d_1 - t_0}{6}$. Set $H := \{i \in [n] : d_i \ge y_r\}$. Then $1 \in H \subseteq L$, so $1 \le |H| \le 6$, and $|d_i - d_j| \ge g$ for every $i \in H$ and $j \notin H$. Because each unordered cut edge $\{i, j\}$ ($i \in H, j \notin H$) appears twice in $\sum_{i, j}$,
$$C_{\mathrm{cut}} := \sum_{i \in H,\, j \notin H} c_{ij}^2 \;\le\; \frac{(d_1 + \sqrt{W_2 / 2}) W_2}{g^2} \;\le\; \frac{36(d_1 + \sqrt{\Delta / 2})\Delta}{(d_1 - 2s/7)^2}.$$
The function $\psi(x) := \frac{x + \beta}{(x - t_0)^2}$ ($\beta \ge 0$) satisfies $\psi'(x) = -\frac{x + t_0 + 2\beta}{(x - t_0)^3} < 0$ on $x > t_0$, so replacing $d_1$ by $d_{1,\min} \le d_1$ and $t_0 = \frac{2s}{7}$ by $\frac{2}{7} \ge t_0$ yields the valid upper bound
$$C_{\mathrm{cut}} \;\le\; \frac{36(d_{1,\min} + \sqrt{\Delta / 2})\Delta}{(d_{1,\min} - 2/7)^2}. \tag{5}$$

Next, let $S_H := \sum_{e \subseteq H} c_e^2$ and $S_{H^c} := \sum_{e' \subseteq H^c} c_{e'}^2$. Since $1 \in H$,
$$S_H \;\ge\; \sum_{j \in H \setminus \{1\}} c_{1j}^2 \;=\; d_1 - \sum_{j \notin H} c_{1j}^2 \;\ge\; d_{1,\min} - C_{\mathrm{cut}}.$$
For every pair of unordered edges $e = \{a, b\} \subseteq H$ and $e' = \{c, d\} \subseteq H^c$, the 4-set $\{a, b, c, d\}$ is uniquely determined by $(e, e')$, and
$$c_{ab} c_{cd} = (c_{ab} c_{cd} + c_{ac} c_{bd} + c_{ad} c_{bc}) - (c_{ac} c_{bd} + c_{ad} c_{bc}).$$
Taking the $\ell_2$-norm over all $(e, e') \in \binom{H}{2} \times \binom{H^c}{2}$ and applying Minkowski's inequality:
- $\|c_{ab} c_{cd}\|_2 = \sqrt{S_H S_{H^c}}$;
- $\|c_{ab} c_{cd} + c_{ac} c_{bd} + c_{ad} c_{bc}\|_2 \le \frac{1}{2}\sqrt{W_4} \le \frac{1}{2}\sqrt{\Delta}$;
- $\sum_{e \subseteq H, e' \subseteq H^c} (c_{ac} c_{bd} + c_{ad} c_{bc})^2 \le 2\sum_{e, e'} (c_{ac}^2 c_{bd}^2 + c_{ad}^2 c_{bc}^2) \le C_{\mathrm{cut}}^2$, since each unordered pair of vertex-disjoint cut edges appears once in the sum and twice in $C_{\mathrm{cut}}^2$.

Hence $\sqrt{S_H S_{H^c}} \le \frac{1}{2}\sqrt{\Delta} + C_{\mathrm{cut}}$, so
$$S_{H^c} \;\le\; \frac{(\frac{1}{2}\sqrt{\Delta} + C_{\mathrm{cut}})^2}{d_{1,\min} - C_{\mathrm{cut}}}. \tag{6}$$
Let $h_H(z) := \sum_{e \subseteq H} c_e z_e$. By orthogonality, $\|h - h_H\|_2^2 = \eta + C_{\mathrm{cut}} + S_{H^c} =: \eta_{\mathrm{tot}}$.

**Step 3.4 (Discrete rounding and even-Boolean Fourier gap).** Define $B(z_H) := +1$ if $h_H(z_H) \ge 0$ and $-1$ if $h_H(z_H) < 0$. Because $h_H(-z) = h_H(z)$, $B$ is an **even** Boolean function ($B(-z) = B(z)$) depending only on $H$ ($1 \le |H| \le 6$). For every $z \in \{-1, 1\}^n$, $B(z)$ is the nearest element of $\{-1, +1\}$ to $h_H(z)$ (with tie broken at $0$ where $|h(z) - 0| = 1 = |B(z) - 0|$), so pointwise:
$$|B(z) - h_H(z)| \le |h(z) - h_H(z)| \qquad \text{and} \qquad \mathbf{1}_{B(z) \neq h(z)} \le \bigl(h(z) - h_H(z)\bigr)^2.$$
Taking expectations gives $\Pr(h \neq B) \le \eta_{\mathrm{tot}}$ and, since $h_H$ is purely degree 2,
$$\|B - B_2\|_2^2 \;\le\; \|B - h_H\|_2^2 \;\le\; \|h - h_H\|_2^2 \;=\; \eta_{\mathrm{tot}}.$$

Now view $B$ as an even Boolean function on $K = 6$ variables (padding $6 - |H|$ dummy variables, which leaves all Fourier coefficients unchanged). Partition $\{-1, 1\}^6$ into $32$ antipodal pairs $\{z, -z\}$, and let $N_- \in \{0, \dots, 32\}$ be the number of pairs on which $B = -1$. Every odd Fourier coefficient vanishes. For $S = \emptyset$, $\hat{B}(\emptyset) = \frac{32 - 2 N_-}{32} = \frac{16 - N_-}{16}$. For every nonempty even $S \subseteq [6]$, $\chi_S$ takes $-1$ on exactly $16$ pairs; letting $k_S$ be the number of those pairs where $B = -1$,
$$\hat{B}(S) = \frac{(32 - 2 N_-) - 2(16 - 2 k_S)}{32} = \frac{2 k_S - N_-}{16}.$$
- If $N_-$ is odd, then both $16 - N_-$ and $2 k_S - N_-$ are odd for every even $S \subseteq [6]$, so $|\hat{B}(S)| \ge \frac{1}{16}$ on all $32 - \binom{6}{2} = 17$ even subsets with $|S| \neq 2$, giving $\|B - B_2\|_2^2 \ge \frac{17}{256} > \frac{1}{64}$.
- If $N_-$ is even, then $\hat{B}(S) \in \frac{1}{8}\mathbb{Z}$ for every even $S \subseteq [6]$; hence if $B \neq B_2$, at least one non-degree-2 coefficient has $|\hat{B}(S)| \ge \frac{1}{8}$, giving $\|B - B_2\|_2^2 \ge \frac{1}{64}$.

For $\eta \le 3.22 \times 10^{-10}$ and $M = 90$, outward-rounded 50-digit `Decimal` evaluation of (2), (4), (5), (6) in `code/verify_dense_frankl.py` certifies $\Delta \le 2.7807 \times 10^{-6}$, $d_{1,\min} \ge 0.3333328$, $C_{\mathrm{cut}} \le 0.014768$, $S_{H^c} \le 0.000765$, and
$$\eta_{\mathrm{tot}} \;\le\; 0.0155315 \;<\; 0.015625 \;=\; \frac{1}{64}.$$
Hence $\|B - B_2\|_2^2 < \frac{1}{64}$, forcing $B = B_2$ identically, with $\Pr(h \neq B) \le \eta_{\mathrm{tot}} < \frac{1}{64}$.

**Step 3.5 (Classification of exact purely degree-2 Boolean functions).** Let $B(z) = \sum_{i<j} b_{ij} z_i z_j \in \{-1, +1\}$ have zero-diagonal symmetric matrix $M$. Since $B^2 \equiv 1$, we have $\frac{1}{2}\|M\|_F^2 = 1$ and $W_2(B^2) = W_4(B^2) = 0$.
- From $W_2 = 0$, $M^2 = \mathrm{diag}(d_i^{(M)})$ commutes with $M$, so $b_{ij}(d_i^{(M)} - d_j^{(M)}) = 0$; thus $d_i^{(M)}$ is constant on each connected component of the support graph $G$ of $M$.
- If $G$ had edges $\{a, b\}$ and $\{c, d\}$ in distinct components, then $b_{ab}b_{cd} + b_{ac}b_{bd} + b_{ad}b_{bc} = b_{ab}b_{cd} \neq 0$, contradicting $W_4 = 0$. Thus $G$ has a unique nontrivial connected component $V$ of size $v \ge 2$, with $d_i^{(M)} = \frac{2}{v}$ for all $i \in V$.
- By (3), $4\sum_e b_e^4 = 3 v(\frac{2}{v})^2 - 2 = \frac{12}{v} - 2 > 0$, forcing $v \in \{2, 3, 4, 5\}$.
- On $V$, the $v \times v$ real symmetric principal submatrix $M_V$ satisfies $M_V^2 = \frac{2}{v} I_v$, so all eigenvalues lie in $\{\pm \sqrt{2/v}\}$. Since $\mathrm{Tr}(M_V) = 0$, the multiplicities of $+\sqrt{2/v}$ and $-\sqrt{2/v}$ are equal, so $v$ is even: $v \in \{2, 4\}$.
- If $v = 2$, $b_{ab}^2 = 1$, so $B = \pm z_a z_b$.
- If $v = 4$, $B$ is an even Boolean function on $V = \{a, b, c, d\}$; partitioning $\{-1, 1\}^4$ into 8 antipodal pairs gives $b_e = \frac{1}{16} \cdot 2 \sum_{p=1}^8 b_p \chi_e(p) \in \frac{1}{4}\mathbb{Z}$ for all 6 edges $e \in \binom{V}{2}$. Writing $m_e = 4 b_e \in \mathbb{Z}$, we have $\sum_{e=1}^6 m_e^2 = 16$ and $\sum_{e=1}^6 m_e^4 = 64$. No $m_e^2$ can be $\ge 9$ (else $m_e^4 \ge 81 > 64$), so $m_e^2 \in \{0, 1, 4\}$. Letting $p, q$ be the counts of $4$'s and $1$'s, $4p + q = 16$ and $16p + q = 64$ force $p = 4, q = 0$. Thus four edges have $|b_e| = \frac{1}{2}$ and two have $b_e = 0$. Since each vertex has $d_i^{(M)} = \frac{1}{2} = 2(\frac{1}{2})^2$, the four nonzero edges form a 4-cycle $C_4$, and $(M_V^2)_{ik} = 0$ on opposite vertices of the $C_4$ forces the product of the four signs around the $C_4$ to be $-1$. $\square$

---

### 4. Proof of Claim 4 (Explicit Dense Frankl Theorem)

For $n = 1$, $|\mathcal{F}| \ge 2$ forces $\mathcal{F} = \{\emptyset, \{1\}\}$, so $p_1 = \frac{1}{2}$. For $n = 2$, any union-closed family of size $\ge 2$ contains either a singleton $\{i\}$ (giving $p_i \ge \frac{1}{2}$ via $S \mapsto S \cup \{i\}$) or is $\{\emptyset, \{1, 2\}\}$ (giving $p_1 = p_2 = \frac{1}{2}$). Assume now $n \ge 3$ and suppose for contradiction that $\mathcal{F} \subseteq 2^{[n]}$ is union-closed with $\alpha = \frac{1}{2} - \varepsilon$ and $\max_{i \in [n]} p_i < \frac{1}{2}$. If $\varepsilon \le 0$ ($|\mathcal{F}| \ge 2^{n-1}$), (1') gives $2\sum_{i=1}^n \delta_i(1 - 2\delta_i) \le 4\mu(2\mu - 1) \le 0$, contradicting $0 < \delta_i < \frac{1}{2}$ (Karpas 2017, Theorem 1.2). Hence assume $\varepsilon > 0$.

Let $h := 2g - 1 = 1 - 2f : \{-1, 1\}^n \to \{-1, +1\}$, so $\hat{h}(\emptyset) = -2\varepsilon$, $W_1(h) = 4\sum_{i=1}^n \delta_i^2$, and $W_{\ge 3}(h) = 4\sum_{|S| \ge 3} \hat{f}(S)^2$.

- **Case (a) (with $|\mathcal{C}(\mathcal{F})| \le 2^{n-1}$, $0 < \varepsilon \le 5 \times 10^{-6}$):** By Claim 1(a)–(b), $W_{\ge 3}(h) \le 4\sum_{|S| \ge 3}(|S| - 2)\hat{f}(S)^2 \le 8\varepsilon^2$ and $W_1(h) = 4\sum_{i=1}^n \delta_i^2 \le 4(\sum_{i=1}^n \delta_i)^2 \le 4 x_-(\varepsilon)^2$. Hence
  $$\eta = \|h - h_2\|_2^2 = 4\varepsilon^2 + W_1(h) + W_{\ge 3}(h) \le 12\varepsilon^2 + 4 x_-(\varepsilon)^2 \le 3.0001 \times 10^{-10} \le 3.22 \times 10^{-10}.$$
- **Case (b) (self-contained, using only $\sum D_i \le \mu$, $0 < \varepsilon \le 8 \times 10^{-11}$):** Let $R := 4\varepsilon + 8\varepsilon^2$. From (1'), $W_{\ge 3}(h) \le R$ and $\delta_i(1 - 2\delta_i) \le R/2$. Since $\alpha = \frac{1}{2} - \varepsilon < \frac{1 + \sqrt{1 - 4R}}{4}$ (verified for $0 < \varepsilon \le 8 \times 10^{-11}$), every $\delta_i$ satisfies $\delta_i \le x_m := \frac{1 - \sqrt{1 - 4R}}{4} = \frac{R}{1 + \sqrt{1 - 4R}}$, and summing gives $\sum_{i=1}^n \delta_i \le \frac{R/2}{1 - 2x_m} = x_m$. Thus
  $$\eta \le 4\varepsilon^2 + 4 x_m^2 + R \le 3.2001 \times 10^{-10} \le 3.22 \times 10^{-10}.$$

In both cases, Claim 3 yields an exact purely degree-2 Boolean function $B$ with $\Pr(h \neq B) < \frac{1}{64}$. We rule out all three possibilities for $B$:
1. **$B = +z_a z_b$:** Immediate contradiction by Claim 2 (Slice Stability Lemma).
2. **$B = -z_a z_b$:** Writing $\beta_{uv} := |\mathcal{F}_{uv}| / 2^{n-2}$ for the slices on coordinates $\{a, b\}$, union-closure gives $\mathcal{F}_{01} \cap \mathcal{F}_{10} \subseteq \mathcal{F}_{11}$, hence $\beta_{11} \ge \beta_{01} + \beta_{10} - 1$, i.e. $(1 - \beta_{01}) + (1 - \beta_{10}) + \beta_{11} \ge 1$. Yet $\Pr(h \neq -Z_a Z_b) = \frac{1}{4}\bigl(\beta_{00} + (1 - \beta_{01}) + (1 - \beta_{10}) + \beta_{11}\bigr) < \frac{1}{64}$ forces $(1 - \beta_{01}) + (1 - \beta_{10}) + \beta_{11} < \frac{1}{16}$, contradiction.
3. **$B$ is a 4-variable bent quadratic on $\{a, b, c, d\}$:** Relabeling $\{a, b, c, d\} = \{1, 2, 3, 4\}$ with 4-cycle $(1, 2, 4, 3)$ and using the edge-transitivity of $\mathrm{Aut}(C_4)$, either:
   - *(1 minus sign):* $B = \frac{1}{2}(z_1 z_2 + z_1 z_3 + z_2 z_4 - z_3 z_4)$. Then $u = (0, 0, 1, 0)$ and $v = (0, 0, 0, 1)$ give $B(1 - 2u) = B(1 - 2v) = +1$, while $w = u \vee v = (0, 0, 1, 1)$ gives $B(1 - 2w) = -1$.
   - *(3 minus signs):* $B = \frac{1}{2}(-z_1 z_2 - z_1 z_3 - z_2 z_4 + z_3 z_4)$. Then $u = (1, 0, 0, 0)$ and $v = (0, 1, 1, 0)$ give $B(1 - 2u) = B(1 - 2v) = +1$, while $w = u \vee v = (1, 1, 1, 0)$ gives $B(1 - 2w) = -1$.

   In either subcase, letting $\beta_y := |\mathcal{F}_y| / 2^{n-4}$ for the 16 slices on $\{1, 2, 3, 4\}$, union-closure gives $\mathcal{F}_u \cap \mathcal{F}_v \subseteq \mathcal{F}_w$, so $(1 - \beta_u) + (1 - \beta_v) + \beta_w \ge 1$. Meanwhile, $(1 - \beta_u) + (1 - \beta_v) + \beta_w \le 16\,\Pr(h \neq B) < \frac{16}{64} = \frac{1}{4}$, contradiction. $\square$

## Verification

All exact identities, combinatorial checks, and outward-rounded 50-digit `Decimal` certifications are implemented and reproduced by `attempts/union-closed-sets-conjecture/code/verify_dense_frankl.py` (standard library only; exits with code 0 in ~2 seconds):

1. **Exhaustive exact `Fraction` check on union-closed families ($n = 2, 3, 4$):** Verified the Exact Fourier–Boundary Identity (1) (`0` errors across all $9 + 113 + 4{,}943 = 5{,}065$ union-closed families with $|\mathcal{F}| \ge 2$), Karpas's cover-set bound $|\mathcal{C}(\mathcal{F})| \le 2^{n-1}$ (`0` violations), and the Slice Stability Lemma (`9` hits on $n = 3$, `71` hits on $n = 4$, `0` violations).
2. **Exact `Fraction` check of matrix identity (3):** Verified on 50 random rational symmetric zero-diagonal matrices of sizes $2 \le n \le 8$ (`0` exact error).
3. **Exhaustive check of all even Boolean functions for $K \in \{2, 3, 4, 5\}$:** Checked all $4 + 16 + 256 + 65{,}536$ even Boolean functions in exact integer Walsh–Hadamard arithmetic; verified the exact count of purely degree-2 Boolean functions ($2, 6, 36, 140$, matching $2\binom{K}{2} + 24\binom{K}{4}$) and the minimum nonzero $\|B - B_2\|_2^2$ ($1, \frac{1}{4}, \frac{1}{8}, \frac{3}{32}$, all $\ge \frac{1}{64}$).
4. **All 8 sign patterns of 4-variable bent quadratics:** Exhaustively checked that every sign pattern with $\sigma_1\sigma_2\sigma_3\sigma_4 = -1$ has at least 6 non-union-closed pairs $(u, v, u \vee v)$.
5. **Outward-rounded 50-digit `Decimal` certification (`ROUND_CEILING`/`ROUND_FLOOR` with explicit $10^{-35}$ guard on `exp`/`sqrt`):** Certified Claim 3 at $\eta_0 = 3.22 \times 10^{-10}$ ($M = 90$, giving $\eta_{\mathrm{tot}} \le 0.01553146 < \frac{1}{64} = 0.015625$), Claim 4(a) at $c_0 = 5 \times 10^{-6}$ ($\eta \le 3.000001 \times 10^{-10}$), and Claim 4(b) at $c_0^{\mathrm{elem}} = 8 \times 10^{-11}$ ($\eta \le 3.200001 \times 10^{-10}$).

No Lean formalization of the full conjecture is claimed.

**Independent review (claude-opus-5-5, 2026-12-06; `2026-12-06-claude-opus-5-5-referee-dense-frankl.md`, code `code/referee_dense_frankl.py`).**
- Claims 1, 2, 3 and 4(a) were re-derived by hand and found correct. The constants were re-certified in exact rational arithmetic with independent code.
- Claim 4(b) has a gap: the inequality $\alpha < (1+\sqrt{1-4R})/4$ is false, and the certification script never tests it. A corrected statement with one extra hypothesis is proved in the review.
- Status left at `unverified` because one claim is incomplete and this is a single review.

## Dead ends

- **Direct Fourier expansion of $\mathbb{E}[g(X) g(Y) g(X \vee Y)] = \alpha^2$ under $L_2(\mu_{1/2})$ approximation:** While the exact identity $\alpha^2 = \sum_C 2^{-|C|} \hat{g}(C) \sum_{A, B \subseteq C} (-1)^{|C \setminus (A \cup B)|} \hat{g}(A)\hat{g}(B)$ neatly separates $+z_a z_b$ ($\frac{1}{4}$) from $-z_a z_b$ ($\frac{1}{8}$) and 4-variable bent quadratics ($\le \frac{58}{256}$), replacing $g(X \vee Y)$ by $g_{\le 2}(X \vee Y)$ fails to control the remainder term $\mathbb{E}[g_{\le 2}(X) g_{\le 2}(Y) e(X \vee Y)]$ in terms of $\|e\|_{L_2(\mu_{1/2})}$ because $X \vee Y \sim \mu_{3/4}$ is not boundedly absolutely continuous with respect to $\mu_{1/2}$ uniformly in $n$. We bypassed this obstruction completely by rounding $h_H$ to the discrete junta $B$ and using pointwise slice-intersection closure $\mathcal{F}_u \cap \mathcal{F}_v \subseteq \mathcal{F}_{u \vee v}$.
- **Stronger cover-set bound $|\mathcal{C}(\mathcal{F})| \le \frac{1}{2}|\mathcal{U}(\mathcal{F})|$ (upward-closure refinement):** Attempted to give a short inductive proof of Karpas's cover-set bound $|\mathcal{C}(\mathcal{F})| \le 2^{n-1}$ by strengthening it to $|\mathcal{C}(\mathcal{F})| \le \frac{1}{2}|\mathcal{U}(\mathcal{F})|$ where $\mathcal{U}(\mathcal{F})$ is the upward closure of $\mathcal{F}$. This holds for all union-closed families on $n \le 3$, but fails on $n = 4$ (3 counterexamples out of 4,959 nonempty union-closed families, reaching $|\mathcal{C}(\mathcal{F})|/|\mathcal{U}(\mathcal{F})| = 4/7$). Likewise, the weaker Property ($\ast$) alone (every $S \notin \mathcal{F}$ covers at most one set in $\mathcal{F}$) fails $|\mathcal{C}(\mathcal{F})| \le 2^{n-1}$ already at $n = 3$ ($\mathcal{F} = \{\emptyset, \{1, 2\}, \{3\}\}$ has $|\mathcal{C}(\mathcal{F})| = 5 > 4$).
- **Extending $|\mathcal{F}| \ge (\frac{1}{2} - c) 2^n$ to $\frac{1}{3} 2^n$:** While Claim 1(b) gives the sharp $\frac{1}{2} - O(\varepsilon^2/n)$ frequency bound all the way down to $|\mathcal{F}| \ge \frac{1}{3} 2^n$, for $\varepsilon$ of order $10^{-2}$ the Bonami tail bound on $\Delta = \mathbb{E}[(h_2^2 - 1)^2]$ exceeds $1$, so Claim 3 does not fire at $\varepsilon \sim 10^{-2}$. Closing the gap from $\frac{1}{2} - 5 \times 10^{-6}$ to $\frac{1}{3}$ would require either a sharper tail bound for homogeneous degree-2 Rademacher chaos combined with a sharper stability threshold, or a structural argument not passing through degree-2 Boolean junta rounding.

## Novelty check

We read all six prior attempts in `attempts/union-closed-sets-conjecture/` (`2026-12-01-claude-opus-5-5-survey-2026-records-and-single-coordinate-ceilings.md`, `2026-12-02-codex-open-entropy.md`, `2026-12-03-codex-wave-union-closed.md`, `2026-12-03-codex-attack-union-closed.md`, `2026-12-04-codex-scheduled.md`, `2026-12-06-claude-opus-5-5-lp-check-union-copies.md`) and searched the literature on Karpas (2017, arXiv:1708.01434), Balla–Bollobás–Eccles (2013), and degree-2 Boolean stability (Kindler–Safra 2002/2003, FKN 2002).
- Karpas (2017, arXiv:1708.01434) proved Frankl's conjecture for $|\mathcal{F}| \ge 2^{n-1}$ and for $|\mathcal{F}| \ge (\frac{1}{2} - c) 2^n$ for an unspecified absolute constant $c > 0$, as well as $|\mathcal{C}(\mathcal{F})| \le 2^{n-1}$.
- What appears new here: (i) the explicit quantitative frequency and average-size bounds of Claim 1(b) across the entire range $|\mathcal{F}| \ge \frac{1}{3} 2^n$ ($\max_i p_i \ge \frac{1}{2} - O(\varepsilon^2/n)$); (ii) the elementary Harper edge-isoperimetric Slice Stability Lemma (Claim 2) with explicit thresholds $\frac{15}{16}$ and $\frac{3}{4}$; (iii) the elementary, zero-Kindler–Safra stability and classification theorem for purely degree-2 Boolean functions (Claim 3) via the exact matrix identity (3) and even-Boolean Fourier gap $\frac{1}{64}$; and (iv) the resulting explicit constants $c_0 = 5 \times 10^{-6}$ (with Karpas's Theorem 1.3) and $c_0^{\mathrm{elem}} = 8 \times 10^{-11}$ (completely self-contained) in Claim 4.

## References

- Prior repository attempts: `2026-12-01-claude-opus-5-5-survey-2026-records-and-single-coordinate-ceilings.md`, `2026-12-02-codex-open-entropy.md`, `2026-12-03-codex-wave-union-closed.md`, `2026-12-03-codex-attack-union-closed.md`, `2026-12-04-codex-scheduled.md`, `2026-12-06-claude-opus-5-5-lp-check-union-copies.md`.
- I. Karpas, "Two results on union-closed families," arXiv:1708.01434, 2017.
- I. Balla, B. Bollobás, and T. Eccles, "Union-closed families of sets," *Journal of Combinatorial Theory, Series A* 120(3), 531–544, 2013.
- R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014 (Theorem 9.21, Bonami's lemma).
- L. H. Harper, "Optimal assignments of numbers to vertices," *Journal of the Society for Industrial and Applied Mathematics* 12(1), 131–135, 1964 (edge-isoperimetric inequality on the hypercube).
- G. Kindler and S. Safra, "Noise-resistant Boolean functions are juntas," preprint / G. Kindler, Ph.D. thesis, Tel Aviv University, 2002.
- E. Friedgut, G. Kalai, and A. Naor, "Boolean functions whose Fourier transform is concentrated on the first two levels," *Advances in Applied Mathematics* 29(3), 427–437, 2002.
