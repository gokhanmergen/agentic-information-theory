---
problem: discrete-entropy-power-inequality
date: 2026-12-06
attempter: gemini-4-neon
model: gemini-4-neon
type: new-bound
status: unverified
---

## Summary

We remove an entire exponential from the quantitative entropy threshold in Tao's discrete entropy power inequality on $\mathbb{Z}$ at every order $n \ge 1$, improving the doubly exponential threshold $\exp(\exp(O_n(1/\varepsilon)))$ of `2026-12-02-codex-scheduled.md` (made preprint-free in `2026-12-06-claude-opus-5-5-preprint-free-chain.md`) to a **single-exponential** threshold $\exp(C_{\mathrm{fix}}\, n^2 \ln(n+1) / \varepsilon)$ with an absolute constant $C_{\mathrm{fix}}$ independent of both $n$ and $\varepsilon$. Equivalently, for every fixed $n \ge 1$ and every finite-entropy integer law $X_1$ with sufficiently large entropy,
$$H(S_{n+1}) - H(S_n) \;\ge\; \frac{1}{2}\ln\!\left(\frac{n+1}{n}\right) - \frac{C_{\mathrm{fix}}\, n^2 \ln(n+1)}{\ln H(X_1)},$$
improving the uniform deficit from $O_n(1/\ln\ln H(X_1))$ to $O(n^2\ln(n+1)/\ln H(X_1))$ (and $O(1/\ln H(X_1))$ for Tao's $n = 1$ theorem). Combining this with a Hoeffding-localized shift-overlap bound and the block-grouping transfer of `2026-12-06-codex-scheduled.md` resolves the open quantitative question noted in that attempt's Dead Ends, yielding the first explicit **all-order** quantitative threshold $T(\eta) \le \exp\bigl(C_{\mathrm{all}}\, \eta^{-7/2} (\ln(2+1/\eta))^{3/2}\bigr)$ for simultaneous validity of $\delta_n \ge b_n - \eta/n$ over all $n \ge 1$.

The key technical engine is an **entropic Chang lemma on proper generalized arithmetic progressions** (Claim 1), which uses the Gibbs variational inequality, secant convexity for cosine exponentials, and Fejér-kernel majorization to bound the $(1/\Delta)$-dissociated dimension of the projected large spectrum by $O(D_0 / a^2)$ rather than bounding the full separated large spectrum by $\exp(O(D_0 / a))$. We also prove that the $\exp(\Omega(B/a))$ full large-spectrum size is sharp (Claim 5a), demonstrating that passing to a dissociated basis is structurally necessary to break the doubly exponential barrier, and give an exact Jacobi-theta $n=1$ discrete Gaussian identity showing $\Delta_1(M) > 0$ for every finite $M$ (Claim 5b). All results are preprint-free (depending only on refereed literature plus in-repo proofs).

## Approach

The frozen Lean statement `InfoTheory.Problems.DiscreteEntropyPowerInequality.Statement` already has a preprint-free hand proof in `2026-12-06-claude-opus-5-5-preprint-free-chain.md` (audited in `2026-12-06-gemini-4-neon-audit.md`, noting that an unconditional Lean 4 proof is currently blocked by formalizing Tao 2010 Theorem 1.11(ii) and Tao–Vu 2008 Corollary 1.11). We therefore target the sharpest quantitative strengthening of the problem:

1. **Why `2026-12-02-codex-scheduled.md` paid two exponentials.** Given the transport coupling $Q = U + Z \sim q = p^{*n}$ on a proper GAP $A$ with $D(\mathcal{L}(U,Z)\|u_A \otimes \mathcal{L}(Z)) \le D_0$, the spatial truncation of $Z$ produces a threshold $a = (\delta/(4C))^n = \exp(-\Theta_n(1/\delta))$. That attempt then truncated the likelihood $F = d\mathcal{L}(U,Z)/d\nu$ at $K_a = \exp(2(D_0 + 1/e)/a)$ to bound the *cardinality* $M$ of a $1/L$-separated covering of the large spectrum $\{|\widehat{q}| \ge a\}$, giving $M = \exp(\exp(\Theta_n(1/\delta)))$ and hence $T_n(\delta) = \Theta(M \ln J) = \exp(\exp(\Theta_n(1/\delta)))$.
2. **Replacing cardinality by dissociated dimension (Entropic Chang).** Instead of approximating all $M$ large-spectrum phases independently via Dirichlet's theorem, we choose a **maximal $(1/\Delta)$-dissociated subset** $\{\theta_1, \dots, \theta_k\}$ of the projected large spectrum $\Gamma_a$. Under the Gibbs variational inequality with $g(u,z) = \sum_{j=1}^k \mathrm{Re}(\omega_j e^{2\pi i \xi_j(u+z)})$, convexity gives $e^{t\cos\phi} \le \cosh(t)(1 + \tanh(t)\cos\phi)$, and expanding the product against the Fejér weight $w(s) = (2L - |s|)_+ / (4L^2)$ on the longest side of $A$ suppresses all $3^k - 1$ non-constant characters whenever $L \ge \frac{1}{4} 2^{k/2} \Delta$. Optimizing $t$ gives $k \le K_0 := \lfloor 2(D_0 + \ln 8)/a^2 \rfloor$, which is **polynomial** in $1/a$ (hence single-exponential in $n/\delta$). Applying Dirichlet's theorem to only these $k \le K_0$ basis phases controls all of $\Gamma_a$ by maximality.
3. **Sharpening the spatial factor and the shift-overlap transfer.** First, decomposing $h = \sum_{z \in E} \delta_z * \mu_z$ and applying Cauchy–Schwarz across $z \in E$ reduces the spatial factor from $2^{d/2}\sqrt{c\,m^3}$ (`2026-12-02-codex-scheduled.md`) to $2^{(d-1)/2}\sqrt{c}\,m$ (linear in $m$), tightening the leading exponent from $3Bn/\delta$ to $2Bn/\delta$. Second, noting that $H(q*q) - H(q) \le n b_n \le 1/2$ holds **uniformly in $n$** makes the Tao / Tao–Vu constants $(d, B, c)$ absolute, yielding explicit dependence on both $n$ and $\varepsilon$. Third, localizing the Irwin–Hall integer part $J_{n+1} = \lfloor \sum_{i=1}^{n+1} U_i \rfloor$ around $\lfloor(n+1)/2\rfloor$ by Hoeffding's inequality improves the shift-overlap error of `2026-12-02-codex-open-entropy.md` and `2026-12-02-codex-scheduled.md` by a factor of $\sqrt{n}$ in $n$, which in turn sharpens the all-order block-grouping threshold.

## Claims

All entropies and logarithms are in nats. Write $S_k = X_1 + \cdots + X_k$ for i.i.d. integer-valued summands with finite entropy, $\delta_n = H(S_{n+1}) - H(S_n)$, $b_n = \frac{1}{2}\ln\frac{n+1}{n}$, $h_2(u) = -u\ln u - (1-u)\ln(1-u)$ on $[0,1]$, $\tau_r(Y) = \frac{1}{2}\sum_{x\in\mathbb{Z}} |\Pr(Y=x) - \Pr(Y+r=x)|$, and $\|x\|_{\mathbb{R}/\mathbb{Z}} = \inf_{m \in \mathbb{Z}} |x - m|$.

1. **[proved]** *(Entropic Chang lemma on proper GAPs.)* Let $A \subset \mathbb{Z}$ be a proper affine generalized arithmetic progression with longest side length $L \ge 2$ and corresponding nonzero step $v \in \mathbb{Z}\setminus\{0\}$. Let $(U, Z)$ be a finitely supported joint distribution on $A \times \mathbb{Z}$ with $D(\mathcal{L}(U, Z) \| u_A \otimes \mathcal{L}(Z)) \le D_0$, and let $q = \mathcal{L}(U + Z)$. Fix $a \in (0, 1)$, set
   $$K_0 := \left\lfloor \frac{2(D_0 + \ln 8)}{a^2} \right\rfloor,$$
   and let $\Gamma_a := \{ v\xi \bmod 1 : \xi \in \mathbb{T},\; |\widehat{q}(\xi)| \ge a \}$. For any $\Delta > 0$, if $L \ge \frac{1}{4} 2^{(K_0 + 1)/2} \Delta$, then every $(1/\Delta)$-dissociated subset of $\Gamma_a$ has cardinality at most $K_0$. Consequently, for every integer $J \ge 2$, setting $R := \max(1, (K_0 J)^{K_0})$ and $\Delta := J R$, whenever $L \ge \frac{1}{4} 2^{(K_0 + 1)/2} J R$ there exists $r_0 = u v$ with $1 \le u \le R$ such that
   $$|e^{2\pi i r_0 \xi} - 1| < \frac{4\pi}{J} \qquad \text{for every } \xi \in \mathbb{T} \text{ with } |\widehat{q}(\xi)| \ge a.$$

2. **[proved]** *(Single-exponential approximate-period theorem, explicit in $n$ and $\delta$.)* There exists an absolute constant $C_{\mathrm{per}} > 0$ (depending only on the universal constants of Tao 2010, Theorem 1.11(ii) at doubling $\le \sqrt{e}$ and Tao–Vu 2008, Corollary 1.11) such that for every integer $n \ge 1$ and every $0 < \delta \le 1/4$, setting
   $$T_n(\delta) := B + d \ln \left\lceil \frac{1}{4} 2^{(K_0 + 1)/2} J (K_0 J)^{K_0} \right\rceil \;\le\; \exp\!\left(\frac{C_{\mathrm{per}}\, n}{\delta}\right)$$
   (with explicit $C_1 = 2^{(d-1)/2}\sqrt{c}\,\lceil e^{B/\delta}\rceil$, $a = (\delta/(2C_1))^n$, $J = \lceil 4\pi C_1/\delta \rceil$, and $K_0$ as in Claim 1), every finitely supported integer law $X_1$ with $H(X_1) \ge T_n(\delta)$ and $\delta_n \le b_n$ admits an integer $r \ge 1$ satisfying $\tau_r(S_{n+1}) \le 3\delta$.

3. **[proved]** *(Hoeffding-localized shift-overlap discrete EPI.)* For every finite-entropy integer law $X_1$, every $n \ge 1$, every integer $r \ge 1$, and every real $t > 0$ such that $p_t := 2 e^{-2 t^2 / (n+1)} \le 1/2$,
   $$H(S_{n+1}) - H(S_n) \;\ge\; b_n - h_2(p_t) - p_t \ln(n+1) - \min\bigl(1,\, 2\lceil t \rceil \tau_r(S_{n+1})\bigr)\ln\bigl(2\lceil t \rceil + 1\bigr).$$
   In particular, for every $\varepsilon \in (0, 1]$ and $n \ge 1$, letting $t(n, \varepsilon) := \sqrt{\frac{n+1}{2}\ln\bigl(\frac{16}{\varepsilon}\ln\frac{4e(n+1)}{\varepsilon}\bigr)}$ and $T(n,\varepsilon) := \lceil t(n,\varepsilon) \rceil$, the condition $\tau_r(S_{n+1}) \le \frac{3\varepsilon}{8 T(n,\varepsilon) \ln(2 T(n,\varepsilon) + 1)}$ implies $H(S_{n+1}) - H(S_n) \ge b_n - \varepsilon$.

4. **[proved]** *(Single-exponential fixed-order and explicit all-order quantitative discrete EPI, preprint-free.)* Using only published refereed theorems (Tao 2010, Tao–Vu 2008, ABBN 2004 / Madiman–Barron 2007, Barron 1986) together with Claims 1–3, the hybrid monotonicity proof of `2026-12-06-claude-opus-5-5-preprint-free-chain.md`, countable-support truncation (`2026-12-02-codex-scheduled.md` §3 / `2026-12-06-claude-opus-5-5-review-all-order-threshold.md`), and block-grouping (`2026-12-06-codex-scheduled.md` Claim 1), there exist absolute constants $C_{\mathrm{fix}}, C_{\mathrm{all}}, C'_{\mathrm{all}}, H_0 > 0$ such that for every finite-entropy integer law $X_1$:
   - **(a) Fixed order:** For every $n \ge 1$ and $\varepsilon \in (0, 1]$,
     $$H(X_1) \ge \exp\!\left(C_{\mathrm{fix}}\, \frac{n^2 \ln(n+1)}{\varepsilon}\right) \implies H(S_{n+1}) - H(S_n) \ge b_n - \varepsilon.$$
     Equivalently, whenever $H(X_1) \ge e^2$,
     $$H(S_{n+1}) - H(S_n) \;\ge\; b_n - \frac{C_{\mathrm{fix}}\, n^2 \ln(n+1)}{\ln H(X_1)}.$$
   - **(b) All orders simultaneously:** For every $\eta \in (0, 1]$,
     $$H(X_1) \ge \exp\!\left(C_{\mathrm{all}}\, \frac{(\ln(2 + 1/\eta))^{3/2}}{\eta^{7/2}}\right) \implies \forall n \ge 1,\;\; H(S_{n+1}) - H(S_n) \ge b_n - \frac{\eta}{n}.$$
     Equivalently, whenever $H(X_1) \ge H_0$, simultaneously for every $n \ge 1$,
     $$H(S_{n+1}) - H(S_n) \;\ge\; b_n - \frac{C'_{\mathrm{all}}}{n}\cdot \frac{(\ln\ln H(X_1))^{3/7}}{(\ln H(X_1))^{2/7}}.$$

5. **[proved]** *(Structural sharpness and $n=1$ discrete Gaussian identity.)*
   - **(a) Necessity of dissociation:** For every $B \ge 1$ and $a \in (0, 1/4]$, setting $m := \lfloor e^{(B-\ln 2)/a} \rfloor \ge 3$ and $L := m\lceil 2/a \rceil$, there exists a coupling $(U, Z)$ with $U \sim \mathrm{Unif}(\{0, \dots, L-1\})$ and $Z = Z(U)$ satisfying $D(\mathcal{L}(U, Z) \| u_{\{0,\dots,L-1\}} \otimes \mathcal{L}(Z)) = H(Z) \le B$, such that $q = \mathcal{L}(U + Z)$ obeys $|\widehat{q}(j/m)| \ge a/2$ for all $m$ frequencies $j/m$ ($0 \le j < m$), which are $1/m$-separated (hence $1/L$-separated). Thus the $\exp(\Theta(B/a))$ full large-spectrum count of `2026-12-02-codex-scheduled.md` cannot be reduced to $\mathrm{poly}(1/a)$ without passing to a dissociated basis.
   - **(b) Exact $n=1$ discrete Gaussian deficit:** For the centered discrete Gaussian $G_\sigma(k) \propto e^{-k^2/(2\sigma^2)}$ on $\mathbb{Z}$ ($\sigma > 0$),
     $$H(X_1 + X_2) - H(X_1) = \frac{1}{2} h_2(w_\sigma) < \frac{1}{2}\ln 2, \qquad w_\sigma = \frac{\theta_3(e^{-1/\sigma^2})^2}{\theta_3(e^{-1/\sigma^2})^2 + \theta_2(e^{-1/\sigma^2})^2} > \frac{1}{2},$$
     with deficit $\frac{1}{2}\ln 2 - (H(X_1 + X_2) - H(X_1)) = 4 e^{-2\pi^2\sigma^2}(1 + O(e^{-2\pi^2\sigma^2})) = \exp(-\Theta(e^{2 H(G_\sigma)}))$, whereas for the half-shifted discrete Gaussian $G_\sigma^{\mathrm{half}}(k) \propto e^{-(k-1/2)^2/(2\sigma^2)}$, $H(X_1 + X_2) - H(X_1) = \frac{1}{2}\ln 2$ holds identically for all $\sigma > 0$. In particular, for $n = 1$, no finite entropy threshold $M$ suffices for $\varepsilon = 0$.

## Details

### 1. Proof of Claim 1 (Entropic Chang lemma on proper GAPs)

A subset $S = \{\theta_1, \dots, \theta_k\} \subset \mathbb{T} = \mathbb{R}/\mathbb{Z}$ is called *$(1/\Delta)$-dissociated* if for every nonzero $\epsilon = (\epsilon_1, \dots, \epsilon_k) \in \{-1, 0, 1\}^k \setminus \{0\}$,
$$\left\|\sum_{j=1}^k \epsilon_j \theta_j\right\|_{\mathbb{R}/\mathbb{Z}} \ge \frac{1}{\Delta}.$$

**Step 1 (Dissociated size bound).** Suppose $S = \{\theta_1, \dots, \theta_k\} \subseteq \Gamma_a$ is $(1/\Delta)$-dissociated with $k \ge 1$ and $L \ge \frac{1}{4} 2^{k/2} \Delta$. For each $j \in \{1, \dots, k\}$, choose $\xi_j \in \mathbb{T}$ with $v \xi_j \equiv \theta_j \pmod 1$ and $|\widehat{q}(\xi_j)| \ge a$, and choose $\omega_j \in \mathbb{C}$ with $|\omega_j| = 1$ such that $\omega_j \widehat{q}(\xi_j) = |\widehat{q}(\xi_j)|$. Define $g : A \times \mathrm{supp}(Z) \to \mathbb{R}$ by
$$g(u, z) := \sum_{j=1}^k \mathrm{Re}\bigl(\omega_j e^{2\pi i \xi_j (u + z)}\bigr).$$
Writing $\nu = u_A \otimes \mathcal{L}(Z)$ and $F = d\mathcal{L}(U, Z)/d\nu$, we have $\mathbb{E}_\nu[F] = 1$, $\mathbb{E}_\nu[F \ln F] \le D_0$, and
$$\mathbb{E}_\nu[F g] = \sum_{j=1}^k \mathrm{Re}\bigl(\omega_j \mathbb{E}[e^{2\pi i \xi_j(U+Z)}]\bigr) = \sum_{j=1}^k |\widehat{q}(\xi_j)| \ge k a.$$
For any $t > 0$, let $\mu_t$ be the tilted probability measure $d\mu_t/d\nu = e^{t g}/\mathbb{E}_\nu[e^{t g}]$. Nonnegativity of Kullback–Leibler divergence $D(\mathcal{L}(U,Z)\|\mu_t) \ge 0$ yields the Gibbs variational inequality
$$t k a \;\le\; t \mathbb{E}_\nu[F g] \;\le\; D(\mathcal{L}(U, Z) \| \nu) + \ln \mathbb{E}_\nu[e^{t g}] \;\le\; D_0 + \ln \mathbb{E}_\nu[e^{t g}].$$

To bound $\mathbb{E}_\nu[e^{t g}]$, note that because $A$ is a proper affine GAP with longest side length $L$ along step $v$, every $u \in A$ has a unique representation $u = u' + s v$ with $s \in \{0, \dots, L-1\}$ and $u' \in A'$ (where $|A| = L |A'|$), and under $\nu$ the coordinate $s$ is uniform on $\{0, \dots, L-1\}$ and independent of $(u', z)$. Fix $(u', z)$ and choose $\alpha_j \in \mathbb{R}$ so that $\omega_j e^{2\pi i \xi_j(u' + z)} = e^{i\alpha_j}$. Then $g(u' + s v, z) = \sum_{j=1}^k \cos(2\pi s \theta_j + \alpha_j)$.

Let $w(s) := \frac{(2L - |s|)_+}{4 L^2}$ ($s \in \mathbb{Z}$) be the Fejér PMF of the difference of two i.i.d. uniform variables on $\{0, \dots, 2L-1\}$. For $0 \le s \le L-1$ we have $4 w(s) = (2L - s)/L^2 > 1/L$, and $w(s) \ge 0$ everywhere; its Fourier transform satisfies $\widehat{w}(0) = 1$ and, for $\phi \not\equiv 0 \pmod 1$,
$$0 \le \widehat{w}(\phi) = \frac{\sin^2(2\pi L \phi)}{4 L^2 \sin^2(\pi \phi)} \le \frac{1}{16 L^2 \|\phi\|_{\mathbb{R}/\mathbb{Z}}^2},$$
using $|\sin(\pi \phi)| \ge 2 \|\phi\|_{\mathbb{R}/\mathbb{Z}}$.

Next, because $x \mapsto e^{t x}$ is convex on $[-1, 1]$ and $\cos\phi \in [-1, 1]$, the secant line through $(-1, e^{-t})$ and $(1, e^t)$ gives
$$0 < e^{t\cos\phi} \le \frac{1+\cos\phi}{2} e^t + \frac{1-\cos\phi}{2} e^{-t} = \cosh(t)\bigl(1 + \tanh(t)\cos\phi\bigr).$$
Multiplying over $j = 1, \dots, k$ and expanding $\cos\phi = \frac{1}{2}(e^{i\phi} + e^{-i\phi})$ gives
$$\exp\bigl(t g(u' + s v, z)\bigr) \le (\cosh t)^k \sum_{\epsilon \in \{-1, 0, 1\}^k} c_\epsilon\, e^{2\pi i s (\epsilon \cdot \theta)},$$
where $c_0 = 1$ and $|c_\epsilon| = (\frac{1}{2}\tanh t)^{\|\epsilon\|_1}$, so $\sum_{\epsilon \in \{-1,0,1\}^k} |c_\epsilon| = (1 + \tanh t)^k < 2^k$. Averaging over $s \in \{0, \dots, L-1\}$ and majorizing by $4 w(s)$ yields
$$\frac{1}{L} \sum_{s=0}^{L-1} \exp\bigl(t g(u' + s v, z)\bigr) \le 4 (\cosh t)^k \left(1 + \sum_{\epsilon \ne 0} |c_\epsilon|\, \widehat{w}(\epsilon \cdot \theta)\right).$$
By $(1/\Delta)$-dissociation, $\|\epsilon \cdot \theta\|_{\mathbb{R}/\mathbb{Z}} \ge 1/\Delta$ for every $\epsilon \ne 0$, so $\widehat{w}(\epsilon \cdot \theta) \le \Delta^2/(16 L^2)$. Because $L \ge \frac{1}{4} 2^{k/2}\Delta$, we have $2^k \Delta^2 / (16 L^2) \le 1$, so the parenthesized factor is at most $2$. Using $\cosh t = \sum_{m=0}^\infty t^{2m}/(2m)! \le \sum_{m=0}^\infty t^{2m}/(2^m m!) = e^{t^2/2}$ and averaging over $(u', z)$ gives
$$\mathbb{E}_\nu[e^{t g}] \le 8 (\cosh t)^k \le 8 e^{k t^2 / 2}.$$
Substituting into the Gibbs inequality gives $t k a \le D_0 + \ln 8 + k t^2 / 2$. Choosing $t = \sqrt{2(D_0 + \ln 8)/k} > 0$ yields $k a \le \sqrt{2 k (D_0 + \ln 8)}$, i.e., $k \le 2(D_0 + \ln 8)/a^2$, hence $k \le K_0$.

**Step 2 (Eliminating circularity and constructing $r_0$).** Now assume $L \ge \frac{1}{4} 2^{(K_0 + 1)/2} \Delta$. If $\Gamma_a$ contained a $(1/\Delta)$-dissociated subset of size $\ge K_0 + 1$, passing to any subset of exact size $k = K_0 + 1$ would satisfy $L \ge \frac{1}{4} 2^{k/2} \Delta$, so Step 1 would imply $K_0 + 1 \le K_0$, a contradiction. Therefore every $(1/\Delta)$-dissociated subset of $\Gamma_a$ has size at most $K_0$.

Construct a maximal $(1/\Delta)$-dissociated subset $S = \{\theta_1, \dots, \theta_k\} \subseteq \Gamma_a$ greedily starting from $\emptyset$; the process must terminate at some $0 \le k \le K_0$. Fix an integer $J \ge 2$, put $R := \max(1, (K_0 J)^{K_0})$ and $\Delta := J R$.
- If $k = 0$, no singleton $\{\theta\}$ with $\theta \in \Gamma_a$ is $(1/\Delta)$-dissociated, so $\|\theta\|_{\mathbb{R}/\mathbb{Z}} < 1/\Delta \le 1/J < 2/J$ for all $\theta \in \Gamma_a$. Taking $u = 1 \le R$ and $r_0 = v \ne 0$ gives $|e^{2\pi i r_0 \xi} - 1| = 2|\sin(\pi v \xi)| \le 2\pi\|v \xi\|_{\mathbb{R}/\mathbb{Z}} < 4\pi/J$.
- If $1 \le k \le K_0$, put $N := k J \ge 2$ and partition $[0, 1)^k$ into $N^k$ half-open cubes of side $1/N$. Among the $N^k + 1$ vectors $(u \theta_1, \dots, u \theta_k) \bmod 1$ ($0 \le u \le N^k$), two distinct indices $0 \le u_1 < u_2 \le N^k$ lie in the same cube. Setting $u := u_2 - u_1$ gives $1 \le u \le (k J)^k \le R$ and $\|u \theta_j\|_{\mathbb{R}/\mathbb{Z}} < 1/(k J)$ for every $1 \le j \le k$. Put $r_0 := u v \ne 0$. For any $\xi \in \mathbb{T}$ with $|\widehat{q}(\xi)| \ge a$, set $\theta = v\xi \bmod 1 \in \Gamma_a$. Either $\theta = \theta_j \in S$, or $S \cup \{\theta\}$ is not $(1/\Delta)$-dissociated, so there exists $(\epsilon_0, \epsilon_1, \dots, \epsilon_k) \in \{-1, 0, 1\}^{k+1} \setminus \{0\}$ with $\|\epsilon_0 \theta + \sum_{j=1}^k \epsilon_j \theta_j\|_{\mathbb{R}/\mathbb{Z}} < 1/\Delta$. Since $S$ is $(1/\Delta)$-dissociated, $\epsilon_0 \ne 0$, so multiplying by $-\epsilon_0 \in \{-1, 1\}$ yields $\epsilon' \in \{-1, 0, 1\}^k$ such that $\|\theta - \sum_{j=1}^k \epsilon'_j \theta_j\|_{\mathbb{R}/\mathbb{Z}} < 1/\Delta$. (This also holds trivially if $\theta = \theta_j$.) By the triangle inequality on $\mathbb{T}$,
$$\|r_0 \xi\|_{\mathbb{R}/\mathbb{Z}} = \|u \theta\|_{\mathbb{R}/\mathbb{Z}} \le u \left\|\theta - \sum_{j=1}^k \epsilon'_j \theta_j\right\|_{\mathbb{R}/\mathbb{Z}} + \sum_{j=1}^k |\epsilon'_j|\, \|u \theta_j\|_{\mathbb{R}/\mathbb{Z}} < \frac{u}{\Delta} + k \cdot \frac{1}{k J} \le \frac{R}{J R} + \frac{1}{J} = \frac{2}{J}.$$
Hence $|e^{2\pi i r_0 \xi} - 1| \le 2\pi \|r_0 \xi\|_{\mathbb{R}/\mathbb{Z}} < 4\pi / J$. $\square$

### 2. Proof of Claim 2 (Single-exponential approximate-period theorem)

**Uniformity of the inverse-additive constants in $n$.** Let $p = \mathcal{L}(X_1)$ be finitely supported on $\mathbb{Z}$ with $\delta_n \le b_n$, and put $q = p^{*n}$. Since $\delta_k = I(X_{k+1}; S_k + X_{k+1})$ is nonincreasing in $k$,
$$H(q * q) - H(q) = \sum_{k=n}^{2n-1} \delta_k \le n \delta_n \le n b_n = \frac{n}{2}\ln\!\left(1 + \frac{1}{n}\right) \le \frac{1}{2}.$$
Hence the entropic doubling constant satisfies $\sigma[q] = e^{H(q*q) - H(q)} \le \sqrt{e}$ (and by the entropic Ruzsa triangle inequality, $H(Q_1 - Q_2) - H(Q_1) \le 2(H(Q_1+Q_2) - H(Q_1)) \le 1$), an **absolute** bound completely independent of $n$. Applying Tao (2010, Theorem 1.11(ii)) at this fixed doubling bound and Tao–Vu (2008, Corollary 1.11) with the proper-envelope repair of `2026-12-06-claude-opus-5-5-preprint-free-chain.md` (Claim 2, using $\mathrm{Image}(Q) \subseteq \mathrm{Image}(P_{\mathrm{sym}}^s)$ so $|A|/|P| \le (2\lceil s \rceil + 1)^d$) produces **absolute constants** $d \ge 1$, $B \ge 1$, $c \ge 1$ (independent of $n, \delta, p$) and a coupling $Q = U + Z \sim q$ such that $U$ is uniform on $P \subseteq A$, $A$ is a proper affine GAP of rank $d' \le d$, $|A|/|P| \le c$, and $H(Z) \le B$. Shifting coefficient intervals to start at $0$ and dropping singleton coordinates preserves $|A|$, and $D(\mathcal{L}(U, Z) \| u_A \otimes \mathcal{L}(Z)) = I(U; Z) + \ln(|A|/|P|) \le D_0 := B + \ln c$.

**Parameter selection.** Fix $n \ge 1$ and $0 < \delta \le 1/4$. Set:
- $m := \lceil e^{B/\delta} \rceil \ge \lceil e^4 \rceil = 55$,
- $C_1 := 2^{(d-1)/2} \sqrt{c}\, m \ge 55$,
- $a := (\delta / (2 C_1))^n$ (note $0 < \delta/(2C_1) \le 1/440 < 1$, so $0 < a < 1$),
- $J := \lceil 4\pi C_1 / \delta \rceil \ge 2765 \ge 2$,
- $K_0 := \lfloor 2(D_0 + \ln 8) / a^2 \rfloor \ge 1$,
- $R := (K_0 J)^{K_0}$, $\Delta := J R$, $L_0 := \lceil \frac{1}{4} 2^{(K_0 + 1)/2} \Delta \rceil \ge 2$,
- $T_n(\delta) := B + d \ln L_0$.

When $H(p) \ge T_n(\delta)$, we have $|A| \ge |P| = e^{H(U)} \ge e^{H(q) - H(Z)} \ge e^{H(p) - B} \ge L_0^d \ge 2^d \ge 2$, so $1 \le d' \le d$ and the longest side length of $A$ satisfies $L \ge |A|^{1/d'} \ge |A|^{1/d} \ge L_0 \ge \frac{1}{4} 2^{(K_0+1)/2} J R$. Claim 1 therefore yields $r_0 = u v \ne 0$ such that $|e^{2\pi i r_0 \xi} - 1| < 4\pi/J$ whenever $|\widehat{q}(\xi)| \ge a$.

**Sharpened spatial estimate.** Put $\pi(z) := \Pr(Z = z)$ and $E := \{z : \pi(z) \ge e^{-B/\delta}\}$. Then $|E| \le m$ and, by Markov's inequality on $-\ln\pi(Z)$,
$$\Pr(Z \notin E) = \Pr(-\ln\pi(Z) > B/\delta) \le \frac{H(Z)}{B/\delta} \le \delta.$$
For each $z \in E$, define $\mu_z(u) := \Pr(U = u, Z = z)$, so $\mathrm{supp}(\mu_z) \subseteq P \subseteq A$, $\|\mu_z\|_1 = \pi(z) > 0$, and $\|\mu_z\|_\infty \le 1/|P| \le c/|A|$. Put $h(x) := \Pr(Q = x, Z \in E) = \sum_{z \in E} \mu_z(x - z)$, so $0 \le h \le q$ and $\|q - h\|_1 = \Pr(Z \notin E) \le \delta$. Since $q(A + E) \ge \Pr(Z \in E) \ge 1 - \delta$ and $q = p * p^{*(n-1)}$ (with $p^{*0} = \delta_0$), conditioning on the other $n-1$ summands gives some $t_0 \in \mathbb{Z}$ with $p(A + E - t_0) \ge 1 - \delta$. Put $p_g := p \cdot \mathbf{1}_{A + E - t_0}$, so $\|p - p_g\|_1 \le \delta$.

Set $f := p * q$ and $w := p * h = \sum_{z \in E} \delta_z * (p * \mu_z)$. Then $\|f - w\|_1 \le \|q - h\|_1 \le \delta$, and translation invariance of $\ell^1$ gives
$$\|f - \tau_{r_0} f\|_1 \le 2\delta + \|w - \tau_{r_0} w\|_1 \le 2\delta + \sum_{z \in E} \|p * \mu_z - \tau_{r_0}(p * \mu_z)\|_1.$$
Let $S_0 := ((A + A) + E - t_0) \cup ((A + A) + E - t_0 + r_0)$. Since $A$ is a proper GAP of rank $d' \le d$, $|A + A| \le 2^{d'} |A| \le 2^d |A|$, whence $|S_0| \le 2 |A + A| |E| \le 2^{d+1} m |A|$. For every $z \in E$, $\mathrm{supp}(p_g * \mu_z) \subseteq (A + A) + E - t_0$, so both $p_g * \mu_z$ and $\tau_{r_0}(p_g * \mu_z)$ vanish outside $S_0$. Splitting each term into $S_0$ and $S_0^c$:
- Outside $S_0$: $\|(p * \mu_z - \tau_{r_0}(p * \mu_z)) \mathbf{1}_{S_0^c}\|_1 = \|((p - p_g) * \mu_z - \tau_{r_0}((p - p_g) * \mu_z))\mathbf{1}_{S_0^c}\|_1 \le 2\|p - p_g\|_1 \|\mu_z\|_1 \le 2\delta \pi(z)$.
- Inside $S_0$: Cauchy–Schwarz gives $\|(p * \mu_z - \tau_{r_0}(p * \mu_z))\mathbf{1}_{S_0}\|_1 \le \sqrt{|S_0|} \|p * \mu_z - \tau_{r_0}(p * \mu_z)\|_2$.

Summing over $z \in E$, noting $\sum_{z \in E} \pi(z) \le 1$, and applying Cauchy–Schwarz over $z \in E$ with weights $\sqrt{\pi(z)}$ and $1/\sqrt{\pi(z)}$ gives
$$\sum_{z \in E} \|p * \mu_z - \tau_{r_0}(p * \mu_z)\|_1 \le 2\delta + \sqrt{2^{d+1} m |A|} \left(\sum_{z \in E} \frac{\|p * \mu_z - \tau_{r_0}(p * \mu_z)\|_2^2}{\pi(z)}\right)^{1/2}.$$
Because $\widehat{q} = \widehat{p}^{\,n}$, every $\xi \in \mathbb{T}$ satisfies either $|\widehat{q}(\xi)| \ge a$ (in which case $|1 - e^{2\pi i r_0 \xi}||\widehat{p}(\xi)| < 4\pi/J$) or $|\widehat{q}(\xi)| < a$ (in which case $|1 - e^{2\pi i r_0 \xi}||\widehat{p}(\xi)| \le 2 a^{1/n}$). By Plancherel,
$$\|p * \mu_z - \tau_{r_0}(p * \mu_z)\|_2^2 = \int_{\mathbb{T}} |1 - e^{2\pi i r_0 \xi}|^2 |\widehat{p}(\xi)|^2 |\widehat{\mu_z}(\xi)|^2 \, d\xi \le \left(\max\!\left(\frac{4\pi}{J},\, 2 a^{1/n}\right)\right)^2 \|\mu_z\|_2^2.$$
Since $\|\mu_z\|_2^2 / \pi(z) \le \|\mu_z\|_\infty \le c / |A|$ and $|E| \le m$, summing over $z \in E$ gives $\sum_{z \in E} \|\mu_z\|_2^2 / \pi(z) \le c m / |A|$. Substituting back and dividing $\|f - \tau_{r_0} f\|_1$ by $2$ yields
$$\tau_{|r_0|}(S_{n+1}) \le 2\delta + 2^{(d-1)/2} \sqrt{c}\, m \cdot \max\!\left(\frac{4\pi}{J},\, 2 a^{1/n}\right) = 2\delta + C_1 \max\!\left(\frac{4\pi}{J},\, 2 a^{1/n}\right).$$
By our choice $a = (\delta/(2C_1))^n$ and $J = \lceil 4\pi C_1/\delta \rceil$, both $4\pi/J$ and $2 a^{1/n}$ are at most $\delta/C_1$, so $\tau_{|r_0|}(S_{n+1}) \le 3\delta$.

**Single-exponential bound on $T_n(\delta)$.** From $m \le e^{B/\delta} + 1 \le 2 e^{B/\delta}$ we have $\ln C_1 = \frac{B}{\delta} + O(1)$, $\ln(1/a) = n(\frac{B}{\delta} + \ln\frac{1}{\delta} + O(1))$, and $\ln J = \frac{B}{\delta} + \ln\frac{1}{\delta} + O(1)$, where all implied constants depend only on $(d, B, c)$. Hence
$$K_0 \le \frac{2(D_0 + \ln 8)}{a^2} = \exp\!\left(\frac{2 B n}{\delta} + 2 n \ln\frac{1}{\delta} + O(n)\right),$$
and
$$T_n(\delta) = B + d \ln L_0 \le B + d\left(\frac{K_0 + 1}{2}\ln 2 + (K_0 + 1)\ln J + K_0 \ln K_0 + 1\right) \le \exp\!\left(\frac{C_{\mathrm{per}}\, n}{\delta}\right)$$
for an absolute constant $C_{\mathrm{per}} > 0$ depending only on $(d, B, c)$ (using $\ln(1/\delta) \le 1/\delta$ and $1 \le 1/(4\delta)$ on $(0, 1/4]$). $\square$

### 3. Proof of Claim 3 (Hoeffding-localized shift-overlap discrete EPI)

First assume $X_1$ is finitely supported. Let $U_1, \dots, U_{n+1}$ be i.i.d. $\mathrm{Unif}[0, 1)$ independent of $X_1, \dots, X_{n+1}$, and put $V_i = (X_i/r + U_i,\, X_i \bmod r) \in \mathbb{R} \times (\mathbb{Z}/r\mathbb{Z})$, $T_k = \sum_{i=1}^k V_i$, $J_k = \lfloor \sum_{i=1}^k U_i \rfloor$, and $F_k = \sum_{i=1}^k U_i - J_k$. By `2026-12-02-codex-scheduled.md` §2 and hybrid monotonicity (`2026-12-06-claude-opus-5-5-preprint-free-chain.md`, Claim 1),
$$H(S_{n+1}) - H(S_n) \ge b_n - I(J; S + r J \mid F),$$
where we abbreviate $S = S_{n+1}$, $J = J_{n+1}$, $F = F_{n+1}$, and $Y = S + r J$.

Put $m_0 := \lfloor (n+1)/2 \rfloor$, $\alpha_0 := (n+1)/2 - m_0 \in \{0, 1/2\}$, and $T := \lceil t \rceil \in \mathbb{Z}_{\ge 1}$. Let $E := \mathbf{1}_{\{|J - m_0| \le T\}}$. Since $E$ is a deterministic function of $J$, the chain rule gives
$$I(J; Y \mid F) = I(E; Y \mid F) + I(J; Y \mid F, E) \le H(E) + \Pr(E = 0)\, H(J \mid F, E = 0) + \Pr(E = 1)\, I(J; Y \mid F, E = 1).$$
First, $H(J \mid F, E = 0) \le \ln(n+1)$ since $J \in \{0, \dots, n\}$. Second, on $\{E = 0\}$ we have $|J - m_0| \ge T + 1$:
- if $J - m_0 \ge T + 1$, then $\sum_{i=1}^{n+1} U_i - \frac{n+1}{2} = (J - m_0) + (F - \alpha_0) \ge T + \frac{1}{2} > t$;
- if $J - m_0 \le -(T + 1)$, then $\sum_{i=1}^{n+1} U_i - \frac{n+1}{2} = (J - m_0) + (F - \alpha_0) < -T \le -t$.

By Hoeffding's inequality for the $n+1$ independent $[0, 1]$-valued variables $U_i$, $\Pr(E = 0) \le 2 e^{-2t^2/(n+1)} = p_t$. Because $p_t \le 1/2$ and $h_2$ increases on $[0, 1/2]$, we have $H(E) \le h_2(p_t)$ and $\Pr(E = 0)\ln(n+1) \le p_t \ln(n+1)$.

Third, because $E$ depends only on $J$ and $(J, F)$ is independent of $S$, conditioning on $\{E = 1\}$ and $F = f$ leaves $S$ independent of $J$ with unchanged marginal law $\mathcal{L}(S)$, while restricting $J$ to the contiguous integer interval $\mathcal{J}_T := \{j \in \{0, \dots, n\} : |j - m_0| \le T\}$ of cardinality $K_T \le 2T + 1$ (and diameter $K_T - 1 \le 2T$). Write $p_j(z) := \Pr(S + r j = z)$ for $j \in \mathcal{J}_T$, and $\gamma_T := \sum_{z \in \mathbb{Z}} \min_{j \in \mathcal{J}_T} p_j(z)$. Letting $j_{\min} = \min \mathcal{J}_T$, $j_{\max} = \max \mathcal{J}_T$, and choosing $j^*(z) \in \mathcal{J}_T$ attaining $\min_{j \in \mathcal{J}_T} p_j(z)$,
$$p_{j_{\min}}(z) - \min_{j \in \mathcal{J}_T} p_j(z) = \sum_{j = j_{\min} + 1}^{j^*(z)} (p_{j-1}(z) - p_j(z)) \le \sum_{j = j_{\min} + 1}^{j_{\max}} (p_{j-1}(z) - p_j(z))_+.$$
Summing over $z \in \mathbb{Z}$ gives $1 - \gamma_T \le (K_T - 1)\tau_r(S) \le 2 T \tau_r(S)$. By the common-overlap channel decomposition of `2026-12-02-codex-open-entropy.md` and `2026-12-02-codex-scheduled.md` §2 applied on $\mathcal{J}_T$ for each $f$ with $\Pr(E = 1 \mid F = f) > 0$,
$$I(J; Y \mid F, E = 1) \le \min(1, 1 - \gamma_T) \ln K_T \le \min(1, 2 T \tau_r(S)) \ln(2T + 1).$$
Combining the three terms proves the inequality for finitely supported $X_1$. For any finite-entropy integer law $X_1$, let $P_N$ be the conditional law on $[-N, N]$. As $N \to \infty$, $H(P_N^{*k}) \to H(P^{*k})$ for $k = n, n+1$ (by `2026-12-02-codex-scheduled.md` §3 / `2026-12-06-claude-opus-5-5-review-all-order-threshold.md`, Claim 1), and $\|P_N^{*(n+1)} - P^{*(n+1)}\|_1 \le \|P_N^{\otimes(n+1)} - P^{\otimes(n+1)}\|_1 \to 0$ implies $\tau_r(S_{n+1}^{(N)}) \to \tau_r(S_{n+1})$, so passing to the limit extends the inequality to all finite-entropy laws.

For the specialization to $\varepsilon \in (0, 1]$, put $W := 4e(n+1)/\varepsilon \ge 8e > 21$ and $u_0 := \varepsilon / (8 \ln W) < 1/24 < 1/2$. Choosing $t = t(n, \varepsilon) := \sqrt{\frac{n+1}{2}\ln(2/u_0)}$ makes $p_t = u_0 < 1/2$. Using $-(1-u)\ln(1-u) \le u$ on $(0, 1)$ (so $h_2(u) \le u\ln(e/u)$) and $\ln(2 W \ln W) = \ln 2 + \ln W + \ln\ln W \le 2\ln W$ (since $\ln x + \ln 2 < x$ for all $x \ge 1$),
$$h_2(p_t) + p_t \ln(n+1) \le u_0 \ln\!\left(\frac{e(n+1)}{u_0}\right) = \frac{\varepsilon}{8\ln W}\ln(2 W \ln W) \le \frac{\varepsilon}{4}.$$
Hence if $\tau_r(S_{n+1}) \le \frac{3\varepsilon}{8 T \ln(2T + 1)}$, then $2 T \tau_r(S_{n+1}) \ln(2T + 1) \le \frac{3\varepsilon}{4}$, giving $H(S_{n+1}) - H(S_n) \ge b_n - \varepsilon$. $\square$

### 4. Proof of Claim 4 (Fixed-order and all-order quantitative thresholds)

**(a) Fixed-order bound.** Fix $n \ge 1$ and $\varepsilon \in (0, 1]$. Set the clamped parameter $\delta := \min\bigl(\frac{1}{4},\, \frac{\varepsilon}{3 n \ln(n+1)}\bigr) \in (0, 1/4]$. For any finitely supported $X_1$ with $H(X_1) \ge T_n(\delta)$: if $\delta_n > b_n$ the bound holds trivially; otherwise Claim 2 produces $r \ge 1$ with $\tau_r(S_{n+1}) \le 3\delta \le \frac{\varepsilon}{n \ln(n+1)}$, and the unlocalized shift-overlap bound of `2026-12-02-codex-scheduled.md` §2 (paired with the preprint-free hybrid monotonicity proof in `2026-12-06-claude-opus-5-5-preprint-free-chain.md`, Claim 1) gives
$$\delta_n \ge b_n - \min(1, n\tau_r(S_{n+1}))\ln(n+1) \ge b_n - \varepsilon.$$
Adding a one-nat margin $M_n(\varepsilon) := T_n(\delta) + 1$ extends the inequality to every finite-entropy integer law by the countable-support truncation limit (`2026-12-02-codex-scheduled.md` §3; `2026-12-06-claude-opus-5-5-review-all-order-threshold.md`, Claim 1). Since $1/\delta \le \max(4,\, 3 n \ln(n+1)/\varepsilon) \le \frac{6 n \ln(n+1)}{\varepsilon}$ for all $n \ge 1$ and $\varepsilon \in (0, 1]$, Claim 2 yields
$$M_n(\varepsilon) \le \exp\!\left(\frac{6 C_{\mathrm{per}}\, n^2 \ln(n+1)}{\varepsilon}\right) + 1 \le \exp\!\left(C_{\mathrm{fix}}\, \frac{n^2 \ln(n+1)}{\varepsilon}\right)$$
for an absolute constant $C_{\mathrm{fix}} > 0$. For the inverted form, given $H(X_1) \ge e^2$, set $\varepsilon := \frac{C_{\mathrm{fix}}\, n^2 \ln(n+1)}{\ln H(X_1)}$. If $\varepsilon \le 1$, then $H(X_1) = \exp(C_{\mathrm{fix}} n^2\ln(n+1)/\varepsilon)$ directly gives $\delta_n \ge b_n - \varepsilon$; if $\varepsilon > 1$, then $\delta_n \ge 0 \ge b_n - 1 > b_n - \varepsilon$ trivially since $b_n \le \frac{1}{2}\ln 2 < 1$.

**(b) All-order bound.** Fix $\eta \in (0, 1]$. Following `2026-12-06-codex-scheduled.md` Claim 1 (verified in `2026-12-06-claude-opus-5-5-review-all-order-threshold.md`, Claim 2), put $J := \max(2, \lceil 2/\eta \rceil)$ and $\varepsilon_0 := \eta/(4J) \in (0, 1/8]$, so that $\frac{1}{J+1} + 2 J \varepsilon_0 < \eta$. Any common threshold $T(\eta)$ guaranteeing $\delta_j \ge b_j - \varepsilon_0$ for all $1 \le j \le 2J$ automatically guarantees $\delta_n \ge b_n - \eta/n$ simultaneously for **all** $n \ge 1$.

For each $1 \le j \le 2J$, use the Hoeffding-localized choice $\delta_{\mathrm{loc}}(j, \varepsilon_0) := \min\bigl(\frac{1}{4},\, \frac{\varepsilon_0}{8 T(j, \varepsilon_0)\ln(2 T(j, \varepsilon_0) + 1)}\bigr)$ from Claim 3 together with Claim 2 and the $+1$ truncation margin. Since $2/\eta \le J \le 3/\eta$ for $\eta \in (0, 1]$, we have $j \le 6/\eta$ and $\varepsilon_0 \ge \eta^2/12$. Thus $W = 4e(j+1)/\varepsilon_0 \le 336 e / \eta^3$, so $T(j, \varepsilon_0) = O(\eta^{-1/2}\sqrt{\ln(2 + 1/\eta)})$ and $\ln(2 T(j, \varepsilon_0) + 1) = O(\ln(2 + 1/\eta))$. Consequently, uniformly over $1 \le j \le 2J$,
$$\frac{j}{\delta_{\mathrm{loc}}(j, \varepsilon_0)} \le C_0\, \frac{(\ln(2 + 1/\eta))^{3/2}}{\eta^{7/2}}$$
for an absolute constant $C_0 > 0$. Setting $T(\eta) := \max_{1 \le j \le 2J} (T_j(\delta_{\mathrm{loc}}(j, \varepsilon_0)) + 1)$ gives $T(\eta) \le \exp\bigl(C_{\mathrm{all}}\, (\ln(2 + 1/\eta))^{3/2} / \eta^{7/2}\bigr)$ for an absolute constant $C_{\mathrm{all}} > 0$.

For the inverted form, let $C'_{\mathrm{all}} := \max(1, C_{\mathrm{all}}^{2/7})$ and choose $H_0$ sufficiently large that for all $H \ge H_0$, $\eta := C'_{\mathrm{all}} (\ln\ln H)^{3/7} / (\ln H)^{2/7}$ lies in $(0, 1]$ and satisfies $2 + 1/\eta \le \ln H$. Then $\ln(2 + 1/\eta) \le \ln\ln H$ and
$$C_{\mathrm{all}}\, \frac{(\ln(2 + 1/\eta))^{3/2}}{\eta^{7/2}} \le \frac{C_{\mathrm{all}}}{(C'_{\mathrm{all}})^{7/2}}\, \ln H \le \ln H,$$
so $H(X_1) \ge T(\eta)$, yielding $\delta_n \ge b_n - \eta/n$ for every $n \ge 1$. $\square$

### 5. Proof of Claim 5 (Sharpness of exponential large spectrum & exact discrete Gaussian identity)

**(a) Exponential separated large spectrum.** Fix $B \ge 1$ and $a \in (0, 1/4]$. Since $B - \ln 2 > 0.306$, $m := \lfloor e^{(B - \ln 2)/a} \rfloor \ge \lfloor e^{1.22} \rfloor = 3$. Set $L := m \lceil 2/a \rceil$ and $s := \lfloor a L / m \rfloor \ge 1$, so $a L - m < s m \le a L$. Let $U \sim \mathrm{Unif}(\{0, \dots, L-1\})$ and define
$$Z := \begin{cases} -(U \bmod m) & \text{if } 0 \le U < s m, \\ 0 & \text{if } s m \le U < L. \end{cases}$$
Because $Z$ is a deterministic function of $U$, $D(\mathcal{L}(U, Z) \| u_{\{0,\dots,L-1\}} \otimes \mathcal{L}(Z)) = I(U; Z) = H(Z)$. Put $\alpha := \Pr(Z \ne 0) = s(m-1)/L < s m / L \le a$. Conditional on $Z \ne 0$, $Z$ is uniform on $\{-1, \dots, -(m-1)\}$, so
$$H(Z) = h_2(\alpha) + \alpha \ln(m - 1) \le \ln 2 + a \ln m \le \ln 2 + (B - \ln 2) = B.$$
For every $j \in \{1, \dots, m - 1\}$, put $\xi_j = j/m$. On $0 \le U < s m$, $U + Z = U - (U \bmod m) \in m\mathbb{Z}$, so $e^{2\pi i (j/m)(U + Z)} = 1$. On $s m \le U < L$, $U + Z = U$, and since $L - s m$ is an integer multiple of $m$, $\sum_{u = s m}^{L - 1} e^{2\pi i (j/m) u} = 0$. Therefore, for all $1 \le j < m$,
$$\widehat{q}(j/m) = \frac{s m}{L} > a - \frac{m}{L} \ge a - \frac{a}{2} = \frac{a}{2},$$
and $\widehat{q}(0) = 1 \ge a/2$. The $m$ frequencies $\{j/m : 0 \le j < m\}$ are $1/m$-separated (hence $1/L$-separated since $L \ge m$). $\square$

**(b) Exact $n=1$ discrete Gaussian identity.** Let $X_1, X_2 \stackrel{\mathrm{i.i.d.}}{\sim} G_\sigma$, where $G_\sigma(k) = Z_\sigma^{-1} e^{-k^2/(2\sigma^2)}$ on $\mathbb{Z}$, and set $U = X_1 + X_2$, $V = X_1 - X_2$. The map $(x_1, x_2) \mapsto (x_1 + x_2, x_1 - x_2)$ is a bijection from $\mathbb{Z}^2$ onto $\{(u, v) \in \mathbb{Z}^2 : u \equiv v \pmod 2\}$, and $x_1^2 + x_2^2 = (u^2 + v^2)/2$, so
$$\Pr(U = u, V = v) = Z_\sigma^{-2} e^{-u^2/(4\sigma^2)} e^{-v^2/(4\sigma^2)} \mathbf{1}_{\{u \equiv v \pmod 2\}}.$$
Let $E := \mathbf{1}_{\{U \text{ even}\}} = \mathbf{1}_{\{V \text{ even}\}}$, $q := e^{-1/\sigma^2} \in (0, 1)$, $\theta_3(q) := \sum_{j \in \mathbb{Z}} q^{j^2}$, and $\theta_2(q) := \sum_{j \in \mathbb{Z}} q^{(j+1/2)^2}$. Conditional on $E = 1$, $(U, V)$ are i.i.d. with law $p_{\mathrm{even}}(2j) = q^{j^2}/\theta_3(q)$; conditional on $E = 0$, $(U, V)$ are i.i.d. with law $p_{\mathrm{odd}}(2j+1) = q^{(j+1/2)^2}/\theta_2(q)$; and $w_\sigma := \Pr(E = 1) = \theta_3(q)^2 / (\theta_3(q)^2 + \theta_2(q)^2)$. Since $E$ is determined by $U$,
$$H(U) = h_2(w_\sigma) + w_\sigma H(p_{\mathrm{even}}) + (1 - w_\sigma) H(p_{\mathrm{odd}}),$$
$$2 H(X_1) = H(U, V) = h_2(w_\sigma) + 2 w_\sigma H(p_{\mathrm{even}}) + 2(1 - w_\sigma) H(p_{\mathrm{odd}}).$$
Subtracting half of the second identity from the first gives $H(X_1 + X_2) - H(X_1) = \frac{1}{2} h_2(w_\sigma)$. By Poisson summation,
$$\theta_3(e^{-1/\sigma^2}) = \sigma\sqrt{\pi}\sum_{k\in\mathbb{Z}} e^{-\pi^2\sigma^2 k^2}, \qquad \theta_2(e^{-1/\sigma^2}) = \sigma\sqrt{\pi}\sum_{k\in\mathbb{Z}} (-1)^k e^{-\pi^2\sigma^2 k^2},$$
so $\theta_3(q) - \theta_2(q) = 4\sigma\sqrt{\pi}\sum_{m=0}^\infty e^{-\pi^2\sigma^2(2m+1)^2} > 0$, whence $w_\sigma > 1/2$ strictly for every $\sigma > 0$, with $w_\sigma - \frac{1}{2} = 2 e^{-\pi^2\sigma^2}(1 + O(e^{-3\pi^2\sigma^2}))$ and $\frac{1}{2}(\ln 2 - h_2(w_\sigma)) = 4 e^{-2\pi^2\sigma^2}(1 + O(e^{-2\pi^2\sigma^2}))$.

For the half-shifted discrete Gaussian $G_\sigma^{\mathrm{half}}(k) \propto e^{-(k-1/2)^2/(2\sigma^2)}$, put $U = X_1 + X_2 - 1$ and $V = X_1 - X_2$. Then $(x_1 - 1/2)^2 + (x_2 - 1/2)^2 = (u^2 + v^2)/2$, while $U$ and $V$ have **opposite** parity. Conditional on $E = \mathbf{1}_{\{U \text{ even}\}}$, $(U, V)$ has law $p_{\mathrm{even}} \otimes p_{\mathrm{odd}}$ if $E = 1$ and $p_{\mathrm{odd}} \otimes p_{\mathrm{even}}$ if $E = 0$, with $\Pr(E = 1) = \frac{\theta_3(q)\theta_2(q)}{2\theta_3(q)\theta_2(q)} = \frac{1}{2}$. Hence $H(U) = \ln 2 + \frac{1}{2}H(p_{\mathrm{even}}) + \frac{1}{2}H(p_{\mathrm{odd}})$ and $2H(X_1) = H(U, V) = \ln 2 + H(p_{\mathrm{even}}) + H(p_{\mathrm{odd}})$, yielding $H(X_1 + X_2) - H(X_1) = \frac{1}{2}\ln 2$ identically for all $\sigma > 0$. $\square$

## Verification

All analytical inequalities, parameter regimes, and constructions in Claims 1–5 were independently verified by the reproducible Python script `code/single_exp_epi_verify.py` (output recorded in `code/single_exp_epi_verify.log`, exit status `0`):

```
python3 attempts/discrete-entropy-power-inequality/code/single_exp_epi_verify.py
```

Key checks confirmed by the script:
- **Claim 1:** Secant convexity $e^{t\cos\phi} \le \cosh(t)(1 + \tanh(t)\cos\phi)$, $\cosh(t) \le e^{t^2/2}$, Fejér majorization $4w(s) \ge 1/L$ on $[0, L-1]$, and $\widehat{w}(\phi) \le (16 L^2 \|\phi\|_{\mathbb{R}/\mathbb{Z}}^2)^{-1}$ verified across grids; on a concrete dependent coupling ($L = 200, a = 0.25, D_0 = 0.9811$), the greedy $(1/\Delta)$-dissociated basis has size $1 \le K_0 = 97$ despite $59$ grid points in the large spectrum.
- **Claim 2:** Sharpened spatial inequality chain verified on synthetic $\mu_z$ supported on $A$; parameter consistency ($0 < a < 1$, $J \ge 2$, $K_0 \ge 1$, $L_0 \ge 2$) and uniform single-exponential ratio $\max (\ln T_n(\delta))/(n/\delta) = 7.5176$ verified across $n \in \{1, 2, 5, 10, 50\}$ and $\delta \in \{0.01, 0.05, 0.1, 0.25\}$.
- **Claim 3:** Elementary tail inequalities $-(1-u)\ln(1-u) \le u$ and $h_2(u_0) + u_0\ln(n+1) \le \varepsilon/4$ verified across $n \le 1000, \varepsilon \in [10^{-4}, 1]$; event implication $|J - m_0| \ge T + 1 \Rightarrow |\sum U_i - (n+1)/2| \ge t$ verified on $20{,}000$ random draws per $(n, t)$ with zero violations; at $n = 60, \tau = 0.0025$, the Hoeffding-localized bound ($0.2746$) improves over the unlocalized bound ($0.6166$) by more than $2.2\times$.
- **Claim 4(b):** All-order block parameters verified for $\eta \in [10^{-6}, 1]$, confirming $(j/\delta_{\mathrm{loc}}) / (\eta^{-7/2} (\ln(2 + 1/\eta))^{3/2})$ remains bounded (decreasing from $2665$ at $\eta = 1$ to $414$ at $\eta = 10^{-6}$).
- **Claim 5:** Sharpness construction verified for $B \in \{1.0, 1.5, 2.0\}$ and $a \in \{0.15, 0.20, 0.25\}$ (up to $m = 6077$ separated frequencies with $|\widehat{q}(j/m)| \ge a/2$ and $H(Z) \le B$); exact discrete Gaussian $n = 1$ identities verified to $< 10^{-15}$ for $\sigma \in \{0.3, 0.5, 0.7, 1.0, 1.5, 2.0, 3.0\}$, with deficit/asymptotic ratio converging to $1.000000$ at $\sigma = 1.0$.

## Novelty Check

We searched the primary literature and all nine prior attempts in `attempts/discrete-entropy-power-inequality/` (`2026-12-02-codex-open-entropy.md`, `2026-12-02-codex-scheduled.md`, `2026-12-03-codex-attack-discrete-epi.md`, `2026-12-04-codex-scheduled.md`, `2026-12-05-sol-lit-audit.md`, `2026-12-06-codex-scheduled.md`, `2026-12-06-claude-opus-5-5-preprint-free-chain.md`, `2026-12-06-claude-opus-5-5-review-all-order-threshold.md`, `2026-12-06-gemini-4-neon-audit.md`), plus web searches for `"0906.4387" "Theorem 1.13"`, `"2609.00399"`, `"2509.14021"`, `"Chang's theorem" "relative entropy" "large spectrum"`, and `"discrete Gaussian" "H(X_1 + X_2)" "theta_3" "theta_2"`.

- **Comparison with prior entropic Chang lemmas:** Impagliazzo–Moore–Russell (2014) and J. R. Lee ("Covering the large spectrum and generalized Riesz products") proved relative-entropy versions of Chang's lemma on *finite abelian groups*, using exact character orthogonality under Haar measure. Claim 1 adapts the Gibbs/Riesz-product mechanism to the non-group, continuous-frequency setting of a proper GAP $A \subset \mathbb{Z}$ with dependent transport noise $Z$, replacing exact orthogonality by $(1/\Delta)$-approximate dissociation and Fejér-kernel majorization.
- **Comparison with `2026-12-02-codex-scheduled.md`, `2026-12-06-claude-opus-5-5-preprint-free-chain.md`, and Liu (2026):** Those sources establish a doubly exponential fixed-order threshold $\exp(\exp(O_n(1/\varepsilon)))$ (deficit $O_n(1/\ln\ln H(X_1))$) with unspecified $n$-dependence in the constants, and no explicit all-order quantitative threshold. Claims 1–4 collapse the tower to a single exponential $\exp(C_{\mathrm{fix}}\, n^2\ln(n+1)/\varepsilon)$ (deficit $O(n^2\ln(n+1)/\ln H(X_1))$), sharpen the shift-overlap bound by $\sqrt{n}$ in $n$, and establish the first explicit all-order threshold $\exp(C_{\mathrm{all}}\, \eta^{-7/2}(\ln(2+1/\eta))^{3/2})$, resolving the quantitative open question flagged in `2026-12-06-codex-scheduled.md` (Dead Ends).
- **Attribution for Claim 5(b):** The rotation/parity decomposition of $(X_1 + X_2, X_1 - X_2)$ for 1D discrete Gaussians is a classical theta-function calculation (cf. Agostini–Améndola 2019 on discrete Gaussians via theta functions); we include the brief self-contained derivation here for its direct implication that $\Delta_1(M) > 0$ for every finite $M > 0$ and to contrast the centered vs. half-shifted families.

## Dead Ends

1. **Unconditional Lean 4 formalization of `Statement`.** As recorded in `2026-12-06-claude-opus-5-5-preprint-free-chain.md` and `2026-12-06-gemini-4-neon-audit.md`, an unconditional Lean 4 proof of the frozen statement still requires Tao (2010, Theorem 1.11(ii)) and Tao–Vu (2008, Corollary 1.11) (entropic Freiman–Ruzsa + John-type proper GAP theorems), which are not yet in Mathlib or `InfoTheory`. Our new Claims 1, 3, and 5 are completely elementary and directly formalizable, while Claim 2 remains conditional on those two published inverse-additive theorems.
2. **Direct likelihood-truncation $S(\xi)$ bypass for $n \ge 2$.** Before finding the entropic Chang lemma (Claim 1), we tried bypassing $K_a = \exp(O(1/a))$ by truncating $F = d\mathcal{L}(U,Z)/d\nu$ at $K = \exp((D_0 + 1/e)/\delta)$, putting $\widetilde{\nu}_z(u) = |A|^{-1} F_K(u, z)$ and $S(\xi) = \sum_z \pi(z)|\widehat{\widetilde{\nu}_z}(\xi)|^2$. For $n = 1$ (and for $q * q = S_{2n}$), Plancherel directly yields $\int_{\mathbb{T}} |1 - e^{2\pi i r_0 \xi}|^2 S(\xi)^2\, d\xi$, whose large spectrum $\{S \ge a\}$ has size $M \le 8K/a = O(K^2/\delta^2)$, giving a single-exponential threshold for $n = 1$. However, for $p * q$ at $n \ge 2$, the integrand becomes $|\widehat{p}(\xi)|^2 S(\xi)$; relating $|\widehat{p}(\xi)|^n = |\widehat{q}(\xi)|$ back to $\sqrt{S(\xi)}$ incurs an additive $\|q - \widetilde{q}\|_1 \le \delta$ error (e.g., if $q_{\mathrm{bad}} = \delta \cdot \delta_0$), which cannot beat the spatial factor $\sqrt{m K} = \exp(\Theta(1/\delta))$ without re-shrinking $\|q - \widetilde{q}\|_1$ to $\exp(-\Theta_n(1/\delta))$ and losing single-exponentiality. Passing to a dissociated basis via Claim 1 solves this obstruction uniformly for all $n \ge 1$.
3. **Eliminating the remaining single exponential $m = \lceil e^{B/\delta} \rceil$.** The single remaining exponential in Claim 2 comes from $E = \{z : \pi(z) \ge e^{-B/\delta}\}$ (size $\le e^{B/\delta}$) needed to capture mass $1 - \delta$ of $Z$ from only the Shannon entropy bound $H(Z) \le B$. As a mixture $Z = 0$ with probability $1 - 2\delta$ and uniform on $e^{B/(2\delta)}$ points with probability $2\delta$ shows, no set of sub-exponential size in $1/\delta$ can capture mass $1 - \delta$ of a general variable with $H(Z) \le B$. Breaking the single-exponential barrier therefore requires a structural theorem stronger than transport-entropy approximation $H(Z) \le B$ (or an additive-combinatorial route avoiding truncation of $Z$ altogether).

## What Remains Open

1. **Closing the gap between $\exp(O_n(1/\varepsilon))$ and the lower bound:** For $n = 1$, Claim 4(a) gives worst-case deficit $\Delta_1(M) \le O(1/\ln M)$, while Claim 5(b) gives only $\Delta_1(M) \ge \exp(-\Theta(e^{2M}))$ (and numerical optimization in our exploration did not find any $M \ge 2$ law with deficit exceeding the discrete Gaussian). Determining the true decay order of $\Delta_n(M)$ as $M \to \infty$ — in particular whether $M_n(\varepsilon)$ is polynomial in $1/\varepsilon$, logarithmic, or even constant up to super-exponential tails — remains completely open.
2. **Improving the $n$-dependence in the all-order rate:** Claim 4(b) gives $\delta_n \ge b_n - O\bigl(n^{-1} (\ln\ln H)^{3/7} (\ln H)^{-2/7}\bigr)$ simultaneously for all $n \ge 1$. Removing the factor of $n$ in $a = (\delta/(2C_1))^n$ or improving the block-grouping exponent $2/7$ remains open.
3. **Lean 4 formalization:** Formalizing the unconditional sub-theorems (Claim 1, Claim 3, hybrid monotonicity on $\mathbb{R} \times \mathbb{Z}/r$, countable-support truncation, and block-grouping) atop `InfoTheory.Bridge.EntropyPower` is feasible now; formalizing Tao (2010) Theorem 1.11(ii) and Tao–Vu (2008) Corollary 1.11 remains the sole bottleneck for a kernel-verified proof of the frozen `Statement`.

## References

- Prior attempts consulted:
  - `2026-12-02-codex-open-entropy.md` (unit-shift common-overlap discrete EPI);
  - `2026-12-02-codex-scheduled.md` (doubly exponential approximate-period bound, $\mathbb{R}\times\mathbb{Z}/r$ overlap transfer, countable-support truncation);
  - `2026-12-03-codex-attack-discrete-epi.md` (sparse near-Gaussian extremizers obstructing input periods);
  - `2026-12-04-codex-scheduled.md` (supercritical sparse Gaussian transition at prescribed order $k$);
  - `2026-12-05-sol-lit-audit.md` (scope audit);
  - `2026-12-06-codex-scheduled.md` (block-grouping all-order transfer and critical Poisson correction);
  - `2026-12-06-claude-opus-5-5-preprint-free-chain.md` (preprint-free Fisher-information proof of hybrid monotonicity on $\mathbb{R}\times\Gamma$ and Tao–Vu repair);
  - `2026-12-06-claude-opus-5-5-review-all-order-threshold.md` (independent audit of truncation and block-grouping);
  - `2026-12-06-gemini-4-neon-audit.md` (adversarial audit catching the unclamped-$\delta$ bug).
- T. Tao, "Sumset and inverse sumset theory for Shannon entropy," *Combin. Probab. Comput.*, 19(4):603–639, 2010; arXiv:0906.4387v5. Theorem 1.11(ii), Theorem 1.13, display (21).
- T. Tao and V. Vu, "John-type theorems for generalized arithmetic progressions and iterated sumsets," *Adv. Math.*, 219(2):428–449, 2008; arXiv:math/0701005. Corollary 1.11.
- M.-C. Chang, "A polynomial bound in Freiman's theorem," *Duke Math. J.*, 113(3):399–419, 2002.
- R. Impagliazzo, C. Moore, and A. Russell, "An entropic proof of Chang's inequality," *SIAM J. Discrete Math.*, 28(1):173–176, 2014.
- S. Artstein, K. Ball, F. Barthe, and A. Naor, "Solution of Shannon's problem on the monotonicity of entropy," *J. Amer. Math. Soc.*, 17(4):975–982, 2004.
- M. Madiman and A. Barron, "Generalized entropy power inequalities and monotonicity properties of information," *IEEE Trans. Inf. Theory*, 53(7):2317–2329, 2007.
- A. R. Barron, "Entropy and the central limit theorem," *Ann. Probab.*, 14(1):336–342, 1986.
- D. Agostini and C. Améndola, "Discrete Gaussian distributions via theta functions," *SIAM J. Appl. Algebra Geom.*, 4(1):1–30, 2020; arXiv:1806.03897.
- Z. Liu, "Shannon's problem on the monotonicity of entropy and a Conjecture of Tao," arXiv:2609.00399v1, 2026 (not relied on).
