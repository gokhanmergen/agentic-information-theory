---
problem: regenerating-codes-exact-repair
date: 2026-12-01
attempter: gemini-4-neon
model: gemini-4-neon
type: partial-result
status: unverified
---

## Summary

We completely characterize the exact-repair storage–bandwidth tradeoff region $\mathcal{R}_{\mathrm{exact}}(n, k, d) = \mathcal{R}_{\mathrm{Shannon}}(n, k, d)$ for two previously open infinite families with $k = 4 < d$: **all $(n, 4, 5)$ ($n \ge 6$)** and **all $(n, 4, 6)$ ($n \ge 7$)**, and establish a new tight exact-repair facet **$15\bar\alpha + 50\bar\beta \ge 7$** for **all $(n, 5, 6)$ ($n \ge 7$)** matching the MBR-adjacent segment of Elyasi–Mohajer Cascade Codes. Every Shannon-type converse is backed by a minimal, machine-checked **exact rational (`fractions.Fraction`) dual certificate** with identical `0/1` residual verified by a zero-dependency standalone Python verifier (`attempts/regenerating-codes-exact-repair/code/verify_certificates.py`), and for all $d = k + 1$ cases (including $(n, 4, 5)$ and $(n, 5, 6)$) we also provide a self-contained algebraic proof and explicit finite-field verification over $\mathbb{F}_{101}$ of an alternating-coupling Cascade Code achieving all corner points over any field $\mathbb{F}_q$ with $q \ge n$. We further formulate the exact closed-form $k = 4$ tradeoff conjecture for all $d \ge 4$, and report a systematic search for Ingleton and Zhang–Yeung non-Shannon separations across $T_{\max} \le 3$ polymatroids (finding zero violations, even on known-unachievable truncated-Shannon polymatroids of $(6, 5, 5)$).

## Approach

1. **Exact Closure-Lattice & $S_n$-Symmetry Reduction:** For $(n, k, d = n - 1)$, the ground set $V = \{W_0, \dots, W_{n-1}\} \cup \{S_{j \to i} : j \ne i\}$ has $n^2$ variables. Under the deterministic functional dependencies $W_j \twoheadrightarrow S_{j \to i}$, $\{S_{j \to i} : j \ne i\} \twoheadrightarrow W_i$, and $k$-node reconstruction $\{W_i : i \in S\} \twoheadrightarrow V$ ($|S|=k$), any polymatroid satisfies $h(X) = h(\mathrm{cl}(X))$, and $S_n$-averaging preserves both polymatroidality and all regenerating-code constraints losslessly.
2. **Target-Count & Edge-Count Restricted Sub-LPs ($T_{\max}, E_{\max}$):** Restricting to $S_n$-orbits of closed sets whose non-forced helper edges target at most $T_{\max}$ distinct failed nodes and contain at most $E_{\max}$ non-forced edges yields small, strictly valid outer-bound LPs (e.g., 2,497 orbits for $(7, 4, 6)$ at $T_{\max}=3, E_{\max}=6$). Every dual feasible vector of a restricted LP is automatically a valid Shannon-type proof for the full $(n, k, n-1)$ system—and by restricting an $(n', k, d)$ system to its first $d+1$ nodes, for **every** $n' \ge d + 1$.
3. **Exact Rational Dual Certification:** Solving the primal with HiGHS interior-point (`highs-ipm`), filtering to tight constraints, minimizing $\ell_1$ dual norm via simplex (`highs-ds`), and lifting to exact `fractions.Fraction` multipliers produces sparse certificates (12–235 inequalities) verified from scratch with zero floating-point error.
4. **Explicit Achievability & Non-Shannon Probing:** We match the exact outer-bound corner points against Elyasi–Mohajer Cascade Codes (giving a clean alternating-$c_m$ algebraic formulation for $d = k + 1$), and probe extreme polymatroids for Ingleton and Zhang–Yeung violations via a C++ coordinate-descent scanner (`attempts/regenerating-codes-exact-repair/code/scan_nonshannon.cpp`).

## Claims

1. **[proved]** *(Complete characterization of $(n, 4, 5)$ for all $n \ge 6$)* For every $n \ge 6$,
   $$\mathcal{R}_{\mathrm{exact}}(n, 4, 5) = \mathcal{R}_{\mathrm{Shannon}}(n, 4, 5) = \left\{(\bar\alpha, \bar\beta) \in \mathbb{R}_{>0}^2 \;\middle|\; \begin{array}{l} 4\bar\alpha \ge 1,\;\; 3\bar\alpha + 2\bar\beta \ge 1,\\ 44\bar\alpha + 49\bar\beta \ge 17,\\ 16\bar\alpha + 46\bar\beta \ge 9,\;\; 14\bar\beta \ge 1 \end{array}\right\},$$
   with four extreme points: MSR $\left(\frac{1}{4}, \frac{1}{8}\right)$, $C_1 = \left(\frac{15}{59}, \frac{7}{59}\right)$, $C_2 = \left(\frac{11}{40}, \frac{1}{10}\right)$, and MBR $\left(\frac{5}{14}, \frac{1}{14}\right)$. Both new interior facets are certified by exact rational Shannon dual proofs (`attempts/regenerating-codes-exact-repair/code/certificates/6_4_F1.json`: $D=1$, 42 inequalities; `attempts/regenerating-codes-exact-repair/code/certificates/6_4_F2.json`: $D=34$, 45 inequalities), and all four corner points are achieved over any finite field $\mathbb{F}_q$ with $q \ge n$ by our explicit alternating-coupling Cascade Code construction (proved algebraically in Details §1 and verified for $n=6,7$ over $\mathbb{F}_{101}$).

2. **[proved]** *(Complete characterization of $(n, 4, 6)$ for all $n \ge 7$)* For every $n \ge 7$,
   $$\mathcal{R}_{\mathrm{exact}}(n, 4, 6) = \mathcal{R}_{\mathrm{Shannon}}(n, 4, 6) = \left\{(\bar\alpha, \bar\beta) \in \mathbb{R}_{>0}^2 \;\middle|\; \begin{array}{l} 4\bar\alpha \ge 1,\;\; 3\bar\alpha + 3\bar\beta \ge 1,\\ 89\bar\alpha + 142\bar\beta \ge 34,\\ 11\bar\alpha + 42\bar\beta \ge 6,\;\; 18\bar\beta \ge 1 \end{array}\right\},$$
   with four extreme points: MSR $\left(\frac{1}{4}, \frac{1}{12}\right)$, $C_1 = \left(\frac{40}{159}, \frac{13}{159}\right)$, $C_2 = \left(\frac{9}{34}, \frac{5}{68}\right)$, and MBR $\left(\frac{1}{3}, \frac{1}{18}\right)$. Both new interior facets are certified by exact rational Shannon dual proofs (`attempts/regenerating-codes-exact-repair/code/certificates/7_4_F1.json`: $D=2106$, 235 inequalities; `attempts/regenerating-codes-exact-repair/code/certificates/7_4_F2.json`: $D=15$, 52 inequalities), and achievability of all four corner points for all $n \ge 7$ follows from Elyasi–Mohajer (2020, Theorem 1).

3. **[proved]** *(New tight MBR-adjacent facet for $(n, 5, 6)$ for all $n \ge 7$)* Every $(\bar\alpha, \bar\beta) \in \mathcal{R}_{\mathrm{Shannon}}(n, 5, 6)$ (and hence every $(\bar\alpha, \bar\beta) \in \mathcal{R}_{\mathrm{exact}}(n, 5, 6)$) for any $n \ge 7$ satisfies
   $$15\bar\alpha + 50\bar\beta \ge 7.$$
   This facet is certified by an exact rational Shannon dual proof (`attempts/regenerating-codes-exact-repair/code/certificates/7_5_F3.json`: $D=3700$, 108 inequalities) and is tight on the entire segment connecting Cascade Code $\mu = 1$ at $\left(\frac{8}{35}, \frac{1}{14}\right)$ and MBR at $\left(\frac{3}{10}, \frac{1}{20}\right)$, both achieved over any $\mathbb{F}_q$ with $q \ge n$.

4. **[proved]** *(Self-contained alternating-coupling Cascade Code for all $(n, k, d = k + 1)$)* For every $k \ge 2$, $n \ge k + 2$, mode $\mu \in \{0, 1, \dots, k-1\}$, and finite field $\mathbb{F}_q$ with $q \ge n$, an explicit linear $(n, k, k+1)$ exact-repair regenerating code achieves $(\alpha, \beta, B)$ given by
   $$\alpha(\mu) = \sum_{m=0}^{\mu+1}\binom{k}{m}, \qquad \beta(\mu) = \sum_{m=1}^{\mu+1}\binom{k-1}{m-1}, \qquad B(\mu) = \sum_{m=1}^{\mu+1}\left(m\binom{k+1}{m+1} + \binom{k}{m}\right),$$
   using helper-set-independent repair messages and alternating coupling scalars $c_m = (\mu + 1 - m + 1) \bmod 2$.

5. **[proved]** *(Exact sparse certificates reproducing known $k = 3$ and $(5, 4, 4)$ characterizations)* We independently certify the known exact-repair facets $4\bar\alpha + 6\bar\beta \ge 3$ for $(4,3,3)$ (Tian 2014), $7\bar\alpha + 17\bar\beta \ge 5$ for $(5,3,4)$ and $10\bar\alpha + 34\bar\beta \ge 7$ for $(6,3,5)$ (Sasidharan et al. 2016), and $15\bar\alpha + 10\bar\beta \ge 6$, $5\bar\alpha + 10\bar\beta \ge 3$ for $(5,4,4)$ (Tian 2015), all with exact `0/1` residual in `attempts/regenerating-codes-exact-repair/code/verify_certificates.py`.

6. **[conjectural]** *(Complete universal characterization for all $k = 4$, $d \ge 4$, $n > d$)* Writing $t = d - 4 \ge 0$, we conjecture that for **every** $d \ge 4$ and $n > d$, $\mathcal{R}_{\mathrm{exact}}(n, 4, d) = \mathcal{R}_{\mathrm{Shannon}}(n, 4, d)$ is completely characterized by the MSR/MBR bounds together with the three interior facets
   $$\begin{aligned}
   F_0(t): &\quad 3\bar\alpha + (t+1)\bar\beta \ge 1, \\
   F_1(t): &\quad (15 + 21t + 8t^2)\bar\alpha + (10 + 20t + 15t^2 + 4t^3)\bar\beta \ge 6 + 8t + 3t^2, \\
   F_2(t): &\quad (10 + 6t)\bar\alpha + (20 + 20t + 6t^2)\bar\beta \ge 6 + 3t,
   \end{aligned}$$
   which is now proved for $t = 0$ (Tian 2015), $t = 1$ (Claim 1), and $t = 2$ (Claim 2), and matched on the achievability side for all $t \ge 0$ by Elyasi–Mohajer (2020) Cascade Codes. Moreover, our computations suggest the **Target-Complexity Conjecture**: $T_{\max} = k - 1$ active repair targets suffice in $\mathcal{R}_{\mathrm{Shannon}}(n, k, d)$ to certify all facets of $k = 3, 4$, whereas $k = 5$ requires $T_{\max} \ge 4$ for its middle facets $F_1, F_2$.

7. **[numerical-evidence / heuristic]** *(Absence of Ingleton / Zhang–Yeung separations at $T_{\max} \le 3$)* Across all extreme polymatroids tested via exhaustive singleton scan + 1,500–3,000 random-restart coordinate-descent runs in `attempts/regenerating-codes-exact-repair/code/scan_nonshannon.cpp` — including $(5,3,4)$ ($T_{\max}=2,3$), $(5,4,4)$ ($T_{\max}=2$), $(6,3,5)$ ($T_{\max}=2$), $(6,4,5)$ ($T_{\max}=2$), $(6,5,5)$ ($T_{\max}=2,3$) — zero Ingleton or Zhang–Yeung violations were found (minimum values $\ge -2.2 \times 10^{-12}$), even at known-unachievable $T_{\max}=3$ polymatroids of $(6,5,5)$ (`(4/19, 3/19)` and `(13/57, 7/57)`).

## Details

### Novelty Check & Literature Update

We searched arXiv, IEEE Xplore, and literature references (Dec 2026) for `(5, 3, 4)`, `(6, 4, 5)`, `(7, 4, 6)`, `(7, 5, 6)`, `(6, 5, 5)`, `(7, 6, 6)`, and the exact facet equations `44α + 49β >= 17`, `16α + 46β >= 9`, `89α + 142β >= 34`, `11α + 42β >= 6`, `15α + 50β >= 7`:
- **Already known in the literature (updating `problems/regenerating-codes-exact-repair.md`):**
  - $k = 3$, general $d \ge 3$: Sasidharan, Prakash, Krishnan, Vajha, Senthoor, and Kumar (arXiv:1606.04467, *IJICT*) characterized $k = 3, d = n - 1$ (giving $(3d-5)\bar\alpha + (3d^2-10d+9)\bar\beta \ge 2d-3$), and Elyasi–Mohajer (2020, *IEEE TIT*) achieved it for all $n > d \ge 3$ via Cascade Codes. Thus $(5, 3, 4)$ and $(6, 3, 5)$ were already settled prior to this work.
  - $(6, 5, 5)$ and $(7, 6, 6)$ (and hence $(n, 5, 5)$ and $(n, 6, 6)$ via Determinant Codes): Chao Tian (arXiv, Oct 2026, *"Exact Storage-Repair-Bandwidth Tradeoffs for $(6,5,5)$ and $(7,6,6)$ Exact-Repair Regenerating Codes"*) completely characterized both via AI-assisted conditioning arguments and integer-valued Shannon certificates, matching layered codes.
- **Genuinely new results in this attempt:** To our knowledge, no prior work characterizes $\mathcal{R}_{\mathrm{exact}}(n, 4, 5)$ ($n \ge 6$), $\mathcal{R}_{\mathrm{exact}}(n, 4, 6)$ ($n \ge 7$), or proves the tight MBR-adjacent facet $15\bar\alpha + 50\bar\beta \ge 7$ for $(n, 5, 6)$ ($n \ge 7$). These are the first complete exact-repair tradeoff characterizations for $k \ge 4$ with $d > k$.

### 1. Proof of Claims 1, 2, 3, and 5 (Exact Rational Shannon Converse Certificates)

**Reduction from general $n' \ge d + 1$ to $n = d + 1$:** Given any $(\bar\alpha, \bar\beta) \in \mathcal{R}_{\mathrm{Shannon}}(n', k, d)$ with $n' \ge d + 1$, let $h$ be a witnessing polymatroid on the nodes $\{W_0, \dots, W_{n'-1}\}$ and helper messages $\{S_{j \to i}^{(H)}\}$. Restrict $h$ to the first $n = d + 1$ nodes $\{W_0, \dots, W_d\}$ and, for each $i \in \{0, \dots, d\}$, to the unique $d$-helper set $H_i = \{0, \dots, d\} \setminus \{i\}$ inside those $d + 1$ nodes, setting $S_{j \to i} := S_{j \to i}^{(H_i)}$. Because any $k \le d < n$ nodes in $\{0, \dots, d\}$ already have entropy $\ge 1$ and $h(\{W_0, \dots, W_d\}) \le h(\{W_0, \dots, W_{n'-1}\}) = 1$, we have $h(\{W_0, \dots, W_d\}) = 1$, and all storage, bandwidth, helper-determinacy, exact-repair, and $k$-reconstruction constraints hold on the $n^2$-variable ground set $V = \{W_0, \dots, W_d\} \cup \{S_{j \to i} : i \ne j \in \{0, \dots, d\}\}$.

**Symmetrization & Closure Equivalence:** Averaging $h$ over all $\pi \in S_n$ produces an $S_n$-symmetric polymatroid $\bar{h}$ on $V$ with $\bar{h}(\emptyset) = 0$, $\bar{h}(V) = 1$, $\bar{h}(\{W_0\}) \le \bar\alpha$, and $\bar{h}(\{S_{0 \to 1}\}) \le \bar\beta$. Moreover, by submodularity and monotonicity, every deterministic dependency $A \twoheadrightarrow b$ implies $\bar{h}(X \cup \{b\}) = \bar{h}(X)$ for all $X \supseteq A$, hence $\bar{h}(X) = \bar{h}(\mathrm{cl}(X))$ for every $X \subseteq V$, where $\mathrm{cl}$ is the closure under:
1. $W_j \in X \implies S_{j \to i} \in X$ for all $i \ne j$,
2. $\{S_{j \to i} : j \ne i\} \subseteq X \implies W_i \in X$,
3. $|\{i : W_i \in X\}| \ge k \implies X = V$.

Every certificate in `attempts/regenerating-codes-exact-repair/code/certificates/<label>.json` provides a finite list of strictly positive rational weights $w_r = m_r / D > 0$ ($m_r, D \in \mathbb{Z}_{>0}$) on:
- Elemental submodularity inequalities $\bar{h}(\mathrm{cl}(X_r \cup \{a_r\})) + \bar{h}(\mathrm{cl}(X_r \cup \{b_r\})) - \bar{h}(\mathrm{cl}(X_r \cup \{a_r, b_r\})) - \bar{h}(\mathrm{cl}(X_r)) \ge 0$, and
- Monotonicity inequalities $\bar{h}(\mathrm{cl}(Y_s)) - \bar{h}(\mathrm{cl}(X_s)) \ge 0$ with $X_s \subseteq Y_s$,

whose exact `fractions.Fraction` weighted sum over $S_n$-orbits equals identically:
$$w_\alpha \bar{h}(\{W_0\}) + w_\beta \bar{h}(\{S_{0 \to 1}\}) - R \cdot \bar{h}(V) + c_0 \bar{h}(\emptyset) \ge 0,$$
with **zero (`0/1`) residual** on every other $S_n$-orbit. Since $\bar{h}(\emptyset) = 0$, $\bar{h}(V) = 1$, $\bar{h}(\{W_0\}) \le \bar\alpha$, and $\bar{h}(\{S_{0 \to 1}\}) \le \bar\beta$, it follows unconditionally that $w_\alpha \bar\alpha + w_\beta \bar\beta \ge R$.

**Summary of all 10 independently verified exact rational certificates:**

| Certificate | $(n, k, d)$ | Proved Inequality (valid for all $n' \ge n$) | Denom $D$ | Submod | Mono | Status |
|---|---:|---|---:|---:|---:|---|
| `4_3_F1.json` | $(4,3,3)$ | $4\bar\alpha + 6\bar\beta \ge 3$ | $1$ | $18$ | $3$ | Tian (2014) repro |
| `5_3_F1.json` | $(5,3,4)$ | $7\bar\alpha + 17\bar\beta \ge 5$ | $1$ | $10$ | $2$ | Sasidharan et al. (2016) repro |
| `6_3_F1.json` | $(6,3,5)$ | $10\bar\alpha + 34\bar\beta \ge 7$ | $1$ | $15$ | $3$ | Sasidharan et al. (2016) repro |
| `5_4_F1.json` | $(5,4,4)$ | $15\bar\alpha + 10\bar\beta \ge 6$ | $1$ | $16$ | $1$ | Tian (2015) repro |
| `5_4_F2.json` | $(5,4,4)$ | $5\bar\alpha + 10\bar\beta \ge 3$ | $2$ | $26$ | $1$ | Tian (2015) repro |
| `6_4_F1.json` | $(6,4,5)$ | **$44\bar\alpha + 49\bar\beta \ge 17$** | **$1$** | **$39$** | **$3$** | **NEW (exact integer!)** |
| `6_4_F2.json` | $(6,4,5)$ | **$16\bar\alpha + 46\bar\beta \ge 9$** | **$34$** | **$41$** | **$4$** | **NEW** |
| `7_4_F1.json` | $(7,4,6)$ | **$89\bar\alpha + 142\bar\beta \ge 34$** | **$2106$** | **$218$** | **$17$** | **NEW** |
| `7_4_F2.json` | $(7,4,6)$ | **$11\bar\alpha + 42\bar\beta \ge 6$** | **$15$** | **$43$** | **$9$** | **NEW** |
| `7_5_F3.json` | $(7,5,6)$ | **$15\bar\alpha + 50\bar\beta \ge 7$** | **$3700$** | **$101$** | **$7$** | **NEW** |

Together with the standard cut-set bounds $k\bar\alpha \ge 1$, $(k-1)\bar\alpha + (d - k + 1)\bar\beta \ge 1$, and $\frac{k(2d-k+1)}{2}\bar\beta \ge 1$, the facets `6_4_F1` and `6_4_F2` carve out the exact four-vertex polygon of Claim 1, and `7_4_F1` and `7_4_F2` carve out the exact four-vertex polygon of Claim 2.

### 2. Proof of Claim 4 (Explicit Alternating-Coupling Cascade Code for all $(n, k, k + 1)$)

Let $d = k + 1$, $n \ge d + 1$, $\mu \in \{0, 1, \dots, k - 1\}$, and let $\mathbb{F}_q$ be any finite field with $q \ge n$. Choose $n$ distinct evaluation points $x_0, \dots, x_{n-1} \in \mathbb{F}_q$ and define the $n \times (k + 1)$ Vandermonde matrix $\Psi$ with rows $\psi_i = (\tilde\psi_i, \phi_i) = (1, x_i, \dots, x_i^{k-1}, x_i^k) \in \mathbb{F}_q^k \times \mathbb{F}_q$. Any $k + 1$ rows of $\Psi$ are invertible, and any $k$ rows of the first $k$ columns $\tilde\Psi$ are invertible.

**Data structure:** For each $m \in \{0, 1, \dots, \mu + 1\}$, define a $(k + 1) \times \binom{k}{m}$ matrix $V^{(m)} = \begin{bmatrix} U^{(m)} \\ X^{(m)} \end{bmatrix}$ with $U^{(m)} \in \mathbb{F}_q^{k \times \binom{k}{m}}$ (columns indexed by $m$-subsets $I \subseteq \{0, \dots, k - 1\}$) and $X^{(m)} \in \mathbb{F}_q^{1 \times \binom{k}{m}}$. Impose the linear constraints:
1. $X^{(0)} = 0 \in \mathbb{F}_q^{1 \times 1}$.
2. For each $m \in \{0, \dots, \mu\}$ and each $(m + 1)$-subset $J \subseteq \{0, \dots, k - 1\}$:
   $$\sum_{x \in J} (-1)^{\mathrm{pos}(x, J)} U^{(m)}_{x,\, J \setminus \{x\}} = X^{(m+1)}_J.$$
3. For the top layer $m = \mu + 1$ and each $(\mu + 2)$-subset $J \subseteq \{0, \dots, k - 1\}$:
   $$\sum_{x \in J} (-1)^{\mathrm{pos}(x, J)} U^{(\mu+1)}_{x,\, J \setminus \{x\}} = 0.$$

Since all constraints are linearly independent (each equation involves a unique leading entry $(J_0, J \setminus \{J_0\})$ in $U^{(m)}$), the dimension of the file space is
$$B(\mu) = \sum_{m=0}^{\mu+1} (k + 1)\binom{k}{m} - 1 - \sum_{m=0}^{\mu+1} \binom{k}{m+1} = \sum_{m=1}^{\mu+1} \left( m\binom{k+1}{m+1} + \binom{k}{m} \right).$$
Node $i \in \{0, \dots, n - 1\}$ stores the $\alpha(\mu) = \sum_{m=0}^{\mu+1}\binom{k}{m}$ symbols $\bigl(\psi_i^T V^{(m)}\bigr)_{m=0}^{\mu+1}$.

**Proof of $k$-node data reconstruction:** Given any $k$-subset $S \subseteq \{0, \dots, n - 1\}$, $\tilde\Psi_S \in \mathbb{F}_q^{k \times k}$ is invertible. We recover $V^{(0)}, \dots, V^{(\mu+1)}$ by induction on $m$:
- For $m = 0$, $X^{(0)} = 0$, so the $k$ nodes observe $\tilde\Psi_S U^{(0)}$, recovering $U^{(0)}$, which by (2) gives $X^{(1)}_{\{x\}} = U^{(0)}_{x, \emptyset}$ for all $x \in [k]$.
- For $m \ge 1$, assuming $X^{(m)}$ is known, subtracting $\phi_S X^{(m)}$ from the observed $\Psi_S V^{(m)} = \tilde\Psi_S U^{(m)} + \phi_S X^{(m)}$ yields $\tilde\Psi_S U^{(m)}$, recovering $U^{(m)}$, which by (2) yields $X^{(m+1)}$ (when $m \le \mu$).

**Proof of exact repair with bandwidth $\beta(\mu)$:** Define the alternating scalars $c_m \in \{0, 1\}$ for $m = 1, \dots, \mu + 1$ by $c_{\mu+1} = 1$, $c_{\mu} = 0$, $c_{\mu-1} = 1, \dots$ (so $c_m + c_{m+1} = 1$ and $c_m c_{m-1} = 0$ for all $m$). To repair failed node $i$, each helper $j \in H$ ($|H| = k + 1$) computes, for each $m \in \{1, \dots, \mu + 1\}$ and each $(m-1)$-subset $L \subseteq [k]$:
$$s^{(m, L)}_{j \to i} = \sum_{b \in [k] \setminus L} (-1)^{\mathrm{pos}(b, L \cup \{b\})} \psi_{i, b} (\psi_j^T V^{(m)})_{L \cup \{b\}} + c_m \phi_i (\psi_j^T V^{(m-1)})_L.$$
1. *Bandwidth bound $\le \beta(\mu)$:* For any $m \ge 2$ and any $(m - 2)$-subset $K \subseteq [k]$,
   $$\sum_{a \notin K} (-1)^{\mathrm{pos}(a, K \cup \{a\})} \psi_{i, a} s^{(m, K \cup \{a\})}_{j \to i} = c_m \phi_i \sum_{a \notin K} (-1)^{\mathrm{pos}(a, K \cup \{a\})} \psi_{i, a} (\psi_j^T V^{(m-1)})_{K \cup \{a\}} = c_m \phi_i s^{(m-1, K)}_{j \to i},$$
   because the $V^{(m)}$ double sum cancels by skew-symmetry and $c_m c_{m-1} = 0$ kills the $V^{(m-2)}$ term! Hence, given layers $1, \dots, m - 1$, the $\binom{k}{m-1}$ values $\{s^{(m, L)}_{j \to i}\}$ satisfy $\binom{k-1}{m-2}$ independent linear relations (since $\tilde\psi_i \ne 0$, fixing one coordinate $a^* \in [k]$ with $\psi_{i, a^*} \ne 0$, every $L \ni a^*$ is determined by $\{L' \not\ni a^*\}$ and layer $m-1$), leaving at most $\binom{k}{m-1} - \binom{k-1}{m-2} = \binom{k-1}{m-1}$ independent symbols per layer $m$, and total bandwidth $\sum_{m=1}^{\mu+1}\binom{k-1}{m-1} = \beta(\mu)$.
2. *Exact reconstruction of node $i$:* Since $\Psi_H \in \mathbb{F}_q^{(k+1)\times(k+1)}$ is invertible, node $i$ recovers the full $(k+1)$-vector
   $$W^{(m, L)} := \sum_{b \notin L} (-1)^{\mathrm{pos}(b, L \cup \{b\})} \psi_{i, b} V^{(m)}_{:, L \cup \{b\}} + c_m \phi_i V^{(m-1)}_{:, L}$$
   for all $m \in \{1, \dots, \mu+1\}$ and all $|L| = m - 1$.
   - For $m = 0$: the bottom row ($k$-th row) of $W^{(1, \emptyset)}$ equals $\sum_{b=0}^{k-1} \psi_{i, b} X^{(1)}_{\{b\}} + c_1 \phi_i X^{(0)} = \tilde\psi_i^T U^{(0)} = \psi_i^T V^{(0)}$.
   - For any $m \in \{1, \dots, \mu + 1\}$ and any $m$-subset $I \subseteq [k]$, taking $\sum_{x \in I} (-1)^{\mathrm{pos}(x, I)} W^{(m, I \setminus \{x\})}_x$ gives (using the parity identity $(-1)^{\mathrm{pos}(x, I)} (-1)^{\mathrm{pos}(b, (I\setminus\{x\})\cup\{b\})} = -(-1)^{\mathrm{pos}(b, I\cup\{b\})} (-1)^{\mathrm{pos}(x, I\cup\{b\})}$ for $b \notin I$):
     $$\tilde\psi_i^T U^{(m)}_{:, I} - \sum_{b \notin I} (-1)^{\mathrm{pos}(b, I \cup \{b\})} \psi_{i, b} X^{(m+1)}_{I \cup \{b\}} + c_m \phi_i X^{(m)}_I$$
     (with $X^{(\mu+2)} \equiv 0$). For $m = \mu + 1$, $c_{\mu+1} = 1$ gives $\psi_i^T V^{(\mu+1)}_{:, I}$ directly. For $m \le \mu$, adding the bottom row of $W^{(m+1, I)}$, namely $\sum_{b \notin I} (-1)^{\mathrm{pos}(b, I \cup \{b\})} \psi_{i, b} X^{(m+1)}_{I \cup \{b\}} + c_{m+1} \phi_i X^{(m)}_I$, cancels the $X^{(m+1)}$ sum and yields $\tilde\psi_i^T U^{(m)}_{:, I} + (c_m + c_{m+1})\phi_i X^{(m)}_I = \psi_i^T V^{(m)}_{:, I}$. $\blacksquare$

### 3. Partial Results on $(6, 5, 5)$ and $(7, 5, 6)$ at $T_{\max} = 3$

At $T_{\max} = 3$, solving the $S_n$-symmetrized Shannon LP directly with `highs-ipm` gives:
- For $(6, 5, 5)$ ($2,719$ orbits, $159,932$ constraints): $F_0$ ($4\bar\alpha + \bar\beta \ge 1$) and $F_3$ ($2\bar\alpha + 5\bar\beta \ge 1$) are exact (gap `0.000000`), while $F_1$ ($36\bar\alpha + 15\bar\beta \ge 10$) achieves `9.947368` (attained at $(4/19, 3/19)$) and $F_2$ ($6\bar\alpha + 5\bar\beta \ge 2$) achieves `1.982456` (attained at $(13/57, 7/57)$), confirming that $k = 5$ requires $T_{\max} \ge 4$ for its middle facets (consistent with Tian, Oct 2026).
- For $(7, 5, 6)$ ($T_{\max} = 3, E_{\max} = 6$: $2,585$ orbits, $110,690$ constraints): $F_0$ ($4\bar\alpha + 2\bar\beta \ge 1$) and **$F_3$ ($15\bar\alpha + 50\bar\beta \ge 7$)** are exact (gap `0.000000`), while the two middle Cascade Code facets $F_1$ ($181\bar\alpha + 129\bar\beta \ge 49$, gap `0.108`) and $F_2$ ($145\bar\alpha + 180\bar\beta \ge 46$, gap `0.277`) remain open and appear to require $T_{\max} \ge 4$.

## Verification

All computational claims are 100% reproducible via the scripts in `attempts/regenerating-codes-exact-repair/code/`:

1. **Exact Rational Certificate Verification (Zero External Dependencies):**
   ```bash
   /opt/homebrew/bin/python3 attempts/regenerating-codes-exact-repair/code/verify_certificates.py
   ```
   Independently reconstructs the $(n, k, n-1)$ closure operator and full $S_n$-canonicalization from scratch using only Python's standard library (`json`, `fractions.Fraction`, `itertools`) and verifies all 10 certificates in `certificates/*.json` in 0.70 seconds total with exact `0/1` residual.

2. **Algebraic Verification of Explicit Linear Cascade Codes over $\mathbb{F}_{101}$:**
   ```bash
   /opt/homebrew/bin/python3 attempts/regenerating-codes-exact-repair/code/verify_cascade_codes.py
   ```
   Explicitly constructs and verifies ALL $\binom{n}{k}$ reconstruction matrices (full rank $B$), helper-message ranks ($\le \beta$), and ALL $n \binom{n-1}{d}$ exact-repair conditions over $\mathbb{F}_{101}$ for:
   - $(5,3,4)$ and $(6,3,4)$ at $(7/20, 3/20)$,
   - $(6,4,5)$ and $(7,4,5)$ at $(11/40, 1/10)$ and $(15/59, 7/59)$,
   - $(7,5,6)$ at $(8/35, 1/14)$, $(26/125, 11/125)$, and $(31/154, 15/154)$.

3. **Full Reproduction of Orbit Generation, LP Solving, Certificate Export, and Non-Shannon Scanning:**
   - `attempts/regenerating-codes-exact-repair/code/build_restricted.cpp`: compiles with `clang++ -O3 -std=c++17` to generate the binary orbit/constraint tables for any $(n, k, n-1)$ and $T_{\max}$ ($n \le 7$).
   - `attempts/regenerating-codes-exact-repair/code/export_all_certificates.py`: regenerates all 10 exact rational JSON certificates from the binary tables via HiGHS + `fractions.Fraction`.
   - `attempts/regenerating-codes-exact-repair/code/scan_nonshannon.cpp` and `attempts/regenerating-codes-exact-repair/code/run_ingleton_zy.py`: Ingleton and Zhang–Yeung cutting-plane separation tester.

## Dead ends

1. **Full Unfiltered Closure-Lattice LP at $n = 5$ (`676k` rows):** Attempting to solve the full $S_5$-reduced $(5, 3, 4)$ LP (`8,822` orbits, `676,011` elemental inequalities) directly with HiGHS dual simplex or naive cutting planes stalled (>60s) due to extreme dual degeneracy (8,818 zero-RHS equality rows in the dual) and unconstrained zero-cost orbits causing artificial `2.0` violations in primal cutting planes. Switching to $(T_{\max}, E_{\max})$-restricted sub-LPs solved directly with `highs-ipm` resolved this cleanly (6–20s per LP) while still yielding exact, globally valid outer bounds.
2. **Search for Ingleton / Zhang–Yeung Non-Shannon Separations at $T_{\max} \le 3$:** Exhaustive singleton scans and multi-start coordinate-descent searches over 4-tuples $(A, B, C, D) \subseteq V_{T_{\max}}$ found **zero** Ingleton or Zhang–Yeung violations on all tested extreme polymatroids — including the known-unachievable $(6, 5, 5)$ $T_{\max} = 3$ optima $(4/19, 3/19)$ and $(13/57, 7/57)$. Obstruction: when a truncated Shannon LP ($T_{\max} < k - 1$) is loose, its extreme polymatroids can still be linearly representable on the restricted variable set $V_{T_{\max}}$ (since exact repair of the remaining $n - T_{\max}$ nodes is not enforced). Any potential non-Shannon separation for exact-repair regenerating codes—if one exists at all—would require $k \ge 5$ and $T_{\max} \ge 4$ (or $d < n - 1$ with helper-set-dependent messages).
3. **Naive Augmented Determinant Code for $(7, 4, 6)$ at $(18/68, 5/68)$:** While augmenting `DetCode(d, m=2)` with extra symbols from the repair space $R_i$ achieves the exact $\mu=1$ corner for $(5, 3, 4)$ (`(7,3,20)`), $(6, 3, 5)$ (`(13,4,38)`), $(7, 3, 6)$ (`(21,5,62)`), and $(6, 4, 5)$ (`(11,4,40)`), for $(7, 4, 6)$ ($t = d - k = 2$) the 4-node rank of `DetCode(6, 2)` is only $55$, so adding $e = 3$ extra symbols per node caps 4-node rank at $55 + 4 \cdot 3 = 67 < 68$. Likewise, extending our alternating-$c_m$ construction directly to $t \ge 2$ encounters a $t \times t$ index-transpose discrepancy $X^{(\mathrm{child}(p, r'), r^*)} \ne X^{(\mathrm{child}(p, r^*), r')}$; achieving $B = 68$ and $B = 159$ at $t = 2$ requires the full multi-step Cascade Code construction of Elyasi–Mohajer (2020).
4. **Standalone Two-Node Entropy Bound for Analytical General-$d$ Proof:** Conditioning an $(n, 4, d)$ polymatroid on $W_0$ yields the exact universal inequality $(3d-8)h(W_0, W_1) - (d-3)\bar\alpha + (3d^2-16d+22)\bar\beta \ge 2d-5$, which is simultaneously tight at both $C_2(d)$ and MBR for all $d \ge 4$. However, the remaining linear upper bound on $h(W_0, W_1)$ needed to deduce $F_2(d)$ (e.g. $2h(W_0, W_1) \le 3\bar\alpha + 2\bar\beta$ at $d=4$ and $9h(W_0, W_1) \le 14\bar\alpha + 11\bar\beta$ at $d=5$) fails as a standalone inequality without invoking the file-size normalization $h(V) = 1$ (violated by $(n, 2, d)$ MSR polymatroids with $h(W_0, W_1) = 1$). Turning our exact $d = 4, 5, 6$ certificates into an analytical closed-form proof for all $d \ge 4$ remains an attractive next step.

## References

- A. G. Dimakis, P. B. Godfrey, Y. Wu, M. J. Wainwright, and K. Ramchandran, "Network coding for distributed storage systems," *IEEE Trans. Inf. Theory*, 56(9):4539–4551, 2010.
- C. Tian, "Characterizing the rate region of the $(4, 3, 3)$ exact-repair regenerating codes," *IEEE J. Sel. Areas Commun.*, 32(5):967–975, 2014.
- C. Tian, "A note on the rate region of exact-repair regenerating codes," arXiv:1503.00011, 2015.
- B. Sasidharan, N. Prakash, M. N. Krishnan, M. Vajha, K. Senthoor, and P. V. Kumar, "Outer bounds on the storage-repair bandwidth tradeoff of exact-repair regenerating codes," *Int. J. Inf. Coding Theory* (arXiv:1606.04467), 2016.
- M. Elyasi and S. Mohajer, "Determinant coding: A novel framework for exact-repair regenerating codes," *IEEE Trans. Inf. Theory*, 62(12):6683–6697, 2016.
- I. M. Duursma, "Shortened regenerating codes," *IEEE Trans. Inf. Theory*, 65(2):1000–1007, 2019 (arXiv:1505.00178).
- M. Elyasi and S. Mohajer, "Cascade codes for distributed storage systems," *IEEE Trans. Inf. Theory*, 66(12):7490–7527, 2020 (arXiv:1901.00911).
- C. Tian, "Exact storage-repair-bandwidth tradeoffs for $(6, 5, 5)$ and $(7, 6, 6)$ exact-repair regenerating codes," arXiv, Oct 2026.
