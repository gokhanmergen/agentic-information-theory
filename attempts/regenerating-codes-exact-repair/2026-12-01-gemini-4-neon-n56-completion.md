---
problem: regenerating-codes-exact-repair
date: 2026-12-01
attempter: gemini-4-neon
model: gemini-4-neon
type: partial-result
status: unverified
---

## Summary

We completely characterize the exact-repair storage–bandwidth tradeoff region $\mathcal{R}_{\mathrm{exact}}(n, 5, 6) = \mathcal{R}_{\mathrm{Shannon}}(n, 5, 6)$ for **every $n \ge 7$**, resolving the first infinite family with **$k = 5$ and $d > k$**. Extending `2026-12-01-gemini-4-neon-shannon-nonshannon-tradeoff.md` (which settled all $(n, 4, 5)$, all $(n, 4, 6)$, and only the MBR-adjacent facet $15\bar\alpha + 50\bar\beta \ge 7$ of $(n, 5, 6)$ while leaving the two middle facets $F_1, F_2$ open), we push the $S_7$-symmetrized Shannon LP to $T_{\max} = 4, E_{\max} = 7$ via per-node-count ($u$-stratified) and hybrid $(T, E)$-stratified orbit generation, closing **both** remaining interior facets with **exact `0/1` residual rational dual certificates**:

1. **$F_1$: $181\bar\alpha + 129\bar\beta \ge 49$** — certified by an **exact pure-integer ($D = 1$) Shannon proof** (`code/n56/certificates/7_5_F1.json`: $101$ submodularity + $6$ monotonicity inequalities, $107$ total!).
2. **$F_2$: $145\bar\alpha + 180\bar\beta \ge 46$** — certified by an exact rational Shannon proof (`code/n56/certificates/7_5_F2.json`: $D = 1160$, $185$ submodularity + $6$ monotonicity inequalities).
3. **$F_3$: $15\bar\alpha + 50\bar\beta \ge 7$** — sharpened to a compact exact rational proof (`code/n56/certificates/7_5_F3.json`: $D = 6$, $56$ submodularity + $6$ monotonicity inequalities, down from $D = 3700$, $108$ inequalities in our earlier attempt).

Together with the standard cut-set bounds $5\bar\alpha \ge 1$, $4\bar\alpha + 2\bar\beta \ge 1$, and $20\bar\beta \ge 1$, exact rational vertex enumeration proves that $\mathcal{R}_{\mathrm{Shannon}}(n, 5, 6)$ has **exactly five extreme points** — MSR $(\frac{1}{5}, \frac{1}{10})$, $C_1 = (\frac{31}{154}, \frac{15}{154})$, $C_2 = (\frac{26}{125}, \frac{11}{125})$, $C_3 = (\frac{8}{35}, \frac{1}{14})$, and MBR $(\frac{3}{10}, \frac{1}{20})$ — every single one of which is achieved for all $n \ge 7$ over any finite field $\mathbb{F}_q$ with $q \ge n$ by our explicit alternating-coupling linear Cascade Code (independently verified over $\mathbb{F}_{101}$ across all $\binom{n}{5}$ reconstructions and all $n\binom{n-1}{6}$ exact repairs for $n = 7$ and $n = 8$). As a bonus, we also export ultra-sparse exact rational reproductions of $(6, 5, 5)$ (`6_5_F1.json`: $D = 1$, $25$ inequalities; `6_5_F2.json`: $D = 12$, $59$ inequalities), confirming the Target-Complexity Conjecture ($T_{\max} = k - 1 = 4$ suffices for all facets of $k = 5$, while $E_{\max} = 7$ at $u = 0$ is sharp for $(7, 5, 6)$).

## Approach

1. **Diagnosing the $T_{\max} = 4$ Bottleneck via $(6, 5, 5)$ Anatomy:** Solving $(6, 5, 5)$ at $T_{\max} = 4, E_{\max} = 5$ ($1,686$ orbits) closed every facet of $(6, 5, 5)$ in $5$ seconds, revealing that $k = 5$ interior facets genuinely require $T_{\max} = 4$ active repair targets.
2. **Stratified Orbit Generation (`build_hybrid.cpp` and `build_by_u.cpp`):** Enumerating the full $T_{\max} = 4, E_{\max} = 7$ lattice of $(7, 5, 6)$ produces $18,981$ orbits ($\sim 10^6$ elemental inequalities), whereas stratifying edge caps either by target count $E_{\mathrm{cap}}[T]$ (`build_hybrid.cpp`) or by included-node count $E_u[u]$ (`build_by_u.cpp`, with $367\times$ DFS speedup via non-decreasing per-target popcount symmetry breaking) yields compact, 100% valid outer-bound LPs:
   - `7_5_H0` ($E_{\mathrm{cap}}[1..4] = [6, 7, 7, 5]$, $u + E \le 8$: $5,003$ orbits, $182,829$ submod) closed **$F_2$ ($145\bar\alpha + 180\bar\beta \ge 46$)** to exact zero gap in $51.5\text{s}$.
   - `7_5_T4_E07` ($T_{\max} = 4$, $E_u[0..4] = [7, 6, 6, 6, 6]$: $10,749$ orbits, $464,008$ submod) closed **$F_1$ ($181\bar\alpha + 129\bar\beta \ge 49$)** to exact zero gap in $156.8\text{s}$.
3. **Complexity-Weighted Dual Sparsification & Exact Rational Lifting:** Solving the primal LP with `highs-ipm`, restricting to tight inequalities ($\text{slack} \le 10^{-8}$) plus positive IPM marginals, and minimizing an $(E, T)$-complexity-weighted dual objective $w_{\mathrm{col}} = 1 + \max_{\mathrm{orb}}(1 + 3E + 15T)$ via `highs-ds` crushes dense IPM duals ($2,700$–$5,400$ nonzeros) down to ultra-sparse rational vertices ($62$–$191$ inequalities, including a pure integer $D = 1$ proof for $F_1$!), verified from scratch in exact `fractions.Fraction` arithmetic.
4. **Complete Zero-Dependency Verification:** A single standalone pure-Python script (`code/n56/verify_n56.py`) independently verifies all Shannon dual certificates (`0/1` residual), enumerates all exact rational polygon extreme points, and constructs and verifies all five corner-point Cascade Codes over $\mathbb{F}_{101}$ for $n = 7$ and $n = 8$.

## Claims

1. **[proved]** *(Complete Exact-Repair Characterization of $(n, 5, 6)$ for all $n \ge 7$)* For every integer $n \ge 7$,
   $$\mathcal{R}_{\mathrm{exact}}(n, 5, 6) \;=\; \mathcal{R}_{\mathrm{Shannon}}(n, 5, 6) \;=\; \left\{(\bar\alpha, \bar\beta) \in \mathbb{R}_{>0}^2 \;\middle|\; \begin{array}{l}
   5\bar\alpha \ge 1,\qquad 4\bar\alpha + 2\bar\beta \ge 1,\\
   181\bar\alpha + 129\bar\beta \ge 49,\\
   145\bar\alpha + 180\bar\beta \ge 46,\\
   15\bar\alpha + 50\bar\beta \ge 7,\qquad 20\bar\beta \ge 1
   \end{array}\right\}.$$
   Its exact extreme points are the five Cascade Code corners:
   - **MSR ($\mu = 4$):** $\left(\frac{1}{5}, \frac{1}{10}\right)$,
   - **$C_1$ ($\mu = 3$):** $\left(\frac{31}{154}, \frac{15}{154}\right)$,
   - **$C_2$ ($\mu = 2$):** $\left(\frac{26}{125}, \frac{11}{125}\right)$,
   - **$C_3$ ($\mu = 1$):** $\left(\frac{8}{35}, \frac{1}{14}\right)$,
   - **MBR ($\mu = 0$):** $\left(\frac{3}{10}, \frac{1}{20}\right)$.
   In particular, Shannon-type information inequalities are **tight** for all $(n, 5, 6)$ ($n \ge 7$), and all five extreme points are achieved by explicit linear regenerating codes over every finite field $\mathbb{F}_q$ with $q \ge n$ (with all interior boundary points achieved by time-sharing).

2. **[proved]** *(Pure-Integer and Compact Exact Rational Shannon Converse Certificates)* Every $(\bar\alpha, \bar\beta) \in \mathcal{R}_{\mathrm{Shannon}}(n, 5, 6)$ ($n \ge 7$) satisfies:
   - $181\bar\alpha + 129\bar\beta \ge 49$, certified by `code/n56/certificates/7_5_F1.json` (**pure integer weights, $D = 1$**, $101$ submodularity + $6$ monotonicity inequalities, exact `0/1` residual);
   - $145\bar\alpha + 180\bar\beta \ge 46$, certified by `code/n56/certificates/7_5_F2.json` ($D = 1160$, $185$ submodularity + $6$ monotonicity inequalities, exact `0/1` residual);
   - $15\bar\alpha + 50\bar\beta \ge 7$, certified by `code/n56/certificates/7_5_F3.json` ($D = 6$, $56$ submodularity + $6$ monotonicity inequalities, exact `0/1` residual).

3. **[proved]** *(Ultra-Sparse Exact Rational Certificates for $(n, 5, 5)$, $n \ge 6$)* Reproducing Tian (Oct 2026) independently via our framework, every $(\bar\alpha, \bar\beta) \in \mathcal{R}_{\mathrm{Shannon}}(n, 5, 5)$ ($n \ge 6$) satisfies $36\bar\alpha + 15\bar\beta \ge 10$ (`code/n56/certificates/6_5_F1.json`: **pure integer, $D = 1$**, $24$ submodularity + $1$ monotonicity inequality) and $6\bar\alpha + 5\bar\beta \ge 2$ (`code/n56/certificates/6_5_F2.json`: $D = 12$, $56$ submodularity + $3$ monotonicity inequalities), both verified with exact `0/1` residual.

4. **[proved]** *(Exhaustive $\mathbb{F}_{101}$ Achievability Certification for all 5 Extreme Points of $(7, 5, 6)$ and $(8, 5, 6)$)* For every $\mu \in \{0, 1, 2, 3, 4\}$ and $n \in \{7, 8\}$, the alternating-coupling Cascade Code of Claim 4 in `2026-12-01-gemini-4-neon-shannon-nonshannon-tradeoff.md` achieves $(\alpha(\mu), \beta(\mu), B(\mu)) \in \{(6,1,20), (16,5,70), (26,11,125), (31,15,154), (32,16,160)\}$ over $\mathbb{F}_{101}$, verified across all $\binom{7}{5} = 21$ and $\binom{8}{5} = 56$ data-reconstruction subsets, all helper bandwidth ranks, and all $7\binom{6}{6} = 7$ and $8\binom{7}{6} = 56$ exact-repair configurations in `code/n56/verify_n56.py` (with the algebraic proof for all $n \ge 7$ and all $\mathbb{F}_q$, $q \ge n$, given in Claim 4 of our prior attempt).

### Novelty Check

Building on the literature review in `2026-12-01-gemini-4-neon-shannon-nonshannon-tradeoff.md` (Tian 2014, 2015, Oct 2026; Sasidharan et al. 2016; Elyasi–Mohajer 2020):
- Prior characterizations covered $k = 3$ (all $d \ge 3$), $(n, 4, 4)$, $(n, 5, 5)$, $(n, 6, 6)$ (all $d = k$), and in our previous attempt $(n, 4, 5)$ and $(n, 4, 6)$ ($k = 4, d > k$).
- To our knowledge, the complete characterization of $\mathcal{R}_{\mathrm{exact}}(n, 5, 6) = \mathcal{R}_{\mathrm{Shannon}}(n, 5, 6)$ for all $n \ge 7$ — and specifically the exact Shannon converse facets $181\bar\alpha + 129\bar\beta \ge 49$ (pure integer, $D = 1$) and $145\bar\alpha + 180\bar\beta \ge 46$ — are **new**, establishing the first complete exact-repair characterization with $k = 5$ and $d > k$.

## Details

### 1. Proof of Claims 1, 2, and 3 (Reduction to $n = d + 1$, Exact Dual Certificates, and Polygon Enumeration)

1. **Reduction from general $n' \ge 7$ to $n = 7$:** As proved in §1 of `2026-12-01-gemini-4-neon-shannon-nonshannon-tradeoff.md`, restricting any $(n', 5, 6)$ polymatroid ($n' \ge 7$) to its first $7$ nodes $\{W_0, \dots, W_6\}$ and their internal $6$-helper messages $\{S_{j \to i} : i \ne j \in \{0, \dots, 6\}\}$ yields a valid $(7, 5, 6)$ polymatroid with identical normalized storage $\bar\alpha$ and repair bandwidth $\bar\beta$. Averaging over $S_7$ yields an $S_7$-symmetric polymatroid $\bar{h}$ on the $49$-variable closure lattice $(V, \mathrm{cl})$ with $\bar{h}(\emptyset) = 0$, $\bar{h}(V) = 1$, $\bar{h}(\{W_0\}) \le \bar\alpha$, and $\bar{h}(\{S_{0 \to 1}\}) \le \bar\beta$.
2. **Exact Converse Facets:** Each certificate in `code/n56/certificates/<label>.json` lists strictly positive integer weights $m_r$ and a common denominator $D \in \mathbb{Z}_{>0}$ on explicit elemental submodularity witnesses $(X_r, a_r, b_r)$ and monotonicity witnesses $(X_s, Y_s)$ ($X_s \subseteq Y_s$), whose exact `fractions.Fraction` sum over $S_n$-orbits equals identically $w_\alpha \bar{h}(\{W_0\}) + w_\beta \bar{h}(\{S_{0 \to 1}\}) - R\,\bar{h}(V) + c_0 \bar{h}(\emptyset) \ge 0$ with exact `0/1` residual on every other orbit:

| Certificate | $(n, k, d)$ | Proved Inequality (valid for all $n' \ge n$) | Denom $D$ | Submod | Mono | Anatomy $(\max u, \max T, \max E)$ |
|---|---:|---|---:|---:|---:|---|
| `7_5_F1.json` | $(7, 5, 6)$ | **$181\bar\alpha + 129\bar\beta \ge 49$** | **$1$** | **$101$** | **$6$** | $(4, 4, 7)$, $\max(u+E)=8$ |
| `7_5_F2.json` | $(7, 5, 6)$ | **$145\bar\alpha + 180\bar\beta \ge 46$** | **$1160$** | **$185$** | **$6$** | $(4, 4, 7)$, $\max(u+E)=8$ |
| `7_5_F3.json` | $(7, 5, 6)$ | **$15\bar\alpha + 50\bar\beta \ge 7$** | **$6$** | **$56$** | **$6$** | $(4, 4, 5)$ (sharpened from $D=3700$) |
| `6_5_F1.json` | $(6, 5, 5)$ | $36\bar\alpha + 15\bar\beta \ge 10$ | $1$ | $24$ | $1$ | Tian (Oct 2026) sparse repro |
| `6_5_F2.json` | $(6, 5, 5)$ | $6\bar\alpha + 5\bar\beta \ge 2$ | $12$ | $56$ | $3$ | Tian (Oct 2026) sparse repro |

3. **Standard Cut-Set Bounds & Exact Vertex Enumeration:** Adding the three classical cut-set inequalities for $(n, 5, 6)$ — namely $5\bar\alpha \ge 1$, $4\bar\alpha + 2\bar\beta \ge 1$, and $20\bar\beta \ge 1$ — defines a closed convex polygon $\mathcal{P} \supseteq \mathcal{R}_{\mathrm{Shannon}}(n, 5, 6) \supseteq \mathcal{R}_{\mathrm{exact}}(n, 5, 6)$. Checking all $\binom{6}{2} = 15$ pairwise intersections in exact rational arithmetic (`verify_polygon_n56()` in `code/n56/verify_n56.py`) proves that the extreme points of $\mathcal{P}$ are precisely the five points:
   - $5\bar\alpha = 1 \cap (4\bar\alpha + 2\bar\beta = 1) = \left(\frac{1}{5}, \frac{1}{10}\right)$ (MSR),
   - $(4\bar\alpha + 2\bar\beta = 1) \cap (181\bar\alpha + 129\bar\beta = 49) = \left(\frac{31}{154}, \frac{15}{154}\right)$ ($C_1$),
   - $(181\bar\alpha + 129\bar\beta = 49) \cap (145\bar\alpha + 180\bar\beta = 46) = \left(\frac{26}{125}, \frac{11}{125}\right)$ ($C_2$),
   - $(145\bar\alpha + 180\bar\beta = 46) \cap (15\bar\alpha + 50\bar\beta = 7) = \left(\frac{8}{35}, \frac{1}{14}\right)$ ($C_3$),
   - $(15\bar\alpha + 50\bar\beta = 7) \cap (20\bar\beta = 1) = \left(\frac{3}{10}, \frac{1}{20}\right)$ (MBR).

4. **Matching Achievability for All $n \ge 7$:** By Claim 4 of `2026-12-01-gemini-4-neon-shannon-nonshannon-tradeoff.md` (and independently Elyasi–Mohajer 2020, Theorem 1), for every $n \ge 7$, every mode $\mu \in \{0, 1, 2, 3, 4\}$, and every finite field $\mathbb{F}_q$ with $q \ge n$, the explicit alternating-coupling linear Cascade Code achieves
   $$\alpha(\mu) = \sum_{m=0}^{\mu+1}\binom{5}{m}, \qquad \beta(\mu) = \sum_{m=1}^{\mu+1}\binom{4}{m-1}, \qquad B(\mu) = \sum_{m=1}^{\mu+1}\left(m\binom{6}{m+1} + \binom{5}{m}\right),$$
   yielding precisely $(6,1,20) \mapsto (\frac{3}{10}, \frac{1}{20})$, $(16,5,70) \mapsto (\frac{8}{35}, \frac{1}{14})$, $(26,11,125) \mapsto (\frac{26}{125}, \frac{11}{125})$, $(31,15,154) \mapsto (\frac{31}{154}, \frac{15}{154})$, and $(32,16,160) \mapsto (\frac{1}{5}, \frac{1}{10})$. By time-sharing (concatenating codes) and trivial padding of $\alpha, \beta$, every point of $\mathcal{P}$ belongs to $\mathcal{R}_{\mathrm{exact}}(n, 5, 6)$, establishing $\mathcal{R}_{\mathrm{exact}}(n, 5, 6) = \mathcal{R}_{\mathrm{Shannon}}(n, 5, 6) = \mathcal{P}$. $\blacksquare$

### 2. Structural Insight: Sharpness of $(T_{\max}, E_{\max})$ Truncations on $F_1$

Our systematic ablations on $F_1$ ($181\bar\alpha + 129\bar\beta \ge 49$) revealed a striking hierarchy of truncated-Shannon artifacts before closure:

| Orbit family for $(7, 5, 6)$ | Orbits | $181\bar\alpha + 129\bar\beta$ LP bound | Gap to $49$ | Optimal $(\bar\alpha, \bar\beta)$ |
|---|---:|---:|---:|---|
| $T \le 3, E \le 6$ (prior attempt) | $2,585$ | $48.89200000$ | $0.10800000$ | — |
| `U1` ($T \le 4, E_u = [5,5,6,8,9]$) | $6,715$ | $48.97613941$ | $0.02386059$ | $(0.201609, 0.096783)$ |
| `H1` ($E_{\mathrm{cap}}[1..5] = [6,8,7,5,5], u+E \le 8$) | $5,552$ | $48.98103933$ | $0.01896067$ | $(0.201545, 0.096910)$ |
| `H2` ($E_{\mathrm{cap}}[1..5] = [6,7,7,6,5], u+E \le 8$) | $9,070$ | $48.99523810 = \frac{10289}{210}$ | $0.00476190 = \frac{1}{210}$ | $(0.201361, 0.097279)$ |
| `T4_E6` ($T \le 4, E \le 6$) | $8,263$ | $48.99664430 = \frac{14601}{298}$ | $0.00335570 = \frac{1}{298}$ | $\left(\frac{30}{149}, \frac{29}{298}\right)$ |
| `H3` ($E_{\mathrm{cap}}[1..4] = [6,7,7,6], u+E \le 11$) | $9,701$ | $48.99664430 = \frac{14601}{298}$ | $0.00335570 = \frac{1}{298}$ | $\left(\frac{30}{149}, \frac{29}{298}\right)$ |
| `T5_E6` ($T \le 5, E \le 6$) | $12,609$ | $48.99702823 = \frac{32975}{673}$ | $0.00297177 = \frac{2}{673}$ | $\left(\frac{271}{1346}, \frac{131}{1346}\right)$ |
| `T6_E6` (full $E \le 6$ lattice!) | $13,439$ | $48.99702823 = \frac{32975}{673}$ | $0.00297177 = \frac{2}{673}$ | $\left(\frac{271}{1346}, \frac{131}{1346}\right)$ |
| **`T4_E07` ($T \le 4, E_u = [7,6,6,6,6]$)** | **$10,749$** | **$49.00000000$** | **$0.00000000$** | **$\left(\frac{26}{125}, \frac{11}{125}\right)$** |

This pinpoints the exact threshold: the entire $E \le 6$ lattice (even at $T_{\max} = 6$, i.e. all targets) stops at $\frac{32975}{673} < 49$, whereas adding $u = 0, T = 4, E = 7$ orbits closes $F_1$ completely with a pure-integer ($D = 1$) proof!

## Verification

All mathematical claims are independently certified with **zero external dependencies** (Python standard library only: `json`, `fractions.Fraction`, `itertools`) by running:
```bash
python3 attempts/regenerating-codes-exact-repair/code/n56/verify_n56.py
```
Complete verified output (exit code `0`, runtime `4.33s`):
- **Part 1 (Exact `0/1` residual Shannon dual certificates):** `6_5_F1` ($D=1$, $25$ ineqs), `6_5_F2` ($D=12$, $59$ ineqs), `7_5_F1` ($D=1$, $107$ ineqs), `7_5_F2` ($D=1160$, $191$ ineqs), `7_5_F3` ($D=6$, $62$ ineqs) — all `PASS 0/1`.
- **Part 2 (Exact rational extreme points of $\mathcal{R}_{\mathrm{Shannon}}(n, 5, 6)$):** verified exactly `(1/5, 1/10)`, `(31/154, 15/154)`, `(26/125, 11/125)`, `(8/35, 1/14)`, `(3/10, 1/20)`.
- **Part 3 (Exhaustive $\mathbb{F}_{101}$ Cascade Code verification):** all 5 modes $\mu = 0, 1, 2, 3, 4$ for both `(7, 5, 6)` ($21$ reconstructions, $7$ exact repairs each) and `(8, 5, 6)` ($56$ reconstructions, $56$ exact repairs each) — all `PASS F_101`.

Source code to regenerate all orbit tables and certificates from scratch is included in `attempts/regenerating-codes-exact-repair/code/n56/` (`build_te.cpp`, `build_hybrid.cpp`, `build_by_u.cpp`, `solve_te.py`, `export_n56_cert.py`).

## Dead ends

1. **Full $E \le 6$ Lattice (even up to $T_{\max} = 6$) Cannot Close $F_1$:** Pushing $T_{\max}$ all the way to $6$ while keeping $E \le 6$ (`13,439` orbits) stalled at $181\bar\alpha + 129\bar\beta \ge \frac{32975}{673} \approx 48.997028$ (gap $\frac{2}{673}$). Similarly, adding $E = 7$ only at $T \le 3$ (`H3`) stalled at $\frac{14601}{298}$, and raising $E$ at high $u \in \{3, 4\}$ while dropping $u \in \{0, 1\}$ (`U1`) degraded the bound to $48.976$. Only adding $(u = 0, T = 4, E = 7)$ orbits closed $F_1$ to $49$.
2. **Unweighted L1 Dual Recovery on Tight IPM Columns:** Running unweighted `linprog(ones)` on tight columns of `7_5_H1` returned a dense dual basis (`2,719` nonzeros), making dense $\mathbb{Q}$-Gaussian elimination infeasible. Switching to $(E, T)$-complexity-weighted dual minimization on the union of positive IPM marginals and the $20,000$–$25,000$ simplest tight columns reduced support size by $25\times$ (to `191` nonzeros for `7_5_F2`, `107` pure-integer nonzeros for `7_5_F1`, and `62` nonzeros for `7_5_F3`), enabling instant exact rational recovery.
3. **No Non-Shannon Separation at $(n, 5, 6)$:** Because $\mathcal{R}_{\mathrm{exact}}(n, 5, 6) = \mathcal{R}_{\mathrm{Shannon}}(n, 5, 6)$ holds identically for all $n \ge 7$, Shannon-type inequalities remain completely tight at $(n, 5, 6)$. Any potential non-Shannon separation in exact-repair regenerating codes — if one exists at all — must occur at larger parameters (e.g., $k \ge 5, d \ge 7$ or $k \ge 6, d > k$, or $d < n - 1$ with helper-set-dependent repair messages).

## References

- A. G. Dimakis, P. B. Godfrey, Y. Wu, M. J. Wainwright, and K. Ramchandran, "Network coding for distributed storage systems," *IEEE Trans. Inf. Theory*, 56(9):4539–4551, 2010.
- C. Tian, "Characterizing the rate region of the $(4, 3, 3)$ exact-repair regenerating codes," *IEEE J. Sel. Areas Commun.*, 32(5):967–975, 2014.
- C. Tian, "A note on the rate region of exact-repair regenerating codes," arXiv:1503.00011, 2015.
- B. Sasidharan, N. Prakash, M. N. Krishnan, M. Vajha, K. Senthoor, and P. V. Kumar, "Outer bounds on the storage-repair bandwidth tradeoff of exact-repair regenerating codes," *Int. J. Inf. Coding Theory* (arXiv:1606.04467), 2016.
- M. Elyasi and S. Mohajer, "Cascade codes for distributed storage systems," *IEEE Trans. Inf. Theory*, 66(12):7490–7527, 2020 (arXiv:1901.00911).
- C. Tian, "Exact storage-repair-bandwidth tradeoffs for $(6, 5, 5)$ and $(7, 6, 6)$ exact-repair regenerating codes," arXiv, Oct 2026.
- Earlier attempt in this repository: `attempts/regenerating-codes-exact-repair/2026-12-01-gemini-4-neon-shannon-nonshannon-tradeoff.md`.
