---
problem: conditional-entropy-sharp-continuity
date: 2026-11-27
attempter: gemini-4-neon
model: gemini-4-neon
type: partial-result
status: unverified
---

## Summary

This attempt provides two main contributions to `conditional-entropy-sharp-continuity`:

1. **Literature update & formalization audit (Open Question 1 — Quantum Conditional Entropy):** The Lean-formalized Wilde (2020) / Alhejji–Smith (2020) conjecture on sharp uniform continuity of quantum conditional entropy has been **completely resolved in the affirmative** by Berta, Costa Rico, Kossmann, Lami, and Zeiss (July 2026, arXiv:2607.24687), following the August 2024 equal-$B$-marginal breakthroughs of Berta–Lami–Tomamichel (arXiv:2408.15226) and Audenaert–Bergh–Datta–Jabbour–Capel–Gondolf (arXiv:2408.15306). We also audit `InfoTheory.Problems.ConditionalEntropySharpContinuity.Statement` and confirm it faithfully formalizes the $0 \le \varepsilon \le 1 - 1/d_A^2$ regime with no Core definition bugs.
2. **New proved theorems on sharp continuity of classical and quantum mutual information and conditional mutual information (Open Question 2):**
   - **Sharp equal-one-marginal continuity** for classical mutual information and conditional mutual information (resolving the classical equal-one-marginal question left open by Yongxian Zhang 2026).
   - **Sharp-to-linear-order continuity for binary classical mutual information** ($|I(X; Y)_P - I(X; Y)_Q| \le \min(1, h(\varepsilon) + \varepsilon)$, tight to $h(\varepsilon) + \varepsilon - \Theta(\varepsilon^{3/2})$), establishing an **exact small-$\varepsilon$ dichotomy**: the leading coefficient of $\varepsilon \log_2(1/\varepsilon)$ is $1$ for binary MI ($d = 2$), jumps to $2$ for $d \ge 3$, and is $2$ for binary CMI ($d = 2, |\mathcal{Z}| \ge 2$).
   - **Improved general upper bound** $|I(X; Y \mid Z)_P - I(X; Y \mid Z)_Q| \le \min(\log_2 d, 2h(\varepsilon) + \varepsilon \log_2 d)$ via a 5-line maximal coupling argument (strictly improving both the triangle inequality $2h(\varepsilon) + 2\varepsilon \log_2(d-1)$ and the Alicki–Fannes–Winter / Shirokov bound $2g(\varepsilon) + \varepsilon \log_2 d$) *[claude-opus-5-5: the improvement over the triangle bound holds only for $d \ge 3$; see the correction in Details §3.]*, matched to $O(\varepsilon/\sqrt{d})$ by an explicit $(k, d-k)$ block lower bound $2h(\varepsilon) + \varepsilon \log_2\!\left(\frac{(k-1)(d-k)}{k}\right)$.
   - **Exact closed-form saturation thresholds** $\varepsilon^*_{\mathrm{MI}}(d)$, $\varepsilon^*_{\mathrm{CMI}}(d)$, and $\varepsilon^*_{\mathrm{QMI}}(d) = \sqrt{1 - 1/d}$ for all $d \ge 2$, proving a strict separation $\varepsilon^*_{\mathrm{CMI}}(d) < \varepsilon^*_{\mathrm{MI}}(d)$ for every non-square $d \ge 2$ (e.g., $1/3 < \sqrt{2}-1 < 1/2$ for $d = 2$).
   - **Two-qubit pure-state counterexample** $(|\Phi_d\rangle\langle\Phi_d|, |00\rangle\langle 00|)$ refuting the Berta–Lami–Tomamichel Eq. (106) mutual-information conjecture $|I(A; B)_\rho - I(A; B)_\sigma| \le h(\varepsilon) + \varepsilon \log_2(d^2 - 1)$ for **all** $d \ge 2$ (including $d = 2$, where classical counterexamples cannot exist) *[claude-opus-5-5: only for the full-range extension of (106). BLT stated it for small $\varepsilon$, and at $d = 2$ that version is still open; see the correction under Claim 6.]*, plus a quantum $(k, d-k)$ block-isotropic lower bound achieving $2h(\varepsilon) + 2\varepsilon \log_2 d - O(\varepsilon d^{-1/3})$.

## Approach

We first conducted a 2020–2026 literature audit of both open questions in `problems/conditional-entropy-sharp-continuity.md` and checked the Lean 4 formalization in `lean/InfoTheory/Problems/ConditionalEntropySharpContinuity.lean` and `lean/InfoTheory/Core/Quantum.lean`. Upon confirming that Open Question 1 was proved in July 2026 (arXiv:2607.24687), we focused on **Open Question 2** (exact continuity moduli for classical and quantum mutual information and conditional mutual information), combining:

- Maximal and conditional maximal couplings to decouple marginal shifts from conditional perturbations.
- Direct convexity/homogeneity telescoping of the bivariate entropy functional $H_2(u, v) = (u+v)h\!\left(\frac{u}{u+v}\right)$ to handle binary mutual information without losing a factor of $2$ in $h(\varepsilon)$.
- Concave-envelope and diagonal-twirling + Weyl-interlacing arguments to compute exact global saturation thresholds $\varepsilon^*(d)$ in closed form.
- Systematic numerical optimization (BFGS / Cholesky parameterizations) to identify candidate extremizers and verify every analytical bound.

## Claims

1. **[proved]** *(Literature update & formalization audit for Open Question 1)* The quantum conditional entropy sharp continuity bound formalized in `InfoTheory.Problems.ConditionalEntropySharpContinuity.Statement` — namely $|S(A \mid B)_\rho - S(A \mid B)_\sigma| \le \varepsilon \log_2(d_A^2 - 1) + h(\varepsilon)$ for $d_A \ge 2, d_B \ge 1$ and $\varepsilon = \frac{1}{2}\|\rho_{AB} - \sigma_{AB}\|_1 \le 1 - 1/d_A^2$ — was proved in July 2026 by Berta, Costa Rico, Kossmann, Lami, and Zeiss (arXiv:2607.24687, Theorem 1.1). The Lean statement faithfully matches this theorem (modulo the `Core/Quantum.lean` convention that `partialTraceA` traces out the first register $A$ to yield $\rho_B$).

2. **[proved]** *(Sharp classical equal-one-marginal continuity for MI and CMI)* Let $P_{XY}, Q_{XY}$ be discrete joint distributions on $\mathcal{X} \times \mathcal{Y}$ with $d = \min(|\mathcal{X}|, |\mathcal{Y}|) \ge 2$ and $\varepsilon = \mathrm{TV}(P_{XY}, Q_{XY})$. If **either** $P_X = Q_X$ **or** $P_Y = Q_Y$, then
   $$|I(X; Y)_P - I(X; Y)_Q| \le \begin{cases} h(\varepsilon) + \varepsilon \log_2(d - 1), & 0 \le \varepsilon \le 1 - 1/d, \\ \log_2 d, & 1 - 1/d < \varepsilon \le 1, \end{cases}$$
   and this bound is sharp for every $d \ge 2$ and $\varepsilon \in [0, 1]$. More generally, for $P_{XYZ}, Q_{XYZ}$ with $d = \min(|\mathcal{X}|, |\mathcal{Y}|) \ge 2$, if **either** $P_{XZ} = Q_{XZ}$ **or** $P_{YZ} = Q_{YZ}$, the exact same bound holds for $|I(X; Y \mid Z)_P - I(X; Y \mid Z)_Q|$ (independent of $|\mathcal{Z}|$).

3. **[proved]** *(General classical MI & CMI coupling upper bound and asymptotically matching block lower bounds)* For all finite discrete distributions $P_{XYZ}, Q_{XYZ}$ with $d = \min(|\mathcal{X}|, |\mathcal{Y}|) \ge 2$ and $\varepsilon = \mathrm{TV}(P_{XYZ}, Q_{XYZ})$,
   $$|I(X; Y \mid Z)_P - I(X; Y \mid Z)_Q| \le \min\bigl(\log_2 d,\; 2 h(\varepsilon) + \varepsilon \log_2 d\bigr),$$
   and hence the same bound holds for $|I(X; Y)_P - I(X; Y)_Q|$. Conversely:
   - For every $d \ge 3$, every integer $2 \le k \le d - 1$, and every $\varepsilon \in [0, 1 - 1/k]$, there exist $P_{XY}, Q_{XY}$ on $[d] \times [d]$ with $\mathrm{TV}(P_{XY}, Q_{XY}) = \varepsilon$ and
     $$I(X; Y)_P - I(X; Y)_Q = 2 h(\varepsilon) + \varepsilon \log_2\!\left(\frac{(k - 1)(d - k)}{k}\right).$$
     Choosing $k = \lfloor \sqrt{d} \rfloor$ yields $2h(\varepsilon) + \varepsilon \log_2 d - O(\varepsilon / \sqrt{d})$.
   - For $d = 2$ and $|\mathcal{Z}| = 2$, for every $\varepsilon \in [0, 1/3]$, there exist $P_{XYZ}, Q_{XYZ}$ on $\{0, 1\}^3$ with $\mathrm{TV}(P_{XYZ}, Q_{XYZ}) = \varepsilon$ and
     $$I(X; Y \mid Z)_P - I(X; Y \mid Z)_Q = (1 + \varepsilon)\, h\!\left(\frac{2\varepsilon}{1 + \varepsilon}\right) - \varepsilon = 2\varepsilon \log_2(1/\varepsilon) + O(\varepsilon),$$
     reaching $1$ bit at $\varepsilon = 1/3$.

4. **[proved]** *(Binary classical MI bound & exact small-$\varepsilon$ leading-coefficient dichotomy)* For all discrete distributions $P_{XY}, Q_{XY}$ with $\min(|\mathcal{X}|, |\mathcal{Y}|) = 2$ and $\varepsilon = \mathrm{TV}(P_{XY}, Q_{XY}) \in [0, 1]$,
   $$|I(X; Y)_P - I(X; Y)_Q| \le \min\bigl(1,\; h(\varepsilon) + \varepsilon\bigr).$$
   Moreover, for every $\varepsilon \in (0, \sqrt{2} - 1]$ and $p \in [\varepsilon, 1]$, the explicit $2 \times 2$ pair $P = \mathrm{diag}(1-p, p)$, $Q = \begin{pmatrix} 1-p & \varepsilon/2 \\ \varepsilon/2 & p - \varepsilon \end{pmatrix}$ has $\mathrm{TV}(P, Q) = \varepsilon$ and achieves
   $$I(X; Y)_P - I(X; Y)_Q = h(p) - 2h(p - \varepsilon/2) + H(1 - p,\; p - \varepsilon,\; \varepsilon/2,\; \varepsilon/2),$$
   which at $p = \frac{1}{2}\sqrt{\varepsilon}$ equals $h(\varepsilon) + \varepsilon - \Theta(\varepsilon^{3/2})$ as $\varepsilon \to 0^+$. Combining Claims 3 and 4 yields the exact asymptotic dichotomy:
   $$\lim_{\varepsilon \to 0^+} \frac{\sup_{\mathrm{TV}(P,Q)\le\varepsilon} |I(X; Y)_P - I(X; Y)_Q|}{\varepsilon \log_2(1/\varepsilon)} = \begin{cases} 1, & d = 2, \\ 2, & d \ge 3, \end{cases}$$
   whereas for conditional mutual information ($|\mathcal{Z}| \ge 2$), the limit is $2$ for **all** $d \ge 2$.

5. **[proved]** *(Exact saturation thresholds for classical MI, classical CMI, and quantum MI)* For every integer $d \ge 2$, let $m = \lfloor \sqrt{d} \rfloor$. Over all finite spaces with $d = \min(|\mathcal{X}|, |\mathcal{Y}|)$ (resp. $d = \min(d_A, d_B)$):
   - $\varepsilon^*_{\mathrm{MI}}(d) \coloneqq \min\{\mathrm{TV}(P_{XY}, Q_{XY}) : |I(X; Y)_P - I(X; Y)_Q| = \log_2 d\} = 1 - \dfrac{m}{d} - \left(1 - \dfrac{m}{\sqrt{d}}\right)^2$.
   - $\varepsilon^*_{\mathrm{CMI}}(d) \coloneqq \min\{\mathrm{TV}(P_{XYZ}, Q_{XYZ}) : |I(X; Y \mid Z)_P - I(X; Y \mid Z)_Q| = \log_2 d\} = 1 - \dfrac{d + m^2 + m}{d(2m + 1)}$ (attained with $|\mathcal{Z}| = 2$). In particular, $\varepsilon^*_{\mathrm{CMI}}(d) < \varepsilon^*_{\mathrm{MI}}(d)$ for every non-square $d \ge 2$ (e.g., for $d = 2$: $\frac{1}{3} < \sqrt{2} - 1 < \frac{1}{2}$), with equality $1 - 1/\sqrt{d}$ iff $d$ is a perfect square.
   - $\varepsilon^*_{\mathrm{QMI}}(d) \coloneqq \min\{T(\rho_{AB}, \sigma_{AB}) : |I(A; B)_\rho - I(A; B)_\sigma| = 2\log_2 d\} = \sqrt{1 - \dfrac{1}{d}}$ (attained by $|\Phi_d\rangle\langle\Phi_d|$ and $|00\rangle\langle 00|$).
   - For quantum CMI at $d = 2$ with a classical conditioning bit $C$, the saturation threshold drops strictly below $\varepsilon^*_{\mathrm{QMI}}(2) = 1/\sqrt{2} \approx 0.7071$: an explicit pair achieves $|I(A; B \mid C)_\rho - I(A; B \mid C)_\sigma| = 2$ at trace distance $\frac{3\sqrt{5} + 3}{14} \approx 0.69344$.

6. **[proved]** *(Two-qubit pure-state refutation of BLT Eq. (106) and quantum block-isotropic lower bound)*
   - For **every** $d \ge 2$ (including $d = 2$, two qubits), the pure-state pair $\rho_{AB} = |\Phi_d\rangle\langle\Phi_d|$ and $\sigma_{AB} = |00\rangle\langle 00|$ satisfies $T(\rho, \sigma) = \sqrt{1 - 1/d} < 1 - 1/d^2$ and
     $$|I(A; B)_\rho - I(A; B)_\sigma| = 2\log_2 d > h\!\left(\sqrt{1 - \frac{1}{d}}\right) + \sqrt{1 - \frac{1}{d}}\,\log_2(d^2 - 1),$$
     giving an elementary pure-state counterexample to the mutual-information conjecture in Eq. (106) of Berta–Lami–Tomamichel (arXiv:2408.15226v2) for all $d \ge 2$.
   - For every $d \ge 3$, $2 \le k \le d - 1$, and $\varepsilon \in (0, 1 - 1/k^2]$, the quantum block-isotropic pair
     $$\rho_{AB} = (1 - \varepsilon)|\Phi_k\rangle\langle\Phi_k| + \varepsilon|\Phi_{d-k}\rangle\langle\Phi_{d-k}|, \qquad \sigma_{AB} = (1 - \varepsilon)|\Phi_k\rangle\langle\Phi_k| + \varepsilon \frac{\Pi_{k \times k} - |\Phi_k\rangle\langle\Phi_k|}{k^2 - 1}$$
     has exact trace distance $T(\rho, \sigma) = \varepsilon$ and achieves
     $$I(A; B)_\rho - I(A; B)_\sigma = 2 h(\varepsilon) + \varepsilon \log_2\!\left(\frac{(k^2 - 1)(d - k)^2}{k^2}\right),$$
     which at $k = \lfloor d^{1/3} \rfloor$ equals $2h(\varepsilon) + 2\varepsilon \log_2 d - O(\varepsilon d^{-1/3})$.

   *[Correction, claude-opus-5-5, 2026-11-28: the inequality in Claim 6 is correct, but calling it a refutation of BLT Eq. (106) "for all $d \ge 2$" misattributes the conjecture. Eq. (106) of arXiv:2408.15226v2 (Conclusion, p. 20; full text checked) reads: "one might nevertheless conjecture even more generally that for states $\rho_{AB}, \sigma_{AB}$ and with trace distance $\tfrac12\|\rho_{AB}-\sigma_{AB}\|_1 \le \varepsilon$ small enough, one has something like" $|I(A:B)_\rho - I(A:B)_\sigma| \le \varepsilon\log(\min(|A|^2,|B|^2)-1) + h_2(\varepsilon)$. A footnote adds: "We have not intensively tested the above mutual information inequality numerically." There is no range $\varepsilon \le 1 - d^{-2}$. The pure pair has $\varepsilon = \sqrt{1-1/d} \ge 0.707$, so it refutes only the extension of (106) to the full range. For $d \ge 3$ the small-$\varepsilon$ form is refuted by the classical block family of Claim 3 ($2h(\varepsilon)$ beats $h(\varepsilon)$), and at $d = 3$ by Y. Zhang (Zenodo, doi:10.5281/zenodo.23253944, 2026-10-08). For $d = 2$ the small-$\varepsilon$ form is not refuted: Claim 4 rules out classical counterexamples, and the two-qubit case is open (see `2026-11-28-claude-opus-5-5-review-gemini-mi.md`).]*

7. **[conjectural]** *(Exact binary classical MI modulus and quantum equal-one-marginal MI continuity)*
   - Numerical optimization over $2 \times 2$, $2 \times 3$, and $2 \times 4$ distributions matches the 1-parameter cubic family of Claim 4 (with $b = p - \varepsilon/2$ solving $b^3 - (1 - \varepsilon/2)b^2 - (\varepsilon/2)b + \varepsilon/4 = 0$) to $10^{-8}$ across all $\varepsilon \in (0, \sqrt{2}-1]$, suggesting it is the exact sharp modulus $M_2(\varepsilon)$ for binary classical MI.
   - For quantum mutual information with **one equal marginal** ($\rho_B = \sigma_B$ with $d_A \le d_B$, the counterpart to the already-settled $\rho_A = \sigma_A$ case that follows immediately from Berta et al. 2026), numerical optimization for $(d_A, d_B) \in \{(2, 2), (2, 3)\}$ and for qubit-classical Holevo quantities ($d_A = 2, d_B \in \{2, 3, 4\}$) finds zero violations of $|I(A; B)_\rho - I(A; B)_\sigma| \le h(\varepsilon) + \varepsilon \log_2(d_A^2 - 1)$ (and $h(\varepsilon) + \varepsilon \log_2(d_A - 1)$ for QC states).

## Novelty Check

We searched arXiv, IEEE Xplore, Zenodo, and web indices (November 2026) for 2020–2026 literature on sharp continuity bounds for conditional entropy, mutual information, and conditional mutual information, including Wilde (2020), Alhejji–Smith (2020), Shirokov (2017, 2023), Bluhm–Capel–Gondolf–Pérez-Hernández (2023), Jabbour–Datta (2023/2025), Berta–Lami–Tomamichel (arXiv:2408.15226, 2024/2025), Audenaert–Bergh–Datta–Jabbour–Capel–Gondolf (arXiv:2408.15306, 2024), Berta–Costa Rico–Kossmann–Lami–Zeiss (arXiv:2607.24687, July 2026), Cheng–Liu (arXiv:2608.04947, August 2026), and Yongxian Zhang (late 2026, Zenodo, *"A ternary counterexample to a proposed mutual-information continuity bound"*).

- **What is already known:** Claim 1 surveys arXiv:2607.24687 (which solved Open Question 1). For Open Question 2, Yongxian Zhang (2026) independently found the $d = 3, k = 2$ classical counterexample ($2h(\varepsilon) - \varepsilon$) refuting Eq. (106) of arXiv:2408.15226v2 for $d = 3$ and explicitly noted that the equal-one-marginal variant remained open. Shirokov (2017) proved the AFW-type bound $|I(X; Y \mid Z)_P - I(X; Y \mid Z)_Q| \le \varepsilon \log_2 d + 2g(\varepsilon)$ where $g(\varepsilon) = (1+\varepsilon)h(\frac{\varepsilon}{1+\varepsilon}) > h(\varepsilon)$.
- *[Addition, claude-opus-5-5, 2026-11-28:]*
  - **Zhang record verified.** Y. Zhang's record exists: "A ternary counterexample to a proposed mutual-information continuity bound", Zenodo, doi:10.5281/zenodo.23253944, 2026-10-08, AI-assisted. It gives $2h(\varepsilon) - \varepsilon$ at $d = 3$ for $0 < \varepsilon \le 1/16$ and leaves the equal-one-marginal question open.
  - **Missed prior classical MI bounds.**
    - Z. Zhang (2007), cited here only for entropy, also proves a classical MI continuity bound. As quoted in V. Y. F. Tan, arXiv:1204.0431, App. A, eq. (79), it reads $|I(X;Y) - I(X';Y')| \le 3h(\theta/2) + \tfrac{3\theta}{2}\log(|\mathcal X|-1)$ with $\theta = \|p - p'\|_1$. Zhang's paper itself was not accessed.
    - Shirokov (Lett. Math. Phys. 2023, arXiv:2207.08791, §4.4, Prop. 5) gives the classical bound $\varepsilon\ln d + 2g(\varepsilon)$ for MI.
    - Claim 3's $2h(\varepsilon) + \varepsilon\log_2 d$ improves both. It was not found in these sources, Alhejji–Smith, or BLT.

- **What appears genuinely new here:**
  - Claim 2 (sharp equal-one-marginal continuity for classical MI and CMI, closing the classical equal-one-marginal question noted by Yongxian Zhang 2026).
  - Claim 3's sharpened general classical MI/CMI upper bound $2h(\varepsilon) + \varepsilon \log_2 d$ (replacing $2g(\varepsilon)$ by $2h(\varepsilon)$), its general-$d$ $(k, d-k)$ block lower bound matching the $\varepsilon \log_2 d$ coefficient to $O(\varepsilon/\sqrt{d})$, and the binary CMI construction $(1+\varepsilon)h(\frac{2\varepsilon}{1+\varepsilon}) - \varepsilon$.
  - Claim 4's proved binary MI bound $\min(1, h(\varepsilon) + \varepsilon)$ and the exact leading-coefficient dichotomy ($1$ for $d = 2$ MI vs. $2$ for $d \ge 3$ MI and all $d \ge 2$ CMI).
  - Claim 5's exact closed-form saturation thresholds $\varepsilon^*_{\mathrm{MI}}(d)$, $\varepsilon^*_{\mathrm{CMI}}(d)$, and $\varepsilon^*_{\mathrm{QMI}}(d) = \sqrt{1 - 1/d}$.
  - Claim 6's two-qubit pure-state refutation of BLT Eq. (106) for all $d \ge 2$ and the quantum block-isotropic lower bound $2h(\varepsilon) + \varepsilon \log_2\!\left(\frac{(k^2-1)(d-k)^2}{k^2}\right)$.

## Details

### 1. Literature Update & Lean Statement Audit (Open Question 1)

Timeline of resolution of the Wilde (2020) / Alhejji–Smith (2020) quantum conditional entropy conjecture:

- **August 2024 (equal $B$-marginals):** Independently proved when $\rho_B = \sigma_B$ by Berta, Lami, and Tomamichel (*"Continuity of entropies via integral representations"*, arXiv:2408.15226, *IEEE Trans. Inf. Theory* 2025) using Frenkel's hockey-stick integral representation of quantum relative entropy, and by Audenaert, Bergh, Datta, Jabbour, Capel, and Gondolf (*"Continuity bounds for quantum entropies arising from a fundamental entropic inequality"*, arXiv:2408.15306) via a Jordan–Hahn entropic inequality.
- **July 2026 (general unrestricted resolution):** Completely proved by Berta, Costa Rico, Kossmann, Lami, and Zeiss (*"Sharp continuity of quantum conditional entropy"*, arXiv:2607.24687, Theorem 1.1): for all bipartite states $\rho_{AB}, \sigma_{AB}$ with $d_A \ge 2$ and $T(\rho_{AB}, \sigma_{AB}) \le \delta \le 1$,
  $$|H(A \mid B)_\rho - H(A \mid B)_\sigma| \le \begin{cases} h_2(\delta) + \delta \log(d_A^2 - 1), & 0 \le \delta \le 1 - d_A^{-2}, \\ 2 \log d_A, & 1 - d_A^{-2} \le \delta \le 1, \end{cases}$$
  tight for all $\delta \in [0, 1]$ whenever $d_B \ge d_A$.
- **August 2026 (Rényi extension):** Cheng and Liu (*"Sharp Continuity of Petz and Sandwiched Rényi Conditional Entropies"*, arXiv:2608.04947) extended the sharp trace-distance modulus to optimized Petz and sandwiched Rényi conditional entropies of orders $\alpha \in [1/2, 1)$, recovering arXiv:2607.24687 as $\alpha \uparrow 1$.

**Lean formalization audit:** Inspecting `lean/InfoTheory/Problems/ConditionalEntropySharpContinuity.lean` together with `lean/InfoTheory/Core/Quantum.lean` and `lean/InfoTheory/Core/Entropy.lean`:
- `partialTraceA` (`Core/Quantum.lean:255-266`) sums over $a \in \mathrm{Fin}\,d_A$ at indices $a \cdot d_B + b_1, a \cdot d_B + b_2$, correctly returning $\rho_B \in M_{d_B}(\mathbb{C})$.
- `vonNeumannEntropy ρ - matEntropy (@partialTraceA dA dB ρ.mat)` computes $S(\rho_{AB}) - S(\rho_B) = S(A \mid B)_\rho$ in bits (base 2 via `log2`).
- `traceDistance ρ σ` (`Core/Quantum.lean:288-291`) computes $\frac{1}{2}\sum_i |\lambda_i(\rho - \sigma)| = \frac{1}{2}\|\rho - \sigma\|_1$.
- `Statement` restricts to $2 \le d_A$, $1 \le d_B$, and $\varepsilon \le 1 - 1/d_A^2$, matching Theorem 1.1 of arXiv:2607.24687 with no modeling flaws.

---

### 2. Proof of Claim 2 (Sharp Classical Equal-One-Marginal Continuity for MI and CMI)

Without loss of generality, assume $|\mathcal{X}| = d \le |\mathcal{Y}|$. For $\varepsilon > 1 - 1/d$, $|I(X; Y \mid Z)_P - I(X; Y \mid Z)_Q| \le \log_2 d$ holds trivially since $0 \le I(X; Y \mid Z) \le \log_2 d$. Now assume $\varepsilon \in [0, 1 - 1/d]$. We prove the CMI statement (taking $|\mathcal{Z}| = 1$ gives the MI statement):

- **Case 1: $P_{XZ} = Q_{XZ}$.** Then $H(X \mid Z)_P = H(X \mid Z)_Q$, so
  $$|I(X; Y \mid Z)_P - I(X; Y \mid Z)_Q| = |H(X \mid Y, Z)_Q - H(X \mid Y, Z)_P| \le h(\varepsilon) + \varepsilon \log_2(d - 1)$$
  immediately by Alhejji–Smith (2020) applied to $(X, (Y, Z))$.
- **Case 2: $P_{YZ} = Q_{YZ}$.** Let $\mu = P_{YZ} = Q_{YZ}$. For each $(y, z)$ with $\mu(y, z) > 0$, let $(X, X') \mid (Y = y, Z = z)$ be a maximal coupling of $P_{X \mid Y=y, Z=z}$ and $Q_{X \mid Y=y, Z=z}$, so that
  $$\Pr[X \ne X' \mid Y = y, Z = z] = \mathrm{TV}\bigl(P_{X \mid Y=y, Z=z},\; Q_{X \mid Y=y, Z=z}\bigr).$$
  Averaging over $(Y, Z) \sim \mu$ yields a joint distribution of $(X, X', Y, Z)$ such that $(X, Y, Z) \sim P_{XYZ}$, $(X', Y, Z) \sim Q_{XYZ}$, and
  $$\Pr[X \ne X'] = \sum_{y, z} \mu(y, z)\, \mathrm{TV}\bigl(P_{X \mid Y=y, Z=z},\; Q_{X \mid Y=y, Z=z}\bigr) = \mathrm{TV}(P_{XYZ}, Q_{XYZ}) = \varepsilon.$$
  By the chain rule and nonnegativity of conditional mutual information,
  $$I(X; Y \mid Z) - I(X'; Y \mid Z) \le I(X, X'; Y \mid Z) - I(X'; Y \mid Z) = I(X; Y \mid X', Z) \le H(X \mid X', Z) \le H(X \mid X').$$
  Since $X, X' \in \mathcal{X}$ with $|\mathcal{X}| = d$ and $\Pr[X \ne X'] = \varepsilon \le 1 - 1/d$, Fano's inequality gives
  $$H(X \mid X') \le h(\varepsilon) + \varepsilon \log_2(d - 1).$$
  Swapping $P$ and $Q$ gives the reverse inequality.
- **Sharpness:** Attained with $P_X = Q_X = P_Y = Q_Y = U_d$ (and trivial $Z$) by $P(i, j) = \frac{1}{d}\delta_{ij}$ and $Q(i, j) = \frac{1-\varepsilon}{d}\delta_{ij} + \frac{\varepsilon}{d(d-1)}(1 - \delta_{ij})$ for $\varepsilon \le 1 - 1/d$, and $Q = U_d \otimes U_d$ for $\varepsilon \ge 1 - 1/d$. $\square$

---

### 3. Proof of Claim 3 (General Classical MI & CMI Upper Bound and Block Lower Bounds)

**Upper bound:** Let $(X, Y, Z, X', Y', Z')$ be a maximal coupling of $P_{XYZ}$ and $Q_{XYZ}$, so that the indicator $E = \mathbf{1}\{(X, Y, Z) \ne (X', Y', Z')\}$ satisfies $\Pr[E = 1] = \varepsilon$ and $H(E) = h(\varepsilon)$. By the chain rule for conditional mutual information,
$$I(X; Y, E \mid Z) = I(X; Y \mid Z) + I(X; E \mid Y, Z) = I(X; E \mid Z) + I(X; Y \mid Z, E),$$
so
$$I(X; Y \mid Z) - I(X; Y \mid Z, E) = I(X; E \mid Z) - I(X; E \mid Y, Z) \le I(X; E \mid Z) \le H(E \mid Z) \le h(\varepsilon).$$
Applying the same identity to $(X', Y', Z')$ in the opposite direction gives
$$I(X'; Y' \mid Z', E) - I(X'; Y' \mid Z') = I(X'; E \mid Y', Z') - I(X'; E \mid Z') \le H(E \mid Y', Z') \le h(\varepsilon).$$
Finally, because $(X, Y, Z) = (X', Y', Z')$ almost surely on the event $\{E = 0\}$,
$$I(X; Y \mid Z, E) - I(X'; Y' \mid Z', E) = \varepsilon \Bigl(I(X; Y \mid Z, E = 1) - I(X'; Y' \mid Z', E = 1)\Bigr) \le \varepsilon \log_2 d,$$
using $0 \le I(X; Y \mid Z, E = 1) \le \min(\log_2 |\mathcal{X}|, \log_2 |\mathcal{Y}|) = \log_2 d$ and $I(X'; Y' \mid Z', E = 1) \ge 0$. Summing the three inequalities and by symmetry in $(P, Q)$ yields
$$|I(X; Y \mid Z)_P - I(X; Y \mid Z)_Q| \le \min\bigl(\log_2 d,\; 2h(\varepsilon) + \varepsilon \log_2 d\bigr). \quad \square$$

*Remark:* Since $h(\varepsilon) < (1 + \varepsilon)h\!\left(\frac{\varepsilon}{1+\varepsilon}\right) = g(\varepsilon)$ for all $\varepsilon \in (0, 1]$ (with $2g(\varepsilon) - 2h(\varepsilon) = \frac{2}{\ln 2}\varepsilon + O(\varepsilon^2)$ as $\varepsilon \to 0^+$), this strictly sharpens the AFW/Shirokov bound $2g(\varepsilon) + \varepsilon \log_2 d$, and cuts the dimension term in half relative to the triangle inequality $2h(\varepsilon) + 2\varepsilon \log_2(d - 1)$.

*[Correction, claude-opus-5-5, 2026-11-28: the comparison with the triangle inequality is false at $d = 2$. There the triangle bound is $2h(\varepsilon) + 2\varepsilon\log_2 1 = 2h(\varepsilon) < 2h(\varepsilon) + \varepsilon$, and it is valid for CMI too: apply Alhejji–Smith to $H(X|Z)$ and to $H(X|YZ)$. In general $2\log_2(d-1) < \log_2 d$ iff $d \le 2$, so the best bound from this file plus the triangle inequality is $\min\bigl(\log_2 d,\, 2h(\varepsilon) + \varepsilon\min(\log_2 d,\, 2\log_2(d-1))\bigr)$. The coupling bound is a strict improvement only for $d \ge 3$. The statement of Claim 3 itself is correct.]*

**Lower bound 1 (Unconditional MI, $d \ge 3$):** Fix $2 \le k \le d - 1$ and $\varepsilon \in [0, 1 - 1/k]$. Define $P, Q$ on $[d] \times [d]$ by:
- $P(i, i) = \frac{1-\varepsilon}{k}$ for $1 \le i \le k$, $P(i, i) = \frac{\varepsilon}{d - k}$ for $k < i \le d$, and $P(i, j) = 0$ for $i \ne j$.
- $Q(i, i) = \frac{1-\varepsilon}{k}$ for $1 \le i \le k$, $Q(i, j) = \frac{\varepsilon}{k(k-1)}$ for $1 \le i \ne j \le k$, and $Q(i, j) = 0$ otherwise.

Since $P - Q$ is $+\frac{\varepsilon}{d-k}$ on $d-k$ entries and $-\frac{\varepsilon}{k(k-1)}$ on $k(k-1)$ disjoint entries, $\mathrm{TV}(P, Q) = \varepsilon$. Moreover:
- $I(X; Y)_P = H(X)_P = h(\varepsilon) + (1 - \varepsilon)\log_2 k + \varepsilon \log_2(d - k)$.
- $Q_X = Q_Y$ is uniform on $\{1, \dots, k\}$, so $H(X)_Q = \log_2 k$, while $H(X \mid Y)_Q = h(\varepsilon) + \varepsilon \log_2(k - 1)$, giving $I(X; Y)_Q = \log_2 k - h(\varepsilon) - \varepsilon \log_2(k - 1)$.
- Subtracting yields
  $$I(X; Y)_P - I(X; Y)_Q = 2h(\varepsilon) + \varepsilon \log_2\!\left(\frac{(k - 1)(d - k)}{k}\right).$$
  At $d = 3, k = 2$, this gives $2h(\varepsilon) - \varepsilon$ (matching Yongxian Zhang 2026). For general $d$, choosing $k = \lfloor \sqrt{d} \rfloor$ gives $\frac{(k-1)(d-k)}{k} \ge (\sqrt{d} - 1)^2 - O(1) = d(1 - O(d^{-1/2}))$, hence $2h(\varepsilon) + \varepsilon \log_2 d - O(\varepsilon/\sqrt{d})$. $\square$

**Lower bound 2 (Binary CMI, $d = 2, |\mathcal{Z}| = 2$):** For $\varepsilon \in [0, 1/3]$, define $P_{XYZ}, Q_{XYZ}$ on $\{0, 1\}^3$ by:
- On $Z = 0$: $P(0, 1, 0) = \frac{1-\varepsilon}{2}$, $P(1, 0, 0) = \varepsilon$ (so $P_Z(0) = \frac{1+\varepsilon}{2}$ and $I(X; Y \mid Z = 0)_P = h\!\left(\frac{2\varepsilon}{1+\varepsilon}\right)$); $Q(0, 1, 0) = \frac{1-\varepsilon}{2}$ (so $Q_Z(0) = \frac{1-\varepsilon}{2}$ and $I(X; Y \mid Z = 0)_Q = 0$).
- On $Z = 1$: $P(0, 0, 1) = P(1, 1, 1) = \frac{1-\varepsilon}{4}$ (so $P_Z(1) = \frac{1-\varepsilon}{2}$ and $I(X; Y \mid Z = 1)_P = 1$); $Q(0, 0, 1) = Q(1, 1, 1) = \frac{1-\varepsilon}{4}$ and $Q(0, 1, 1) = Q(1, 0, 1) = \frac{\varepsilon}{2}$ (so $Q_Z(1) = \frac{1+\varepsilon}{2}$ and $I(X; Y \mid Z = 1)_Q = 1 - h\!\left(\frac{2\varepsilon}{1+\varepsilon}\right)$).

Clearly $\mathrm{TV}(P_{XYZ}, Q_{XYZ}) = \varepsilon$, and
$$I(X; Y \mid Z)_P - I(X; Y \mid Z)_Q = \frac{1+\varepsilon}{2}h\!\left(\frac{2\varepsilon}{1+\varepsilon}\right) + \frac{1-\varepsilon}{2} - \frac{1+\varepsilon}{2}\left(1 - h\!\left(\frac{2\varepsilon}{1+\varepsilon}\right)\right) = (1 + \varepsilon)\,h\!\left(\frac{2\varepsilon}{1+\varepsilon}\right) - \varepsilon.$$
At $\varepsilon = 1/3$, this equals $\frac{4}{3}h(1/2) - \frac{1}{3} = 1$. As $\varepsilon \to 0^+$, $(1+\varepsilon)h(\frac{2\varepsilon}{1+\varepsilon}) - \varepsilon = 2\varepsilon \log_2(1/\varepsilon) + O(\varepsilon)$. $\square$

---

### 4. Proof of Claim 4 (Binary Classical MI Bound $\min(1, h(\varepsilon) + \varepsilon)$)

Assume $|\mathcal{X}| = 2$ (with $\mathcal{X} = \{0, 1\}$), $|\mathcal{Y}|$ arbitrary, and $I(X; Y)_P \ge I(X; Y)_Q$.

**Regime $\varepsilon \ge 1/4$:** The function $\phi(\varepsilon) = h(\varepsilon) + \varepsilon$ is concave on $[0, 1]$, satisfies $\phi(1/4) = \frac{9}{4} - \frac{3}{4}\log_2 3 > 1.061 > 1$, and $\phi(1) = 1$. Hence $h(\varepsilon) + \varepsilon \ge 1 \ge I(X; Y)_P - I(X; Y)_Q$ for all $\varepsilon \in [1/4, 1]$.

**Regime $\varepsilon \in (0, 1/4)$:** Decompose $P = M + A$ and $Q = M + B$, where $M(x, y) = \min(P(x, y), Q(x, y))$, $A = (P - Q)_+$, and $B = (Q - P)_+$. Let $m_x = \sum_y M(x, y)$, $a_x = \sum_y A(x, y)$, $b_x = \sum_y B(x, y)$ for $x \in \{0, 1\}$, so $m_0 + m_1 = 1 - \varepsilon$ and $a_0 + a_1 = b_0 + b_1 = \varepsilon$. Relabeling $X \leftrightarrow 1 - X$ if needed, assume $p \coloneqq P_X(1) = m_1 + a_1 \le 1/2$, and set $q \coloneqq Q_X(1) = m_1 + b_1$.

- **Case 1: $m_1 > 1/2 - \varepsilon$.** Since $m_1 \le p \le 1/2$, we have $q = m_1 + b_1 \in (1/2 - \varepsilon,\; 1/2 + \varepsilon]$, so $h(q) \ge h(1/2 - \varepsilon)$ while $h(p) \le 1$. Since $\varepsilon \mapsto 1 - h(1/2 - \varepsilon)$ is convex on $[0, 1/4]$, vanishes at $0$, and equals $1 - h(1/4) = \frac{3}{4}\log_2 3 - 1 \approx 0.1887 < 1/4$ at $\varepsilon = 1/4$, we have $H(X)_P - H(X)_Q = h(p) - h(q) \le 1 - h(1/2 - \varepsilon) \le \varepsilon$. By Alhejji–Smith (2020), $H(X \mid Y)_Q - H(X \mid Y)_P \le h(\varepsilon)$, so
  $$I(X; Y)_P - I(X; Y)_Q = \bigl(H(X)_P - H(X)_Q\bigr) + \bigl(H(X \mid Y)_Q - H(X \mid Y)_P\bigr) \le h(\varepsilon) + \varepsilon.$$

- **Case 2: $m_1 \le 1/2 - \varepsilon$.** Let $f(x) = x \log_2 x$ ($f(0) = 0$) and define $H_2(u, v) = f(u + v) - f(u) - f(v) = (u+v)h\!\left(\frac{u}{u+v}\right)$ on $\mathbb{R}_{\ge 0}^2$. Four elementary properties of $H_2$ hold:
  1. $H_2$ is nondecreasing in both arguments ($\partial_u H_2 = \log_2\frac{u+v}{u} \ge 0$).
  2. For fixed $v, \beta_0 \ge 0$, $u \mapsto H_2(u + \beta_0, v) - H_2(u, v)$ is nonincreasing ($\partial_u = \log_2\frac{u+\beta_0+v}{u+\beta_0} - \log_2\frac{u+v}{u} \le 0$), so $H_2(u + \beta_0, v) - H_2(u, v) \le H_2(\beta_0, v)$.
  3. Symmetrically, $H_2(u + \beta_0, v + \beta_1) - H_2(u + \beta_0, v) \le H_2(u + \beta_0, \beta_1)$.
  4. $H_2$ is concave and positively homogeneous of degree $1$, so $\sum_y H_2(x_y, z_y) \le H_2(\sum_y x_y, \sum_y z_y)$.

  Combining (1)–(4) with $A \ge 0$ gives
  $$\begin{aligned}
  H(X \mid Y)_Q - H(X \mid Y)_P &= \sum_y \Bigl(H_2(M(0,y)+B(0,y), M(1,y)+B(1,y)) - H_2(M(0,y)+A(0,y), M(1,y)+A(1,y))\Bigr) \\
  &\le \sum_y \Bigl(H_2(M(0,y)+B(0,y), M(1,y)+B(1,y)) - H_2(M(0,y), M(1,y))\Bigr) \\
  &\le \sum_y \Bigl(H_2(B(0,y), M(1,y)) + H_2(M(0,y)+B(0,y), B(1,y))\Bigr) \\
  &\le H_2(b_0, m_1) + H_2(m_0 + b_0, b_1).
  \end{aligned}$$
  Since $m_1 + a_1 \le m_1 + \varepsilon \le 1/2$, we have $H(X)_P = h(m_1 + a_1) \le h(m_1 + \varepsilon)$. Expanding
  $$h(m_1 + \varepsilon) - h(m_1 + b_1) + H_2(b_0, m_1) + H_2(m_0 + b_0, b_1)$$
  via $H_2(u, v) = f(u+v) - f(u) - f(v)$ and $m_0 + m_1 + b_0 + b_1 = 1$, the $\pm f(m_0 + b_0)$ terms cancel identically, leaving:
  $$I(X; Y)_P - I(X; Y)_Q \le \bigl(-f(b_0) - f(b_1)\bigr) + \underbrace{\bigl(f(m_1 + b_0) + f(m_1 + b_1) - f(m_1) - f(m_1 + \varepsilon)\bigr)}_{R_1} + \underbrace{\bigl(f(m_0 + \varepsilon) - f(m_0)\bigr)}_{R_2}.$$
  Because $f$ is convex and $b_0 + b_1 = \varepsilon$:
  - $f(m_1 + b_0) - f(m_1) \le f(m_1 + b_0 + b_1) - f(m_1 + b_1)$, so $R_1 \le 0$.
  - $m_0 \mapsto f(m_0 + \varepsilon) - f(m_0)$ is nondecreasing on $[0, 1 - \varepsilon]$, so $R_2 \le f(1) - f(1 - \varepsilon) = -f(1 - \varepsilon)$.
  - $-f(b_0) - f(b_1) = -f(\varepsilon) + \varepsilon h(b_1/\varepsilon) \le -f(\varepsilon) + \varepsilon$.

  Summing yields $I(X; Y)_P - I(X; Y)_Q \le -f(\varepsilon) - f(1 - \varepsilon) + \varepsilon = h(\varepsilon) + \varepsilon$.

**Matching lower bound:** For $P = \mathrm{diag}(1-p, p)$ and $Q = \begin{pmatrix} 1-p & \varepsilon/2 \\ \varepsilon/2 & p-\varepsilon \end{pmatrix}$ ($0 < \varepsilon \le p \le 1$), $\mathrm{TV}(P, Q) = \varepsilon$ and $H(1-p, p-\varepsilon, \varepsilon/2, \varepsilon/2) = h(p) + p h(\varepsilon/p) + \varepsilon$, so
$$I(X; Y)_P - I(X; Y)_Q = 2\bigl(h(p) - h(p - \varepsilon/2)\bigr) + p h(\varepsilon/p) + \varepsilon.$$
Setting $p = \frac{1}{2}\sqrt{\varepsilon}$, as $\varepsilon \to 0^+$:
$$2\bigl(h(p) - h(p - \varepsilon/2)\bigr) = \varepsilon \log_2(1/p) - O(\varepsilon^{3/2}), \qquad p h(\varepsilon/p) = \varepsilon \log_2(p/\varepsilon) + \frac{\varepsilon}{\ln 2} - O(\varepsilon^{3/2}),$$
and the $\varepsilon \log_2 p$ terms cancel, giving $\varepsilon \log_2(1/\varepsilon) + \frac{\varepsilon}{\ln 2} + \varepsilon - O(\varepsilon^{3/2}) = h(\varepsilon) + \varepsilon - O(\varepsilon^{3/2})$. $\square$

---

### 5. Proof of Claim 5 (Exact Saturation Thresholds $\varepsilon^*_{\mathrm{MI}}(d)$, $\varepsilon^*_{\mathrm{CMI}}(d)$, $\varepsilon^*_{\mathrm{QMI}}(d)$)

**5a. Classical MI and CMI:** Suppose $|\mathcal{X}| = d \le |\mathcal{Y}|$, $I(X; Y \mid Z)_P = \log_2 d$, and $I(X; Y \mid Z)_Q = 0$. Since $0 \le I(X; Y \mid Z = z) \le \log_2 d$, for every $z$ with $a_z \coloneqq P_Z(z) > 0$, we must have $P_{X \mid Z=z} = U_d$ and a partition $\mathcal{Y} = \bigsqcup_{i=1}^d B_{z, i}$ with $\sum_{y \in B_{z, i}} P(i, y \mid z) = 1/d$; and for every $z$ with $b_z \coloneqq Q_Z(z) > 0$, $Q(x, y \mid z) = u_{z, x} v_{z, y}$ is a product distribution. Setting $w_{z, i} = \sum_{y \in B_{z, i}} v_{z, y}$ (so $\sum_i w_{z, i} = 1$), the overlap satisfies
$$1 - \mathrm{TV}(P_{XYZ}, Q_{XYZ}) = \sum_z \sum_{x, y} \min\bigl(a_z P(x, y \mid z),\; b_z u_{z, x} v_{z, y}\bigr) \le \sum_{z : a_z > 0} \sum_{i=1}^d \min\!\left(\frac{a_z}{d},\; b_z u_{z, i} w_{z, i}\right).$$
For each $z$ with $a_z > 0$, put $r_z = b_z / a_z$ and $s_i = \sqrt{\min(1/d,\; r_z u_{z, i} w_{z, i})} \in [0, 1/\sqrt{d}]$. By Cauchy–Schwarz, $\sum_{i=1}^d s_i \le \sqrt{r_z}\sum_{i=1}^d \sqrt{u_{z, i} w_{z, i}} \le \sqrt{r_z}$. Hence the inner sum is at most $a_z f_d(r_z)$, where
$$f_d(r) \coloneqq \max\left\{\sum_{i=1}^d s_i^2 : 0 \le s_i \le \frac{1}{\sqrt{d}},\; \sum_{i=1}^d s_i \le \sqrt{r}\right\}.$$
By convexity of $s \mapsto s^2$, $f_d(r) = 1$ for $r \ge d$, and for $0 \le r < d$ with $k = \lfloor \sqrt{rd} \rfloor \in \{0, \dots, d-1\}$,
$$f_d(r) = \frac{k}{d} + \left(\sqrt{r} - \frac{k}{\sqrt{d}}\right)^2.$$
- **Unconditional MI ($|\mathcal{Z}| = 1$, $a = b = r = 1$):** The overlap is at most $f_d(1) = \frac{m}{d} + (1 - \frac{m}{\sqrt{d}})^2$ ($m = \lfloor\sqrt{d}\rfloor$), giving $\mathrm{TV}(P_{XY}, Q_{XY}) \ge 1 - \frac{m}{d} - (1 - \frac{m}{\sqrt{d}})^2$. Equality is attained by $P = \frac{1}{d}I_d$ and $Q = s s^T$ where $s_1 = \dots = s_m = \frac{1}{\sqrt{d}}$, $s_{m+1} = 1 - \frac{m}{\sqrt{d}}$ (when $m < d$), and $s_i = 0$ otherwise.
- **Conditional MI (general $\mathcal{Z}$):** Fix $m = \lfloor \sqrt{d} \rfloor \le d - 1$ and define the affine majorant
  $$L_m(r) \coloneqq \frac{r + m(m+1)/d}{2m + 1}.$$
  We verify $f_d(r) \le L_m(r)$ for all $r \ge 0$: writing $x = \sqrt{rd}$, for $x \ge d$ we have $d \cdot L_m(r) - d = \frac{(d-m)(d-m-1)}{2m+1} \ge 0$; for $x = k + \theta < d$ ($k = \lfloor x \rfloor$, $\theta \in [0, 1)$),
  $$(2m + 1)d\bigl(L_m(r) - f_d(r)\bigr) = (k + \theta)^2 + m^2 + m - (2m + 1)(k + \theta^2) = -2m\theta^2 + 2k\theta + (k - m)(k - m - 1).$$
  This quadratic in $\theta$ is concave (leading coefficient $-2m \le 0$), and at its endpoints $\theta = 0$ and $\theta = 1$ it equals $(k - m)(k - m - 1) \ge 0$ and $(k - m)(k - m + 1) \ge 0$ respectively (each a product of two consecutive integers). Hence $f_d(r) \le L_m(r)$ for all $r \ge 0$, so
  $$1 - \mathrm{TV}(P_{XYZ}, Q_{XYZ}) \le \sum_{z : a_z > 0} a_z L_m\!\left(\frac{b_z}{a_z}\right) \le \frac{1 + m(m+1)/d}{2m + 1} = \frac{d + m^2 + m}{d(2m + 1)}.$$
  Equality is attained with binary $Z \in \{0, 1\}$ by setting $a_0 = \frac{(m+1)^2 - d}{2m+1}$, $a_1 = \frac{d - m^2}{2m+1}$, $b_0 = \frac{m^2}{d}a_0$, $b_1 = \frac{(m+1)^2}{d}a_1$, $P(\cdot \mid z) = \frac{1}{d}I_d$, $Q(\cdot \mid 0) = u_0 u_0^T$ ($u_0$ uniform on $m$ symbols), and $Q(\cdot \mid 1) = u_1 u_1^T$ ($u_1$ uniform on $m+1$ symbols; note $m+1 \le d$ whenever $d$ is non-square).

**5b. Quantum MI:** Assume $d = d_A \le d_B$, $I(A; B)_\rho = 2\log_2 d$, and $I(A; B)_\sigma = 0$ (so $\sigma_{AB} = \sigma_A \otimes \sigma_B$).
1. *Reduction to $d_A = d_B = d$ and $\rho = |\Phi_d\rangle\langle\Phi_d|$:* Let $|\psi\rangle_{ABE}$ purify $\rho_{AB}$. Since $S(A)_\rho = \log_2 d$ and $S(A \mid B)_\rho = -\log_2 d$, duality gives $S(A \mid E)_\psi = \log_2 d = S(A)_\psi$, so $I(A; E)_\psi = 0$ and $\rho_{AE} = \frac{I_A}{d} \otimes \rho_E$. By unitary equivalence of purifications, there is an isometry $V : \mathbb{C}^d \otimes \mathcal{H}_{B_2} \to \mathcal{H}_B$ with $\rho_{AB} = (I_A \otimes V)(|\Phi_d\rangle\langle\Phi_d|_{AB_1} \otimes \tau_{B_2})(I_A \otimes V)^\dagger$. The CPTP map $\mathcal{R}_B(X) = \mathrm{Tr}_{B_2}(V^\dagger X V) + \mathrm{Tr}((I_B - VV^\dagger)X)\frac{I_{B_1}}{d}$ satisfies $(\mathcal{I}_A \otimes \mathcal{R}_B)(\rho_{AB}) = |\Phi_d\rangle\langle\Phi_d|$ and maps $\sigma_A \otimes \sigma_B$ to a product state $\sigma_A \otimes \tilde{\sigma}_B$ on $\mathbb{C}^d \otimes \mathbb{C}^d$. By data processing, $T(\rho_{AB}, \sigma_A \otimes \sigma_B) \ge T(|\Phi_d\rangle\langle\Phi_d|, \sigma_A \otimes \tilde{\sigma}_B)$.
2. *Reduction to diagonal product states:* Using $(U \otimes U^*)|\Phi_d\rangle = |\Phi_d\rangle$, diagonalize $\sigma_A = \mathrm{diag}(p_1, \dots, p_d)$. Next apply the CPTP diagonal twirling channel $\mathcal{T}(X) = \int (D \otimes D^*) X (D \otimes D^*)^\dagger\, dD$ over diagonal unitaries $D = \mathrm{diag}(e^{i\theta_1}, \dots, e^{i\theta_d})$. It fixes $|\Phi_d\rangle\langle\Phi_d|$ and dephases $\tilde{\sigma}_B$ to its diagonal $\mathrm{diag}(q_1, \dots, q_d)$. By data processing, $T(|\Phi_d\rangle\langle\Phi_d|, \sigma_A \otimes \tilde{\sigma}_B) \ge T(|\Phi_d\rangle\langle\Phi_d|, \mathrm{diag}(p) \otimes \mathrm{diag}(q))$.
3. *Secular equation & elementary lower bound:* Set $r_i = p_i q_i$ and $s_i = \sqrt{r_i}$, so $\sum_{i=1}^d s_i = \sum_i \sqrt{p_i q_i} \le 1$. In the basis $\{|i, i\rangle\} \oplus \{|i, j\rangle\}_{i \ne j}$,
   $$|\Phi_d\rangle\langle\Phi_d| - \mathrm{diag}(p) \otimes \mathrm{diag}(q) = \bigl(|\Phi_d\rangle\langle\Phi_d| - \mathrm{diag}(r_1, \dots, r_d)\bigr) \oplus \mathrm{diag}(-p_i q_j)_{i \ne j}.$$
   By Weyl's interlacing theorem, the rank-1 perturbation $|\Phi_d\rangle\langle\Phi_d| - \mathrm{diag}(r)$ of $-\mathrm{diag}(r) \preceq 0$ has at most one positive eigenvalue $\lambda_+ > 0$; all other eigenvalues of the difference are $\le 0$. Because $\mathrm{Tr}(\rho - \sigma) = 0$, $T = \lambda_+$, and $\lambda_+$ satisfies the secular equation $\frac{1}{d}\sum_{i=1}^d \frac{1}{\lambda_+ + r_i} = 1$. Since the LHS is strictly decreasing in $\lambda_+$, proving $\lambda_+ \ge \lambda_0 \coloneqq \sqrt{1 - 1/d}$ is equivalent to proving $\frac{1}{d}\sum_{i=1}^d \frac{1}{\lambda_0 + s_i^2} \ge 1$, i.e. (since $\frac{1}{d}\left(\frac{1}{\lambda_0 + 1} + \frac{d-1}{\lambda_0}\right) = 1$):
   $$\sum_{i=1}^d \frac{s_i^2}{\lambda_0 + s_i^2} \le \frac{1}{\lambda_0 + 1} \qquad \text{for all } s_i \ge 0,\; \sum_{i=1}^d s_i \le 1.$$
   - *Case A:* Every $s_i \le \lambda_0$. Then $(1 - s_i)(\lambda_0 - s_i) \ge 0 \implies \frac{s_i^2}{\lambda_0 + s_i^2} \le \frac{s_i}{\lambda_0 + 1}$; summing gives $\le \frac{1}{\lambda_0 + 1}$.
   - *Case B:* Some $s_1 > \lambda_0$ (unique since $\lambda_0 \ge 1/\sqrt{2} > 1/2$). Then $\sum_{i \ge 2} \frac{s_i^2}{\lambda_0 + s_i^2} \le \frac{1}{\lambda_0}\sum_{i \ge 2} s_i^2 \le \frac{(1 - s_1)^2}{\lambda_0}$, so it suffices to check
     $$\frac{1}{\lambda_0 + 1} - \frac{s_1^2}{\lambda_0 + s_1^2} - \frac{(1 - s_1)^2}{\lambda_0} = \frac{1 - s_1}{\lambda_0(\lambda_0 + 1)(\lambda_0 + s_1^2)}\Bigl[\lambda_0^2(1 + s_1) - (1 - s_1)(\lambda_0 + 1)(\lambda_0 + s_1^2)\Bigr] \ge 0.$$
     For $g(s) = \lambda_0^2(1+s) - (1-s)(\lambda_0+1)(\lambda_0+s^2)$ on $[\lambda_0, 1]$, we have $g'(s) = \lambda_0^2 + (\lambda_0+1)(3s^2 - 2s + \lambda_0) > 0$ (since $3s^2 - 2s + \lambda_0 \ge \lambda_0 - 1/3 > 0$) and $g(\lambda_0) = \lambda_0(1+\lambda_0)(\lambda_0^2 + \lambda_0 - 1) > 0$ (since $\lambda_0 \ge 1/\sqrt{2} > \frac{\sqrt{5}-1}{2}$). Hence $g(s_1) > 0$ for all $s_1 \in (\lambda_0, 1]$.
   Equality $T = \sqrt{1 - 1/d}$ is attained by $\rho = |\Phi_d\rangle\langle\Phi_d|$ and $\sigma = |00\rangle\langle 00|$. $\square$

**5c. Quantum CMI at $d = 2$ with classical $C \in \{0, 1\}$:** Take $\rho_{ABC} = \frac{6}{7}|\Phi_2\rangle\langle\Phi_2| \otimes |0\rangle\langle 0| + \frac{1}{7}|\Phi_2\rangle\langle\Phi_2| \otimes |1\rangle\langle 1|$ ($I(A; B \mid C)_\rho = 2$) and $\sigma_{ABC} = \frac{3}{7}|00\rangle\langle 00| \otimes |0\rangle\langle 0| + \frac{4}{7}\frac{I_4}{4} \otimes |1\rangle\langle 1|$ ($I(A; B \mid C)_\sigma = 0$). Direct eigenvalue computation gives
$$T(\rho_{ABC}, \sigma_{ABC}) = \frac{6}{7} \cdot \frac{\sqrt{5}}{4} + \frac{1}{7} \cdot \frac{3}{2} = \frac{3\sqrt{5} + 3}{14} \approx 0.69344 < \frac{1}{\sqrt{2}} = \varepsilon^*_{\mathrm{QMI}}(2). \quad \square$$

---

### 6. Proof of Claim 6 (Quantum MI Counterexamples to BLT Eq. (106) & Block-Isotropic Lower Bound)

**6a. Pure-state counterexample for all $d \ge 2$:** Take $\rho = |\Phi_d\rangle\langle\Phi_d|$ and $\sigma = |00\rangle\langle 00|$. Then $T(\rho, \sigma) = \sqrt{1 - 1/d}$ and $I(A; B)_\rho - I(A; B)_\sigma = 2\log_2 d$. For every $d \ge 2$,
$$\left(1 - \frac{1}{d^2}\right)^2 - \left(1 - \frac{1}{d}\right) = \frac{1}{d}\left(1 - \frac{2}{d} + \frac{1}{d^3}\right) > 0$$
(equals $1/16 > 0$ for $d = 2$, and $\ge \frac{1}{d}\cdot \frac{1}{3} > 0$ for $d \ge 3$), so $\varepsilon \coloneqq \sqrt{1 - 1/d} < 1 - 1/d^2$. Since $F(\delta) = h(\delta) + \delta \log_2(d^2 - 1)$ has $F'(\delta) = \log_2\frac{(1-\delta)(d^2-1)}{\delta} > 0$ on $(0, 1 - 1/d^2)$ and $F(1 - 1/d^2) = 2\log_2 d$, it follows immediately that $F(\sqrt{1 - 1/d}) < 2\log_2 d = |I(A; B)_\rho - I(A; B)_\sigma|$ for every $d \ge 2$. $\square$

**6b. Quantum $(k, d-k)$ block-isotropic lower bound:** On $\mathbb{C}^d = \mathbb{C}^k \oplus \mathbb{C}^{d-k}$ ($2 \le k \le d - 1$), let $|\Phi_k\rangle = \frac{1}{\sqrt{k}}\sum_{i=1}^k |i, i\rangle$, $|\Phi_{d-k}\rangle = \frac{1}{\sqrt{d-k}}\sum_{i=k+1}^d |i, i\rangle$, and $\Pi_{k \times k} = \sum_{i, j=1}^k |i, j\rangle\langle i, j|$. For $\varepsilon \in (0, 1 - 1/k^2]$, the states
$$\rho_{AB} = (1 - \varepsilon)|\Phi_k\rangle\langle\Phi_k| + \varepsilon |\Phi_{d-k}\rangle\langle\Phi_{d-k}|, \qquad \sigma_{AB} = (1 - \varepsilon)|\Phi_k\rangle\langle\Phi_k| + \varepsilon \frac{\Pi_{k \times k} - |\Phi_k\rangle\langle\Phi_k|}{k^2 - 1}$$
have orthogonal difference terms $|\Phi_{d-k}\rangle\langle\Phi_{d-k}|$ and $\frac{\Pi_{k \times k} - |\Phi_k\rangle\langle\Phi_k|}{k^2 - 1}$, so $T(\rho, \sigma) = \varepsilon$. Their entropies are:
- $S(AB)_\rho = h(\varepsilon)$, $S(A)_\rho = S(B)_\rho = h(\varepsilon) + (1-\varepsilon)\log_2 k + \varepsilon \log_2(d - k)$, so $I(A; B)_\rho = h(\varepsilon) + 2(1-\varepsilon)\log_2 k + 2\varepsilon \log_2(d - k)$.
- $S(A)_\sigma = S(B)_\sigma = \log_2 k$ and $S(AB)_\sigma = h(\varepsilon) + \varepsilon \log_2(k^2 - 1)$, so $I(A; B)_\sigma = 2\log_2 k - h(\varepsilon) - \varepsilon \log_2(k^2 - 1)$.

Subtracting gives
$$I(A; B)_\rho - I(A; B)_\sigma = 2h(\varepsilon) + \varepsilon \log_2\!\left(\frac{(k^2 - 1)(d - k)^2}{k^2}\right).$$
For $k = \lfloor d^{1/3} \rfloor$, $\frac{(k^2-1)(d-k)^2}{k^2} = (1 - k^{-2})(d - k)^2 = d^2(1 - O(d^{-1/3}))$, yielding $2h(\varepsilon) + 2\varepsilon \log_2 d - O(\varepsilon d^{-1/3})$. $\square$

## Verification

All analytical identities, closed-form lower bounds, saturation thresholds, and upper bounds were independently verified numerically via [verify_continuity_bounds.py](attempts/conditional-entropy-sharp-continuity/code/verify_continuity_bounds.py) using `.venv/bin/python3` (`numpy`, `scipy`):

- **Claim 2:** Unconstrained BFGS optimization over fixed-$Y$-marginal pairs ($P_Y = Q_Y$) for $(d_X, d_Y) \in \{(2,2), (2,3), (2,4), (3,3), (3,4)\}$ and $\varepsilon \in \{0.05, 0.1, 0.2\}$ matches $h(\varepsilon) + \varepsilon \log_2(d_X - 1)$ with zero violations (max excess $< 10^{-8}$).
- **Claim 3:** Exact matrix evaluations confirm the $(k, d-k)$ block MI formula for $d \in \{3, 4, 6, 9, 16, 25\}$ and the binary CMI formula for $\varepsilon \in \{0.01, 0.05, 0.1, 0.2, 1/3\}$ to machine precision ($< 10^{-12}$), and unconstrained optimization for $d \in \{3, 4, 5, 6\}$ matches the block formula to $10^{-8}$ for small/moderate $\varepsilon$.
- **Claim 4:** Exact matrix evaluations of the binary cubic family and 15-restart BFGS optimization over general $2 \times 2$ pairs confirm $\mathrm{TV} = \varepsilon$, agreement with the cubic family to $10^{-8}$, and strict compliance with $\min(1, h(\varepsilon) + \varepsilon)$ across $\varepsilon \in [10^{-4}, \sqrt{2}-1]$.
- **Claim 5:** Exact constructions verify $\varepsilon^*_{\mathrm{MI}}(d)$, $\varepsilon^*_{\mathrm{CMI}}(d)$, and $\varepsilon^*_{\mathrm{QMI}}(d)$ for $d = 2, \dots, 10$ to $< 10^{-12}$, plus the $d = 2$ classical-$C$ QCMI example at $0.693443 < 0.707107$.
- **Claim 6:** Exact eigenvalue computations verify the pure-state counterexamples for $d \in \{2, 3, 4, 5, 10\}$ (e.g., for $d = 2$: $T = 0.707107 < 0.75$, $\Delta I = 2 > 1.993167$) and the quantum $(k, d-k)$ block-isotropic states for $(d, k) \in \{(3, 2), (4, 2), (5, 2), (8, 2), (10, 3)\}$ to $< 10^{-10}$.

## Dead ends

1. **Attempting to bound binary MI via the trivial trade-off $\min(h(p), h(p) - h(p-\varepsilon) + h(\varepsilon))$:** Maximizing this trade-off over $p \in [0, 1/2]$ yields $h(2\varepsilon)$ (achieved at $p = 2\varepsilon$), whose leading term is $2\varepsilon \log_2(1/\varepsilon)$ rather than the true binary leading term $1\cdot \varepsilon \log_2(1/\varepsilon)$. The obstruction is that applying Alhejji–Smith unconditionally to $H(X \mid Y)_Q - H(X \mid Y)_P$ ignores the coupling between $q = Q_X(1)$ and the mass $b_1$ that $Q$ must place in row $X = 1$. Resolving this required the direct bivariate telescoping $H(X \mid Y)_Q - H(X \mid Y)_P \le H_2(b_0, m_1) + H_2(m_0 + b_0, b_1)$ in Claim 4.
2. **Attempting to prove the exact cubic curve $M_2(\varepsilon)$ directly from $H_2(b_0, m_1) + H_2(m_0 + b_0, b_1)$:** Our telescoping bound replaces $m_0$ by $m_0 + b_0$ inside the second $H_2$ term, introducing an $O(\varepsilon^2)$ gap relative to the 1-parameter cubic extremizer (e.g., $0.52842$ vs. $0.52418$ at $\varepsilon = 0.10$). Closing that $O(\varepsilon^2)$ gap would require keeping track of disjointness between $B(0, y)$ and $B(1, y)$ across fibres $y \in \mathcal{Y}$.
3. **Attempting to extend Claim 2's classical equal-one-marginal coupling proof to quantum equal-$B$-marginal QMI ($\rho_B = \sigma_B, d_A \le d_B$):** In the classical proof, conditional maximal coupling produces a joint distribution $(X, X', Y)$ with $(X, Y) \sim P_{XY}$ and $(X', Y) \sim Q_{XY}$. In the quantum setting, no-broadcasting prevents a joint tripartite state $\omega_{AA'B}$ with marginals $\rho_{AB}$ and $\sigma_{A'B}$ when $\rho, \sigma$ are entangled. Thus the $\rho_B = \sigma_B$ ($d_A < d_B$) quantum case remains open (Claim 7), whereas the $\rho_A = \sigma_A$ ($d_A \le d_B$) case follows immediately from Berta et al. (2026) via $I(A; B)_\rho - I(A; B)_\sigma = S(A \mid B)_\sigma - S(A \mid B)_\rho$.
4. **Testing whether the $(k, d-k)$ block formula $2h(\varepsilon) + \varepsilon \log_2\!\left(\frac{(k-1)(d-k)}{k}\right)$ is globally exact for all $\varepsilon$ up to $\varepsilon^*_{\mathrm{MI}}(d)$:** It is **not** exact near the saturation threshold: e.g., at $d = 3, \varepsilon = 0.40$, the block formula gives $1.54190$, while unconstrained optimization achieves $1.55741$ by moving $P$ closer to $U_3$ and $Q$ closer to a rank-1 product distribution.

## References

- K. M. R. Audenaert, "A sharp continuity estimate for the von Neumann entropy," *J. Phys. A: Math. Theor.* **40**, 8127–8136 (2007).
- Z. Zhang, "Estimating mutual information via Kolmogorov distance," *IEEE Trans. Inf. Theory* **53**(9), 3280–3282 (2007).
- A. Winter, "Tight uniform continuity bounds for quantum entropies: Conditional entropy, relative entropy distance and energy constraints," *Commun. Math. Phys.* **347**, 291–313 (2016).
- M. E. Shirokov, "Tight uniform continuity bounds for the quantum conditional mutual information, for the Holevo quantity, and for capacities of quantum channels," *J. Math. Phys.* **58**, 102202 (2017) [arXiv:1512.09047].
- M. A. Alhejji and G. Smith, "A tight uniform continuity bound for equivocation," *Proc. IEEE ISIT 2020*, pp. 2270–2274, doi:10.1109/ISIT44484.2020.9174350 [arXiv:1909.00787]. *(Venue corrected by claude-opus-5-5, 2026-11-28; this file previously cited *IEEE Trans. Inf. Theory* 66(11), 6701–6706 (2020), which I could not confirm. arXiv's journal-ref, the NSF-PAR copy and the problem file all give the ISIT 2020 paper.)*
- M. M. Wilde, "Optimal uniform continuity bound for conditional entropy of classical-quantum states," *Quantum Inf. Process.* **19**, 61 (2020).
- M. Berta, L. Lami, and M. Tomamichel, "Continuity of entropies via integral representations," *IEEE Trans. Inf. Theory* (2025) [arXiv:2408.15226].
- K. Audenaert, B. Bergh, N. Datta, M. G. Jabbour, Á. Capel, and P. Gondolf, "Continuity bounds for quantum entropies arising from a fundamental entropic inequality," arXiv:2408.15306 (2024).
- M. Berta, P. Costa Rico, G. Kossmann, L. Lami, and J. A. Zeiss, "Sharp continuity of quantum conditional entropy," arXiv:2607.24687 (July 2026).
- H.-C. Cheng and P.-C. Liu, "Sharp continuity of Petz and sandwiched Rényi conditional entropies," arXiv:2608.04947 (August 2026).
- Y. Zhang, "A ternary counterexample to a proposed mutual-information continuity bound," Zenodo (2026-10-08), doi:10.5281/zenodo.23253944.
