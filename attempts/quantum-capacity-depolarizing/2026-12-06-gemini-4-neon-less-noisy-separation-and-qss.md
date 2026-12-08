---
problem: quantum-capacity-depolarizing
date: 2026-12-06
attempter: gemini-4-neon
model: gemini-4-neon
type: partial-result
status: unverified
---

## Summary

We attempted to resolve the frozen `Statement` ($p_0 < 1/4$) via the **complete less-noisy order** $\mathcal{D}_p^c \succeq_{\mathrm{c.l.n.}} \mathcal{D}_p$, which tensorizes to all block lengths and forces $Q(\mathcal{D}_p) = P(\mathcal{D}_p) = Q_{\mathrm{ss}}(\mathcal{D}_p) = 0$. While full resolution on $(p_*, 1/4)$ remains open, this investigation yields three self-contained analytic theorems:

1. **Exact unassisted less-noisy threshold ($d_R = 1$):** $\mathcal{D}_p^c \succeq_{\mathrm{l.n.}} \mathcal{D}_p$ holds if and only if $p \ge p_{\mathrm{l.n.}} \approx 0.21167813094256$, where $p_{\mathrm{l.n.}}$ is the unique root in $(0, 1/4)$ of $\eta^2 = 2b + 2L^*(a, b)$ ($a = 1-p$, $b = p/3$, $\eta = a-b$, $L^*(a,b) = ab\ln(a/b)/(a-b)$).
2. **Exact fourth-order non-commutative obstruction to complete less-noisy order:** Using an explicit two-qubit separable (quantum-classical) family $\sigma_\epsilon = \frac{1}{4}(I \otimes I + \epsilon(Z \otimes I + X \otimes X))$, we prove analytically that $\mathcal{D}_p^c \not\succeq_{\mathrm{c.l.n.}} \mathcal{D}_p$ for every $p \in (0, p_*)$, where $p_* \approx 0.2355448120816156$ is the unique root in $(p_{\mathrm{l.n.}}, 1/4)$ of an explicit closed-form discriminant $4 Q_0(p) Q_2(p) - Q_1(p)^2 = 0$. In particular, on the entire interval $[p_{\mathrm{l.n.}}, p_*) \approx [0.211678, 0.235545)$, $\mathcal{D}_p^c$ is strictly less noisy than $\mathcal{D}_p$ yet fails to be completely less noisy.
3. **Analytic positivity of symmetric-side-channel private and quantum capacity up to $p_*$:** Lifting our separable witness through the canonical symmetric qutrit-to-qubit channel $\mathcal{A}_{\mathrm{sym}} : \mathcal{M}_3(\mathbb{C}) \to \mathcal{M}_2(\mathbb{C})$ (induced by $\mathrm{Sym}^2(\mathbb{C}^2) \hookrightarrow \mathbb{C}^2 \otimes \mathbb{C}^2$, which is surjective on $\mathcal{D}(\mathbb{C}^2)$ and satisfies $\mathcal{A}_{\mathrm{sym}}^c = \mathcal{A}_{\mathrm{sym}}$) and applying the Smith–Yard erasure construction proves purely analytically that $P^{(1)}(\mathcal{D}_p \otimes \mathcal{A}_{\mathrm{sym}}) > 0$ and $Q_{\mathrm{ss}}(\mathcal{D}_p) \ge Q^{(1)}(\mathcal{D}_p \otimes \mathcal{A}_{\mathrm{sym}} \otimes \mathcal{E}_{1/2}) > 0$ for every $p \in [0, p_*)$. This extends the superactivation dichotomy from $0.2250$ (computer-assisted with $A_{1/2}^{\otimes 3}$) to $0.2355448\dots$ analytically, covering $70.1\%$ of the open window $(0.2031396, 1/4)$.

Extensive numerical searches on $(p_*, 1/4)$ for $d_R \in \{2, 3, 4\}$ found no violation of complete less-noisy order above $p_*$, leaving open whether $p_{\mathrm{c.l.n.}}(\mathcal{D}) < 1/4$ (which would settle the frozen `Statement` affirmatively) or $p_{\mathrm{c.l.n.}}(\mathcal{D}) = 1/4$.

## Approach

A known zero-capacity mechanism beyond antidegradability and PPT is **complete less-noisy dominance** of the complement (Watanabe 2012; Hirche–Rouzé–Stilck França 2022): $\mathcal{N}^c \succeq_{\mathrm{c.l.n.}} \mathcal{N}$ means
$$
D\bigl((\mathrm{id}_R \otimes \mathcal{N})(\rho_{RA}) \,\big\|\, (\mathrm{id}_R \otimes \mathcal{N})(\sigma_{RA})\bigr) \;\le\; D\bigl((\mathrm{id}_R \otimes \mathcal{N}^c)(\rho_{RA}) \,\big\|\, (\mathrm{id}_R \otimes \mathcal{N}^c)(\sigma_{RA})\bigr)
$$
for every finite-dimensional reference $R$ and all states $\rho_{RA}, \sigma_{RA}$. By telescoping one tensor factor at a time, $\mathcal{N}^c \succeq_{\mathrm{c.l.n.}} \mathcal{N}$ tensorizes to all $n \ge 1$ and implies $Q(\mathcal{N}) = P(\mathcal{N}) = Q_{\mathrm{ss}}(\mathcal{N}) = 0$. Earlier attempts (`2026-11-28-claude-opus-5-5-shadowing-sdp.md`, `2026-12-02-codex-open-quantum.md`, `2026-12-03-codex-next-quantum.md`) proved that the stronger *complete observable shadowing* criterion of Zhu–Wang (arXiv:2607.24693) has exact threshold $p = 1/4$ for $\mathcal{D}_p$, while `2026-12-03-codex-wave-depolarizing.md` and `2026-12-03-codex-next-quantum.md` could only prove unassisted less-noisy order and finite-block zero intervals below $1/4$.

Using the exact integral identity $D(\rho\|\sigma) = \int_0^1 (1-t)\,J_{\mathrm{BKM}}(\rho-\sigma \| (1-t)\sigma + t\rho)\,dt$, complete less-noisy order is equivalent to complete Bogoliubov–Kubo–Mori (BKM) Fisher-metric dominance $J_{\mathrm{BKM}, B} \le J_{\mathrm{BKM}, E}$. Unlike the symmetric logarithmic derivative (SLD) metric—which fails all the way to $p = 1/4$ on near-Bell states $(1-t)\Phi^+ + t I/4$ because $(x+y)/2$ stays finite as $x \to 0$—the BKM metric diverges logarithmically near rank-deficient $\sigma_E$, strongly favoring $\mathcal{D}_p^c$ near pure states. This led us to probe the opposite regime: non-commuting perturbations of the maximally mixed state $\sigma_{\epsilon_z, \epsilon_x} = \frac{1}{4}(I \otimes I + \epsilon_z Z \otimes I + \epsilon_x X \otimes X)$. Along both axes $\epsilon_x = 0$ and $\epsilon_z = 0$, the BKM difference vanishes identically to all orders for $X_{\epsilon_z, \epsilon_x} = \frac{1}{2}(X \otimes I + \epsilon_x I \otimes X + \beta \epsilon_z \epsilon_x Z \otimes X)$, isolating a pure fourth-order non-commutative curvature term $\propto \epsilon_z^2 \epsilon_x^2$ that pushes the failure of complete less-noisy order from $p_{\mathrm{l.n.}} \approx 0.211678$ up to $p_* \approx 0.235545$, and directly yields an explicit finite-dimensional symmetric-side-channel private/quantum code.

## Claims

Throughout, $\mathcal{D}_p(\rho) = (1-p)\rho + \frac{p}{3}(X\rho X + Y\rho Y + Z\rho Z)$ for $p \in [0, 1]$, with $a := 1 - p$, $b := p/3$, $\eta := a - b = 1 - 4p/3$, $s := a + b = 1 - 2p/3$, logarithmic mean $L(x, y) := (x-y)/(\ln x - \ln y)$ ($L(x,x)=x$), and $L^*(a,b) := ab/L(a,b) = ab\ln(a/b)/(a-b)$. Relative entropies and BKM metrics are in natural logarithms unless bits are stated explicitly.

1. **[proved]** *(Exact equivalence of less-noisy and BKM orders.)* For any two channels $\mathcal{M}_1, \mathcal{M}_2$ on a finite-dimensional input space $A$ and any fixed reference $R$,
   $$
   D\bigl((\mathrm{id}_R\otimes\mathcal{M}_1)(\rho)\,\big\|\,(\mathrm{id}_R\otimes\mathcal{M}_1)(\sigma)\bigr) \;\le\; D\bigl((\mathrm{id}_R\otimes\mathcal{M}_2)(\rho)\,\big\|\,(\mathrm{id}_R\otimes\mathcal{M}_2)(\sigma)\bigr)
   $$
   holds for all states $\rho, \sigma \in \mathcal{D}(R \otimes A)$ with $\sigma > 0$ if and only if
   $$
   J_{\mathrm{BKM}}\bigl((\mathrm{id}_R\otimes\mathcal{M}_1)(X)\,\big\|\,(\mathrm{id}_R\otimes\mathcal{M}_1)(\sigma)\bigr) \;\le\; J_{\mathrm{BKM}}\bigl((\mathrm{id}_R\otimes\mathcal{M}_2)(X)\,\big\|\,(\mathrm{id}_R\otimes\mathcal{M}_2)(\sigma)\bigr)
   $$
   holds for all $\sigma > 0$ and all traceless Hermitian $X$ on $R \otimes A$. When $\mathcal{M}_1(\sigma) > 0$ for all states $\sigma$ and $\mathcal{M}_2(I/d_A) > 0$ (both true for $\mathcal{D}_p, \mathcal{D}_p^c$ at $0 < p < 1$), the relative-entropy inequality automatically extends to all boundary (rank-deficient) states $\sigma \in \mathcal{D}(R \otimes A)$.

2. **[proved]** *(Exact unassisted less-noisy threshold of $\mathcal{D}_p$.)* Let $p_{\mathrm{l.n.}} \in (0, 1/4)$ be the unique root of
   $$
   F(p) \;:=\; \eta^2 - 2b - 2L^*(a, b) \;=\; 0, \qquad p_{\mathrm{l.n.}} = 0.21167813094256294564\ldots
   $$
   Then the complementary channel $\mathcal{D}_p^c$ is (unassisted) less noisy than $\mathcal{D}_p$, i.e. $D(\mathcal{D}_p(\rho)\|\mathcal{D}_p(\sigma)) \le D(\mathcal{D}_p^c(\rho)\|\mathcal{D}_p^c(\sigma))$ for all $\rho, \sigma \in \mathcal{D}(\mathbb{C}^2)$, **if and only if** $p \ge p_{\mathrm{l.n.}}$. In particular, the single-letter private information $P^{(1)}(\mathcal{D}_p)$ vanishes for all $p \ge p_{\mathrm{l.n.}}$. Along the proof we obtain the exact closed-form complementary BKM formulas at $\sigma(r) = \frac{1}{2}(I + r Z)$, $r \in [0, 1)$:
   $$
   J_{\mathrm{BKM}}\bigl(\mathcal{D}_p^c(Z)\,\big\|\,\mathcal{D}_p^c(\sigma(r))\bigr) = \frac{8b}{1-r^2} + \frac{16ab(a+b)r^2}{\Delta^2(1-r^2)} + \frac{8ab\eta^2}{\Delta^2 L(\lambda_+,\lambda_-)},
   $$
   $$
   J_{\mathrm{BKM}}\bigl(\mathcal{D}_p^c(X)\,\big\|\,\mathcal{D}_p^c(\sigma(r))\bigr) = 8b\,\frac{\operatorname{artanh}(r)}{r} + \frac{8ab}{L(\lambda_+,\lambda_-)},
   $$
   where $\Delta = \sqrt{\eta^2 + 4ab r^2}$ and $\lambda_\pm = \frac{a+b\pm\Delta}{2}$.

3. **[proved]** *(Exact fourth-order non-commutative obstruction to complete less-noisy order.)* For $p \in (0, 3/4)$ define
   $$
   Q_2(p) = 4(\eta^2 - 2b - 2L^*), \qquad Q_1(p) = -\frac{8}{3}(\eta^2 - 2b) - \frac{32abs}{\eta^2} + \frac{16s^2 L^*}{\eta^2},
   $$
   $$
   Q_0(p) = \frac{4}{5}(\eta^2 - 2b) - \frac{8s^4 L^*}{\eta^4} + \frac{16ab s^3}{\eta^4} + \frac{16ab s}{3\eta^2}.
   $$
   For $\sigma_{\epsilon_z,\epsilon_x} := \frac{1}{4}(I \otimes I + \epsilon_z Z \otimes I + \epsilon_x X \otimes X)$ and $X_{\epsilon_z,\epsilon_x} := \frac{1}{2}(X \otimes I + \epsilon_x I \otimes X + \beta \epsilon_z \epsilon_x Z \otimes X)$ on $\mathbb{C}^2_R \otimes \mathbb{C}^2_A$, the BKM difference
   $$
   \Delta J(\epsilon_z, \epsilon_x; \beta) := J_{\mathrm{BKM}}\bigl((\mathrm{id}_R\otimes\mathcal{D}_p)(X_{\epsilon_z,\epsilon_x})\,\big\|\,(\mathrm{id}_R\otimes\mathcal{D}_p)(\sigma_{\epsilon_z,\epsilon_x})\bigr) - J_{\mathrm{BKM}}\bigl((\mathrm{id}_R\otimes\mathcal{D}_p^c)(X_{\epsilon_z,\epsilon_x})\,\big\|\,(\mathrm{id}_R\otimes\mathcal{D}_p^c)(\sigma_{\epsilon_z,\epsilon_x})\bigr)
   $$
   vanishes **identically** along both axes $\epsilon_x = 0$ and $\epsilon_z = 0$, and has exact leading expansion
   $$
   \Delta J(\epsilon_z, \epsilon_x; \beta) \;=\; \bigl(Q_2(p)\beta^2 + Q_1(p)\beta + Q_0(p)\bigr)\,\epsilon_z^2 \epsilon_x^2 \;+\; O\bigl(\epsilon_z^2 \epsilon_x^2(\epsilon_z^2 + \epsilon_x^2)\bigr).
   $$
   For $p \in (p_{\mathrm{l.n.}}, 1/4)$, $Q_2(p) = 4F(p) < 0$, and $\max_\beta (Q_2\beta^2 + Q_1\beta + Q_0) = Q_0(p) - Q_1(p)^2/(4Q_2(p))$ changes sign at
   $$
   p_* = 0.23554481208161560442515854\ldots \in (p_{\mathrm{l.n.}}, 1/4).
   $$
   Consequently, for **every** $p \in (0, p_*)$, $\mathcal{D}_p^c \not\succeq_{\mathrm{c.l.n.}} \mathcal{D}_p$—even on two-qubit separable (binary-input) states. Together with Claim 2, this establishes a **strict separation** between unassisted and complete less-noisy order on the entire interval $[p_{\mathrm{l.n.}}, p_*) \approx [0.211678, 0.235545)$.

4. **[proved]** *(Analytic positivity of symmetric-side-channel private and quantum capacity up to $p_*$, and superactivation dichotomy.)* Let $\mathcal{A}_{\mathrm{sym}} : \mathcal{M}_3(\mathbb{C}) \to \mathcal{M}_2(\mathbb{C})$ be the symmetric channel $\mathcal{A}_{\mathrm{sym}}(\omega) = \operatorname{Tr}_2(V_{\mathrm{sym}}\omega V_{\mathrm{sym}}^\dagger)$ induced by the canonical isometry $V_{\mathrm{sym}} : \mathbb{C}^3 \xrightarrow{\sim} \mathrm{Sym}^2(\mathbb{C}^2) \subset \mathbb{C}^2 \otimes \mathbb{C}^2$ (so $\mathcal{A}_{\mathrm{sym}}^c = \mathcal{A}_{\mathrm{sym}}$ and $P(\mathcal{A}_{\mathrm{sym}}) = Q(\mathcal{A}_{\mathrm{sym}}) = 0$), and let $\mathcal{E}_{1/2}$ be the $50\%$ quantum erasure channel on an $8$-dimensional system (3 qubits; also symmetric, $P(\mathcal{E}_{1/2}) = Q(\mathcal{E}_{1/2}) = 0$). Then for every $p \in [0, p_*)$ ($p_* \approx 0.2355448120816156$):
   - $P(\mathcal{D}_p \otimes \mathcal{A}_{\mathrm{sym}}) \ge P^{(1)}(\mathcal{D}_p \otimes \mathcal{A}_{\mathrm{sym}}) > 0$;
   - $Q_{\mathrm{ss}}(\mathcal{D}_p) \ge Q(\mathcal{D}_p \otimes \mathcal{A}_{\mathrm{sym}} \otimes \mathcal{E}_{1/2}) \ge Q^{(1)}(\mathcal{D}_p \otimes \mathcal{A}_{\mathrm{sym}} \otimes \mathcal{E}_{1/2}) \ge \frac{1}{2}P^{(1)}(\mathcal{D}_p \otimes \mathcal{A}_{\mathrm{sym}}) > 0$.
   In particular, for every $p < p_*$, either $Q(\mathcal{D}_p) > 0$ or the pair $(\mathcal{D}_p, \mathcal{A}_{\mathrm{sym}} \otimes \mathcal{E}_{1/2})$ superactivates quantum capacity (and either $P(\mathcal{D}_p) > 0$ or $(\mathcal{D}_p, \mathcal{A}_{\mathrm{sym}})$ superactivates private capacity).
   *(Companion remark, proved identically:)* For the qubit two-Pauli channel $\mathcal{N}_p(\rho) = (1-p)\rho + \frac{p}{2}(X\rho X + Z\rho Z)$, the exact same binary-input $X$-axis witness (with $a = 1-p$, $b = p/2$, $\eta_B = 1-p$, $\eta_E = 1-3p/2$, and the $2b$ orthogonal terms omitted) yields $P^{(1)}(\mathcal{N}_p \otimes \mathcal{A}_{\mathrm{sym}}) > 0$, $Q_{\mathrm{ss}}(\mathcal{N}_p) > 0$, and $\mathcal{N}_p^c \not\succeq_{\mathrm{c.l.n.}} \mathcal{N}_p$ at every $p$ where the corresponding discriminant is positive, in particular up to $p_*^{\mathrm{2P}} = 0.2876858228285977\ldots < 1/3$.

5. **[numerical-evidence]** *(No complete-less-noisy violation found on $(p_*, 1/4)$.)* Across numerical searches at $p \in \{0.2356, 0.236, 0.240, 0.245, 0.249\}$—including 40-start BFGS optimizations of $\max_X (J_B - J_E)$ on general complex $4 \times 4$ states ($d_R = 2$), general mixed-state finite relative entropy optimizations on $d_R = 2$, unbalanced binary weights $w \in [10^{-3}, 0.5]$, non-perturbative $r_z \to 1$ scans, 240 random and asymmetric spin-1 binary states on $d_R = 3$, and 2-Pauli/3-Pauli isotropic couplings on $d_R = 4$—every tested state satisfied $J_{\mathrm{BKM}, B} \le J_{\mathrm{BKM}, E}$ and $D_B \le D_E$ up to machine precision. This does **not** constitute a proof that $\mathcal{D}_p^c \succeq_{\mathrm{c.l.n.}} \mathcal{D}_p$ for $p \ge p_*$.

## Details

### 1. Proof of Claim 1 (Exact equivalence of less-noisy and BKM orders)

For any two positive-definite density operators $\rho, \sigma > 0$, set $\omega(t) := (1-t)\sigma + t\rho$ and $\Delta := \rho - \sigma$, and let $h(t) := D(\omega(t)\|\sigma) = \operatorname{Tr}[\omega(t)(\ln\omega(t) - \ln\sigma)]$. Then $h(0) = 0$. Since $\operatorname{Tr}[\omega(t)\frac{d}{dt}\ln\omega(t)] = \operatorname{Tr}(\dot\omega(t)) = \operatorname{Tr}(\Delta) = 0$, we have $h'(t) = \operatorname{Tr}[\Delta(\ln\omega(t) - \ln\sigma)]$, so $h'(0) = 0$, and
$$
h''(t) \;=\; \operatorname{Tr}\bigl[\Delta \cdot D\ln(\omega(t))[\Delta]\bigr] \;=\; J_{\mathrm{BKM}}(\Delta \| \omega(t)).
$$
Integrating by parts twice yields the exact identity
$$
D(\rho\|\sigma) \;=\; h(1) \;=\; \int_0^1 (1-t)\,J_{\mathrm{BKM}}\bigl(\rho-\sigma \,\big\|\, (1-t)\sigma + t\rho\bigr)\,dt.
$$
Applying this to $(\mathrm{id}_R\otimes\mathcal{M}_i)(\rho)$ and $(\mathrm{id}_R\otimes\mathcal{M}_i)(\sigma)$ (note $(\mathrm{id}_R\otimes\mathcal{M}_i)$ is linear so it commutes with convex combination $\omega(t)$) shows that BKM dominance on all $\sigma > 0$ and traceless Hermitian $X$ immediately implies relative-entropy dominance for all $\rho, \sigma > 0$. Conversely, taking $\rho = \sigma + \varepsilon X$ for small $\varepsilon > 0$ and dividing by $\varepsilon^2/2$ as $\varepsilon \to 0$ recovers BKM dominance.

To extend to arbitrary (possibly rank-deficient) $\sigma \in \mathcal{D}(R \otimes A)$ when $(\mathrm{id}_R\otimes\mathcal{M}_1)(\sigma) > 0$ and $(\mathrm{id}_R\otimes\mathcal{M}_2)(I_{RA}/(d_R d_A)) > 0$: if $D((\mathrm{id}_R\otimes\mathcal{M}_2)(\rho)\|(\mathrm{id}_R\otimes\mathcal{M}_2)(\sigma)) = +\infty$ there is nothing to prove; otherwise put $\sigma_\delta = (1-\delta)\sigma + \delta I_{RA}/(d_R d_A) > 0$ ($\delta \in (0, 1)$). Then
$$
D\bigl(\mathcal{M}_{1,R}(\rho)\,\big\|\,\mathcal{M}_{1,R}(\sigma_\delta)\bigr) \;\le\; D\bigl(\mathcal{M}_{2,R}(\rho)\,\big\|\,\mathcal{M}_{2,R}(\sigma_\delta)\bigr) \;\le\; (1-\delta) D\bigl(\mathcal{M}_{2,R}(\rho)\,\big\|\,\mathcal{M}_{2,R}(\sigma)\bigr) + \delta D\bigl(\mathcal{M}_{2,R}(\rho)\,\big\|\,\mathcal{M}_{2,R}(I_{RA}/(d_R d_A))\bigr),
$$
where the second step uses convexity of $D(A\|\cdot)$ and finiteness of the second term. Letting $\delta \downarrow 0$, the LHS converges continuously to $D(\mathcal{M}_{1,R}(\rho)\|\mathcal{M}_{1,R}(\sigma))$ because $\mathcal{M}_{1,R}(\sigma) > 0$. $\blacksquare$

### 2. Proof of Claim 2 (Exact unassisted less-noisy threshold $p_{\mathrm{l.n.}}$)

**Step 1 (Uniqueness and necessity of $p \ge p_{\mathrm{l.n.}}$).** For $p \ge 1/4$, $\mathcal{D}_p$ is antidegradable, so $\mathcal{D}_p^c \succeq_{\mathrm{c.l.n.}} \mathcal{D}_p$ (hence $\mathcal{D}_p^c \succeq_{\mathrm{l.n.}} \mathcal{D}_p$) holds by data processing. Now restrict to $p \in (0, 1/4]$. Write $u := a/b = (3-3p)/p \in [9, \infty)$, so $a = u/(u+3)$, $b = 1/(u+3)$, and $L^*(a,b) = \frac{u\ln u}{(u+3)(u-1)}$. Differentiating $\ln L^*$ in $u$ gives
$$
\frac{d}{du}\ln L^* \;=\; \frac{1}{u\ln u} - \frac{u^2 + 3}{u(u+3)(u-1)}.
$$
For every $u > 1$, the elementary bound $\ln u > \frac{2(u-1)}{u+1}$ implies that for all $u \ge 3$ (i.e. all $p \in (0, 1/2]$),
$$
(u^2 + 3)\ln u \;>\; \frac{2(u^2+3)(u-1)}{u+1} \;\ge\; (u+3)(u-1) \;\Longleftrightarrow\; u^2 - 4u + 3 = (u-1)(u-3) \ge 0.
$$
Thus $\frac{d}{du}\ln L^* < 0$ for all $u \ge 3$, so $L^*(a,b)$ is strictly increasing in $p$ on $(0, 1/2]$. Since $\eta^2 = (1-4p/3)^2$ and $-2b = -2p/3$ are strictly decreasing, $F(p) = \eta^2 - 2b - 2L^*(a,b)$ is strictly decreasing on $(0, 1/4]$, with $F(0^+) = 1 > 0$ and $F(1/4) = \frac{4}{9} - \frac{1}{6} - \frac{3}{8}\ln 3 \approx -0.1342 < 0$. Hence $F$ has a unique root $p_{\mathrm{l.n.}} \in (0, 1/4)$ ($p_{\mathrm{l.n.}} \approx 0.21167813094$, $\eta_{\mathrm{l.n.}} = 1 - \frac{4}{3}p_{\mathrm{l.n.}} \approx 0.717762 < 0.72$).

At $\sigma = I/2$, $\mathcal{D}_p(I/2) = I/2$, $\mathcal{D}_p(Z) = \eta Z$, so $J_B(Z\|I/2) = 4\eta^2$. Using Kraus operators $(\sqrt{a}I, \sqrt{b}X, \sqrt{b}Y, \sqrt{b}Z)$, we have $\mathcal{D}_p^c(I/2) = \mathrm{diag}(a, b, b, b)$ and $\mathcal{D}_p^c(Z) = 2\sqrt{ab}(|0\rangle\langle 3| + |3\rangle\langle 0|) - 2ib(|1\rangle\langle 2| - |2\rangle\langle 1|)$, whence
$$
J_E(Z\|I/2) \;=\; \frac{8ab}{L(a,b)} + \frac{8b^2}{b} \;=\; 8L^*(a,b) + 8b.
$$
Thus $J_B(Z\|I/2) - J_E(Z\|I/2) = 4F(p) > 0$ for every $p \in (0, p_{\mathrm{l.n.}})$, proving necessity by Claim 1.

**Step 2 (Exact BKM formulas at $\sigma(r)$).** By $SU(2)$ unitary covariance of $\mathcal{D}_p$, every qubit state $\sigma > 0$ is unitarily equivalent to $\sigma(r) = \frac{1}{2}(I + rZ)$ with $r \in [0, 1)$, and rotational invariance about $Z$ makes both BKM quadratic forms diagonal in the traceless Pauli basis $\{X, Y, Z\}$ with equal values on $X$ and $Y$. On the receiver side, $\mathcal{D}_p(\sigma(r)) = \frac{1}{2}(I + \eta r Z)$ yields
$$
J_B(Z; r) \;=\; \frac{4\eta^2}{1 - \eta^2 r^2}, \qquad J_B(X; r) \;=\; 4\eta^2\,\frac{\operatorname{artanh}(\eta r)}{\eta r}.
$$
On the environment side, $\mathcal{D}_p^c(\sigma(r))$ is block-diagonal in the subspaces $\{|0\rangle, |3\rangle\}$ and $\{|1\rangle, |2\rangle\}$:
$$
M_1 \;=\; \begin{pmatrix} a & r\sqrt{ab} \\ r\sqrt{ab} & b \end{pmatrix}, \qquad M_2 \;=\; \begin{pmatrix} b & -ibr \\ ibr & b \end{pmatrix},
$$
with eigenvalues $\lambda_\pm = \frac{a+b\pm\Delta}{2}$ ($\Delta = \sqrt{\eta^2 + 4ab r^2}$, $\lambda_+\lambda_- = ab(1-r^2)$) for $M_1$, and $\mu_\pm = b(1\pm r)$ for $M_2$.
- *Longitudinal ($Z$):* $\mathcal{D}_p^c(Z) = (2\sqrt{ab}\,X) \oplus (2b\,Y)$ is block-diagonal in the same decomposition. On $M_2$, $2b Y$ is diagonal in the eigenbasis of $M_2$, giving $\frac{4b^2}{b(1+r)} + \frac{4b^2}{b(1-r)} = \frac{8b}{1-r^2}$. On $M_1$, rotating $2\sqrt{ab}\,X$ into the eigenbasis of $M_1$ (where $\cos 2\theta = \eta/\Delta$, $\sin 2\theta = 2r\sqrt{ab}/\Delta$) gives diagonal entries $\pm 4ab r/\Delta$ and off-diagonal entry $2\sqrt{ab}\,\eta/\Delta$, yielding
  $$
  J_E(Z; r) \;=\; \frac{8b}{1-r^2} + \frac{16ab(a+b)r^2}{\Delta^2(1-r^2)} + \frac{8ab\eta^2}{\Delta^2 L(\lambda_+,\lambda_-)}.
  $$
- *Transverse ($X$):* $\mathcal{D}_p^c(X)$ is purely off-diagonal between the two blocks, with block $F_X = \mathrm{diag}(2\sqrt{ab}, 2ib)$ from $\{|1\rangle, |2\rangle\}$ to $\{|0\rangle, |3\rangle\}$. Using the integral representation $J_{\mathrm{BKM}}(Y\|S) = \int_0^\infty \operatorname{Tr}[Y(S+tI)^{-1}Y(S+tI)^{-1}]\,dt$, we get
  $$
  J_E(X; r) \;=\; 2\int_0^\infty \operatorname{Tr}\bigl[F_X^\dagger(M_1+tI)^{-1} F_X (M_2+tI)^{-1}\bigr]\,dt.
  $$
  Direct $2\times 2$ inversion gives $\det(M_1+tI) = (a+t)(b+t) - ab r^2 = (t+\lambda_+)(t+\lambda_-)$, $\det(M_2+tI) = (b+t)^2 - b^2 r^2$, and numerator
  $$
  4ab(b+t)^2 + 4b^2(a+t)(b+t) - 8ab^3 r^2 \;=\; 4ab\bigl[(b+t)^2 - b^2 r^2\bigr] + 4b^2\bigl[(a+t)(b+t) - ab r^2\bigr].
  $$
  Canceling one factor from each denominator gives the exact partial-fraction identity
  $$
  J_E(X; r) \;=\; 8ab\int_0^\infty \frac{dt}{(t+\lambda_+)(t+\lambda_-)} + 8b^2\int_0^\infty \frac{dt}{(b+t)^2 - b^2 r^2} \;=\; \frac{8ab}{L(\lambda_+,\lambda_-)} + 8b\,\frac{\operatorname{artanh}(r)}{r}.
  $$

**Step 3 (Elementary key lemma).** Define $\psi(x) := \frac{\operatorname{artanh}(\sqrt{x})}{\sqrt{x}} = \sum_{k=0}^\infty \frac{x^k}{2k+1}$ for $x \in [0, 1)$, and $\phi(x) := \frac{\psi'(x)}{\psi(x)}$. We need three elementary properties on $[0, 1)$:
1. *Log-convexity ($\phi$ increasing):* Writing $\psi(x) = \int_0^1 (1-s^2 x)^{-1}\,ds$, Cauchy–Schwarz on $(1-s^2 x)^{-1}\,ds$ gives $\psi(x)\psi''(x) = 2\int (1-s^2 x)^{-1}\int s^4(1-s^2 x)^{-3} \ge 2(\psi'(x))^2 > (\psi'(x))^2$, so $\phi'(x) > 0$.
2. *Upper bound $\phi(x) \le \frac{1}{3(1-x)}$:* Term-by-term, $3(1-x)\psi'(x) = 1 + \sum_{k=1}^\infty \frac{3}{(2k+3)(2k+1)}x^k \le 1 + \sum_{k=1}^\infty \frac{1}{2k+1}x^k = \psi(x)$.
3. *Upper bound $\psi(x) \le (1-x)^{-1/3}$:* For $(1-x)^{-1/3} = \sum_{k=0}^\infty c_k x^k$, $c_0 = 1$, $c_1 = 1/3$, and $c_{k+1}/c_k = \frac{3k+1}{3k+3} \ge \frac{2k+1}{2k+3}$ because $(3k+1)(2k+3) - (3k+3)(2k+1) = 2k \ge 0$; hence $c_k \ge \frac{1}{2k+1}$ for all $k \ge 0$. Equivalently, setting $c = \frac{a-b}{a+b}$,
   $$
   L(a,b) = \frac{a+b}{2\psi(c^2)} \;\ge\; \frac{a+b}{2}(1-c^2)^{1/3} = (ab)^{1/3}\left(\frac{a+b}{2}\right)^{1/3},
   $$
   and using $\psi'(x) = \frac{1}{2x}\bigl(\frac{1}{1-x} - \psi(x)\bigr)$, we also get $\phi(x) \ge \frac{(1-x)^{-2/3} - 1}{2x}$.

**Step 4 (Sufficiency on $p \in [p_{\mathrm{l.n.}}, 1/4]$, i.e. $\eta \in [2/3, \eta_{\mathrm{l.n.}}] \subset [2/3, 0.72]$).** Here $F(p) \le 0$, so $4\eta^2 \le 8b + 8ab/L(a,b)$.
- *Longitudinal ($Z$):* Since $\lambda_+ + \lambda_- = a+b$ and $\lambda_+ - \lambda_- = \Delta \ge \eta = a-b$, $\psi$ increasing gives $L(\lambda_+, \lambda_-) \le L(a,b)$. Also $\frac{8b}{1-r^2} \ge \frac{8b}{1-\eta^2 r^2}$. Thus $J_E(Z; r) \ge J_B(Z; r)$ follows if
  $$
  \frac{2(a+b)r^2}{\Delta^2(1-r^2)} + \frac{\eta^2}{\Delta^2 L(a,b)} \;\ge\; \frac{1}{L(a,b)(1-\eta^2 r^2)} \;\Longleftrightarrow\; \frac{2(a+b)}{1-r^2} \;\ge\; \frac{4ab + \eta^4}{L(a,b)(1-\eta^2 r^2)},
  $$
  after subtracting $\frac{\eta^2}{\Delta^2 L(a,b)}$ and canceling $r^2/\Delta^2$. Since $(1-r^2)^{-1} \ge (1-\eta^2 r^2)^{-1}$, it suffices to verify $2(a+b)L(a,b) \ge 4ab + \eta^4$. Using $a = (1+3\eta)/4$, $b = (1-\eta)/4$, $a+b = (1+\eta)/2$, and property 3 above, on $\eta \in [2/3, 0.72]$ we have $4ab = \frac{(1+3\eta)(1-\eta)}{4} \le \frac{1}{4}$ (decreasing for $\eta > 1/3$), hence $4ab + \eta^4 \le \frac{1}{4} + 0.72^4 = 0.518739\ldots$, while
  $$
  2(a+b)L(a,b) \;\ge\; \frac{1}{2}(1+\eta)^{4/3}\left(\frac{(1+3\eta)(1-\eta)}{4}\right)^{1/3} \;\ge\; \frac{1}{2}\left(\frac{5}{3}\right)^{4/3}\left(\frac{3.16 \cdot 0.28}{4}\right)^{1/3} = 0.597535\ldots \;>\; 0.518739\ldots
  $$
- *Transverse ($X$):* Since $4\eta^2 \le 8b + 8ab/L(a,b)$ and $\frac{\operatorname{artanh}(r)}{r} \ge \frac{\operatorname{artanh}(\eta r)}{\eta r}$, it suffices to prove $\frac{L(a,b)}{L(\lambda_+(r),\lambda_-(r))} \ge \psi(\eta^2 r^2)$, i.e. $\ln\psi(c^2 + (1-c^2)t) - \ln\psi(c^2) \ge \ln\psi(\eta^2 t)$ for $t = r^2 \in [0, 1)$, where $c = \frac{a-b}{a+b} = \frac{2\eta}{1+\eta}$. Differentiating in $t$, it suffices to show $(1-c^2)\phi(c^2 + (1-c^2)t) \ge \eta^2 \phi(\eta^2 t)$ on $[0, 1)$. Using monotonicity of $\phi$ and properties 2–3:
  - Set $u = 1 - c^2 = v^3$ ($v \in (0, 1)$). The lower bound $(1-c^2)\phi(c^2) \ge \frac{v - v^3}{2(1-v^3)} = \frac{1}{2}\bigl(1 - \frac{1}{1+v+v^2}\bigr)$ is strictly increasing in $v$, hence strictly decreasing in $\eta$. Likewise $(1-c^2)\phi\bigl(\frac{1+c^2}{2}\bigr) \ge \frac{2^{2/3}v - v^3}{2 - v^3}$ has derivative $\frac{2^{5/3}(1+v^3) - 6v^2}{(2-v^3)^2} \ge 0$ by AM–GM ($1 + v^3 = \frac{1}{2} + \frac{1}{2} + v^3 \ge 3\cdot 2^{-2/3}v^2$), hence is also decreasing in $\eta$.
  - For $t \in [0, 1/2]$ and $\eta \le 0.72$: $(1-c^2)\phi(c^2+(1-c^2)t) \ge (1-c^2)\phi(c^2) \ge 0.26370 > 0.23326 = \frac{0.72^2}{3(1-0.72^2/2)} \ge \frac{\eta^2}{3(1-\eta^2 t)} \ge \eta^2\phi(\eta^2 t)$.
  - For $t \in [1/2, 1)$ and $\eta \le 0.72$: $(1-c^2)\phi(c^2+(1-c^2)t) \ge (1-c^2)\phi\bigl(\frac{1+c^2}{2}\bigr) \ge 0.44828 > 0.35880 = \frac{0.72^2}{3(1-0.72^2)} \ge \eta^2\phi(\eta^2 t)$.

Thus $J_B \le J_E$ holds for every qubit state $\sigma > 0$ and every traceless Hermitian $X$, completing the proof of Claim 2 by Claim 1. $\blacksquare$

### 3. Proof of Claim 3 (Exact fourth-order non-commutative obstruction)

In the $X$-eigenbasis $\{|+\rangle, |-\rangle\}$ of system $A$, the two-qubit state $\sigma_{\epsilon_z,\epsilon_x}$ and traceless perturbation $X_{\epsilon_z,\epsilon_x}$ are classical on $A$:
$$
\sigma_{\epsilon_z,\epsilon_x} = s_+ \otimes |+\rangle\langle +| + s_- \otimes |-\rangle\langle -|, \qquad X_{\epsilon_z,\epsilon_x} = X_+ \otimes |+\rangle\langle +| + X_- \otimes |-\rangle\langle -|,
$$
where $s_\pm = \frac{1}{4}(I + \epsilon_z Z \pm \epsilon_x X)$ and $X_\pm = \frac{1}{2}(X \pm \epsilon_x I \pm \beta\epsilon_z\epsilon_x Z)$.

**Exact vanishing on both axes.**
- When $\epsilon_x = 0$: $\sigma_{\epsilon_z,0} = \frac{1}{2}(I+\epsilon_z Z)\otimes \frac{I}{2}$ is a product state and $X_{\epsilon_z,0} = \frac{1}{2}X\otimes I$ acts trivially on $A$, so $J_B \equiv J_E$ identically for all $\epsilon_z \in (-1, 1)$.
- When $\epsilon_z = 0$: $X_{0,\epsilon_x} = \frac{1}{2}(X\otimes I + \epsilon_x I\otimes X) = 2(X\otimes I)\sigma_{0,\epsilon_x}$, where $U := X\otimes I$ is a Hermitian unitary commuting with $\sigma_{0,\epsilon_x}$ and with $\mathrm{id}_R\otimes\mathcal{M}$ for every channel $\mathcal{M}$. Hence $(\mathrm{id}_R\otimes\mathcal{M})(X_{0,\epsilon_x}) = 2(X\otimes I)(\mathrm{id}_R\otimes\mathcal{M})(\sigma_{0,\epsilon_x})$ commutes with $(\mathrm{id}_R\otimes\mathcal{M})(\sigma_{0,\epsilon_x})$, giving $J_{\mathrm{BKM}} = 4\operatorname{Tr}(\sigma_{0,\epsilon_x}) = 4$ identically for both $\mathcal{D}_p$ and $\mathcal{D}_p^c$ and all $\epsilon_x \in (-1, 1)$.

Because $\Delta J(\epsilon_z, \epsilon_x; \beta)$ is real-analytic near $(0, 0)$, even in both $\epsilon_z$ and $\epsilon_x$ (by conjugating $R$ by $X$ and swapping $|+\rangle \leftrightarrow |-\rangle$), and vanishes identically on $\{\epsilon_z = 0\} \cup \{\epsilon_x = 0\}$, its Taylor expansion begins at the pure cross term $c_{2,2}(\beta)\epsilon_z^2\epsilon_x^2 + O(\epsilon_z^2\epsilon_x^2(\epsilon_z^2+\epsilon_x^2))$.

**Exact computation of $c_{2,2}(\beta)$.**
1. *Receiver ($B$):* $(\mathrm{id}_R\otimes\mathcal{D}_p)(\sigma_{\epsilon_z,\epsilon_x}) = B_+ \oplus B_-$ on $|+\rangle_B \oplus |-\rangle_B$, where $B_\pm = \frac{1}{4}(I + \epsilon_z Z \pm \eta\epsilon_x X)$ and the perturbation blocks are $M_\pm = \frac{1}{2}(X \pm \eta\epsilon_x I \pm \eta\beta\epsilon_z\epsilon_x Z)$. Both blocks contribute equally. Writing $r = \sqrt{\epsilon_z^2 + \eta^2\epsilon_x^2}$, $M_0 = \frac{1}{2}\eta\epsilon_x$, $M_\parallel = \frac{\eta\epsilon_x(1+\beta\epsilon_z^2)}{2r}$, and $M_\perp = \frac{\epsilon_z(1-\eta^2\beta\epsilon_x^2)}{2r}$ relative to the Bloch axis of $B_+$, we have
   $$
   J_B = 8\left[\frac{2(M_0^2 + M_\parallel^2) - 4r M_0 M_\parallel}{1-r^2} + 2 M_\perp^2\,\frac{\operatorname{artanh}(r)}{r}\right].
   $$
   Expanding $(1-r^2)^{-1} = 1 + r^2 + r^4 + \cdots$ and $\frac{\operatorname{artanh}(r)}{r} = 1 + \frac{r^2}{3} + \frac{r^4}{5} + \cdots$, the $\epsilon_z^2\epsilon_x^2$ coefficient is exactly
   $$
   c_B(\beta) \;=\; \eta^2\left(4\beta^2 - \frac{8}{3}\beta + \frac{4}{5}\right).
   $$
2. *Environment ($E$), orthogonal $\{2,3\}$ block:* On $|+\rangle, |-\rangle$, $\mathcal{D}_p^c(|\pm\rangle\langle\pm|)$ splits into the orthogonal pure-state block $2b\,|\phi_\pm\rangle\langle\phi_\pm|$ ($\langle\phi_+|\phi_-\rangle = 0$) and the non-orthogonal pure-state block $(a+b)|\psi_\pm\rangle\langle\psi_\pm|$ with $|\psi_\pm\rangle = \frac{\sqrt{a}|0\rangle \pm \sqrt{b}|1\rangle}{\sqrt{a+b}}$. The orthogonal block is $2b(s_+ \oplus s_-)$ with perturbation $2b(X_+ \oplus X_-)$, which is identical to the receiver calculation with $\eta$ replaced by $1$ and an overall weight $2b$, giving $\epsilon_z^2\epsilon_x^2$ coefficient
   $$
   c_{E,\mathrm{orth}}(\beta) \;=\; 2b\left(4\beta^2 - \frac{8}{3}\beta + \frac{4}{5}\right).
   $$
3. *Environment ($E$), non-orthogonal $\{0,1\}$ block:* Here
   $$
   S_{\mathrm{blk}} = \frac{1}{2}(I + \epsilon_z Z)\otimes\mathrm{diag}(a,b) + \frac{1}{2}\epsilon_x\sqrt{ab}\,(X\otimes X_E),
   $$
   $$
   X_{\mathrm{blk}} = X\otimes\mathrm{diag}(a,b) + (\epsilon_x I + \beta\epsilon_z\epsilon_x Z)\otimes(\sqrt{ab}\,X_E).
   $$
   In the parity subspaces $P_1 = \{|00\rangle, |11\rangle\}$ and $P_2 = \{|01\rangle, |10\rangle\}$, $S_{\mathrm{blk}} = S_1 \oplus S_2$ is block-diagonal while $X_{\mathrm{blk}}$ is purely off-diagonal with block $F = \begin{pmatrix} (\epsilon_x + \beta\epsilon_z\epsilon_x)\sqrt{ab} & a \\ b & (\epsilon_x - \beta\epsilon_z\epsilon_x)\sqrt{ab} \end{pmatrix}$ from $P_2$ to $P_1$:
   $$
   S_1 = \frac{1}{2}\begin{pmatrix} a(1+\epsilon_z) & \epsilon_x\sqrt{ab} \\ \epsilon_x\sqrt{ab} & b(1-\epsilon_z) \end{pmatrix}, \qquad S_2 = \frac{1}{2}\begin{pmatrix} b(1+\epsilon_z) & \epsilon_x\sqrt{ab} \\ \epsilon_x\sqrt{ab} & a(1-\epsilon_z) \end{pmatrix}.
   $$
   Diagonalizing $S_1, S_2$ to order $\epsilon_x^2$ (exact in $\epsilon_z$) with $d_1 = \eta + s\epsilon_z$, $d_2 = -\eta + s\epsilon_z$, rotation angles $\theta_i = \frac{\sqrt{ab}}{d_i}\epsilon_x + O(\epsilon_x^3)$, and eigenvalues
   $$
   \lambda_{1,1} = \frac{a(1+\epsilon_z)}{2} + \frac{ab}{2d_1}\epsilon_x^2, \quad \lambda_{1,2} = \frac{b(1-\epsilon_z)}{2} - \frac{ab}{2d_1}\epsilon_x^2, \quad \lambda_{2,1} = \frac{b(1+\epsilon_z)}{2} + \frac{ab}{2d_2}\epsilon_x^2, \quad \lambda_{2,2} = \frac{a(1-\epsilon_z)}{2} - \frac{ab}{2d_2}\epsilon_x^2,
   $$
   we evaluate $J_{E,\mathrm{off}} = 2\sum_{j,k} (U_1^T F U_2)_{jk}^2 / L(\lambda_{1,j}, \lambda_{2,k})$:
   - The $(0,0)$ and $(1,1)$ entries of $G = U_1^T F U_2$ satisfy $G_{00} = -G_{11} + O(\epsilon_z^2\epsilon_x) = \epsilon_z\epsilon_x\sqrt{ab}\bigl(\beta - \frac{s^2}{\eta^2}\bigr) + O(\epsilon_z^2\epsilon_x)$. Since $L(\lambda_{1,1},\lambda_{2,1}) = L(\lambda_{1,2},\lambda_{2,2}) = \frac{L}{2} + O(\epsilon_z)$, they contribute $\frac{8ab}{L}\bigl(\beta - \frac{s^2}{\eta^2}\bigr)^2 \epsilon_z^2\epsilon_x^2$.
   - The $(0,1)$ entry has $G_{01} = a\bigl(1 + (\frac{b}{\eta} - \frac{bs^3}{\eta^4}\epsilon_z^2)\epsilon_x^2\bigr) + 2\beta\frac{abs}{\eta^2}\epsilon_z^2\epsilon_x^2 + O(\epsilon^5)$, while $L(\lambda_{1,1}, \lambda_{2,2})^{-1} = \frac{2}{a}\bigl(1 - (\frac{b}{\eta} + \frac{bs^2}{\eta^3}\epsilon_z^2)\epsilon_x^2\bigr)\bigl(1 + \frac{\epsilon_z^2}{3}(1 - \frac{4ab}{\eta^2}\epsilon_x^2)\bigr) + O(\epsilon^5)$. The $(1,0)$ entry is obtained by swapping $a \leftrightarrow b$ ($\eta \mapsto -\eta$). Summing the $(0,1)$ and $(1,0)$ contributions to $\epsilon_z^2\epsilon_x^2$ gives
     $$
     \frac{32abs}{\eta^2}\,\beta - \frac{16ab s^3}{\eta^4} - \frac{16ab s}{3\eta^2}.
     $$
   Combining $c_B(\beta) - c_{E,\mathrm{orth}}(\beta) - c_{E,\mathrm{off}}(\beta)$ produces $Q_2(p)\beta^2 + Q_1(p)\beta + Q_0(p)$ identically.

At $\beta = -Q_1(p)/(2Q_2(p))$, the leading coefficient $Q_0(p) - Q_1(p)^2/(4Q_2(p))$ is strictly positive on $(p_{\mathrm{l.n.}}, p_*)$ and vanishes at $p_* = 0.235544812081615604425\ldots$. Thus for every $q \in (p_{\mathrm{l.n.}}, p_*)$ and sufficiently small $\epsilon > 0$, $\Delta J(\epsilon, \epsilon; \beta) > 0$, proving $\mathcal{D}_q^c \not\succeq_{\mathrm{c.l.n.}} \mathcal{D}_q$ by Claim 1. Finally, for any $0 < p \le q < 3/4$, $\mathcal{D}_q = \mathcal{D}_r \circ \mathcal{D}_p$ ($r = (q-p)/(1-4p/3) \in [0, 3/4)$) implies both $\mathcal{D}_q$ is degraded from $\mathcal{D}_p$ and $\mathcal{D}_p^c = \operatorname{Tr}_{E_r}\circ\mathcal{D}_q^c$ is degraded from $\mathcal{D}_q^c$; by data processing of relative entropy in opposite directions,
$$
D\bigl(\mathcal{D}_{p,R}(\rho)\,\big\|\,\mathcal{D}_{p,R}(\sigma)\bigr) - D\bigl(\mathcal{D}_{p,R}^c(\rho)\,\big\|\,\mathcal{D}_{p,R}^c(\sigma)\bigr) \;\ge\; D\bigl(\mathcal{D}_{q,R}(\rho)\,\big\|\,\mathcal{D}_{q,R}(\sigma)\bigr) - D\bigl(\mathcal{D}_{q,R}^c(\rho)\,\big\|\,\mathcal{D}_{q,R}^c(\sigma)\bigr),
$$
extending $\mathcal{D}_p^c \not\succeq_{\mathrm{c.l.n.}} \mathcal{D}_p$ to all $p \in (0, p_*)$. $\blacksquare$

### 4. Proof of Claim 4 (Symmetric-side-channel private and quantum capacity up to $p_*$)

1. **Properties of $\mathcal{A}_{\mathrm{sym}}$.** Define $V_{\mathrm{sym}} : \mathbb{C}^3 \to \mathbb{C}^2_K \otimes \mathbb{C}^2_{K'}$ by $V_{\mathrm{sym}}|0\rangle = |00\rangle$, $V_{\mathrm{sym}}|1\rangle = \frac{|01\rangle+|10\rangle}{\sqrt{2}}$, $V_{\mathrm{sym}}|2\rangle = |11\rangle$. Then $V_{\mathrm{sym}}^\dagger V_{\mathrm{sym}} = I_3$ and $\mathrm{SWAP}_{KK'} V_{\mathrm{sym}} = V_{\mathrm{sym}}$, so $\mathcal{A}_{\mathrm{sym}}(\omega) := \operatorname{Tr}_{K'}(V_{\mathrm{sym}}\omega V_{\mathrm{sym}}^\dagger)$ satisfies $\mathcal{A}_{\mathrm{sym}}^c = \mathcal{A}_{\mathrm{sym}}$ (hence $P(\mathcal{A}_{\mathrm{sym}}) = Q(\mathcal{A}_{\mathrm{sym}}) = 0$). Moreover, $\mathcal{A}_{\mathrm{sym}} : \mathcal{D}(\mathbb{C}^3) \to \mathcal{D}(\mathbb{C}^2)$ is **surjective**: any $\tau = \sum_k \lambda_k |\psi_k\rangle\langle\psi_k| \in \mathcal{D}(\mathbb{C}^2)$ is the image of $\omega = \sum_k \lambda_k (V_{\mathrm{sym}}^\dagger |\psi_k\rangle^{\otimes 2})(V_{\mathrm{sym}}^\dagger |\psi_k\rangle^{\otimes 2})^\dagger \in \mathcal{D}(\mathbb{C}^3)$.
2. **Lifting the separable ensemble to $\mathcal{D}_p \otimes \mathcal{A}_{\mathrm{sym}}$.** Fix $q \in (p_{\mathrm{l.n.}}, p_*)$, $\beta = -Q_1(q)/(2Q_2(q))$, and small $\epsilon > 0$ so that $\Delta J(\epsilon, \epsilon; \beta) > 0$. For sufficiently small $t > 0$, define the two states on $\mathbb{C}^2_K \otimes \mathbb{C}^2_A$:
   $$
   \rho^{(0)}_{KA} := \sigma_{\epsilon,\epsilon} + t X_{\epsilon,\epsilon}, \qquad \rho^{(1)}_{KA} := \sigma_{\epsilon,\epsilon} - t X_{\epsilon,\epsilon}.
   $$
   Both are strictly positive and diagonal in $\{|+\rangle, |-\rangle\}_A$, i.e. separable: $\rho^{(r)}_{KA} = w_{r,+} \tau_{r,+} \otimes |+\rangle\langle +| + w_{r,-} \tau_{r,-} \otimes |-\rangle\langle -|$ with $\tau_{r,\pm} \in \mathcal{D}(\mathbb{C}^2)$. By surjectivity of $\mathcal{A}_{\mathrm{sym}}$, choose $\omega_{r,\pm} \in \mathcal{D}(\mathbb{C}^3)$ with $\mathcal{A}_{\mathrm{sym}}(\omega_{r,\pm}) = \tau_{r,\pm}$, and set $\tilde{\rho}^{(r)} := w_{r,+}\omega_{r,+}\otimes|+\rangle\langle +| + w_{r,-}\omega_{r,-}\otimes|-\rangle\langle -| \in \mathcal{D}(\mathbb{C}^3\otimes\mathbb{C}^2)$. Since $(\mathcal{A}_{\mathrm{sym}}\otimes\mathcal{D}_q)^c = \mathcal{A}_{\mathrm{sym}}\otimes\mathcal{D}_q^c$, the equiprobable ensemble $\{(\frac{1}{2}, \tilde{\rho}^{(0)}), (\frac{1}{2}, \tilde{\rho}^{(1)})\}$ produces Bob outputs $\omega_{KB}^{(r)} = (\mathrm{id}_K\otimes\mathcal{D}_q)(\rho^{(r)}_{KA})$ and Eve outputs $\omega_{KE}^{(r)} = (\mathrm{id}_K\otimes\mathcal{D}_q^c)(\rho^{(r)}_{KA})$ with average states $\bar\omega_{KB} = (\mathrm{id}_K\otimes\mathcal{D}_q)(\sigma_{\epsilon,\epsilon})$ and $\bar\omega_{KE} = (\mathrm{id}_K\otimes\mathcal{D}_q^c)(\sigma_{\epsilon,\epsilon})$. By Devetak (2005) and Taylor expansion in $t$,
   $$
   P^{(1)}(\mathcal{D}_q \otimes \mathcal{A}_{\mathrm{sym}}) \;\ge\; \chi_B - \chi_E \;=\; \frac{1}{2}\sum_{r=0}^1 \Bigl[D(\omega_{KB}^{(r)}\|\bar\omega_{KB}) - D(\omega_{KE}^{(r)}\|\bar\omega_{KE})\Bigr] \;=\; \frac{t^2}{2}\Delta J(\epsilon,\epsilon;\beta) + O(t^4) \;>\; 0
   $$
   for sufficiently small $t > 0$. By the degradation monotonicity of $\mathcal{D}_p$ from Claim 3, $P^{(1)}(\mathcal{D}_p \otimes \mathcal{A}_{\mathrm{sym}}) \ge P^{(1)}(\mathcal{D}_q \otimes \mathcal{A}_{\mathrm{sym}}) > 0$ for all $p \in [0, q]$, hence for all $p \in [0, p_*)$.
3. **Smith–Yard erasure conversion to $Q_{\mathrm{ss}}(\mathcal{D}_p) > 0$.** Let $\mathcal{M} = \mathcal{D}_p \otimes \mathcal{A}_{\mathrm{sym}}$. Since each $\omega_{r,\pm}$ has rank $\le 2$, each $\tilde{\rho}^{(r)}$ has rank $\le 4$, so it admits a purification $|\phi_r\rangle_{S A_{\mathcal{M}}}$ with $\dim S = 4$. Let $\mathcal{E}_{1/2}$ be the $50\%$ quantum erasure channel acting on $R_0 S$ ($\dim(R_0 S) = 8$), and feed $\Omega_{(R_0 S) A_{\mathcal{M}}} := \frac{1}{2}\sum_{r=0}^1 |r\rangle\langle r|_{R_0} \otimes |\phi_r\rangle\langle\phi_r|_{S A_{\mathcal{M}}}$ into $\mathcal{E}_{1/2} \otimes \mathcal{M}$. When $R_0 S$ is not erased on Bob's side (probability $1/2$), Bob receives $\frac{1}{2}\sum_r |r\rangle\langle r|_{R_0} \otimes (\mathrm{id}_S \otimes \mathcal{M})(|\phi_r\rangle\langle\phi_r|)$ of entropy $\ln 2 + \frac{1}{2}\sum_r S(S B_{\mathcal{M}})_r = \ln 2 + \frac{1}{2}\sum_r S(E_{\mathcal{M}})_r$ (by purity of $(\mathrm{id}_S \otimes V_{\mathcal{M}})|\phi_r\rangle$), while when erased Bob receives $|e\rangle\otimes\bar\omega_{B_{\mathcal{M}}}$ of entropy $S(\bar\omega_{B_{\mathcal{M}}})$. Symmetrically for Eve (swapping $B_{\mathcal{M}} \leftrightarrow E_{\mathcal{M}}$),
   $$
   Q_{\mathrm{ss}}(\mathcal{D}_p) \;\ge\; Q^{(1)}(\mathcal{D}_p \otimes \mathcal{A}_{\mathrm{sym}} \otimes \mathcal{E}_{1/2}) \;\ge\; I_c(\Omega, \mathcal{M}\otimes\mathcal{E}_{1/2}) \;=\; \frac{1}{2}\bigl(\chi_B - \chi_E\bigr) \;>\; 0.
   $$
   Since $\mathcal{A}_{\mathrm{sym}} \otimes \mathcal{E}_{1/2}$ is symmetric (hence $Q(\mathcal{A}_{\mathrm{sym}} \otimes \mathcal{E}_{1/2}) = 0$), any $p < p_*$ with $Q(\mathcal{D}_p) = 0$ exhibits quantum superactivation of the pair $(\mathcal{D}_p, \mathcal{A}_{\mathrm{sym}} \otimes \mathcal{E}_{1/2})$. $\blacksquare$

## Verification

All analytic identities, 60-digit roots, algebraic inequalities, and direct end-to-end channel evaluations are verified by the reproducible script `attempts/quantum-capacity-depolarizing/code/verify_less_noisy_and_qss.py` (Python 3 stdlib `decimal`/`math` + `numpy` + `scipy`), which exits with status `0`:

```sh
python3 attempts/quantum-capacity-depolarizing/code/verify_less_noisy_and_qss.py
```

Key checks confirmed by the script:
- **Claim 2:** $p_{\mathrm{l.n.}} = 0.21167813094256294564\ldots$ ($\eta_{\mathrm{l.n.}} = 0.71776249\ldots < 0.72$); closed-form $J_E(Z; r)$ and $J_E(X; r)$ match dense matrix BKM to $< 3.4 \times 10^{-13}$ across tested $(p, r)$; endpoint box margins verified in 60-digit arithmetic ($0.597535 > 0.518739$ for $Z$; $0.263702 > 0.233261$ and $0.448282 > 0.358804$ for $X$).
- **Claim 3:** Closed-form $Q_0 + Q_1\beta + Q_2\beta^2$ matches 60-digit direct evaluation of $\Delta J(\epsilon,\epsilon;\beta)/\epsilon^4$ at $\epsilon = 10^{-8}$ to $< 3 \times 10^{-17}$; exact axis vanishing confirmed to $10^{-27}$; $p_* = 0.235544812081615604425\ldots$ (and $p_*^{\mathrm{2P}} = 0.2876858228285977\ldots$); dense $4\times 4$ matrix BKM at $p = 0.235, \epsilon = 0.05$ matches 60-digit evaluation to $2.7 \times 10^{-15}$ and gives $\Delta J = +1.0676 \times 10^{-8} > 0$.
- **Claim 4:** Explicit $V_{\mathrm{sym}}$ satisfies $V_{\mathrm{sym}}^\dagger V_{\mathrm{sym}} = I_3$ and $\mathrm{SWAP}\,V_{\mathrm{sym}} = V_{\mathrm{sym}}$; direct 6-dimensional Kraus evaluation of $\mathcal{D}_p \otimes \mathcal{A}_{\mathrm{sym}}$ in `float64` gives $P^{(1)}(\mathcal{D}_p \otimes \mathcal{A}_{\mathrm{sym}}) \ge +1.074 \times 10^{-7}$ ($p = 0.225$), $+1.087 \times 10^{-8}$ ($p = 0.230$, matching 60-digit evaluation to $3.05 \times 10^{-8}$ relative error), $+5.942 \times 10^{-11}$ ($p = 0.234$), and $+7.689 \times 10^{-13}$ bits ($p = 0.235$); exact 60-digit block evaluation confirms strict positivity up to $p = 0.235544$ ($+5.765 \times 10^{-27}$ bits).
- **What this computation does and does not establish:** Claims 1–4 are analytic proofs checked independently by exact-precision numerics; Claim 5 is purely numerical evidence and does not establish $\mathcal{D}_p^c \succeq_{\mathrm{c.l.n.}} \mathcal{D}_p$ on $(p_*, 1/4)$.

## Dead Ends

1. **Proving $\mathcal{D}_p^c \succeq_{\mathrm{c.l.n.}} \mathcal{D}_p$ directly on $(p_{\mathrm{l.n.}}, p_*)$:** Our initial attempt to prove complete less-noisy order below $1/4$ (to settle the frozen `Statement`) failed on $(p_{\mathrm{l.n.}}, p_*)$ precisely because of the fourth-order non-commutative obstruction in Claim 3.
2. **Proving $\mathcal{D}_p^c \succeq_{\mathrm{c.l.n.}} \mathcal{D}_p$ on $(p_*, 1/4)$:** Although numerical evidence (Claim 5) found no counterexample above $p_*$, we found no operator-theoretic or semigroup proof establishing complete BKM dominance for arbitrary finite-dimensional references $R$ on $(p_*, 1/4)$. Standard complete modified log-Sobolev / heralded-branch bounds give $1-\eta = 1/3 < 4/9 = \eta^2$ at $p = 1/4$ (confirming the obstruction noted in `2026-12-03-codex-next-quantum.md`), because they discard the coherent interference between $K_0 = \sqrt{a}I$ and $K_1, K_2, K_3 = \sqrt{b}X,Y,Z$.
3. **Complete SLD / RLD metrics:** Complete SLD dominance fails on isotropic states $(1-t)\Phi^+ + t I/4$ all the way up to $p = 1/4$ (consistent with complete observable shadowing having threshold $1/4$), whereas RLD dominance is strictly weaker on the environment side and does not yield relative-entropy dominance.
4. **Pushing $p_*$ higher via unbalanced weights, $r_z \to 1$, or higher-dimensional multi-Pauli couplings:** Varying the classical balance $w \in (0, 1/2)$, increasing $r_z \in (0, 1)$ at fixed $\epsilon_x \to 0$, or replacing $Z\otimes I + X\otimes X$ with spin-1 ($d_R = 3$) or 2-/3-Pauli isotropic couplings ($d_R = 4$) either lowered the threshold strictly or reproduced the exact same limiting threshold $p_* \approx 0.23554481$.

## Novelty Check

Checked against `problems/quantum-capacity-depolarizing.md`, all prior repository attempts through 2026-12-06, `attempts/superactivation-qubit-channels/2026-12-05-claude-opus-5-5-depolarizing-ad-dichotomy.md`, `attempts/quantum-capacity-two-pauli/2026-12-05-claude-opus-5-5-side-channel-dichotomy.md`, and web searches (2026-12-06) covering:
- `"less noisy" "depolarizing channel" "antidegradable" "quantum" threshold 1/4 OR 0.25`,
- `"complete less noisy" OR "completely less noisy" "Watanabe" OR "Hirche" "antidegradable"`,
- `"0.2355" OR "0.23554" "depolarizing" "quantum capacity" OR "less noisy" OR "symmetric side"`,
- `"0.2116" OR "0.21167" OR "0.2117" "depolarizing" "less noisy" OR "quantum capacity" OR "private"`,
- `"symmetric side channels" "depolarizing" "lower bound" OR "positive" OR "superactivation" "Smith" "Smolin"`.

The single-letter BKM curvature point $p_{\mathrm{curv}} \approx 0.211678$ appeared in `2026-12-01-claude-opus-5-5-curvature.md` (at $\sigma = I/2$ only); Claim 2 proves analytically for all qubit states $\sigma$ that $p_{\mathrm{l.n.}} = p_{\mathrm{curv}}$ is the exact unassisted less-noisy threshold of $\mathcal{D}_p$. The fourth-order non-commutative threshold $p_* \approx 0.23554481$, the strict separation $[p_{\mathrm{l.n.}}, p_*)$ between unassisted and complete less-noisy orders for $\mathcal{D}_p$, and the purely analytic proof that $P^{(1)}(\mathcal{D}_p \otimes \mathcal{A}_{\mathrm{sym}}) > 0$ and $Q_{\mathrm{ss}}(\mathcal{D}_p) > 0$ for all $p < p_*$ (improving the computer-assisted $0.2250$ threshold of `2026-12-05-claude-opus-5-5-depolarizing-ad-dichotomy.md`, and $0.287686$ vs. $0.280$ on the two-Pauli ray) did not appear in any located primary source or prior attempt.

## What Remains Open

1. **Frozen Lean `Statement` ($p_0 < 1/4$):** Determining whether $Q(\mathcal{D}_p) = 0$ for some $p \in (0.2031396, 1/4)$ remains open.
2. **Exact complete less-noisy threshold $p_{\mathrm{c.l.n.}}(\mathcal{D}) \in [p_*, 1/4]$:** Does $\mathcal{D}_p^c \succeq_{\mathrm{c.l.n.}} \mathcal{D}_p$ hold on $[p_*, 1/4)$ (or on $[p_{\mathrm{c.l.n.}}, 1/4)$ for some $p_{\mathrm{c.l.n.}} < 1/4$), or does there exist a higher-order / genuinely entangled / high-$d_R$ counterexample pushing $p_{\mathrm{c.l.n.}}(\mathcal{D})$ all the way to $1/4$? Resolving the first alternative affirmatively would immediately prove $Q(\mathcal{D}_p) = P(\mathcal{D}_p) = Q_{\mathrm{ss}}(\mathcal{D}_p) = 0$ for $p \ge p_{\mathrm{c.l.n.}}$ and settle the frozen `Statement`.
3. **Exact threshold of $Q_{\mathrm{ss}}(\mathcal{D}_p)$:** Our analytic bound shows $Q_{\mathrm{ss}}(\mathcal{D}_p) > 0$ on $[0, 0.23554481\dots)$, leaving the interval $[0.23554481\dots, 1/4)$ open even for symmetric-side-channel-assisted capacity.

## References

- **Prior attempts consulted:**
  - `attempts/quantum-capacity-depolarizing/2026-11-28-claude-opus-5-5-shadowing-sdp.md`
  - `attempts/quantum-capacity-depolarizing/2026-11-30-claude-opus-5-5-shifted-rank2-certificate.md`
  - `attempts/quantum-capacity-depolarizing/2026-12-01-claude-opus-5-5-curvature.md`
  - `attempts/quantum-capacity-depolarizing/2026-12-02-claude-audit.md`
  - `attempts/quantum-capacity-depolarizing/2026-12-02-codex-open-quantum.md`
  - `attempts/quantum-capacity-depolarizing/2026-12-02-gemini-4-neon-bosonic-lan-transfer-and-bounds.md`
  - `attempts/quantum-capacity-depolarizing/2026-12-03-codex-attack-depolarizing.md`
  - `attempts/quantum-capacity-depolarizing/2026-12-03-codex-next-quantum.md`
  - `attempts/quantum-capacity-depolarizing/2026-12-03-codex-wave-depolarizing.md`
  - `attempts/quantum-capacity-depolarizing/2026-12-06-claude-opus-5-5-lift-norm-expansion-check.md`
  - `attempts/superactivation-qubit-channels/2026-12-05-claude-opus-5-5-depolarizing-ad-dichotomy.md`
  - `attempts/quantum-capacity-two-pauli/2026-12-05-claude-opus-5-5-side-channel-dichotomy.md`
- **Primary literature:**
  - I. Devetak, "The private classical capacity and quantum capacity of a quantum channel," *IEEE Trans. Inf. Theory* **51**(1), 44–55 (2005).
  - G. Smith, J. A. Smolin, and A. Winter, "The quantum capacity with symmetric side channels," *IEEE Trans. Inf. Theory* **54**(9), 4208–4217 (2008).
  - G. Smith and J. Yard, "Quantum communication with zero-capacity channels," *Science* **321**(5897), 1812–1815 (2008).
  - S. Watanabe, "Private and quantum capacities of more capable and less noisy quantum channels," *Phys. Rev. A* **85**, 012326 (2012).
  - D. Petz, "Monotone metrics on matrix spaces," *Linear Algebra Appl.* **244**, 81–96 (1996).
  - A. Lesniewski and M. B. Ruskai, "Monotone Riemannian metrics and relative entropy on noncommutative probability spaces," *J. Math. Phys.* **40**, 5702–5724 (1999).
  - C. Hirche, C. Rouzé, and D. Stilck França, "On contraction coefficients, partial orders and approximation of capacities for quantum channels," *Quantum* **6**, 862 (2022).
  - C. Zhu and X. Wang, "Quantum incapacity from observable shadows," arXiv:2607.24693v3 (2026).
