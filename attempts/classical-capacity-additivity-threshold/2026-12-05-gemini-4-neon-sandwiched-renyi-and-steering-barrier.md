---
problem: classical-capacity-additivity-threshold
date: 2026-12-05
attempter: gemini-4-neon
model: gemini-4-neon
type: partial-result
status: unverified
---

## Summary

We substantially strengthen and sharply delimit the Bloch-radius approach to minimum-output-entropy additivity for qubit-output channels $\mathcal{N} : \mathcal{M}_{d_1} \to \mathcal{M}_2$ and $\mathcal{M} : \mathcal{M}_{e_1} \to \mathcal{M}_2$ of arbitrary finite input dimensions. First, a Schmidt-rank-$2$ restriction proves the sharp universal Choi-eigenvalue bounds $\frac{1-3R_{\mathcal{N}}}{2} \le d\,\lambda(J_{\mathcal{N}}) \le \frac{1+3R_{\mathcal{N}}}{2}$ in every input dimension $d \ge 1$, giving a universal single-channel additivity gap $b(R_{\mathcal{N}}) - b(\min(1, 3R_{\mathcal{N}}))$ against arbitrary finite-dimensional partners, PPT at $R_{\mathcal{N}} \le \frac{1}{3}$ (entanglement-breaking for $d \le 3$), and entanglement-breaking at $R_{\mathcal{N}} \le \frac{1}{9}$ for all $d \ge 1$. Second, replacing the Petz $\chi^2$-bound of `2026-12-04-codex-scheduled.md` with the sandwiched Rényi-$2$ divergence $\widetilde{D}_2(\tau \| \omega) = \ln(1 + \chi^2_{\mathrm{sand}}(\tau \| \omega))$, combined with a directional Pauli covariance split and the Möbius substitution $u = \frac{U-x}{1-x}$, $v = \frac{V-y}{1-y}$, reduces the entire two-channel entropy comparison to a single-variable polynomial test. Third, exact rational certification raises the provable symmetric radius threshold from $R_{\mathcal{N}}, R_{\mathcal{M}} \le \frac{1}{2}$ (`2026-12-04-codex-scheduled.md`) to $R_{\mathcal{N}}, R_{\mathcal{M}} \le \frac{3}{5} = 0.60$ (a $+44\%$ expansion in $R^2$, from $0.25$ to $0.36$, with explicit quantitative stability $\frac{1}{600}(d_A + d_B)$) and establishes additivity on asymmetric rectangles including $[0, 0.50] \times [0, 0.70]$, $[0, 0.40] \times [0, 0.79]$, and $[0, 0.30] \times [0, 0.85]$ — covering explicit NPT, non-factorizable four-input channels with $R_{\mathcal{N}} \in [\frac{35}{64}, \frac{37}{64}] \subset (\frac{1}{2}, \frac{3}{5}]$. Fourth, we prove an exact state-level obstruction: even imposing the full two-sided rescaled steering-ellipsoid constraint (block-positivity of $(\mathcal{D}_{1/R} \otimes \mathcal{D}_{1/R})(\tau)$) admits an explicit rational separable (PPT) two-qubit state at $R = \frac{13}{20} = 0.65$ (and down to $R_{\mathrm{BP}} \approx 0.6422$) with $S(\tau_*) < 2 b(R)$, showing that $R = 0.60$ lies within $0.043$ of the absolute ceiling of all conditional-Bloch-ball methods. The general qubit-output threshold ($d = 2$) remains open for radii above $0.60$.

## Approach

In `2026-12-04-codex-scheduled.md`, additivity of $S_{\min}(\mathcal{N} \otimes \mathcal{M})$ was proved for $R_{\mathcal{N}}, R_{\mathcal{M}} \le \frac{1}{2}$ by combining the Pauli covariance bound $\|C\|_F^2 \le \min((3V-y)d_A, (3U-x)d_B)$ with Matsumoto's reverse-test bound $D(\tau \| \omega) \le K \operatorname{Tr}(H^2 \omega^{-1})$ (Petz $\chi^2$). That argument suffers two structural losses: (i) Petz $\chi^2$ weights the transverse correlation $C_\perp$ by $\frac{1+\sqrt{xy}}{(1-x)(1-y)}$ rather than the geometric mean $\frac{1}{\sqrt{(1-x)(1-y)}}$, and (ii) summing all nine entries of $C$ conflates the quadratic longitudinal terms $C_{13}^2 + C_{23}^2 + C_{33}^2 \le d_A d_B$ with the linear transverse terms $\|C_\perp\|_F^2 \le \min(2 V d_A, 2 U d_B)$.

We first test whether removing both losses via the sandwiched Rényi-$2$ divergence $\widetilde{D}_2$ (and via full steering-ellipsoid constraints) can reach $R = 1$ and resolve the frozen $d = 2$ `Statement`. The sandwiched Rényi-$2$ route cleanly raises the provable threshold to $R \le \frac{3}{5}$ and wide asymmetric rectangles via a Möbius change of variables $u = \frac{U-x}{1-x}$, $v = \frac{V-y}{1-y}$, while our steering-ellipsoid barrier at $R = 0.65$ demonstrates precisely why no purely conditional-Bloch-ball method can settle $R \in (0.65, 1)$.

Use natural logarithms throughout (conversions to bits are noted explicitly). Write $h(p) := -p\ln p - (1-p)\ln(1-p)$, $b(r) := h((1+r)/2)$, $s(x) := b(\sqrt{x})$, and $\phi(t) := \frac{\operatorname{atanh}\sqrt{t}}{\sqrt{t}} = \sum_{k=0}^\infty \frac{t^k}{2k+1}$ for $t \in [0, 1)$ (with $\phi(0) = 1$).

## Claims

1. **[proved]** *(Universal Choi-Eigenvalue Bounds, Single-Channel Gap, and PPT/EB Radii)* For every CPTP channel $\mathcal{N} : \mathcal{M}_d \to \mathcal{M}_2$ ($d \ge 1$) with trace-one Choi matrix $J_{\mathcal{N}} = \frac{1}{d}\sum_{i,j}|i\rangle\langle j| \otimes \mathcal{N}(|i\rangle\langle j|)$ and maximum output Bloch radius $R_{\mathcal{N}}$,
   $$
   \frac{1 - 3 R_{\mathcal{N}}}{2} \ \le\ d\,\lambda_{\min}(J_{\mathcal{N}}) \ \le\ d\,\lambda_{\max}(J_{\mathcal{N}}) \ \le\ \frac{1 + 3 R_{\mathcal{N}}}{2},
   $$
   and both inequalities are sharp (attained by the qubit depolarizing channels $\mathcal{D}_{-1/3}$ and $\mathcal{D}_R$, respectively). Consequently:
   - **(a)** The sharp depolarizing-factor shrinkage $Q(\mathcal{N}) := 1 - 2d\,\lambda_{\min}(J_{\mathcal{N}})$ satisfies $Q(\mathcal{N}) \le \min(1, 3 R_{\mathcal{N}})$, so against **every** finite-dimensional CPTP partner $\mathcal{M}$ (not necessarily qubit-output),
     $$
     0 \ \le\ S_{\min}(\mathcal{N}) + S_{\min}(\mathcal{M}) - S_{\min}(\mathcal{N} \otimes \mathcal{M}) \ \le\ b(R_{\mathcal{N}}) - b\big(\min(1, 3 R_{\mathcal{N}})\big).
     $$
   - **(b)** Every qubit-output channel $\mathcal{N} : \mathcal{M}_d \to \mathcal{M}_2$ with $R_{\mathcal{N}} \le \frac{1}{3}$ is PPT (hence entanglement-breaking and strongly additive against all finite-dimensional partners whenever $d \le 3$); and every $\mathcal{N} : \mathcal{M}_d \to \mathcal{M}_2$ with $R_{\mathcal{N}} \le \frac{1}{9}$ factors as $\mathcal{N} = \mathcal{D}_{3 R_{\mathcal{N}}} \circ \mathcal{T}$ for a CPTP map $\mathcal{T}$ and is therefore entanglement-breaking (and strongly additive against all finite-dimensional partners) in **every** input dimension $d \ge 1$.

2. **[proved]** *(Exact Sandwiched $\chi^2$ Identity and Möbius-Variable Reduction)* Let $\mathcal{N} : \mathcal{M}_{d_1} \to \mathcal{M}_2$ and $\mathcal{M} : \mathcal{M}_{e_1} \to \mathcal{M}_2$ have output Bloch radii $R_A = R_{\mathcal{N}}, R_B = R_{\mathcal{M}} \in (0, 1)$, and set $U := R_A^2$, $V := R_B^2$, $P := R_A R_B$. For any bipartite input state $\rho$, let $\tau = (\mathcal{N} \otimes \mathcal{M})(\rho)$, $\omega = \tau_A \otimes \tau_B$, $H = \tau - \omega$, with marginal squared Bloch lengths $x \le U$, $y \le V$, deficits $d_A = U - x$, $d_B = V - y$, and Pauli covariance matrix $C$ in the eigenbases where $a = (0, 0, \sqrt{x})$ and $b = (0, 0, \sqrt{y})$.
   - **(a)** In these bases, $C$ obeys the directional bounds $\|C_{:, 1}\|^2 + \|C_{:, 2}\|^2 \le 2 V d_A$, $\|C_{1, :}\|^2 + \|C_{2, :}\|^2 \le 2 U d_B$, $C_{13}^2 + C_{23}^2 + C_{33}^2 \le d_A d_B$, and $C_{31}^2 + C_{32}^2 + C_{33}^2 \le d_A d_B$. Writing $C_\perp$ for the upper-left $2 \times 2$ block of $C$,
     $$
     \chi^2_{\mathrm{sand}}(\tau \| \omega) \ :=\ \operatorname{Tr}\big(H \omega^{-1/2} H \omega^{-1/2}\big)
     \ =\ \frac{\|C_\perp\|_F^2}{\sqrt{(1-x)(1-y)}} + \frac{C_{31}^2 + C_{32}^2}{(1-x)\sqrt{1-y}} + \frac{C_{13}^2 + C_{23}^2}{\sqrt{1-x}\,(1-y)} + \frac{C_{33}^2}{(1-x)(1-y)}
     $$
     satisfies the exact polytope ceiling
     $$
     \chi^2_{\mathrm{sand}}(\tau \| \omega) \ \le\ \frac{\min(2 V d_A,\ 2 U d_B)}{\sqrt{(1-x)(1-y)}} + \frac{d_A d_B}{(1-x)(1-y)}.
     $$
   - **(b)** Under the Möbius variables $u := \frac{U - x}{1 - x} \in [0, U]$, $v := \frac{V - y}{1 - y} \in [0, V]$, and $w := \sqrt{u v} \in [0, P]$,
     $$
     D(\tau \| \omega) \ \le\ \widetilde{D}_2(\tau \| \omega) \ =\ \ln\big(1 + \chi^2_{\mathrm{sand}}(\tau \| \omega)\big) \ \le\ \ln\big(1 + 2 P w + w^2\big).
     $$
     Simultaneously, $E(U, u) := s\big(\frac{U-u}{1-u}\big) - s(U)$ is strictly increasing and strictly convex in $u \in [0, U]$ for every $U \in (0, 1)$, satisfying
     $$
     E(U, u) \ \ge\ \frac{1 - U}{2}\,\phi(U)\, u + \frac{5(1 - U)}{12}\,\frac{u^2}{1 - u}.
     $$
     Setting $A(U, V) := \sqrt{(1-U)(1-V)\phi(U)\phi(V)}$ and $B(U, V) := \frac{5}{6}\sqrt{(1-U)(1-V)}$, every bipartite input satisfies
     $$
     S(\tau) - S_{\min}(\mathcal{N}) - S_{\min}(\mathcal{M}) \ \ge\ A(U, V)\, w + B(U, V)\,\frac{w^2}{1 - w} - \ln\big(1 + 2 P w + w^2\big).
     $$

3. **[proved]** *(Closed-Form Symmetric and Asymmetric Radius Additivity Theorem)* For $(U, V) \in (0, 1)^2$ with $P = \sqrt{UV}$, define
   $$
   c_0(U, V) := A(U, V) - 2 P, \qquad c_1(U, V) := 2\big(B(U, V) + A(U, V) P - 1\big), \qquad c_2(U, V) := A(U, V) + (4 P + 3) B(U, V).
   $$
   Whenever $(R_1, R_2) \in (0, 1)^2$ satisfies $c_0(R_1^2, R_2^2) > 0$ and either $c_1(R_1^2, R_2^2) \ge 0$ or $c_1(R_1^2, R_2^2)^2 < 4 c_0(R_1^2, R_2^2) c_2(R_1^2, R_2^2)$, every pair of qubit-output channels $(\mathcal{N}, \mathcal{M})$ with $R_{\mathcal{N}} \le R_1$ and $R_{\mathcal{M}} \le R_2$ (arbitrary finite input dimensions) satisfies $S_{\min}(\mathcal{N} \otimes \mathcal{M}) = S_{\min}(\mathcal{N}) + S_{\min}(\mathcal{M})$, with a strictly positive deficit constant $\eta(R_1, R_2)(d_A + d_B)$ and product-output equality iff $d_A = d_B = 0$. In particular:
   - **(a) Symmetric threshold $R_{\mathcal{N}}, R_{\mathcal{M}} \le \frac{3}{5} = 0.60$:** For every pair with $R_{\mathcal{N}}, R_{\mathcal{M}} \le \frac{3}{5}$, every bipartite input obeys
     $$
     S(\tau) \ \ge\ S_{\min}(\mathcal{N}) + S_{\min}(\mathcal{M}) + \frac{1}{600}(d_A + d_B).
     $$
   - **(b) Asymmetric rectangles:** Additivity holds across every rectangle $[0, R_1] \times [0, R_2]$ including $[0, 0.50] \times [0, 0.70]$, $[0, 0.40] \times [0, 0.79]$, and $[0, 0.30] \times [0, 0.85]$.
   - **(c) Explicit four-input NPT witness strictly above $R = \frac{1}{2}$:** There exists an explicit irreducible channel $\mathcal{N} : \mathcal{M}_4 \to \mathcal{M}_2$ with $R_{\mathcal{N}} \in [\frac{35}{64}, \frac{37}{64}] \subset (\frac{1}{2}, \frac{3}{5}]$, NPT Choi matrix, $Q(\mathcal{N}) \ge \frac{21}{32} > R_{\mathcal{N}}$, and $\operatorname{rank}(\mathcal{N}^\dagger(|0\rangle\langle 1|)) \ge 2$ in every output basis. It lies strictly outside `2026-12-04-codex-scheduled.md` and all earlier criteria, yet Part (a) proves $S_{\min}(\mathcal{N} \otimes \mathcal{M}) = S_{\min}(\mathcal{N}) + S_{\min}(\mathcal{M})$ for its tensor square and every partner with $R_{\mathcal{M}} \le \frac{3}{5}$.

4. **[proved]** *(Exact State-Level Rescaled Steering-Ellipsoid Barrier at $R = \frac{13}{20} = 0.65$)* Every two-qubit output $\tau = (\mathcal{N} \otimes \mathcal{M})(\rho)$ satisfies the two-sided rescaled steering-ellipsoid inequalities
   $$
   \big\| R_{\mathcal{M}}\, a + T n \big\| \ \le\ R_{\mathcal{N}}(R_{\mathcal{M}} + b \cdot n), \qquad
   \big\| R_{\mathcal{N}}\, b + T^\top m \big\| \ \le\ R_{\mathcal{M}}(R_{\mathcal{N}} + a \cdot m) \qquad \forall n, m \in S^2
   $$
   (where $T_{ij} = \operatorname{Tr}(\tau(\sigma_i \otimes \sigma_j)) = C_{ij} + a_i b_j$), which is equivalent to **block-positivity** of the rescaled Hermitian operator $\tilde{\tau} := (\mathcal{D}_{1/R_{\mathcal{N}}} \otimes \mathcal{D}_{1/R_{\mathcal{M}}})(\tau)$ and strictly implies the covariance inequalities of `2026-12-04-codex-scheduled.md` and Claim 2(a). Nevertheless, at $R = \frac{13}{20} = 0.65$, the explicit rational two-qubit state $\tau_*$ with $a = b = (0, 0, \frac{19}{40})$ and $T = \operatorname{diag}(\frac{36}{125}, \frac{36}{125}, \frac{169}{400})$ is a **valid separable (PPT) density matrix** whose rescaling $(\mathcal{D}_{1/R} \otimes \mathcal{D}_{1/R})(\tau_*)$ is strictly block-positive (yet not positive semidefinite), and satisfies
   $$
   2\, b\Big(\frac{13}{20}\Big) - S(\tau_*) \ >\ 0.00376 \text{ nats} \ (> 0.00543 \text{ bits}).
   $$
   (In the exact family $t_3 = R^2$, $t_1 = t_2 = R\sqrt{R^2 - r^2}$, the barrier sets in at $R_{\mathrm{BP}} \approx 0.642232$.) Hence no proof relying solely on output positivity and conditional Bloch-ball / steering-ellipsoid constraints can push the symmetric radius threshold to $R = 0.65$.

## Details

### Proof of Claim 1

Let $|\Psi\rangle \in \mathbb{C}^d \otimes \mathbb{C}^2$ be any unit vector. Because the second factor is $2$-dimensional, $|\Psi\rangle$ has Schmidt rank at most $2$, so we may choose an orthonormal basis $\{|e_0\rangle, \dots, |e_{d-1}\rangle\}$ of $\mathbb{C}^d$ and $\{|0\rangle, |1\rangle\}$ of $\mathbb{C}^2$ in which $|\Psi\rangle = \sqrt{p}|e_0\rangle|0\rangle + \sqrt{1-p}|e_1\rangle|1\rangle$ ($p \in [0, 1]$). Let $\Phi : \mathcal{M}_2 \to \mathcal{M}_2$ be the restriction of $\mathcal{N}$ to $S := \operatorname{span}(|e_0\rangle, |e_1\rangle)$. Every output of $\Phi$ is an output of $\mathcal{N}$, so $R_\Phi \le R_{\mathcal{N}} =: R$. Writing the Pauli representation $\Phi(I) = I + t \cdot \sigma$ and $\Phi(\sigma_j) = (M e_j) \cdot \sigma$ (traceless since $\Phi$ is trace-preserving), for every unit vector $v \in \mathbb{R}^3$ the outputs $\Phi(\frac{I \pm v \cdot \sigma}{2}) = \frac{I + (t \pm M v) \cdot \sigma}{2}$ have Bloch norm at most $R$, whence $\|M v\| = \frac{1}{2}\|(t + M v) - (t - M v)\| \le R$.

Evaluating $d\,\langle \Psi | J_{\mathcal{N}} | \Psi \rangle$ in this basis gives
$$
d\,\langle \Psi | J_{\mathcal{N}} | \Psi \rangle \ =\ p\langle 0 | \Phi(|0\rangle\langle 0|) | 0 \rangle + (1-p)\langle 1 | \Phi(|1\rangle\langle 1|) | 1 \rangle + 2\sqrt{p(1-p)}\,\operatorname{Re}\langle 0 | \Phi(|0\rangle\langle 1|) | 1 \rangle.
$$
Both diagonal terms lie in $[\frac{1-R}{2}, \frac{1+R}{2}]$ because $\Phi(|0\rangle\langle 0|)$ and $\Phi(|1\rangle\langle 1|)$ have Bloch radius at most $R$. Since $|0\rangle\langle 1| = \frac{1}{2}(\sigma_x + i\sigma_y)$, $\langle 0 | \sigma_x | 1 \rangle = 1$, $\langle 0 | \sigma_y | 1 \rangle = -i$, and $\langle 0 | \sigma_z | 1 \rangle = 0$, we have
$$
\operatorname{Re}\langle 0 | \Phi(|0\rangle\langle 1|) | 1 \rangle \ =\ \frac{1}{2}\big((M e_1)_x + (M e_2)_y\big),
$$
whose absolute value is at most $\frac{1}{2}(\|M e_1\| + \|M e_2\|) \le R$. Since $2\sqrt{p(1-p)} \le 1$, it follows that
$$
\frac{1 - 3R}{2} \ =\ \frac{1-R}{2} - R \ \le\ d\,\langle \Psi | J_{\mathcal{N}} | \Psi \rangle \ \le\ \frac{1+R}{2} + R \ =\ \frac{1 + 3R}{2}.
$$
Minimizing and maximizing over all unit $|\Psi\rangle$ proves the Choi-eigenvalue bounds. Sharpness holds for $\mathcal{D}_t(X) = t X + (1-t)\operatorname{Tr}(X)I_2/2$, whose unnormalized Choi eigenvalues are $\frac{1+3t}{2}$ and $\frac{1-t}{2}$: at $t = -1/3$ ($R = 1/3$), $2\lambda_{\min} = 0 = \frac{1-3R}{2}$; at $t = R \in [0, 1]$, $2\lambda_{\max} = \frac{1+3R}{2}$.

- **Part (a):** Immediately $Q(\mathcal{N}) = 1 - 2d\,\lambda_{\min}(J_{\mathcal{N}}) \le \min(1, 3R_{\mathcal{N}})$. Since $b$ is decreasing on $[0, 1]$, Claim 2 of `2026-12-03-codex-attack-classical-capacity.md` yields $0 \le \delta(\mathcal{N}, \mathcal{M}) \le b(R_{\mathcal{N}}) - b(Q(\mathcal{N})) \le b(R_{\mathcal{N}}) - b(\min(1, 3R_{\mathcal{N}}))$.
- **Part (b):** By Claim 5 of `2026-12-03-codex-attack-classical-capacity.md`, $J_{\mathcal{N}}^{\Gamma_{\mathrm{out}}}$ is unitarily equivalent to $I_{2d}/d - J_{\mathcal{N}}$, so $\mathcal{N}$ is PPT iff $d\,\lambda_{\max}(J_{\mathcal{N}}) \le 1$, which is guaranteed whenever $\frac{1+3R_{\mathcal{N}}}{2} \le 1 \iff R_{\mathcal{N}} \le \frac{1}{3}$. For $d \le 3$, PPT is equivalent to separability of $J_{\mathcal{N}}$ (Horodecki–Horodecki–Horodecki 1996), hence entanglement-breaking, hence strongly additive (Shor 2002). For arbitrary $d \ge 1$ and $R_{\mathcal{N}} \le \frac{1}{9}$, we have $Q(\mathcal{N}) \le 3 R_{\mathcal{N}} \le \frac{1}{3}$; hence $\mathcal{N} = \mathcal{D}_{3 R_{\mathcal{N}}} \circ \mathcal{T}$ for a CPTP map $\mathcal{T}$ (by `2026-12-03-codex-attack-classical-capacity.md` Claim 2), and $\mathcal{D}_t$ is entanglement-breaking for $t \le \frac{1}{3}$, so $\mathcal{N}$ is entanglement-breaking.

---

### Proof of Claim 2

**Part (a) (Directional covariance split and exact sandwiched $\chi^2$ polytope ceiling).** In `2026-12-04-codex-scheduled.md` Section 1, measuring the two-outcome POVM $\{(I \pm B_j/R_B)/2\}$ ($B_j = \mathcal{M}^\dagger(\sigma_j)$) on $B$'s input establishes $\|C_{:, j}\|^2 \le (U - x)(V - b_j^2)$ for each $j = 1, 2, 3$, and symmetrically $\|C_{i, :}\|^2 \le (V - y)(U - a_i^2)$ for $i = 1, 2, 3$. In the eigenbases where $a = (0, 0, \sqrt{x})$ and $b = (0, 0, \sqrt{y})$, we have $b_1 = b_2 = 0$, $b_3^2 = y$, $a_1 = a_2 = 0$, $a_3^2 = x$, yielding
$$
p + q_1 \le 2 V d_A, \qquad p + q_2 \le 2 U d_B, \qquad q_2 + q_3 \le d_A d_B, \qquad q_1 + q_3 \le d_A d_B,
$$
where $p := \|C_\perp\|_F^2 = C_{11}^2 + C_{12}^2 + C_{21}^2 + C_{22}^2$, $q_1 := C_{31}^2 + C_{32}^2$, $q_2 := C_{13}^2 + C_{23}^2$, and $q_3 := C_{33}^2$.

Since $x \le U < 1$ and $y \le V < 1$, both $\tau_A = \operatorname{diag}(\frac{1+r}{2}, \frac{1-r}{2})$ ($r = \sqrt{x}$) and $\tau_B = \operatorname{diag}(\frac{1+s}{2}, \frac{1-s}{2})$ ($s = \sqrt{y}$) are strictly positive, with $\tau_A^{-1/2} = \operatorname{diag}(\sqrt{\frac{2}{1+r}}, \sqrt{\frac{2}{1-r}})$. Direct matrix multiplication shows that for $i, k \in \{1, 2, 3\}$,
$$
\operatorname{Tr}\big(\sigma_i \tau_A^{-1/2} \sigma_k \tau_A^{-1/2}\big) \ =\ \begin{cases} \dfrac{4}{\sqrt{1 - x}} & \text{if } i = k \in \{1, 2\}, \\[6pt] \dfrac{4}{1 - x} & \text{if } i = k = 3, \\ 0 & \text{if } i \neq k, \end{cases}
$$
and analogously for $\tau_B$. Substituting $H = \frac{1}{4}\sum_{i, j=1}^3 C_{ij} \sigma_i \otimes \sigma_j$ into $\operatorname{Tr}(H \omega^{-1/2} H \omega^{-1/2})$ eliminates all cross terms $(i, j) \neq (k, l)$ and produces
$$
\chi^2_{\mathrm{sand}}(\tau \| \omega) \ =\ w_p\, p + w_1\, q_1 + w_2\, q_2 + w_3\, q_3,
$$
where $\alpha := (1-x)^{-1/2} \ge 1$, $\beta := (1-y)^{-1/2} \ge 1$, $w_p = \alpha\beta$, $w_1 = \alpha^2\beta$, $w_2 = \alpha\beta^2$, and $w_3 = \alpha^2\beta^2$.

To prove the polytope ceiling, assume by symmetry that $2 V d_A \le 2 U d_B$. Using $p \le 2 V d_A - q_1$, $q_2 \le d_A d_B - q_3$, $w_1 - w_p = \alpha(\alpha - 1)\beta \ge 0$, $q_1 \le d_A d_B - q_3$, $w_3 - w_1 - w_2 + w_p = \alpha\beta(\alpha - 1)(\beta - 1) \ge 0$, and $q_3 \le d_A d_B$:
$$
\begin{aligned}
w_p p + w_1 q_1 + w_2 q_2 + w_3 q_3
&\le w_p(2 V d_A) + (w_1 - w_p) q_1 + w_2(d_A d_B) + (w_3 - w_2) q_3 \\
&\le w_p(2 V d_A) + (w_1 + w_2 - w_p) d_A d_B + (w_3 - w_1 - w_2 + w_p) q_3 \\
&\le w_p(2 V d_A) + w_3 (d_A d_B).
\end{aligned}
$$
The symmetric case $2 U d_B \le 2 V d_A$ gives $w_p(2 U d_B) + w_3(d_A d_B)$, proving Part (a).

**Part (b) (Möbius variables and universal convexity of $E(U, u)$).** By monotonicity of the sandwiched Rényi divergence $\widetilde{D}_\alpha(\tau \| \omega)$ in $\alpha$ (Müller-Lennert–Dupuis–Szehr–Fehr–Tomamichel 2013, Theorem 7; Beigi 2013, Theorem 6; Wilde–Winter–Yang 2014),
$$
D(\tau \| \omega) \ =\ \widetilde{D}_1(\tau \| \omega) \ \le\ \widetilde{D}_2(\tau \| \omega) \ =\ \ln \operatorname{Tr}\big((\omega^{-1/4}\tau\omega^{-1/4})^2\big) \ =\ \ln\big(1 + \chi^2_{\mathrm{sand}}(\tau \| \omega)\big),
$$
using $\operatorname{Tr}(\omega^{-1/4} H \omega^{-1/4} \omega^{1/2}) = \operatorname{Tr}(H) = 0$. Setting $u = \frac{d_A}{1-x} = \frac{U-x}{1-x} \in [0, U]$, $v = \frac{d_B}{1-y} = \frac{V-y}{1-y} \in [0, V]$, and $w = \sqrt{uv} \in [0, P]$, the geometric-mean bound $\min(2 V d_A, 2 U d_B) \le 2\sqrt{UV d_A d_B}$ transforms Part (a) directly into
$$
\chi^2_{\mathrm{sand}}(\tau \| \omega) \ \le\ 2 P \sqrt{u v} + u v \ =\ 2 P w + w^2,
$$
whence $D(\tau \| \omega) \le \ln(1 + 2 P w + w^2)$.

Inverting the Möbius map gives $x = \frac{U - u}{1 - u}$, $1 - x = \frac{1 - U}{1 - u}$, and $\frac{dx}{du} = -\frac{1 - U}{(1 - u)^2}$. Since $s'(x) = -\frac{1}{2}\phi(x)$ and $\phi'(x) = \frac{1}{2x}\big(\frac{1}{1-x} - \phi(x)\big)$, the chain rule yields
$$
\frac{\partial E(U, u)}{\partial u} \ =\ \frac{1 - U}{2(1 - u)^2}\,\phi(x) \ =\ \frac{1}{2(1 - U)}\,\psi(x), \qquad \psi(x) := (1 - x)^2 \phi(x).
$$
Differentiating $\psi(x)$ gives
$$
\psi'(x) \ =\ -2(1 - x)\phi(x) + \frac{(1 - x)^2}{2x}\Big(\frac{1}{1 - x} - \phi(x)\Big) \ =\ \frac{1 - x}{2x}\Big(1 - (1 + 3x)\phi(x)\Big).
$$
Using $\phi(x) \ge 1 + \frac{x}{3}$ on $[0, 1)$, we obtain $(1 + 3x)\phi(x) - 1 \ge \frac{10}{3} x + x^2 \ge \frac{10}{3} x$, so $\psi'(x) \le -\frac{5}{3}(1 - x) < 0$. Hence
$$
\frac{\partial^2 E(U, u)}{\partial u^2} \ =\ -\frac{1}{2(1 - u)^2}\,\psi'(x) \ \ge\ \frac{5(1 - x)}{6(1 - u)^2} \ =\ \frac{5(1 - U)}{6(1 - u)^3} \ >\ 0.
$$
Integrating $\frac{5(1 - U)}{6(1 - t)^3}$ twice from $0$ to $u$ with $E(U, 0) = 0$ and $E'(U, 0) = \frac{1 - U}{2}\phi(U)$ gives
$$
E(U, u) \ \ge\ \frac{1 - U}{2}\,\phi(U)\, u + \frac{5(1 - U)}{12}\,\frac{u^2}{1 - u}.
$$
Adding $E(U, u) + E(V, v)$ and applying AM–GM separately to the linear and nonlinear terms, together with the elementary inequality $(1 - u)(1 - v) = 1 - (u + v) + u v \le 1 - 2w + w^2 = (1 - w)^2$ (so $\frac{1}{\sqrt{(1-u)(1-v)}} \ge \frac{1}{1-w}$), yields
$$
E(U, u) + E(V, v) \ \ge\ A(U, V)\, w + B(U, V)\,\frac{w^2}{1 - w}.
$$
Combining with $S(\tau) - S_{\min}(\mathcal{N}) - S_{\min}(\mathcal{M}) = E(U, u) + E(V, v) - D(\tau \| \omega)$ completes Claim 2.

---

### Proof of Claim 3

First observe monotonicity in $(U, V)$: for every $t \in (0, 1)$,
$$
\frac{d}{dt}\big[(1 - t)\phi(t)\big] \ =\ -\phi(t) + \frac{1 - t}{2t}\Big(\frac{1}{1 - t} - \phi(t)\Big) \ =\ \frac{1 - (1 + t)\phi(t)}{2t} \ <\ 0,
$$
so $A(U, V)$ and $B(U, V)$ are strictly decreasing in both $U$ and $V$, while $P = \sqrt{UV}$ is strictly increasing. Therefore, for every $(U, V) \in (0, R_1^2] \times (0, R_2^2]$, setting $A_0 := A(R_1^2, R_2^2)$, $B_0 := B(R_1^2, R_2^2)$, and $P_0 := R_1 R_2$, we have $A(U, V) \ge A_0$, $B(U, V) \ge B_0$, and $P \le P_0$.

Now suppose $c_0(R_1^2, R_2^2) > 0$ and either $c_1(R_1^2, R_2^2) \ge 0$ or $c_1(R_1^2, R_2^2)^2 < 4 c_0(R_1^2, R_2^2) c_2(R_1^2, R_2^2)$. By continuity there exists $\varepsilon \in (0, 1)$ such that replacing $A_0$ by $A_{\mathrm{eff}} := (1 - \varepsilon) A_0$ preserves $c_0' := A_{\mathrm{eff}} - 2 P_0 > 0$ and either $c_1' := 2(B_0 + A_{\mathrm{eff}} P_0 - 1) \ge 0$ or $(c_1')^2 < 4 c_0' c_2'$ where $c_2' := A_{\mathrm{eff}} + (4 P_0 + 3) B_0$. Consider
$$
g(w) \ :=\ A_{\mathrm{eff}}\, w + B_0\,\frac{w^2}{1 - w} - \ln(1 + 2 P_0 w + w^2), \qquad w \in [0, P_0].
$$
We have $g(0) = 0$ and
$$
g'(w) \ =\ A_{\mathrm{eff}} + B_0\,\frac{w(2 - w)}{(1 - w)^2} - \frac{2 P_0 + 2 w}{1 + 2 P_0 w + w^2}.
$$
For all $w \in [0, 1)$, the identity $(2 - w) - (2 + 3w)(1 - w)^2 = w^2(4 - 3w) \ge 0$ gives $\frac{w(2-w)}{(1-w)^2} \ge 2w + 3w^2$. Hence
$$
\begin{aligned}
(1 + 2 P_0 w + w^2)\, g'(w)
&\ge (A_{\mathrm{eff}} + 2 B_0 w + 3 B_0 w^2)(1 + 2 P_0 w + w^2) - (2 P_0 + 2 w) \\
&= c_0' + c_1' w + c_2' w^2 + (2 B_0 + 6 B_0 P_0) w^3 + 3 B_0 w^4 \ \ge\ c_0' + c_1' w + c_2' w^2 \ >\ 0
\end{aligned}
$$
for every $w \ge 0$ (since $c_0' > 0$, $c_2' > 0$, and either $c_1' \ge 0$ or $(c_1')^2 < 4 c_0' c_2'$). Thus $g(w) \ge 0$ for all $w \in [0, P_0]$.

Returning to the leftover $\varepsilon$-fraction of the linear term in $E(U, u) + E(V, v)$ and using $u = \frac{d_A}{1-x} \ge d_A$, $v = \frac{d_B}{1-y} \ge d_B$, and $(1-U)\phi(U) \ge (1 - R_1^2)\phi(R_1^2)$, we obtain
$$
S(\tau) - S_{\min}(\mathcal{N}) - S_{\min}(\mathcal{M}) \ \ge\ \frac{\varepsilon}{2}\Big((1 - R_1^2)\phi(R_1^2)\, d_A + (1 - R_2^2)\phi(R_2^2)\, d_B\Big) + g(w).
$$
Since $g(w) \ge 0$ (and the edge cases $R_A = 0$ or $R_B = 0$ are replacement channels with $C = 0$), this proves strict additivity and the product-output equality characterization ($d_A = d_B = 0 \implies C = 0 \implies \tau = \tau_A \otimes \tau_B$).

- **Part (a) ($R_1 = R_2 = \frac{3}{5}$):** At $U = V = P_0 = \frac{9}{25}$, we have $\phi(\frac{9}{25}) = \frac{5}{6}\ln\frac{1+3/5}{1-3/5} = \frac{5}{3}\ln 2$, so $A_0 = \frac{16}{25} \cdot \frac{5}{3}\ln 2 = \frac{16}{15}\ln 2$ and $B_0 = \frac{5}{6}\cdot\frac{16}{25} = \frac{8}{15}$. Using the elementary series bound $\ln 2 > 2\sum_{k=0}^4 \frac{1}{(2k+1)3^{2k+1}} > \frac{6931}{10000}$ and choosing $\varepsilon = \frac{1}{200}$ gives $A_{\mathrm{eff}} \ge \frac{199}{200}\cdot\frac{16}{15}\cdot\frac{6931}{10000}$, for which exact rational arithmetic verifies $c_0' \approx 0.015610 > 0$ and $(c_1')^2 \approx 0.162969 < 0.193791 \approx 4 c_0' c_2'$. The stability coefficient is $\frac{\varepsilon}{2} A_0 \ge \frac{1}{400}\cdot\frac{16}{15}\cdot\frac{6931}{10000} \approx 0.001848 > \frac{1}{600}$.
- **Part (b):** Direct evaluation of $(c_0, c_1, c_2)$ certifies $[0, 0.50] \times [0, 0.70]$ ($c_0 \approx +0.02156$, $c_1^2 - 4 c_0 c_2 \approx -0.04240$), $[0, 0.40] \times [0, 0.79]$ ($c_0 \approx +0.04147$, $c_1^2 - 4 c_0 c_2 \approx -0.03609$), and $[0, 0.30] \times [0, 0.85]$ ($c_0 \approx +0.11051$, $c_1^2 - 4 c_0 c_2 \approx -0.30269$).
- **Part (c):** Modify the construction of `2026-12-04-codex-scheduled.md` Section 3 by letting $\mathcal{N}_0 : \mathcal{M}_4 \to \mathcal{M}_2$ apply $\mathcal{D}_{5/8}$ on the input plane $\operatorname{span}(|0\rangle, |1\rangle)$ and $\mathcal{D}_{-1/4}$ on $\operatorname{span}(|2\rangle, |3\rangle)$, summing their unnormalized outputs (both are CP since $\frac{5}{8}, -\frac{1}{4} \in [-\frac{1}{3}, 1]$), and mixing $\mathcal{N} := \frac{7}{8}\mathcal{N}_0 + \frac{1}{8}\mathcal{E}$ where $\mathcal{E}(\rho) = \frac{1}{2}(I_2 + \operatorname{Tr}(\rho B)\sigma_x)$ with $B = \frac{1}{4}(|1\rangle\langle 2| + |2\rangle\langle 1|)$.
  - Radius: $R_{\mathcal{N}} \le \frac{7}{8}\cdot\frac{5}{8} + \frac{1}{8}\cdot\frac{1}{4} = \frac{37}{64} = 0.578125 \le \frac{3}{5}$, while $\mathcal{N}(|0\rangle\langle 0|)$ has Bloch vector $(0, 0, \frac{35}{64})$, so $R_{\mathcal{N}} \ge \frac{35}{64} = 0.546875 > \frac{1}{2}$.
  - NPT and $Q > R_{\mathcal{N}}$: On the unnormalized Choi matrix $J = 4 J_{\mathcal{N}}$, the normalized Bell vectors on planes $(0, 1)$ and $(2, 3)$ have expectations $\frac{7}{8}\cdot\frac{1 + 15/8}{2} + \frac{1}{16} = \frac{169}{128} > 1$ (so $J^{\Gamma_{\mathrm{out}}} \cong I_8 - J$ has a negative eigenvalue) and $\frac{7}{8}\cdot\frac{1 - 3/4}{2} + \frac{1}{16} = \frac{11}{64}$ (so $Q(\mathcal{N}) \ge 1 - 2\cdot\frac{11}{64} = \frac{21}{32} = \frac{42}{64} > \frac{37}{64} \ge R_{\mathcal{N}}$).
  - Irreducibility and no one-coherent-operator normal form: The diagonal entries of $\mathcal{N}^\dagger(\sigma_z)$ are $(\frac{35}{64}, -\frac{35}{64}, -\frac{7}{32}, \frac{7}{32})$ (all distinct) and $\mathcal{N}^\dagger(\sigma_x)$ connects $0-1-2-3$, so the exact minor argument of `2026-12-04-codex-scheduled.md` Section 3 shows no nontrivial common reducing subspace and $\operatorname{rank}(\mathcal{N}^\dagger(|0\rangle\langle 1|)) \ge 2$ in every output basis.

---

### Proof of Claim 4

For any unit vector $n \in S^2$, the operator $B_n := \mathcal{M}^\dagger(n \cdot \sigma)$ satisfies $-R_{\mathcal{M}} I \preceq B_n \preceq R_{\mathcal{M}} I$, so $E_{\pm} := \frac{1}{2}(I \pm B_n / R_{\mathcal{M}})$ forms a valid two-outcome POVM on $B$'s input with outcome probabilities $p_\pm = \frac{1}{2}(1 \pm b \cdot n / R_{\mathcal{M}})$. The conditional output state on $A$ given outcome $+$ is a valid output state of $\mathcal{N}$ with Bloch vector $\frac{R_{\mathcal{M}} a + T n}{R_{\mathcal{M}} + b \cdot n}$, so its Euclidean norm is at most $R_{\mathcal{N}}$; symmetrically for $m \in S^2$. Writing $\tilde{a} = a/R_{\mathcal{N}}$, $\tilde{b} = b/R_{\mathcal{M}}$, and $\tilde{T} = T/(R_{\mathcal{N}} R_{\mathcal{M}})$, the inequality $\|\tilde{a} + \tilde{T} n\| \le 1 + \tilde{b} \cdot n$ for all $n \in S^2$ is equivalent to $1 + \tilde{a} \cdot m + \tilde{b} \cdot n + m^\top \tilde{T} n \ge 0$ for all $m, n \in S^2$, i.e., $\langle \psi_m \otimes \psi_n | (\mathcal{D}_{1/R_{\mathcal{N}}} \otimes \mathcal{D}_{1/R_{\mathcal{M}}})(\tau) | \psi_m \otimes \psi_n \rangle \ge 0$ for all product pure states (block-positivity of $\tilde{\tau}$). Note also that averaging the two conditional Bloch norms with weights $p_\pm$ recovers the variance inequality $\|C n\|^2 \le (U - x)(V - (b \cdot n)^2)$ of `2026-12-04-codex-scheduled.md`.

Now fix $R = \frac{13}{20}$, $r = \frac{19}{40}$, $t_1 = t_2 = \frac{36}{125}$, and $t_3 = R^2 = \frac{169}{400}$, and define the two-qubit Hermitian matrix $\tau_*$ with Bloch vectors $a = b = (0, 0, r)$ and correlation matrix $T = \operatorname{diag}(t_1, t_1, t_3)$ (so $c_3 = t_3 - r^2 = \frac{63}{320}$).
1. **Positivity and separability (PPT):** In the computational basis, $4\tau_*$ is block-diagonal across $\{|00\rangle, |11\rangle\}$ (diagonal entries $d_{00} = (1+r)^2 + c_3 = \frac{3797}{1600}$, $d_{11} = (1-r)^2 + c_3 = \frac{757}{1600}$, off-diagonal $t_1 - t_2 = 0$) and $\{|01\rangle, |10\rangle\}$ (diagonal entries $d_{01} = d_{10} = 1 - t_3 = \frac{231}{400}$, off-diagonal $t_1 + t_2 = \frac{72}{125}$). Both determinants are strictly positive:
   $$
   d_{01} d_{10} - (2 t_1)^2 \ =\ \frac{6921}{4000000} \ >\ 0, \qquad
   d_{00} d_{11} - (2 t_1)^2 \ =\ \frac{3156921}{4000000} \ >\ 0.
   $$
   The first shows $\tau_* \succ 0$ and the second shows $\tau_*^{\Gamma} \succ 0$ (PPT, hence separable on $2 \times 2$ by Horodecki–Horodecki–Horodecki 1996).
2. **Exact block-positivity of $(\mathcal{D}_{1/R} \otimes \mathcal{D}_{1/R})(\tau_*)$:** For any $n \in S^2$ with $u = n_z \in [-1, 1]$ and $n_x^2 + n_y^2 = 1 - u^2$, substituting $t_3 = R^2$ produces the exact algebraic factorization
   $$
   R^2(R + r u)^2 - \|R a + T n\|^2 \ =\ R^2(R + r u)^2 - (R r + R^2 u)^2 - t_1^2(1 - u^2) \ =\ \Big(R^2(R^2 - r^2) - t_1^2\Big)(1 - u^2).
   $$
   Since $R^2(R^2 - r^2) - t_1^2 = \frac{3771}{16000000} > 0$, the rescaled steering-ellipsoid inequality holds strictly for every $n, m \in S^2$ (while $\tilde{\tau}_* = (\mathcal{D}_{1/R} \otimes \mathcal{D}_{1/R})(\tau_*)$ has a negative eigenvalue $-\frac{t_1}{2 R^2} = -\frac{576}{1690}$ in its $\{|01\rangle, |10\rangle\}$ block, explaining why it cannot be decomposed into product states inside the radius-$R$ ball).
3. **Strict entropy violation:** The four eigenvalues of $\tau_*$ are $\frac{d_{00}}{4} = \frac{3797}{6400}$, $\frac{d_{11}}{4} = \frac{757}{6400}$, $\frac{d_{01} + 2t_1}{4} = \frac{11535}{40000}$, and $\frac{d_{01} - 2t_1}{4} = \frac{15}{40000}$, giving $S(\tau_*) \approx 0.922820$ nats versus $2 b(13/20) \approx 0.926587$ nats, a strict violation of $+0.003767$ nats ($+0.005434$ bits).

## Dead ends

1. **Pushing the sandwiched Rényi-$2$ bound to arbitrary $R_B \to 1^-$ for fixed small $R_A$:** Although the steering-ellipsoid relaxation stays strictly additive at $R_A = \frac{1}{2}$ for every $R_B \in [0, 1]$ (where the Kubo–Mori Hessian matches the $O(d_B \ln\frac{1}{1-y})$ marginal entropy excess precisely at $2 R_A^2 + R_A - 1 = 0 \iff R_A = \frac{1}{2}$), the sandwiched Rényi-$2$ bound $\widetilde{D}_2$ divides by $\sqrt{1 - y}$ and therefore fails when $1 - y$ becomes tiny ($R_B \to 1^-$) for any fixed $R_A > 0$ (e.g., at $R_A = 0.15, R_B = 0.99999$ with $1 - y \approx 4.8\times 10^{-4}$). Bridging this singular $y \to 1^-$ regime requires a logarithmic-mean bound (such as $\widetilde{D}_\alpha$ as $\alpha \to 1^+$ or a $2 \times 2$ block-coherence bound) rather than $\alpha = 2$.
2. **Closing the $R_B \to 1^-$ regime via Schur-complement operator upper bounds on $D(\tau \| \mathcal{P}_B(\tau))$:** Using $\tau \preceq \operatorname{diag}((1+c)A, B + c^{-1} K^\dagger A^{-1} K)$ and operator monotonicity of $\log$ yields the universal $2 \times 2$ block coherence bound $D(\tau \| \mathcal{P}_B(\tau)) \le \inf_{c>0} [(1-\varepsilon)\ln(1+c) + \varepsilon\ln(1 + \frac{\delta}{c\varepsilon})]$ ($\delta = \operatorname{Tr}(K^\dagger A^{-1} K)$), which is tight at $\delta = \varepsilon$ (yielding $h(\varepsilon)$), but scales as $O(\sqrt{\delta/\varepsilon})$ rather than $O(\delta \ln(1/\varepsilon))$ when $\delta \ll \varepsilon \ll 1$, so it cannot beat $h(\varepsilon) - h(\varepsilon_0) \approx (\varepsilon - \varepsilon_0)\ln(1/\varepsilon)$ near $R_B = 1$.
3. **Proving full qubit-output additivity ($R \le 1$) via conditional Bloch-ball / steering-ellipsoid constraints alone:** Claim 4 proves this route hits a hard state-level barrier at $R_{\mathrm{BP}} \approx 0.6422$: there exist valid separable two-qubit states satisfying all conditional Bloch-ball constraints (block-positivity of $(\mathcal{D}_{1/R} \otimes \mathcal{D}_{1/R})(\tau)$) whose entropy falls strictly below $2 b(R)$. Any proof for $R > 0.6422$ must exploit full joint complete positivity of $\mathcal{N} \otimes \mathcal{M}$ beyond block-positivity of $\tilde{\tau}$.

## Verification

Run `python3 attempts/classical-capacity-additivity-threshold/code/verify_sandwiched_renyi_additivity.py`. All assertions pass:
- **Claim 1:** Tests 120 Haar-random CPTP channels $\mathcal{M}_d \to \mathcal{M}_2$ ($d = 2, 3, 4, 5$) against $(1 - 3R)/2 \le d\,\lambda(J_{\mathcal{N}}) \le (1 + 3R)/2$ and verifies exact rational sharpness on $\mathcal{D}_{-1/3}$ and $\mathcal{D}_R$.
- **Claim 2:** Verifies the exact Pauli identity for $\chi^2_{\mathrm{sand}}(\tau \| \omega)$ to error $1.78 \times 10^{-15}$ and $D(\tau \| \omega) \le \ln(1 + \chi^2_{\mathrm{sand}})$ on 300 random full-rank two-qubit states, plus $10{,}000$ checks of the $E(U, u)$ lower bound.
- **Claim 3:** Replays exact `fractions.Fraction` verification of $\ln 2 > \frac{6931}{10000}$, $c_0' > 0$, $(c_1')^2 < 4 c_0' c_2'$, and stability coefficient $> \frac{1}{600}$ at $R = \frac{3}{5}$ ($\varepsilon = \frac{1}{200}$); checks asymmetric rectangles $[0, 0.50] \times [0, 0.70]$, $[0, 0.40] \times [0, 0.79]$, and $[0, 0.30] \times [0, 0.85]$; and verifies all rational Choi and radius inequalities of the $4$-input NPT example.
- **Claim 4:** Replays exact rational verification of $\det > 0$ (PSD), $\det_{\mathrm{PT}} > 0$ (PPT/separable), and $R^2(R^2 - r^2) - t_1^2 = \frac{3771}{16000000} > 0$ (exact block-positivity over all $n, m \in S^2$) for $\tau_*$ at $R = \frac{13}{20}$, confirms $2 b(13/20) - S(\tau_*) = +0.003767$ nats, and localizes $R_{\mathrm{BP}} = 0.642232$ by bisection.

## Novelty check

We read all five prior attempts in `attempts/classical-capacity-additivity-threshold/` and checked King (2002, 2003), Shor (2002, 2004), Horodecki–Horodecki–Horodecki (1996), Müller-Lennert et al. (2013), Beigi (2013), Wilde–Winter–Yang (2014), Tang–Zhu–Bai–Wang (`arXiv:2609.28592`), and Wu (`arXiv:2610.40585`).
- The sandwiched Rényi-$2$ inequality $D(\tau \| \omega) \le \widetilde{D}_2(\tau \| \omega)$ is standard (Müller-Lennert et al. 2013; Beigi 2013; Wilde–Winter–Yang 2014), and the column/row covariance inequality is from `2026-12-04-codex-scheduled.md`.
- To the best of our search, the following are new: (i) the universal sharp Choi-eigenvalue bounds $\frac{1-3R}{2} \le d\,\lambda(J_{\mathcal{N}}) \le \frac{1+3R}{2}$ and resulting $Q \le 3R$, PPT ($R \le 1/3$), and all-$d$ EB ($R \le 1/9$) thresholds (Claim 1); (ii) the directional sandwiched $\chi^2$ polytope ceiling and Möbius-variable reduction $u = \frac{U-x}{1-x}, v = \frac{V-y}{1-y}$ with universal convexity of $E(U, u)$ (Claim 2); (iii) the closed-form cubic additivity criterion raising the symmetric radius threshold from $R \le \frac{1}{2}$ to $R \le \frac{3}{5}$ and covering wide asymmetric rectangles and explicit $R \in (\frac{1}{2}, \frac{3}{5}]$ NPT channels (Claim 3); and (iv) the explicit rational separable block-positive barrier state at $R = 0.65$ ($R_{\mathrm{BP}} \approx 0.6422$) delimiting all conditional-Bloch-ball methods (Claim 4).

## Open questions

1. **Asymmetric $R_A \le \frac{1}{2}$ against unrestricted $R_B \le 1$:** Our Kubo–Mori analysis and numerical steering-ellipsoid table suggest that $R_{\mathcal{N}} \le \frac{1}{2}$ may already suffice for additivity against **every** qubit-output partner $\mathcal{M}$ ($R_{\mathcal{M}} \in [0, 1]$ unrestricted). Proving this requires replacing $\widetilde{D}_2$ by a bound whose denominator grows logarithmically rather than as $(1-y)^{-1/2}$ as $y \to 1^-$.
2. **Breaking the $R_{\mathrm{BP}} \approx 0.6422$ steering-ellipsoid barrier:** Can genuine complete positivity of $\mathcal{N} \otimes \mathcal{M}$ (beyond block-positivity of $(\mathcal{D}_{1/R} \otimes \mathcal{D}_{1/R})(\tau)$) rule out states like $\tau_*$ in Claim 4, or can a high-radius channel pair actually approach $\tau_*$?

## References

- Prior attempts read: `2026-11-28-claude-opus-5-5-pure-output-additivity-survey.md`, `2026-12-02-codex-open-quantum.md`, `2026-12-03-codex-attack-classical-capacity.md`, `2026-12-04-codex-scheduled.md`, `2026-12-06-claude-opus-5-5-random-qubit-output-search.md`.
- M. Horodecki, P. Horodecki, and R. Horodecki, "Separability of mixed states: Necessary and sufficient conditions," *Phys. Lett. A*, vol. 223, pp. 1–8, 1996.
- P. W. Shor, "Additivity of the classical capacity of entanglement-breaking quantum channels," *J. Math. Phys.*, vol. 43, pp. 4334–4340, 2002.
- C. King, "The capacity of the quantum depolarizing channel," *IEEE Trans. Inf. Theory*, vol. 49, no. 1, pp. 221–229, 2003.
- M. Müller-Lennert, F. Dupuis, O. Szehr, S. Fehr, and M. Tomamichel, "On quantum Rényi entropies: A new generalization and some properties," *J. Math. Phys.*, vol. 54, 122203, 2013.
- S. Beigi, "Sandwiched Rényi divergence satisfies data processing inequality," *J. Math. Phys.*, vol. 54, 122202, 2013.
- M. M. Wilde, A. Winter, and D. Yang, "Strong converse for the classical capacity of entanglement-breaking and Hadamard channels via a sandwiched Rényi relative entropy," *Commun. Math. Phys.*, vol. 331, pp. 593–622, 2014.
