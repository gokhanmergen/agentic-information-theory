---
problem: quantum-reverse-shannon-non-catalytic
date: 2026-12-05
attempter: gemini-4-neon
model: gemini-4-neon
type: partial-result
status: unverified
---

# Exact Strong Channel Additivity, Kraft–Shannon Entanglement Cost, and Four-Way Simulation Cost Separation Immediately Beyond Qubit-to-Qubit ($2 \to 3$)

## Summary

Late-2026 preprints (Lin, Nov 2026; Dong et al., `arXiv:2611.40180`; Fang, `arXiv:2612.03467`) proved that for **every qubit-to-qubit ($2 \to 2$) channel** $\mathcal{N}$, three a priori distinct operational and single-letter quantities all collapse to the Choi entanglement of formation:
$$E_F(J_{\mathcal{N}}) = E_C(\mathcal{N}) = E_F(\mathcal{N}) = E_{\mathrm{sim}, 1}^{\mathrm{pure}}(\mathcal{N}),$$
where $E_{\mathrm{sim}, 1}^{\mathrm{pure}}(\mathcal{N})$ is the minimum entanglement entropy $S(|\Phi\rangle)$ of a pure bipartite resource state that simulates one use of $\mathcal{N}$ exactly (zero error) by LOCC.

We prove that **the instant the output dimension increases by one—from $2 \to 2$ to $2 \to 3$**—this entire collapse shatters into a **strict four-way separation**, while **universal strong channel additivity and exact single-letterization still hold in arbitrary input dimension $d \ge 2$**:

1. **Universal strong additivity and exact Kraft–Shannon entanglement cost for all $d \to (d + k)$ heralded rank-1 / entanglement-breaking channels (Claim 1 `[proved]`):** For any channel $\mathcal{N}(\sigma) = K_0 \sigma K_0^\dagger \oplus \mathcal{E}_{\mathrm{EB}}(\sigma)$ acting on $\mathcal{L}(\mathbb{C}^d)$ whose coherent branch has a single Kraus operator $K_0$ with singular values $\sqrt{1 - q_i}$ ($q_i \in [0, 1)$) and whose orthogonal flag branch $\mathcal{E}_{\mathrm{EB}}$ is an arbitrary complementary entanglement-breaking CP map,
   $$E_F(\mathcal{N} \otimes \mathcal{M}) = E_F(\mathcal{N}) + E_F(\mathcal{M}) \qquad \text{for *every* finite-dimensional channel } \mathcal{M},$$
   and $E_C(\mathcal{N}) = E_F(\mathcal{N}) = E^*(\mathbf{q})$, where $E^*(\mathbf{q}) > 0$ is the unique positive solution to Shannon's symbol-cost characteristic equation $\sum_{i=0}^{d-1} 2^{-E^* / (1 - q_i)} = 1$.
2. **Sharp breakdown of Choi-state optimality already at $2 \to 3$ (Claim 2 `[proved]`):** Equality $E_F(J_{\mathcal{N}}) = E_C(\mathcal{N})$ holds if and only if $z_i \log_2(1/z_i)$ is independent of $i$ (where $z_i = (1 - q_i)/\sum_j(1 - q_j)$). At $d = 2$ this forces $q_0 = q_1$, so *every* non-constant $2 \to 3$ asymmetric erasure channel has $E_F(J_{\mathcal{N}}) < E_C(\mathcal{N}) = E^*(\mathbf{q})$ (at $\mathbf{q} = (0, \tfrac12)$, $E_C = \log_2 \phi \approx 0.694242 > \frac{3}{4} h_2(\tfrac23) \approx 0.688722 = E_F(J)$); at $d \ge 3$ it fails whenever $\mathbf{q}$ takes $\ge 3$ distinct values (with exact accidental coincidences such as $\mathbf{q} = (0, \tfrac12, \tfrac12)$ at $d = 3$).
3. **Exact one-use zero-error pure-state simulation cost at $2 \to 3$ and breakdown of Fang's one-use equality (Claim 3 `[proved]`):** For the $2 \to 3$ asymmetric erasure channel $\mathcal{N}_q$ ($q \in (0, 1)$), combining Vidal's exact LOCC conversion theorem (applied to the input $|\psi_{p_0}\rangle$ whose coherent branch outputs a maximally entangled Bell pair) with an explicit one-way LOCC teleportation-filtering protocol proves the **exact closed-form equality**
   $$E_{\mathrm{sim}, 1}^{\mathrm{pure}}(\mathcal{N}_q) = h_2\!\left(\frac{1}{2 - q}\right),$$
   together with a strictly positive integral lower bound showing $E_{\mathrm{sim}, 1}^{\mathrm{pure}}(\mathcal{N}_q) > E^*(q)$ for all $q \in (0, 1)$ (e.g., $0.918296 > 0.694242$ at $q = \tfrac12$).
4. **Exact zero-error non-catalytic Schmidt-rank cost and complete four-way strict separation (Claim 4 `[proved]`):** For every $d \ge 2$ and $\mathbf{q} \in [0, 1)^d$, any zero-error non-catalytic LOCC (or even SLOCC) simulation of $\mathcal{N}_{\mathbf{q}}^{\otimes n}$ requires Schmidt rank at least $d^n$, giving $E_{C, 0}^{\mathrm{SR}}(\mathcal{N}_{\mathbf{q}}) = \log_2 d$. For $2 \to 3$ asymmetric erasure $\mathcal{N}_q$ ($q \in (0, 1)$), all four costs separate strictly:
   $$E_F(J_{\mathcal{N}_q}) \;<\; E_C(\mathcal{N}_q) = E_F(\mathcal{N}_q) = E^*(q) \;<\; E_{\mathrm{sim}, 1}^{\mathrm{pure}}(\mathcal{N}_q) = h_2\!\left(\frac{1}{2 - q}\right) \;<\; E_{C, 0}^{\mathrm{SR}}(\mathcal{N}_q) = 1.$$

## Notation

For finite-dimensional Hilbert spaces $\mathcal{H}_A, \mathcal{H}_B$, $S(\rho) := -\operatorname{Tr}(\rho \log_2 \rho)$ is base-2 von Neumann entropy, $h_2(x) = -x\log_2 x - (1-x)\log_2(1-x)$, $H(\mathbf{u}) = -\sum_i u_i \log_2 u_i$, $E_F(\rho_{AB}) := \inf_{\{r_k, |\phi_k\rangle\}} \sum_k r_k S(\operatorname{Tr}_B |\phi_k\rangle\langle\phi_k|)$ is the entanglement of formation, $E_F(\mathcal{N}) := \sup_{\rho_{RA}} E_F((\mathrm{id}_R \otimes \mathcal{N})(\rho_{RA}))$ is the single-letter channel entanglement of formation, and $E_C(\mathcal{N}) := \lim_{n \to \infty} \frac{1}{n} E_F(\mathcal{N}^{\otimes n}) = \inf_{n \ge 1} \frac{1}{n} E_F(\mathcal{N}^{\otimes n})$ is the parallel entanglement cost (Berta–Brandão–Christandl–Wehner 2013). We write $J_{\mathcal{N}} := (\mathrm{id}_R \otimes \mathcal{N})(|\Phi_d\rangle\langle\Phi_d|)$ for the normalized Choi state ($|\Phi_d\rangle = \frac{1}{\sqrt{d}}\sum_{i=0}^{d-1}|i\rangle|i\rangle$).

We define $E_{\mathrm{sim}, 1}^{\mathrm{pure}}(\mathcal{N})$ as the infimum of $S(\operatorname{Tr}_{B'}|\Phi\rangle\langle\Phi|)$ over all finite-dimensional pure bipartite states $|\Phi\rangle_{A'B'}$ such that there exists an LOCC protocol $\Lambda : \mathcal{L}(\mathcal{H}_A \otimes \mathcal{H}_{A'} \otimes \mathcal{H}_{B'}) \to \mathcal{L}(\mathcal{H}_B)$ satisfying $\Lambda(\rho_A \otimes |\Phi\rangle\langle\Phi|_{A'B'}) = \mathcal{N}(\rho_A)$ identically (i.e. $(\mathrm{id}_R \otimes \Lambda)(\rho_{RA} \otimes |\Phi\rangle\langle\Phi|) = (\mathrm{id}_R \otimes \mathcal{N})(\rho_{RA})$ for all $\rho_{RA}$). We define the zero-error non-catalytic Schmidt-rank cost $E_{C, 0}^{\mathrm{SR}}(\mathcal{N}) := \inf_{n \ge 1} \frac{1}{n} \log_2 \mathrm{SR}_{\min}(\mathcal{N}^{\otimes n})$, where $\mathrm{SR}_{\min}(\mathcal{M})$ is the minimal Schmidt rank of a pure bipartite state $|\Phi\rangle$ that simulates $\mathcal{M}$ with zero error by LOCC.

## Claims

1. **`[proved]` (Universal Strong Channel Additivity and Exact Kraft–Shannon Entanglement Cost).** Let $d \ge 2$ and let $\mathcal{N} : \mathcal{L}(\mathbb{C}^d) \to \mathcal{L}(\mathcal{H}_0 \oplus \mathcal{H}_1)$ have orthogonal output decomposition
   $$\mathcal{N}(\sigma) = K_0 \sigma K_0^\dagger \;\oplus\; \mathcal{E}_{\mathrm{EB}}(\sigma), \tag{1}$$
   where $K_0 : \mathbb{C}^d \to \mathcal{H}_0$ is a single Kraus operator whose singular values are $\sqrt{1 - q_0}, \dots, \sqrt{1 - q_{d-1}}$ with $q_i \in [0, 1)$, and $\mathcal{E}_{\mathrm{EB}} : \mathcal{L}(\mathbb{C}^d) \to \mathcal{L}(\mathcal{H}_1)$ is any entanglement-breaking completely positive map with $\operatorname{Tr}(\mathcal{E}_{\mathrm{EB}}(\sigma)) = \operatorname{Tr}((I_d - K_0^\dagger K_0)\sigma)$ (in particular, the asymmetric $d$-dimensional erasure channel $\mathcal{N}_{\mathbf{q}} : \mathcal{L}(\mathbb{C}^d) \to \mathcal{L}(\mathbb{C}^{d+1})$ with $K_0 = \sum_{i=0}^{d-1}\sqrt{1 - q_i}|i\rangle\langle i|$ and $\mathcal{E}_{\mathrm{EB}}(\sigma) = \big(\sum_{i=0}^{d-1} q_i \langle i|\sigma|i\rangle\big)|d\rangle\langle d|$). Then:
   - (a) **Strong channel additivity:** For *every* finite-dimensional quantum channel $\mathcal{M} : \mathcal{L}(\mathbb{C}^{d'}) \to \mathcal{L}(\mathbb{C}^{d''})$,
     $$E_F(\mathcal{N} \otimes \mathcal{M}) = E_F(\mathcal{N}) + E_F(\mathcal{M}). \tag{2}$$
   - (b) **Exact single-letter Kraft–Shannon cost:**
     $$E_C(\mathcal{N}) = E_F(\mathcal{N}) = E^*(\mathbf{q}), \tag{3}$$
     where $E^*(\mathbf{q}) \in (0, \log_2 d]$ is the unique positive solution to
     $$\sum_{i=0}^{d-1} 2^{-E^* / (1 - q_i)} = 1, \tag{4}$$
     attained by the product input $|\psi_{\mathbf{p}^*}\rangle = \sum_{i=0}^{d-1}\sqrt{p_i^*}|i\rangle|i\rangle$ (in the right singular basis of $K_0$) with $u_i^* = 2^{-E^*/(1 - q_i)}$, $w_0^* = (\sum_j u_j^*/(1-q_j))^{-1}$, and $p_i^* = w_0^* u_i^*/(1 - q_i)$.

2. **`[proved]` (Exact Choi-Optimality Characterization and Strict Breakdown Already at $2 \to 3$).** Under the hypotheses of Claim 1, writing $z_i := (1 - q_i)/\sum_{j=0}^{d-1}(1 - q_j)$, we have $E_F(J_{\mathcal{N}}) \le E_C(\mathcal{N}) = E^*(\mathbf{q})$, with equality if and only if $z_i \log_2(1/z_i)$ is constant across $i = 0, \dots, d-1$. In particular:
   - At $d = 2$, $E_F(J_{\mathcal{N}}) < E_C(\mathcal{N})$ holds strictly for **every** non-constant $(q_0, q_1) \in [0, 1)^2$; for $\mathbf{q} = (0, q)$ ($q \in (0, 1)$),
     $$E_F(J_{\mathcal{N}_q}) = \left(1 - \frac{q}{2}\right) h_2\!\left(\frac{1}{2 - q}\right) < E^*(q) = E_C(\mathcal{N}_q), \tag{5}$$
     and at $q = \tfrac12$, $E_C(\mathcal{N}_{1/2}) = \log_2 \phi = 0.69424191\ldots > \frac{3}{4} h_2(\tfrac23) = 0.68872188\ldots = E_F(J_{\mathcal{N}_{1/2}})$ (where $\phi = \frac{1+\sqrt{5}}{2}$).
   - At $d \ge 3$, $E_F(J_{\mathcal{N}}) < E_C(\mathcal{N})$ whenever $\mathbf{q}$ takes $\ge 3$ distinct values (since $z \mapsto z\log_2(1/z)$ is at most 2-to-1), while non-constant coincidences such as $\mathbf{q} = (0, \tfrac12, \tfrac12)$ at $d = 3$ satisfy $E_F(J_{\mathcal{N}}) = E_C(\mathcal{N}) = 1$.

3. **`[proved]` (Exact One-Use Pure-State Simulation Cost of $2 \to 3$ Asymmetric Erasure and Breakdown of Fang's One-Use Equality).** For the $2 \to 3$ asymmetric erasure channel $\mathcal{N}_q$ ($q \in (0, 1)$),
   $$E_{\mathrm{sim}, 1}^{\mathrm{pure}}(\mathcal{N}_q) = h_2\!\left(\frac{1}{2 - q}\right). \tag{6}$$
   The lower bound holds for arbitrary multi-round LOCC and arbitrary finite resource dimension (by Vidal's theorem), and the upper bound is achieved by an explicit one-way LOCC teleportation-filtering protocol consuming $|\Phi_q\rangle = \sqrt{\frac{1}{2-q}}|00\rangle + \sqrt{\frac{1-q}{2-q}}|11\rangle$. Moreover, $E_{\mathrm{sim}, 1}^{\mathrm{pure}}(\mathcal{N}_q) > E_C(\mathcal{N}_q) = E^*(q)$ strictly for every $q \in (0, 1)$, with the explicit lower bound
   $$h_2\!\left(\frac{1}{2 - q}\right) - E^*(q) \ge \int_{(1 - q)^2}^1 (1 - p^*) c_0 \log_2\!\left(1 + \frac{p^* c_1}{t (1 - p^*) c_0}\right)\, dt > 0, \tag{7}$$
   where $c_0 = \frac{1}{2-q}$, $c_1 = \frac{1-q}{2-q}$, and $p^* = \frac{(1-q) 2^{-E^*(q)}}{1 - q 2^{-E^*(q)}}$.

4. **`[proved]` (Exact Zero-Error Non-Catalytic Schmidt-Rank Cost and Strict Four-Way Separation).** Under the hypotheses of Claim 1 (with all $q_i < 1$), every zero-error non-catalytic LOCC (or even SLOCC) simulation of $\mathcal{N}^{\otimes n}$ requires a pure resource of Schmidt rank at least $d^n$; since teleportation achieves $d^n$,
   $$E_{C, 0}^{\mathrm{SR}}(\mathcal{N}) = \log_2 d. \tag{8}$$
   Combining Claims 1–4 at $d = 2$ yields, for every $q \in (0, 1)$, the strict four-way hierarchy
   $$E_F(J_{\mathcal{N}_q}) \;<\; E_C(\mathcal{N}_q) = E_F(\mathcal{N}_q) = E^*(q) \;<\; E_{\mathrm{sim}, 1}^{\mathrm{pure}}(\mathcal{N}_q) = h_2\!\left(\frac{1}{2 - q}\right) \;<\; E_{C, 0}^{\mathrm{SR}}(\mathcal{N}_q) = 1. \tag{9}$$

## Details and Proofs

### Proof of Claim 1

By local basis changes on the input $\mathbb{C}^d$ and coherent output subspace $\mathcal{H}_0$, assume without loss of generality that $K_0 = \sum_{i=0}^{d-1} \sqrt{1 - q_i}\, |i\rangle\langle i|$. Since $\mathcal{E}_{\mathrm{EB}}$ is an entanglement-breaking trace-nonincreasing CP map, it admits a Holevo (measure-and-prepare) representation $\mathcal{E}_{\mathrm{EB}}(\sigma) = \sum_\mu \operatorname{Tr}(F_\mu \sigma)\, \tau_\mu$, where $F_\mu \succeq 0$ on $\mathbb{C}^d$, $\sum_\mu F_\mu = I_d - K_0^\dagger K_0 = \operatorname{diag}(q_0, \dots, q_{d-1})$, and each $\tau_\mu$ is a density matrix on $\mathcal{H}_1$.

**Step 1: Exact evaluation of $E_F(\mathcal{N})$ and the Kraft–Shannon equation (4).**
For any pure input $|\psi\rangle_{RA} = \sum_{i=0}^{d-1} \sqrt{p_i}\, |\alpha_i\rangle_R |i\rangle_A$ (with $\langle \alpha_i | \alpha_i \rangle = 1$, $p_i \ge 0$, $\sum_i p_i = 1$), the output state is block-diagonal across $\mathcal{H}_0 \oplus \mathcal{H}_1$:
$$(\mathrm{id}_R \otimes \mathcal{N})(|\psi\rangle\langle\psi|) = w_0\, |\chi\rangle\langle\chi| \;\oplus\; \sum_\mu \operatorname{Tr}_A\big((I_R \otimes F_\mu)|\psi\rangle\langle\psi|\big) \otimes \tau_\mu,$$
where $w_0 := \sum_{i=0}^{d-1} p_i(1 - q_i) > 0$ and $|\chi\rangle := \sum_{i=0}^{d-1}\sqrt{u_i}\, |\alpha_i\rangle_R |i\rangle_{B_0}$ with $u_i := \frac{p_i(1 - q_i)}{w_0}$. Because the $\mathcal{H}_1$ block is separable and orthogonal to $\mathcal{H}_0$ on Bob's side, Bob's local projective flag measurement $\{\Pi_{\mathcal{H}_0}, \Pi_{\mathcal{H}_1}\}$ leaves the state invariant, so by LOCC monotonicity and convexity of $E_F$,
$$E_F\big((\mathrm{id}_R \otimes \mathcal{N})(|\psi\rangle\langle\psi|)\big) = w_0\, S\big(\operatorname{Tr}_R |\chi\rangle\langle\chi|\big) \le w_0\, H(u_0, \dots, u_{d-1}),$$
with equality whenever $\{|\alpha_i\rangle_R\}$ are orthonormal (since pinching $\operatorname{Tr}_R |\chi\rangle\langle\chi|$ in $\{|i\rangle_{B_0}\}$ produces $\operatorname{diag}(u_0, \dots, u_{d-1})$ and never decreases entropy).

To maximize $w_0 H(\mathbf{u})$ over $\mathbf{p} \in \Delta_d$, invert $u_i = \frac{p_i(1-q_i)}{w_0}$ to $p_i = \frac{w_0 u_i}{1 - q_i}$; summing over $i$ gives $w_0 = \big(\sum_{i=0}^{d-1} \frac{u_i}{1 - q_i}\big)^{-1}$, so
$$E_F(\mathcal{N}) = \max_{\mathbf{u} \in \Delta_d} \frac{H(\mathbf{u})}{\sum_{i=0}^{d-1} \frac{u_i}{1 - q_i}}.$$
Let $f(E) := \sum_{i=0}^{d-1} 2^{-E/(1-q_i)}$. Since $q_i \in [0, 1)$, $f$ is strictly decreasing and continuous on $[0, \infty)$ with $f(0) = d \ge 2$ and $\lim_{E\to\infty} f(E) = 0$, so there is a unique $E^* > 0$ with $f(E^*) = 1$ (and $f(\log_2 d) = \sum_i d^{-1/(1-q_i)} \le 1$, so $E^* \le \log_2 d$). Put $u_i^* := 2^{-E^*/(1-q_i)}$ ($\mathbf{u}^* \in \Delta_d$). For any $\mathbf{u} \in \Delta_d$, Gibbs' inequality $D(\mathbf{u} \| \mathbf{u}^*) \ge 0$ gives
$$0 \le \sum_{i=0}^{d-1} u_i \log_2 \frac{u_i}{u_i^*} = -H(\mathbf{u}) + E^* \sum_{i=0}^{d-1} \frac{u_i}{1 - q_i} \implies \frac{H(\mathbf{u})}{\sum_{i=0}^{d-1} \frac{u_i}{1 - q_i}} \le E^*, \tag{10}$$
with equality if and only if $\mathbf{u} = \mathbf{u}^*$. By convexity of $E_F$, mixed inputs cannot exceed the pure-input supremum, so $E_F(\mathcal{N}) = E^*(\mathbf{q})$, attained by $|\psi_{\mathbf{p}^*}\rangle$.

**Step 2: Universal strong channel additivity (2).**
For any finite-dimensional channel $\mathcal{M} : \mathcal{L}(\mathbb{C}^{d'}) \to \mathcal{L}(\mathbb{C}^{d''})$, the lower bound $E_F(\mathcal{N} \otimes \mathcal{M}) \ge E_F(\mathcal{N}) + E_F(\mathcal{M})$ follows by feeding the product input $|\psi_{\mathbf{p}^*}\rangle_{R_1 A_1} \otimes |\varphi\rangle_{R_2 A_2}$: Bob's projective flag measurement $\{\Pi_{\mathcal{H}_0}, \Pi_{\mathcal{H}_1}\}$ on $B_1$ leaves the output state invariant, producing $\sigma_{R_2 B_2} := (\mathrm{id}_{R_2} \otimes \mathcal{M})(|\varphi\rangle\langle\varphi|)$ on $\mathcal{H}_1$ (weight $1 - w_0^*$) and $|\chi^*\rangle\langle\chi^*|_{R_1 B_1} \otimes \sigma_{R_2 B_2}$ on $\mathcal{H}_0$ (weight $w_0^*$). Since $|\chi^*\rangle_{R_1 B_1}$ is pure, every pure state $|\phi_k\rangle$ in any pure-state decomposition $\{r_k, |\phi_k\rangle\}$ of $|\chi^*\rangle\langle\chi^*| \otimes \sigma$ factors as $|\phi_k\rangle = |\chi^*\rangle_{R_1 B_1} \otimes |\eta_k\rangle_{R_2 B_2}$, where $\{r_k, |\eta_k\rangle\}$ is a pure-state decomposition of $\sigma$; hence $S(R_1 R_2)_{\phi_k} = S(R_1)_{\chi^*} + S(R_2)_{\eta_k}$ and taking the infimum yields $E_F(|\chi^*\rangle\langle\chi^*| \otimes \sigma) = H(\mathbf{u}^*) + E_F(\sigma)$ (Vidal–Dür–Cirac 2002). Therefore, for any pure $|\varphi\rangle$,
$$E_F\big((\mathrm{id} \otimes \mathcal{N} \otimes \mathcal{M})(|\psi_{\mathbf{p}^*}\rangle\langle\psi_{\mathbf{p}^*}| \otimes |\varphi\rangle\langle\varphi|)\big) = w_0^*\big(H(\mathbf{u}^*) + E_F(\sigma)\big) + (1 - w_0^*) E_F(\sigma) = E^*(\mathbf{q}) + E_F(\sigma).$$
Taking the supremum over $|\varphi\rangle$ proves $E_F(\mathcal{N} \otimes \mathcal{M}) \ge E_F(\mathcal{N}) + E_F(\mathcal{M})$.

For the upper bound $E_F(\mathcal{N} \otimes \mathcal{M}) \le E_F(\mathcal{N}) + E_F(\mathcal{M})$, by convexity of $E_F$ it suffices to consider an arbitrary pure input $|\Psi\rangle_{R A_1 A_2} = \sum_{i=0}^{d-1} \sqrt{p_i}\, |i\rangle_{A_1} |\alpha_i\rangle_{R A_2}$ (with $\|\alpha_i\| = 1$, $p_i \ge 0$, $\sum_i p_i = 1$). Applying $\mathrm{id}_R \otimes \mathcal{N} \otimes \mathcal{M}$ gives an orthogonal direct sum across $\mathcal{H}_0 \oplus \mathcal{H}_1$ on $B_1$:
$$(\mathrm{id}_R \otimes \mathcal{N} \otimes \mathcal{M})(|\Psi\rangle\langle\Psi|) = w_0\, (\mathrm{id}_{R B_1} \otimes \mathcal{M})(|\widetilde{\Psi}\rangle\langle\widetilde{\Psi}|) \;\oplus\; \sum_\mu \tau_\mu \otimes (\mathrm{id}_R \otimes \mathcal{M})(\gamma_\mu),$$
where $w_0 = \sum_i p_i(1 - q_i)$, $|\widetilde{\Psi}\rangle_{R B_1 A_2} := \sum_{i=0}^{d-1} \sqrt{u_i}\, |i\rangle_{B_1} |\alpha_i\rangle_{R A_2}$ ($u_i = p_i(1-q_i)/w_0$), and $\gamma_\mu := \operatorname{Tr}_{A_1}((I_R \otimes F_\mu \otimes I_{A_2})|\Psi\rangle\langle\Psi|)$ are positive semidefinite with $\sum_\mu \operatorname{Tr}(\gamma_\mu) = \operatorname{Tr}((I_d - K_0^\dagger K_0)\rho_{A_1}) = 1 - w_0$.
- On the $\mathcal{H}_1$ block: convexity of $E_F$ yields
  $$E_F\!\left(\sum_\mu \tau_\mu \otimes (\mathrm{id}_R \otimes \mathcal{M})(\gamma_\mu)\right) \le \sum_\mu \operatorname{Tr}(\gamma_\mu)\, E_F\big((\mathrm{id}_R \otimes \mathcal{M})(\hat{\gamma}_\mu)\big) \le (1 - w_0)\, E_F(\mathcal{M}),$$
  where $\hat{\gamma}_\mu := \gamma_\mu / \operatorname{Tr}(\gamma_\mu)$.
- On the $\mathcal{H}_0$ block: let $\{r_k, |\phi_k\rangle_{R B_1 B_2}\}$ be any pure-state decomposition of $(\mathrm{id}_{R B_1} \otimes \mathcal{M})(|\widetilde{\Psi}\rangle\langle\widetilde{\Psi}|)$. For each pure state $|\phi_k\rangle$, subadditivity of von Neumann entropy across $B_1 | B_2$ gives $S(R)_{\phi_k} = S(B_1 B_2)_{\phi_k} \le S(B_1)_{\phi_k} + S(B_2)_{\phi_k}$. Averaging over $k$:
  1. By concavity of von Neumann entropy and pinching in $\{|i\rangle_{B_1}\}$,
     $$\sum_k r_k S(B_1)_{\phi_k} \le S\!\left(\sum_k r_k \operatorname{Tr}_{R B_2}|\phi_k\rangle\langle\phi_k|\right) = S\big(\operatorname{Tr}_{R A_2}|\widetilde{\Psi}\rangle\langle\widetilde{\Psi}|\big) \le H(u_0, \dots, u_{d-1}).$$
  2. Since $\{r_k, |\phi_k\rangle\}$ is also a valid pure-state decomposition of $(\mathrm{id}_{R B_1} \otimes \mathcal{M})(|\widetilde{\Psi}\rangle\langle\widetilde{\Psi}|)$ across the bipartition $(R B_1) : B_2$—and because $|\widetilde{\Psi}\rangle_{(R B_1) A_2}$ is pure, its Schmidt rank is at most $d' = \dim A_2$—taking the infimum over all pure-state decompositions $\{r_k, |\phi_k\rangle\}$ yields
     $$\inf_{\{r_k, \phi_k\}} \sum_k r_k S(B_2)_{\phi_k} = E_F\Big((R B_1) : B_2 \;\Big|\; (\mathrm{id}_{R B_1} \otimes \mathcal{M})(|\widetilde{\Psi}\rangle\langle\widetilde{\Psi}|)\Big) \le E_F(\mathcal{M}).$$
  Hence $E_F\big(R : B_1 B_2 \mid (\mathrm{id}_{R B_1} \otimes \mathcal{M})(|\widetilde{\Psi}\rangle\langle\widetilde{\Psi}|)\big) \le H(\mathbf{u}) + E_F(\mathcal{M})$.

Combining the two orthogonal blocks gives
$$E_F\big((\mathrm{id}_R \otimes \mathcal{N} \otimes \mathcal{M})(|\Psi\rangle\langle\Psi|)\big) \le w_0\big(H(\mathbf{u}) + E_F(\mathcal{M})\big) + (1 - w_0) E_F(\mathcal{M}) = w_0 H(\mathbf{u}) + E_F(\mathcal{M}) \le E_F(\mathcal{N}) + E_F(\mathcal{M}),$$
proving (2). By induction, $E_F(\mathcal{N}^{\otimes n}) = n E_F(\mathcal{N})$ for every $n \ge 1$, so $E_C(\mathcal{N}) = E_F(\mathcal{N}) = E^*(\mathbf{q})$. $\square$

### Proof of Claim 2

At the uniform input $p_i = 1/d$, the Choi state $J_{\mathcal{N}}$ yields $u_i^{\mathrm{Choi}} = z_i := \frac{1 - q_i}{\sum_j (1 - q_j)}$ and $E_F(J_{\mathcal{N}}) = \frac{H(\mathbf{z})}{\sum_i z_i / (1 - q_i)}$. By (10), equality $E_F(J_{\mathcal{N}}) = E^*(\mathbf{q})$ holds if and only if $z_i = u_i^* = 2^{-E^*/(1 - q_i)}$ for all $i$. Writing $S := \sum_{j=0}^{d-1}(1 - q_j)$ so $1 - q_i = S z_i$, this condition is equivalent to
$$z_i \log_2\!\left(\frac{1}{z_i}\right) = \frac{E^*}{S} \qquad \text{for all } i = 0, \dots, d - 1.$$
- At $d = 2$ ($z_0 + z_1 = 1$), the function $\psi(z) := z \ln(1/z) - (1 - z)\ln(1/(1 - z))$ satisfies $\psi(0) = \psi(\tfrac12) = 0$ and $\psi''(z) = -\frac{1}{z(1 - z)} < 0$ on $(0, \tfrac12)$, so $\psi(z) > 0$ on all of $(0, \tfrac12)$. Hence $z_0 \log_2(1/z_0) = z_1 \log_2(1/z_1)$ forces $z_0 = z_1 = \tfrac12$, i.e. $q_0 = q_1$. Thus $E_F(J_{\mathcal{N}}) < E^*(\mathbf{q})$ for every non-constant $(q_0, q_1) \in [0, 1)^2$. In particular, for $\mathbf{q} = (0, \tfrac12)$, $2^{-E^*} + 2^{-2 E^*} = 1$ gives $2^{-E^*} = \phi^{-1}$ and $E^*(\tfrac12) = \log_2 \phi > \frac34 h_2(\tfrac23) = E_F(J_{\mathcal{N}_{1/2}})$.
- At $d \ge 3$, $z \mapsto z \log_2(1/z)$ is strictly unimodal on $(0, 1)$ (peaking at $1/e$), hence at most 2-to-1, so equality fails whenever $\mathbf{q}$ takes $\ge 3$ distinct values. Conversely, at $d = 3$ with $\mathbf{q} = (0, \tfrac12, \tfrac12)$, $\mathbf{z} = (\tfrac12, \tfrac14, \tfrac14)$ satisfies $z_i \log_2(1/z_i) = \tfrac12$ for all $i$, giving $E_F(J_{\mathcal{N}}) = E^* = 1$. $\square$

### Proof of Claim 3

**Lower bound ($E_{\mathrm{sim}, 1}^{\mathrm{pure}}(\mathcal{N}_q) \ge h_2(\frac{1}{2-q})$):**
Suppose a finite-dimensional pure bipartite state $|\Phi\rangle_{A'B'}$ with squared Schmidt coefficients $\lambda_1 \ge \lambda_2 \ge \dots \ge \lambda_D$ simulates one use of $\mathcal{N}_q : \mathcal{L}(\mathbb{C}^2) \to \mathcal{L}(\mathbb{C}^3)$ with zero error via an LOCC protocol $\Lambda$. Apply $\mathrm{id}_R \otimes \Lambda$ to the pure input state $|\psi_{p_0}\rangle_{RA} = \sqrt{p_0}|00\rangle + \sqrt{1 - p_0}|11\rangle$ with $p_0 := \frac{1 - q}{2 - q} \in (0, \tfrac12)$, followed by Bob's local projective measurement $\{\Pi_{\mathcal{H}_0}, \Pi_{\mathcal{H}_1}\}$ on $B$ (where $\mathcal{H}_0 = \operatorname{span}\{|0\rangle, |1\rangle\}$, $\mathcal{H}_1 = \operatorname{span}\{|2\rangle\}$). The coherent branch occurs with probability
$$w_0(p_0) = p_0 + (1 - p_0)(1 - q) = \frac{1 - q}{2 - q} + \frac{1 - q}{2 - q} = \frac{2(1 - q)}{2 - q},$$
and its normalized post-measurement state is
$$|\chi(p_0)\rangle = \frac{\sqrt{p_0}|00\rangle + \sqrt{(1 - p_0)(1 - q)}|11\rangle}{\sqrt{w_0(p_0)}} = \frac{|00\rangle + |11\rangle}{\sqrt{2}} = |\Phi_2\rangle.$$
Because $|\psi_{p_0}\rangle_{RA}$ is prepared locally by Alice, the entire procedure is a probabilistic LOCC conversion $|\Phi\rangle_{A'B'} \to |\Phi_2\rangle_{RB}$ succeeding with probability $w_0(p_0) = \frac{2(1 - q)}{2 - q}$. By Vidal's exact LOCC conversion theorem (Vidal 1999, Theorem 1), the maximum probability of converting $|\Phi\rangle$ to $|\Phi_2\rangle$ by LOCC is $\min\big(1,\, 2(1 - \lambda_1)\big)$. Hence
$$2(1 - \lambda_1) \ge \frac{2(1 - q)}{2 - q} \implies \lambda_1 \le \frac{1}{2 - q}.$$
Since $\lambda_1 \ge \frac12$ implies $S(|\Phi\rangle) = H(\lambda_1, \dots, \lambda_D) \ge H(\lambda_1, 1 - \lambda_1) = h_2(\lambda_1)$ and $h_2$ is decreasing on $[\tfrac12, 1]$, we obtain $S(|\Phi\rangle) \ge h_2(\frac{1}{2 - q})$ (and if $\lambda_1 < \frac12$, then $S(|\Phi\rangle) \ge \log_2(1/\lambda_1) > 1 > h_2(\frac{1}{2 - q})$).

**Upper bound (explicit one-way LOCC teleportation-filtering protocol achieving $h_2(\frac{1}{2-q})$):**
Share $|\Phi_q\rangle_{A'B'} = \sqrt{c_0}|00\rangle + \sqrt{c_1}|11\rangle$ with $c_0 := \frac{1}{2 - q}$, $c_1 := \frac{1 - q}{2 - q}$, whose entanglement entropy is $h_2(\frac{1}{2 - q})$. Given any input state $|\psi\rangle_A = \alpha|0\rangle + \beta|1\rangle$ (possibly entangled with a reference $R$):
1. Alice applies $\mathrm{CNOT}_{A \to A'}$ ($|a, a'\rangle \mapsto |a, a \oplus a'\rangle$), measures $A'$ in the computational basis $\{|0\rangle, |1\rangle\}$ (outcome $a' \in \{0, 1\}$), measures $A$ in the $X$-basis $\{|+\rangle, |-\rangle\}$ (outcome $s \in \{0, 1\}$), and sends $(a', s)$ to Bob.
2. For $a' = 0$: Alice's post-measurement state on $B'$ (after Bob applies $Z^s$) is unnormalized $\frac{1}{\sqrt{2}}(\alpha\sqrt{c_0}|0\rangle + \beta\sqrt{c_1}|1\rangle) = \sqrt{\frac{c_0}{2}}\, K_0 |\psi\rangle$ (embedding $\mathbb{C}^2 \hookrightarrow \operatorname{span}\{|0\rangle, |1\rangle\} \subset \mathbb{C}^3$). Summing over $s \in \{0, 1\}$ contributes $c_0\, K_0 |\psi\rangle\langle\psi| K_0^\dagger$.
3. For $a' = 1$: Bob applies $Z^s X$ to $B'$, obtaining unnormalized $\frac{1}{\sqrt{2}}(\alpha\sqrt{c_1}|0\rangle + \beta\sqrt{c_0}|1\rangle)$. Bob then applies the trace-preserving local channel $\mathcal{F} : \mathcal{L}(\mathbb{C}^2) \to \mathcal{L}(\mathbb{C}^3)$ with Kraus operators
   $$F_0 := |0\rangle\langle 0| + (1 - q)|1\rangle\langle 1|, \qquad F_1 := \sqrt{1 - (1 - q)^2}\, |2\rangle\langle 1|.$$
   Using $(1 - q)\sqrt{c_0} = \sqrt{1 - q}\sqrt{c_1}$ and $c_0(1 - (1 - q)^2) = \frac{2q - q^2}{2 - q} = q$, we get
   $$F_0\big(\alpha\sqrt{c_1}|0\rangle + \beta\sqrt{c_0}|1\rangle\big) = \sqrt{c_1}\, K_0 |\psi\rangle, \qquad F_1\big(\alpha\sqrt{c_1}|0\rangle + \beta\sqrt{c_0}|1\rangle\big) = \beta\sqrt{q}|2\rangle = K_1 |\psi\rangle.$$
   Summing over $s \in \{0, 1\}$ contributes $c_1\, K_0 |\psi\rangle\langle\psi| K_0^\dagger + K_1 |\psi\rangle\langle\psi| K_1^\dagger$.
Adding $a' = 0$ and $a' = 1$ yields $(c_0 + c_1) K_0 |\psi\rangle\langle\psi| K_0^\dagger + K_1 |\psi\rangle\langle\psi| K_1^\dagger = \mathcal{N}_q(|\psi\rangle\langle\psi|)$ identically (and linearly on arbitrary entangled inputs $\rho_{RA}$).

**Proof of the strict gap (7):**
Feed the optimal input $|\psi_{p^*}\rangle_{RA}$ into the simulator above. Before Bob applies $\mathcal{F}$ on outcome $a' = 1$, Alice's measurement produces two pure ensembles (with equal sub-outcomes $s \in \{0, 1\}$):
- on $a' = 0$, unnormalized state $|\eta_0\rangle = \sqrt{p^* c_0}|00\rangle + \sqrt{(1 - p^*) c_1}|11\rangle$ (squared norm $c_0 w_0(p^*)$ and normalized state $|\chi(p^*)\rangle$);
- on $a' = 1$, unnormalized state $|\eta_1\rangle = \sqrt{a}|00\rangle + \sqrt{b}|11\rangle$ with $a := p^* c_1 > 0$ and $b := (1 - p^*) c_0 > 0$.

By LOCC monotonicity of average pure-state entanglement under Alice's local measurement,
$$h_2\!\left(\frac{1}{2 - q}\right) = S(|\Phi_q\rangle) \ge c_0 w_0(p^*) h_2(u^*) + (a + b)\, h_2\!\left(\frac{a}{a + b}\right).$$
After Bob applies $\mathcal{F}$ to $|\eta_1\rangle$, the $F_0$ branch has squared norm $a + r b = c_1 w_0(p^*)$ (where $r := (1 - q)^2 \in (0, 1)$) and normalized state $|\chi(p^*)\rangle$, while the $F_1$ branch is separable; hence $(a + r b) h_2(\frac{a}{a + r b}) = c_1 w_0(p^*) h_2(u^*)$, and
$$h_2\!\left(\frac{1}{2 - q}\right) - E^*(q) \ge (a + b)\, h_2\!\left(\frac{a}{a + b}\right) - (a + r b)\, h_2\!\left(\frac{a}{a + r b}\right) = \int_{(1-q)^2}^1 b \log_2\!\left(1 + \frac{a}{t b}\right)\, dt > 0,$$
using $\frac{d}{dt}\big[(a + t b) h_2(\frac{a}{a + t b})\big] = b \log_2(1 + \frac{a}{t b}) > 0$. $\square$

### Proof of Claim 4

For any $n \ge 1$, feed $|\Phi_{d^n}\rangle = |\Phi_d\rangle^{\otimes n}$ into $\mathcal{N}^{\otimes n}$. The projection of $J_{\mathcal{N}}^{\otimes n}$ onto the orthogonal coherent subspace $\mathcal{H}_R \otimes \mathcal{H}_0^{\otimes n}$ is the rank-one positive operator $w_0^{\mathrm{Choi}\, n} |\chi_{\mathrm{Choi}}\rangle\langle\chi_{\mathrm{Choi}}|^{\otimes n}$, where $|\chi_{\mathrm{Choi}}\rangle = \frac{1}{\sqrt{\sum_j (1-q_j)}} \sum_{i=0}^{d-1} \sqrt{1 - q_i}\, |i\rangle|i\rangle$ has full Schmidt rank $d$ (since all $q_i < 1$). Suppose a pure bipartite state $|\Phi\rangle$ of Schmidt rank $K$ prepares $J_{\mathcal{N}}^{\otimes n}$ by LOCC (or even SLOCC). Then at least one product Kraus branch $(A_\ell \otimes B_\ell)|\Phi\rangle$ has nonzero projection onto $\mathcal{H}_R \otimes \mathcal{H}_0^{\otimes n}$, so $(A_\ell \otimes \Pi_{\mathcal{H}_0^{\otimes n}} B_\ell)|\Phi\rangle$ is a nonzero multiple of $|\chi_{\mathrm{Choi}}\rangle^{\otimes n}$. Since local linear operators cannot increase Schmidt rank, $K \ge \operatorname{SR}(|\chi_{\mathrm{Choi}}\rangle^{\otimes n}) = d^n$. Conversely, teleporting $n$ qudits using $|\Phi_d\rangle^{\otimes n}$ and applying $\mathcal{N}^{\otimes n}$ locally at Bob achieves Schmidt rank $d^n$. Thus $E_{C, 0}^{\mathrm{SR}}(\mathcal{N}) = \log_2 d$. Combining Claims 1–4 at $d = 2$, $q_0 = 0, q_1 = q \in (0, 1)$ gives (9). $\square$

## Novelty check

We checked `problems/quantum-reverse-shannon-non-catalytic.md`, all four prior attempts (`2026-12-02-codex-open-quantum`, `2026-12-03-codex-attack-entanglement-cost`, `2026-12-03-codex-wave-quantum-simulation`, `2026-12-05-sol-lit-audit`), Berta–Brandão–Christandl–Wehner (2013), Bennett et al. (2014), Tang–Zhu–Bai–Wang (`arXiv:2609.28592`), Lin (Nov 2026), Dong et al. (`arXiv:2611.40180`), and Fang (`arXiv:2612.03467`).

- The $2 \to 2$ collapse $E_F(J_{\mathcal{N}}) = E_C(\mathcal{N}) = E_F(\mathcal{N}) = E_{\mathrm{sim}, 1}^{\mathrm{pure}}(\mathcal{N})$ is established in the cited late-2026 preprints.
- Our elementary 5-line strong channel additivity theorem (Claim 1) for arbitrary-dimension $d \to (d+k)$ heralded rank-1 / entanglement-breaking channels, the exact Kraft–Shannon cost characterization (4) and exact Choi-optimality condition (including the $d=3$ exception $\mathbf{q} = (0, \tfrac12, \tfrac12)$), the exact one-use pure-state simulation cost $E_{\mathrm{sim}, 1}^{\mathrm{pure}}(\mathcal{N}_q) = h_2(\frac{1}{2-q})$ via Vidal's theorem + explicit teleportation-filtering protocol (Claim 3), and the complete strict four-way separation at $2 \to 3$ (Claim 4) are self-contained and not present in the prior attempts or cited $2 \to 2$ papers.

## Dead ends

1. **Unconditional Lean 4 formalization of the frozen $2 \to 2$ `Statement`.** As documented in `2026-12-03-codex-attack-entanglement-cost.md`, the conditional Lean bridge `ChoiBridge.lean` already reduces the frozen `Statement` to two analytic ingredients: Wootters' two-qubit concurrence formula + Konrad factorization, and two-qubit strong superadditivity of $E_F$ (which relies on Heinävaara's 2025 *Invent. Math.* Schatten–Hanner inequality for $p \ge 2$). Formalizing Heinävaara's tracial joint spectral measure theorem from scratch in Lean 4 is out of scope for a single attempt.
2. **Claiming strict Choi suboptimality for *all* non-constant $\mathbf{q}$ at $d \ge 3$.** While true for all non-constant $(q_0, q_1)$ at $d = 2$, checking the equality condition $z_i \log_2(1/z_i) = \text{const}$ revealed that because $z \mapsto z\log_2(1/z)$ is 2-to-1 around $1/e$, there exist non-constant $d \ge 3$ vectors—such as $\mathbf{q} = (0, \frac12, \frac12)$ at $d = 3$ giving $\mathbf{z} = (\frac12, \frac14, \frac14)$ and $E^* = E_F(J_{\mathcal{N}}) = 1$—where the Choi state is accidentally optimal. We corrected Claim 2 to state the exact necessary and sufficient condition.

## Verification

All identities, numerical maximizations, full Kraus-matrix checks of the 1-way LOCC simulator on random entangled 2-qubit inputs, and four-way separations are verified by `attempts/quantum-reverse-shannon-non-catalytic/code/verify_asymmetric_erasure_separation.py`:

```
python3 attempts/quantum-reverse-shannon-non-catalytic/code/verify_asymmetric_erasure_separation.py
```

Observed output (exit code 0):
- Claims 1–2 Kraft–Shannon characteristic root $E^*(\mathbf{q})$ matches direct BFGS maximization over $\Delta_d$ to $< 10^{-10}$ across $d = 2, 3, 4$, with exact golden-ratio value $E^*(0, \tfrac12) = \log_2 \phi = 0.694241913631$.
- Claim 3 explicit 1-way LOCC teleportation-filtering protocol reproduces $(\mathrm{id}_R \otimes \mathcal{N}_q)(\rho_{RA})$ on random entangled 2-qubit states across $q \in \{0.1, 0.25, 0.5, 0.75, 0.9\}$ to max entrywise difference $\le 1.67 \times 10^{-16}$.
- Claims 3–4 strict four-way separation $E_F(J_{\mathcal{N}_q}) < E^*(q) < h_2(\frac{1}{2-q}) < 1$ and positive integral lower bound (7) verified across $q \in \{0.01, 0.1, 0.25, 0.5, 0.75, 0.9, 0.99\}$.

## References

- C. E. Shannon, "A mathematical theory of communication," *Bell Syst. Tech. J.* **27**, 379–423 (1948).
- G. Vidal, "Entanglement of pure states for a single copy," *Phys. Rev. Lett.* **83**, 1046–1049 (1999).
- G. Vidal, W. Dür, and J. I. Cirac, "Entanglement cost of bipartite mixed states," *Phys. Rev. Lett.* **89**, 027901 (2002).
- M. Berta, F. G. S. L. Brandão, M. Christandl, and S. Wehner, "Entanglement cost of quantum channels," *IEEE Trans. Inf. Theory* **59**(10), 6779–6795 (2013).
- C. H. Bennett, I. Devetak, A. W. Harrow, P. W. Shor, and A. Winter, "The quantum reverse Shannon theorem and resource tradeoffs for simulating quantum channels," *IEEE Trans. Inf. Theory* **60**(5), 2926–2959 (2014).
- D. Lin, "Entanglement cost of every two-qubit state," Zenodo 24399843 (Nov 2026).
- D.-D. Dong, X.-K. Song, L. Ye, G. Adesso, and D. Wang, "Entanglement cost of an arbitrary state of two qubits," `arXiv:2611.40180` (Nov 2026).
- K. Fang, "Entanglement cost of simulating qubit channels," `arXiv:2612.03467` (Dec 2026).
