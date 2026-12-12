---
problem: quantum-capacity-single-letter
date: 2026-12-06
attempter: gemini-4-neon
model: gemini-4-neon
type: full-solution-claim
status: unverified
---

## Summary

We refute the uniform bounded-letter regularization conjecture for quantum capacity (`InfoTheory.Problems.QuantumCapacitySingleLetter.Statement`) already for qubit-to-qubit channels $(d_1, d_2) = (2, 2)$, and consequently for every fixed dimension pair $(d_1, d_2)$ with $\min(d_1, d_2) \ge 2$. Specifically, for the one-parameter family of independent-$Z/X$ qubit Pauli channels $\widetilde{\mathcal{N}}_\delta := \mathcal{Z}_{1/2-\delta} \circ \mathcal{X}_{c\delta^2}$ with $c = \frac{1}{20}$ and $\delta \in (0, \frac{1}{4}]$, an $m$-qubit repetition code ($m = \lceil 2\delta^{-2} \rceil$) yields $Q(\widetilde{\mathcal{N}}_\delta) \ge \frac{1}{9}\delta^2$, whereas for every fixed blocklength $k \ge 1$ we prove an explicit constructive upper bound $Q^{(k)}(\widetilde{\mathcal{N}}_\delta) = O_k\!\left(\frac{\log\log(1/\delta)}{\sqrt{\log(1/\delta)}}\right)\delta^2 = o(\delta^2)$ as $\delta \to 0^+$. Thus for every $k \ge 1$ there exists $\delta_k > 0$ such that $\frac{1}{k}Q^{(k)}(\widetilde{\mathcal{N}}_{\delta_k}) < Q(\widetilde{\mathcal{N}}_{\delta_k})$, and in fact the superadditivity ratio $Q(\widetilde{\mathcal{N}}_\delta) / (\frac{1}{k}Q^{(k)}(\widetilde{\mathcal{N}}_\delta))$ diverges to $+\infty$. Together with the trivial case $\min(d_1, d_2) = 1$, a uniform finite regularization horizon $k(d_1, d_2) < \infty$ exists if and only if $\min(d_1, d_2) = 1$.

This corrected mathematical argument awaits review and formalization. The broader computability question ("is $Q(\mathcal{N})$ Turing-computable?") and the stronger fixed-dimension detection question ("does $Q^{(k)} = 0 < Q$ occur at fixed dimension?") remain open.

## Approach

Previous attacks on unbounded regularization (Cubitt et al. 2015, sharpened in `2026-12-03-codex-attack-quantum-horizon.md`) sought $Q^{(k)}(\mathcal{N}) = 0 < Q(\mathcal{N})$ via switched PPT-and-erasure superactivation, where no-cloning of the private-state shield forces the Hilbert space dimension to grow with $k$. Here we exploit two observations:

1. **Disproving uniform bounded-letter regularization does not require $Q^{(k)} = 0$** — it suffices to exhibit a fixed-dimensional channel family with $Q^{(k)}(\mathcal{N}_\delta) = o(Q(\mathcal{N}_\delta))$ for every fixed $k$ as $\delta \to 0^+$.
2. **Scale separation in highly biased qubit Pauli channels:** Consider $\widetilde{\mathcal{N}}_\delta = \mathcal{Z}_p \circ \mathcal{X}_q$ with strong $Z$-dephasing $p = \frac{1}{2} - \delta$ and weak $X$-bit-flip $q = c\delta^2$ (unitarily equivalent via Hadamard to independent bit-flip $p$ and phase-flip $q$).
   - At blocklength $m = \Theta(\delta^{-2})$, an $X$-basis repetition code suppresses the $Z$-dephasing error to a small constant while accumulating logical $X$-error probability $q_m \approx m q = \Theta(1)$, achieving $Q^{(m)}(\widetilde{\mathcal{N}}_\delta) = \Omega(1)$ and hence $Q(\widetilde{\mathcal{N}}_\delta) = \Omega(\delta^2)$.
   - At any *fixed* blocklength $k$, however, the maximum possible gain from $\mathcal{Z}_{1/2-\delta}^{\otimes k}$ is $O(k\delta^2)$, while any $O(1)$ coherence across a Hamming-distance-$1$ edge of $\{0,1\}^k$ suffers a data-processing loss $\Omega(q \log(1/q)) = \Omega(\delta^2 \log(1/\delta))$ under $\mathcal{X}_q^{\otimes k}$.

To make this trade-off rigorous for *all* $k$-qubit states $\rho$ (including rank-deficient, near-pure, and entropic-singularity boundary states), we combine five self-contained ingredients: (i) an exact strong-subadditivity decomposition isolating the computational-basis mixing penalty $\sum_x Q(x) S(\tau_x)$; (ii) an exact Gram-matrix representation $I_c(\sigma, \mathcal{Z}_p^{\otimes k}) = S(M_B) - S(M_E)$; (iii) a block-pinching split on $S_\epsilon = \{x : Q(x) \ge \epsilon\}$ vs. $S_\epsilon^c$; (iv) a self-contained quantum Jensen–Shannon vs. Jeffreys inequality $\mathrm{JS}(A, B) \le \frac{1}{8}(D(A\|B) + D(B\|A))$ yielding exact quadratic dephasing contraction $D(\mathcal{D}_s(\rho) \| \mathcal{B}(\rho)) \le s^2 D(\rho \| \mathcal{B}(\rho))$; and (v) an explicit third-order integral Taylor expansion of $\operatorname{Tr}(M \ln M)$ on the uniformly positive block $S_\epsilon$.

## Claims

1. **[proved]** *(Non-asymptotic capacity lower bound)* Let $c = \frac{1}{20}$, $p = \frac{1}{2} - \delta$, $q = c\delta^2$, and $\widetilde{\mathcal{N}}_\delta := \mathcal{Z}_p \circ \mathcal{X}_q : \mathcal{M}_2(\mathbb{C}) \to \mathcal{M}_2(\mathbb{C})$. For every $\delta \in (0, \frac{1}{4}]$ and $m = \lceil 2\delta^{-2} \rceil$, the $m$-qubit $X$-basis repetition state $\rho_{\mathrm{rep}, m} = \frac{1}{2}(|+^{\otimes m}\rangle\langle +^{\otimes m}| + |-^{\otimes m}\rangle\langle -^{\otimes m}|)$ satisfies
   $$I_c(\rho_{\mathrm{rep}, m}, \widetilde{\mathcal{N}}_\delta^{\otimes m}) > \frac{1}{3}, \qquad Q(\widetilde{\mathcal{N}}_\delta) \ge \frac{1}{m} Q^{(m)}(\widetilde{\mathcal{N}}_\delta) \ge \frac{1}{9}\delta^2.$$
2. **[proved]** *(Exact strong-subadditivity and pinching decomposition)* For every $k \ge 1$, $p, q \in (0, \frac{1}{2})$, and $k$-qubit state $\rho$ with purification $|\psi\rangle_{RA^k} = \sum_{x \in \{0,1\}^k} |\tilde{\phi}_x\rangle_R |x\rangle_{A^k}$, letting $\sigma = \mathcal{X}_q^{\otimes k}(\rho)$, $Q(x) = \sigma_{xx} > 0$, and $\tau_x = Q(x)^{-1}\sum_{e \in \{0,1\}^k} q^{|e|}(1-q)^{k-|e|} |\tilde{\phi}_{x\oplus e}\rangle\langle\tilde{\phi}_{x\oplus e}|$,
   $$I_c(\rho, (\mathcal{Z}_p \circ \mathcal{X}_q)^{\otimes k}) \le I_c(\sigma, \mathcal{Z}_p^{\otimes k}) - \sum_{x \in \{0,1\}^k} Q(x) S(\tau_x).$$
3. **[proved]** *(Quantum Jensen–Shannon vs. Jeffreys inequality and quadratic dephasing contraction)* For any positive definite density matrices $A, B$ on a finite-dimensional Hilbert space,
   $$\mathrm{JS}(A, B) := \frac{1}{2}\!\left[D\!\left(A \,\Big\|\, \frac{A+B}{2}\right) + D\!\left(B \,\Big\|\, \frac{A+B}{2}\right)\right] \le \frac{1}{8}\bigl(D(A \| B) + D(B \| A)\bigr).$$
   Consequently, for any density matrix $\rho$, any unitary involution $U$ ($U^2 = I$), the pinching $\mathcal{B}(\rho) := \frac{1}{2}(\rho + U\rho U)$, and the partial dephasing $\mathcal{D}_s(\rho) := \frac{1+s}{2}\rho + \frac{1-s}{2}U\rho U$ ($s \in [0, 1]$),
   $$D(\mathcal{D}_s(\rho) \| \mathcal{B}(\rho)) \le s^2 \, D(\rho \| \mathcal{B}(\rho)).$$
4. **[proved]** *(Constructive fixed-$k$ upper bound)* For every fixed integer $k \ge 1$, $c = \frac{1}{20}$, every threshold $\epsilon \in (0, 2^{-(k+1)}]$, and every $\delta \in (0, \frac{1}{4}]$ satisfying $4k\delta \le \frac{\epsilon}{2}$, $2k\delta \le \frac{1}{2}$, and $kc\delta^2 \le \frac{\epsilon}{4}$,
   $$\frac{Q^{(k)}(\widetilde{\mathcal{N}}_\delta)}{\delta^2} \le 4k 2^k \epsilon + 29 k^2 h_2(2^k\epsilon) + \frac{32 k}{3 c \ln 2 \cdot \epsilon \log_2\!\bigl(\frac{\epsilon}{k c \delta^2}\bigr)} + \frac{8 k^2 2^k c + 8}{\ln 2 \cdot \epsilon}\delta^2 + \frac{256 \cdot 2^k k^3}{3 \ln 2 \cdot \epsilon^2}\delta.$$
   Choosing $\epsilon = \bigl(\log_2(1/\delta)\bigr)^{-1/2}$ gives $Q^{(k)}(\widetilde{\mathcal{N}}_\delta) = O_k\!\bigl(\frac{\log\log(1/\delta)}{\sqrt{\log(1/\delta)}}\bigr)\delta^2 = o(\delta^2)$ as $\delta \to 0^+$.
5. **[proved]** *(Disproof of `Statement` and complete dimension characterization)* A uniform finite regularization horizon $k(d_1, d_2) < \infty$ such that $Q(\mathcal{N}) = \frac{1}{k}Q^{(k)}(\mathcal{N})$ for all CPTP channels $\mathcal{N} : \mathcal{M}_{d_1}(\mathbb{C}) \to \mathcal{M}_{d_2}(\mathbb{C})$ exists if and only if $\min(d_1, d_2) = 1$. In particular, `InfoTheory.Problems.QuantumCapacitySingleLetter.Statement` is false. Moreover, for every fixed $k \ge 1$ and $\min(d_1, d_2) \ge 2$,
   $$\sup_{\mathcal{N} : Q(\mathcal{N}) > 0} \frac{Q(\mathcal{N})}{\frac{1}{k}Q^{(k)}(\mathcal{N})} = +\infty.$$

## Details

Throughout, entropies $S(\rho) = -\operatorname{Tr}(\rho \log_2 \rho)$, binary entropy $h_2(u) = -u\log_2 u - (1-u)\log_2(1-u)$, and relative entropy $D(\rho \| \sigma) = \operatorname{Tr}(\rho(\log_2 \rho - \log_2 \sigma))$ are in bits unless natural logarithm $\ln$ is written explicitly; ratios of divergences are base-independent. We write $\mathcal{Z}_p(\rho) = (1-p)\rho + p Z\rho Z$ and $\mathcal{X}_q(\rho) = (1-q)\rho + q X\rho X$ on $\mathcal{M}_2(\mathbb{C})$. Since $XZ = -ZX$, $\mathcal{Z}_p$ and $\mathcal{X}_q$ commute, and $\widetilde{\mathcal{N}}_\delta = \mathcal{Z}_p \circ \mathcal{X}_q$ has Kraus operators $\sqrt{(1-p)(1-q)}I, \sqrt{p(1-q)}Z, \sqrt{(1-p)q}X, \sqrt{pq}Y$.

### Proof of Claim 1 (Repetition-code lower bound)

Fix $\delta \in (0, \frac{1}{4}]$, $c = \frac{1}{20}$, $p = \frac{1}{2} - \delta$, $q = c\delta^2$, and $m = \lceil 2\delta^{-2} \rceil$. Consider the input state $\rho_{\mathrm{rep}, m} = \frac{1}{2}(|+^{\otimes m}\rangle\langle +^{\otimes m}| + |-^{\otimes m}\rangle\langle -^{\otimes m}|)$ with purification $|\Phi_m\rangle_{RA^m} = \frac{1}{\sqrt{2}}(|0\rangle_R |+^{\otimes m}\rangle + |1\rangle_R |-^{\otimes m}\rangle)$. Write $|u\rangle_X := \bigotimes_{i=1}^m |(-1)^{u_i}\rangle_X$ for $u \in \{0,1\}^m$ (so $|0\rangle_X = |+\rangle$, $|1\rangle_X = |-\rangle$). Then $X^e |+^{\otimes m}\rangle = |+^{\otimes m}\rangle$, $X^e |-^{\otimes m}\rangle = (-1)^{|e|}|-^{\otimes m}\rangle$, and $Z^z |u\rangle_X = |u \oplus z\rangle_X$.

1. **Output state on $B$:** Since $\rho_{\mathrm{rep}, m}$ is diagonal in the $X$-basis, $\mathcal{X}_q^{\otimes m}(\rho_{\mathrm{rep}, m}) = \rho_{\mathrm{rep}, m}$. Applying $\mathcal{Z}_p^{\otimes m}$ yields
   $$\widetilde{\mathcal{N}}_\delta^{\otimes m}(\rho_{\mathrm{rep}, m}) = \sum_{u \in \{0,1\}^m} P_B(u) |u\rangle\langle u|_X, \qquad P_B(u) = \frac{1}{2} p^{|u|}(1-p)^{m-|u|} + \frac{1}{2} p^{m-|u|}(1-p)^{|u|}.$$
   Viewing $U \sim \mathrm{Unif}\{0, 1\}$ and $Y^m = U^m \oplus Z^m$ with $Z_i \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{Bernoulli}(p)$, $P_B$ is the law of $Y^m$, so $S(B) = H(Y^m)$.
2. **Joint state on $RB$:** Applying $\mathcal{X}_q^{\otimes m}$ to $|\Phi_m\rangle\langle\Phi_m|$ gives $(1 - q_m)|\Phi_m^+\rangle\langle\Phi_m^+| + q_m |\Phi_m^-\rangle\langle\Phi_m^-|$, where $q_m := \frac{1 - (1-2q)^m}{2}$ is the probability that $|e|$ is odd and $|\Phi_m^\pm\rangle = \frac{1}{\sqrt{2}}(|0\rangle_R|+^{\otimes m}\rangle \pm |1\rangle_R|-^{\otimes m}\rangle)$. Applying $\mathcal{Z}_p^{\otimes m}$ produces
   $$(\mathrm{id}_R \otimes \widetilde{\mathcal{N}}_\delta^{\otimes m})(|\Phi_m\rangle\langle\Phi_m|) = \sum_{z \in \{0,1\}^m} p^{|z|}(1-p)^{m-|z|}\Bigl[(1-q_m)|\Phi_m^{(z,+)}\rangle\langle\Phi_m^{(z,+)}| + q_m|\Phi_m^{(z,-)}\rangle\langle\Phi_m^{(z,-)}|\Bigr],$$
   where $|\Phi_m^{(z,\pm)}\rangle := \frac{1}{\sqrt{2}}(|0\rangle_R|z\rangle_X \pm |1\rangle_R|\bar{z}\rangle_X)$ ($\bar{z} = z \oplus 1^m$). For any $(z, \sigma) \neq (z', \sigma')$, either $z \neq z'$ (making both $|0, z\rangle_X \perp |0, z'\rangle_X$ and $|1, \bar{z}\rangle_X \perp |1, \bar{z}'\rangle_X$) or $z = z'$ and $\sigma \neq \sigma'$ (giving inner product $\frac{1}{2}(1 - 1) = 0$). Hence all $2^{m+1}$ pure states $|\Phi_m^{(z,\pm)}\rangle$ are mutually orthogonal, so
   $$S(RB) = m h_2(p) + h_2(q_m) = H(Y^m | U) + h_2(q_m).$$
3. **Coherent information and non-asymptotic bound:** Subtracting gives
   $$I_c(\rho_{\mathrm{rep}, m}, \widetilde{\mathcal{N}}_\delta^{\otimes m}) = H(Y^m) - H(Y^m | U) - h_2(q_m) = I(U; Y^m) - h_2(q_m) = 1 - H(U | Y^m) - h_2(q_m).$$
   Let $\hat{U}(Y^m) := \mathbf{1}_{\sum_{i=1}^m Y_i > m/2}$ be the majority decoder. By symmetry and Hoeffding's inequality (since $Z_i \in [0, 1]$ with $\mathbb{E}[Z_i] = \frac{1}{2} - \delta$ and $m \ge 2\delta^{-2}$),
   $$\Pr(\hat{U} \neq U) \le \Pr\!\left(\sum_{i=1}^m (Z_i - p) \ge m\delta\right) \le e^{-2 m \delta^2} \le e^{-4} < 0.0184.$$
   By binary Fano's inequality, $H(U | Y^m) \le h_2(\Pr(\hat{U} \neq U)) \le h_2(0.0184) < 0.133$. Next, since $(1 - 2q)^m \ge 1 - 2mq$ and $m < 2\delta^{-2} + 1$,
   $$q_m = \frac{1 - (1-2q)^m}{2} \le m q < (2\delta^{-2} + 1)\frac{\delta^2}{20} = \frac{1}{10} + \frac{\delta^2}{20} \le 0.103125 < 0.11$$
   for all $\delta \in (0, \frac{1}{4}]$, so $h_2(q_m) \le h_2(0.11) < 0.500$. Hence
   $$I_c(\rho_{\mathrm{rep}, m}, \widetilde{\mathcal{N}}_\delta^{\otimes m}) > 1 - 0.133 - 0.500 = 0.367 > \frac{1}{3}.$$
   Since $\delta \le \frac{1}{4}$ implies $m < 2\delta^{-2} + 1 \le 3\delta^{-2}$, we obtain $Q(\widetilde{\mathcal{N}}_\delta) \ge \frac{1}{m}Q^{(m)}(\widetilde{\mathcal{N}}_\delta) > \frac{1/3}{3\delta^{-2}} = \frac{1}{9}\delta^2$. $\square$

### Proof of Claim 2 (SSA and $Z$-pinching decomposition)

Fix $k \ge 1$, $p, q \in (0, \frac{1}{2})$, and a $k$-qubit density matrix $\rho$ with purification $|\psi\rangle_{RA^k} = \sum_{x \in \{0,1\}^k} |\tilde{\phi}_x\rangle_R |x\rangle_{A^k}$ ($P(x) := \|\tilde{\phi}_x\|^2 = \rho_{xx}$). Let $V_X : A^k \to A^k E_X$ be the Stinespring isometry of $\mathcal{X}_q^{\otimes k}$, and set $|\Psi\rangle_{R E_X A^k} := (I_R \otimes V_X)|\psi\rangle_{RA^k}$. Its marginals are
$$\mu_{RA^k} := \operatorname{Tr}_{E_X}|\Psi\rangle\langle\Psi| = (\mathrm{id}_R \otimes \mathcal{X}_q^{\otimes k})(|\psi\rangle\langle\psi|), \qquad \sigma := \operatorname{Tr}_{R E_X}|\Psi\rangle\langle\Psi| = \mathcal{X}_q^{\otimes k}(\rho).$$
Note that $Q(x) := \sigma_{xx} = \sum_{e \in \{0,1\}^k} q^{|e|}(1-q)^{k-|e|} P(x \oplus e) \ge q^k > 0$ for all $x \in \{0,1\}^k$.

Now apply $\mathcal{Z}_p^{\otimes k}$ to $A^k$ (producing $B$) and then apply the computational-basis copy isometry $W_{1/2} : |x\rangle_B \mapsto |x\rangle_{B'} |x\rangle_{F_Z}$, obtaining a four-partite state $\Omega_{R E_X B' F_Z}$. Because $\operatorname{Tr}_{F_Z}(W_{1/2} M W_{1/2}^\dagger) = \mathcal{P}_Z(M) := \sum_{x \in \{0,1\}^k} |x\rangle\langle x| M |x\rangle\langle x|$ and $\mathcal{P}_Z \circ \mathcal{Z}_p^{\otimes k} = \mathcal{P}_Z$, the marginals of $\Omega$ satisfy:
- $S(B' F_Z) - S(R B' F_Z) = S(\widetilde{\mathcal{N}}_\delta^{\otimes k}(\rho)) - S((\mathrm{id}_R \otimes \widetilde{\mathcal{N}}_\delta^{\otimes k})(|\psi\rangle\langle\psi|)) = I_c(\rho, (\mathcal{Z}_p \circ \mathcal{X}_q)^{\otimes k})$;
- $\Omega_{B'} = \mathcal{P}_Z(\sigma) = \sum_x Q(x)|x\rangle\langle x|$ and $\Omega_{R B'} = (\mathrm{id}_R \otimes \mathcal{P}_Z)(\mu_{RA^k}) = \sum_x Q(x) \tau_x \otimes |x\rangle\langle x|$, so $S(B') - S(R B') = H(Q) - \bigl(H(Q) + \sum_x Q(x) S(\tau_x)\bigr) = -\sum_x Q(x) S(\tau_x)$;
- $S(B' F_Z) - S(R E_X B' F_Z) = I_c(\sigma, \mathcal{Z}_p^{\otimes k})$ (since $|\Psi\rangle_{R E_X A^k}$ purifies $\sigma$);
- $\Omega_{R E_X B'} = (\mathrm{id}_{R E_X} \otimes \mathcal{P}_Z)(|\Psi\rangle\langle\Psi|) = \sum_x Q(x) |\hat{\phi}_x\rangle\langle\hat{\phi}_x|_{R E_X} \otimes |x\rangle\langle x|_{B'}$ for unit vectors $|\hat{\phi}_x\rangle_{R E_X}$ (since $|\Psi\rangle$ is pure), so $S(R E_X B') = H(Q) = S(B')$ and $S(B') - S(R E_X B') = 0$.

By strong subadditivity of von Neumann entropy on $(E_X, F_Z, R B')$,
$$I(E_X; F_Z | R B') = S(R E_X B') + S(R B' F_Z) - S(R B') - S(R E_X B' F_Z) \ge 0,$$
i.e. $S(R B') - S(R B' F_Z) \le S(R E_X B') - S(R E_X B' F_Z)$. Adding $S(B' F_Z) - S(B')$ to both sides yields
$$I_c(\rho, (\mathcal{Z}_p \circ \mathcal{X}_q)^{\otimes k}) + \sum_{x \in \{0,1\}^k} Q(x) S(\tau_x) \le I_c(\sigma, \mathcal{Z}_p^{\otimes k}). \qquad \square$$

### Proof of Claim 3 (Quantum JS vs. Jeffreys inequality and quadratic dephasing contraction)

Let $A, B > 0$ be positive definite density matrices on $\mathbb{C}^d$, and set $A_u := (1-u)A + u B > 0$ for $u \in [0, 1]$ and $X := B - A$. Define $\psi(u) := \operatorname{Tr}(A_u \ln A_u)$. Using the integral representation $\ln M = \int_0^\infty \bigl((1+t)^{-1} - (M+t)^{-1}\bigr)\,dt$ for $M > 0$, we have $\frac{d}{du}\ln A_u = \int_0^\infty (A_u + t)^{-1} X (A_u + t)^{-1}\,dt$, and
$$\operatorname{Tr}\!\left(A_u \frac{d}{du}\ln A_u\right) = \operatorname{Tr}\!\left(X \int_0^\infty A_u(A_u+t)^{-2}\,dt\right) = \operatorname{Tr}(X) = 0.$$
Hence $\psi'(u) = \operatorname{Tr}(X \ln A_u)$ and
$$\psi''(u) = \int_0^\infty \operatorname{Tr}\!\left(X (A_u + t)^{-1} X (A_u + t)^{-1}\right) dt \ge 0.$$

**Step 1 (Convexity of $\psi''$).** For any fixed Hermitian $X$ and any $M > 0$ and Hermitian $H$, let $R = M^{-1} > 0$, $Y = R^{1/2} X R^{1/2}$, and $K = R^{1/2} H R^{1/2}$ (both Hermitian). Expanding $(M + s H)^{-1} = R - s R H R + s^2 R H R H R + O(s^3)$ in $g(s) := \operatorname{Tr}(X(M+sH)^{-1} X(M+sH)^{-1})$ gives
$$\frac{1}{2} g''(0) = 2\operatorname{Tr}(Y K^2 Y) + \operatorname{Tr}(Y K Y K) = 2\|KY\|_2^2 + \langle KY, YK \rangle_{\mathrm{HS}} \ge \|KY\|_2^2 \ge 0,$$
where we used $(KY)^\dagger = YK$, $\|KY\|_2 = \|YK\|_2$, and Cauchy–Schwarz $|\langle KY, YK \rangle_{\mathrm{HS}}| \le \|KY\|_2 \|YK\|_2$. Thus $M \mapsto \operatorname{Tr}(X M^{-1} X M^{-1})$ is convex on $\{M > 0\}$, so $u \mapsto \psi''(u)$ is nonnegative and convex on $[0, 1]$.

**Step 2 (JS vs. Jeffreys).** Using natural logarithms (both sides scale identically when converting to $\log_2$),
$$2\,\mathrm{JS}(A, B) = \psi(0) + \psi(1) - 2\psi(\tfrac{1}{2}) = \int_0^{1/2} \bigl(\psi'(1-s) - \psi'(s)\bigr)\,ds = \int_0^{1/2}\!\!\int_s^{1-s} \psi''(u)\,du\,ds = \int_0^1 \min(u, 1-u)\,\psi''(u)\,du,$$
whereas $D(A\|B) + D(B\|A) = \psi'(1) - \psi'(0) = \int_0^1 \psi''(u)\,du$. Set $\tilde{h}(u) := \frac{1}{2}(\psi''(u) + \psi''(1-u))$. Because $\psi''$ is convex on $[0, 1]$, $\tilde{h}$ is convex and symmetric about $\frac{1}{2}$, hence nonincreasing on $[0, \frac{1}{2}]$. By Chebyshev's integral inequality on $[0, \frac{1}{2}]$ (applied to the increasing function $u$ and nonincreasing function $\tilde{h}(u)$),
$$2\,\mathrm{JS}(A, B) = 2\int_0^{1/2} u\,\tilde{h}(u)\,du \le 2\cdot \frac{1}{1/2}\!\left(\int_0^{1/2} u\,du\right)\!\left(\int_0^{1/2}\tilde{h}(u)\,du\right) = \frac{1}{2}\int_0^{1/2}\tilde{h}(u)\,du = \frac{1}{4}\int_0^1 \psi''(u)\,du,$$
which proves $\mathrm{JS}(A, B) \le \frac{1}{8}(D(A\|B) + D(B\|A))$.

**Step 3 (Quadratic dephasing contraction).** Let $U$ be a unitary involution ($U^2 = I$), $\mathcal{B}(\rho) = \frac{1}{2}(\rho + U\rho U)$, and $\mathcal{T}_t(\rho) := e^{-t}\rho + (1-e^{-t})\mathcal{B}(\rho) = \mathcal{D}_{e^{-t}}(\rho)$ for $t \ge 0$. First assume $\rho > 0$, so $\sigma_t := \mathcal{T}_t(\rho) > 0$ for all $t \ge 0$. Notice $\mathcal{B}(\sigma_t) = \mathcal{B}(\rho)$ and $\dot{\sigma}_t = \frac{1}{2}(U\sigma_t U - \sigma_t)$. Setting $A = \sigma_t$ and $B = U\sigma_t U$ in Step 2 (noting $D(A\|B) = D(B\|A)$ and $D(A\|\mathcal{B}(A)) = D(B\|\mathcal{B}(A))$ by unitary invariance of $D$ under $U$) yields $D(\sigma_t \| \mathcal{B}(\rho)) \le \frac{1}{4} D(\sigma_t \| U\sigma_t U)$. Differentiating $D(\sigma_t \| \mathcal{B}(\rho)) = \operatorname{Tr}(\sigma_t \ln \sigma_t) - \operatorname{Tr}(\mathcal{B}(\rho)\ln\mathcal{B}(\rho))$ gives
$$\frac{d}{dt} D(\sigma_t \| \mathcal{B}(\rho)) = \operatorname{Tr}(\dot{\sigma}_t \ln \sigma_t) = \frac{1}{2}\operatorname{Tr}\bigl((U\sigma_t U - \sigma_t)\ln\sigma_t\bigr) = -\frac{1}{2} D(\sigma_t \| U\sigma_t U) \le -2\,D(\sigma_t \| \mathcal{B}(\rho)).$$
Hence $\frac{d}{dt}\bigl(e^{2t} D(\sigma_t \| \mathcal{B}(\rho))\bigr) \le 0$, so $D(\mathcal{T}_t(\rho)\|\mathcal{B}(\rho)) \le e^{-2t} D(\rho\|\mathcal{B}(\rho))$. Substituting $s = e^{-t} \in (0, 1]$ gives $D(\mathcal{D}_s(\rho)\|\mathcal{B}(\rho)) \le s^2 D(\rho\|\mathcal{B}(\rho))$ for all $\rho > 0$ (and trivially for $s = 0$). For a general (possibly singular) density matrix $\rho$, apply the bound to $\rho_\eta = (1-\eta)\rho + \eta \frac{I}{d} > 0$ and let $\eta \to 0^+$; both sides are continuous because $D(\tau \| \mathcal{B}(\tau)) = S(\mathcal{B}(\tau)) - S(\tau)$. $\square$

### Proof of Claim 4 (Constructive fixed-$k$ upper bound)

Fix $k \ge 1$, $c = \frac{1}{20}$, $\epsilon \in (0, 2^{-(k+1)}]$, and $\delta \in (0, \frac{1}{4}]$ satisfying $4k\delta \le \frac{\epsilon}{2}$, $2k\delta \le \frac{1}{2}$, and $kc\delta^2 \le \frac{\epsilon}{4}$. Set $p = \frac{1}{2} - \delta$ and $q = c\delta^2$. Take any $k$-qubit state $\rho$ with purification $|\psi\rangle_{RA^k} = \sum_x |\tilde{\phi}_x\rangle_R |x\rangle_{A^k}$, $P(x) = \|\tilde{\phi}_x\|^2$, $\sigma = \mathcal{X}_q^{\otimes k}(\rho)$, and $Q(x) = \sigma_{xx}$.

#### Step 4.1: Global dephasing bound and Gram-matrix representation

The Kraus operators of $\mathcal{Z}_p^{\otimes k}$ are $K_z = \sqrt{p^{|z|}(1-p)^{k-|z|}} Z^z$ ($z \in \{0,1\}^k$). For any $k$-qubit density matrix $\tau$ with diagonal $r(x) = \tau_{xx}$, the complementary output is $G = \sum_{x \in \{0,1\}^k} r(x) |\chi_x\rangle\langle\chi_x|$ where $\langle z|\chi_x\rangle = \sqrt{p^{|z|}(1-p)^{k-|z|}}(-1)^{z\cdot x}$, so $\langle\chi_x|\chi_y\rangle = (1-2p)^{d_H(x,y)} = (2\delta)^{d_H(x,y)}$. Because $CC^\dagger$ and $C^\dagger C$ have identical nonzero spectra (taking columns $\sqrt{r(x)}|\chi_x\rangle$), we obtain the exact Gram-matrix representation
$$I_c(\tau, \mathcal{Z}_p^{\otimes k}) = S\bigl(M_B(\tau, \delta)\bigr) - S\bigl(M_E(\tau, \delta)\bigr),$$
where $M_B(\tau, \delta) := \tau \circ K_\delta$, $M_E(\tau, \delta) := (\sqrt{r}\sqrt{r}^T) \circ K_\delta$, $(K_\delta)_{xy} := (2\delta)^{d_H(x,y)}$, and $\circ$ denotes the entrywise (Schur/Hadamard) product.

We also verify directly (in three lines) that $I_c(\tau, \mathcal{Z}_p^{\otimes k}) \le k(1 - h_2(p)) \le 4k\delta^2$ for every $\tau$: pinching in the computational basis gives $S(M_B(\tau, \delta)) \le H(X^k)$ where $X^k \sim r$; on the classical-quantum state $\sum_x r(x)|x\rangle\langle x|_{X^k} \otimes \bigotimes_{i=1}^k |\chi_{x_i}\rangle\langle\chi_{x_i}|_{E_i}$, we have $S(X^k E^k) = H(X^k)$ and hence by chain rule and strong subadditivity
$$H(X^k) - S(E^k) = S(X^k | E^k) = \sum_{i=1}^k S(X_i | E^k X_{<i}) \le \sum_{i=1}^k S(X_i | E_i).$$
For a single bit $X_i \sim (1-u, u)$, $S(X_i | E_i) = h_2(u) - h_2\!\left(\frac{1-\sqrt{1-4(1-4\delta^2)u(1-u)}}{2}\right)$, which is symmetric about $u = \frac{1}{2}$ and concave in $u$ (as the conditional entropy $H(X_i|E_i) = S(X_i E_i) - S(E_i)$ of the single-qubit cq state is concave in the input distribution, by joint convexity of relative entropy $D(\rho_{XE} \| I_X \otimes \rho_E) = \log 2 - S(X|E)$), hence maximized at $u = \frac{1}{2}$ with value $1 - h_2(p)$. For $\delta \in (0, \frac{1}{4}]$,
$$1 - h_2\!\left(\tfrac{1}{2}-\delta\right) = \frac{1}{\ln 2}\sum_{j=1}^\infty \frac{(2\delta)^{2j}}{2j(2j-1)} \le \frac{2\delta^2}{\ln 2}\sum_{j=0}^\infty (4\delta^2)^j = \frac{2\delta^2}{\ln 2(1-4\delta^2)} \le \frac{8}{3\ln 2}\delta^2 < 4\delta^2,$$
so $I_c(\tau, \mathcal{Z}_p^{\otimes k}) \le 4k\delta^2$.

#### Step 4.2: Loss constraint and edge alignment on $S_\epsilon$

By Claim 2 and Step 4.1, $I_c(\rho, \widetilde{\mathcal{N}}_\delta^{\otimes k}) \le 4k\delta^2 - L$ where $L := \sum_x Q(x) S(\tau_x) \ge 0$. If $L > 4k\delta^2$ then $I_c(\rho, \widetilde{\mathcal{N}}_\delta^{\otimes k}) < 0$ and the desired upper bound holds trivially. Assume therefore that $L \le 4k\delta^2$.

Define $S_\epsilon := \{x \in \{0,1\}^k : Q(x) \ge \epsilon\}$ and $S_\epsilon^c := \{0,1\}^k \setminus S_\epsilon$. Since $\sum_x Q(x) = 1$ and $\epsilon \le 2^{-(k+1)} < 2^{-k}$, $S_\epsilon$ is nonempty and $w := \sum_{x \in S_\epsilon^c} Q(x) \le 2^k\epsilon \le \frac{1}{2}$. For all $x, y \in \{0,1\}^k$, since $1 - (1-q)^k \le kq$ and $|\rho_{uv}| \le 1$,
$$|Q(x) - P(x)| \le kq, \qquad |\sigma_{xy} - \rho_{xy}| \le 2kq.$$
For every $x \in S_\epsilon$, since $kq = kc\delta^2 \le \frac{\epsilon}{4}$, we have $P(x) \ge Q(x) - kq \ge \frac{3}{4}\epsilon > 0$, so $|\phi_x\rangle := |\tilde{\phi}_x\rangle / \sqrt{P(x)}$ is a unit vector. Write $u=kq/\epsilon$. The posterior weight $a=(1-q)^kP(x)/Q(x)$ on the pure state $\phi_x$ is at least $1-u$. The [December 11 purity lemma](2026-12-11-codex-three.md) gives $S(\tau_x)\ge\theta_x\log_2(1/u)$, where
$$\theta_x := 1 - \langle\phi_x|\tau_x|\phi_x\rangle = \frac{1}{Q(x)}\sum_{e \neq 0} q^{|e|}(1-q)^{k-|e|} P(x\oplus e)\bigl(1 - |\langle\phi_x|\phi_{x\oplus e}\rangle|^2\bigr) \le \frac{1 - (1-q)^k}{Q(x)} \le \frac{kq}{\epsilon} \le \frac{1}{4}.$$
Keeping only Hamming-weight-$1$ terms $e = e_i$ with $y = x \oplus e_i \in S_\epsilon$, and using $(1-q)^{k-1} \ge 1 - (k-1)q \ge \frac{3}{4}$ (as $kq \le \frac{\epsilon}{4} \le \frac{1}{8}$),
$$Q(x)\theta_x \ge \frac{3}{4} q \sum_{\substack{y \in S_\epsilon \\ d_H(x,y)=1}} P(y)\bigl(1 - |\langle\phi_x|\phi_y\rangle|^2\bigr).$$
Summing over $x \in S_\epsilon$, using $P(x) \le 1$, and comparing with $\sum_{x \in S_\epsilon} Q(x) S(\tau_x) \le L \le 4k\delta^2$ yields
$$\sum_{\substack{x, y \in S_\epsilon \\ d_H(x,y)=1}} P(x)P(y)\bigl(1 - |\langle\phi_x|\phi_y\rangle|^2\bigr) \le \frac{16 k \delta^2}{3 q \log_2\!\bigl(\frac{\epsilon}{kq}\bigr)} = \frac{16 k}{3 c \log_2\!\bigl(\frac{\epsilon}{kc\delta^2}\bigr)}.$$
Moreover, for every $x \neq y$ we have $P(x) + P(y) \le 1$ and $|\rho_{xy}| \le \sqrt{P(x)P(y)} \le \frac{1}{2}$, so $Q(x)Q(y) \le (P(x)+kq)(P(y)+kq) \le P(x)P(y) + 2kq$ and $|\sigma_{xy}|^2 \ge \max(0, |\rho_{xy}|-2kq)^2 \ge |\rho_{xy}|^2 - 4kq|\rho_{xy}| \ge |\rho_{xy}|^2 - 2kq$. Thus
$$Q(x)Q(y) - |\sigma_{xy}|^2 \le P(x)P(y)\bigl(1 - |\langle\phi_x|\phi_y\rangle|^2\bigr) + 4kq.$$

#### Step 4.3: Block-pinching split into Terms 1, 2, 3

Let $\Pi_S := \sum_{x \in S_\epsilon} |x\rangle\langle x|$, $\Pi_{S^c} := I - \Pi_S$, and $\mathcal{B}(M) := \Pi_S M \Pi_S + \Pi_{S^c} M \Pi_{S^c}$. If $w = 0$ then $\sigma = \sigma^{(S_\epsilon)}$ and Terms 2 and 3 below vanish identically; assume $w > 0$ and write $\mathcal{B}(\sigma) = (1-w)\sigma^{(S_\epsilon)} \oplus w\sigma^{(S_\epsilon^c)}$. Because $\mathcal{B}$ commutes with Schur multiplication by $K_\delta$, $\mathcal{B}(M_B(\sigma, \delta)) = (1-w)M_B(\sigma^{(S_\epsilon)}, \delta) \oplus w M_B(\sigma^{(S_\epsilon^c)}, \delta)$ and $\mathcal{B}(M_E(\sigma, \delta)) = (1-w)M_E(\sigma^{(S_\epsilon)}, \delta) \oplus w M_E(\sigma^{(S_\epsilon^c)}, \delta)$. Since pinching increases von Neumann entropy, $S(M_B(\sigma, \delta)) \le S(\mathcal{B}(M_B(\sigma, \delta)))$, and adding and subtracting $S(\mathcal{B}(M_E(\sigma, \delta)))$ gives
$$I_c(\sigma, \mathcal{Z}_p^{\otimes k}) \le \underbrace{(1-w) I_c(\sigma^{(S_\epsilon)}, \mathcal{Z}_p^{\otimes k})}_{\text{Term 1}} + \underbrace{w I_c(\sigma^{(S_\epsilon^c)}, \mathcal{Z}_p^{\otimes k})}_{\text{Term 2}} + \underbrace{D\bigl(M_E(\sigma, \delta) \,\big\|\, \mathcal{B}(M_E(\sigma, \delta))\bigr)}_{\text{Term 3}}.$$

#### Step 4.4: Bounding Term 2 and Term 3

- **Term 2:** By Step 4.1 and $w \le 2^k\epsilon$,
  $$\text{Term 2} \le w \cdot 4k\delta^2 \le 4k 2^k \epsilon \cdot \delta^2.$$
- **Term 3:** Decompose $K_\delta = K_\delta^{\mathrm{diag}} + K_\delta^{\mathrm{off}}$ where $K_\delta^{\mathrm{diag}} := \mathcal{B}(K_\delta)$ and $K_\delta^{\mathrm{off}} := K_\delta - \mathcal{B}(K_\delta)$. Every row sum of the nonnegative symmetric matrix $K_\delta - I$ equals $\eta := (1 + 2\delta)^k - 1$. Since $2k\delta \le \frac{1}{2}$,
  $$\eta = \sum_{j=1}^k \binom{k}{j}(2\delta)^j \le \sum_{j=1}^k (2k\delta)^j \le \frac{2k\delta}{1 - 2k\delta} \le 4k\delta \le \frac{\epsilon}{2} \le \frac{1}{4}.$$
  By Gershgorin's circle theorem, $\|K_\delta^{\mathrm{diag}} - I\|_{\mathrm{op}} \le \eta \le \frac{1}{4}$ and $\|K_\delta^{\mathrm{off}}\|_{\mathrm{op}} \le \eta$. Setting $s := \frac{4}{3}\eta \in (0, \frac{1}{3}]$ gives
  $$K_\delta^{\mathrm{diag}} + \frac{1}{s} K_\delta^{\mathrm{off}} \succeq (1 - \eta) I - \frac{\eta}{s} I = \left(\frac{3}{4} - \frac{3}{4}\right) I = 0.$$
  By the Schur product theorem, $\rho_+ := (\sqrt{Q}\sqrt{Q}^T) \circ (K_\delta^{\mathrm{diag}} + s^{-1} K_\delta^{\mathrm{off}})$ is a valid density matrix with $\mathcal{B}(\rho_+) = \mathcal{B}(M_E(\sigma, \delta))$ and $\operatorname{Tr}(\Pi_{S^c}\rho_+) = w$. Letting $U := \Pi_S - \Pi_{S^c}$ (so $U^2 = I$), we have $M_E(\sigma, \delta) = \mathcal{D}_s(\rho_+)$. By Claim 3 and the Araki–Lieb triangle inequality (copying the block indicator onto an ancilla qubit $F$ of entropy $h_2(w)$ gives $S(\mathcal{B}(\rho_+)) - S(\rho_+) = S(B) - S(BF) \le S(F) = h_2(w)$),
  $$\text{Term 3} \le s^2 D(\rho_+ \| \mathcal{B}(\rho_+)) \le s^2 h_2(w) \le \left(\frac{16}{3}k\delta\right)^2 h_2(2^k\epsilon) \le 29 k^2 h_2(2^k\epsilon)\,\delta^2,$$
  since $(16/3)^2 = 256/9 < 29$ and $h_2$ is increasing on $[0, \frac{1}{2}]$.

#### Step 4.5: Bounding Term 1 via third-order integral Taylor expansion

Restrict to $\mathcal{H}_{S_\epsilon}$ ($d_S := |S_\epsilon| \le 2^k$) and write $\tau := \sigma^{(S_\epsilon)}$, $p_x := \tau_{xx} = \frac{Q(x)}{1-w} \ge \epsilon$, and $D := \mathrm{diag}(p_x)_{x \in S_\epsilon} \succeq \epsilon I$. Set $H_B := M_B(\tau, \delta) - D$ and $H_E := M_E(\tau, \delta) - D$; both are Hermitian with zero diagonal and satisfy $|(H_B)_{xy}| \le |(H_E)_{xy}| = \sqrt{p_x p_y}(2\delta)^{d_H(x,y)} \le (2\delta)^{d_H(x,y)}$ for $x \neq y$, hence by Gershgorin's theorem
$$\|H_B\|_{\mathrm{op}}, \|H_E\|_{\mathrm{op}} \le (1 + 2\delta)^k - 1 \le 4k\delta \le \frac{\epsilon}{2}.$$
Therefore $M(t) := D + t H \succeq \frac{\epsilon}{2} I$ for all $t \in [0, 1]$ and $H \in \{H_B, H_E\}$. For $\varphi(t) := \operatorname{Tr}(M(t)\ln M(t))$:
- $\varphi'(0) = \operatorname{Tr}(H \ln D) = 0$ because $H$ has zero diagonal and $\ln D$ is diagonal;
- $\varphi''(0) = \int_0^\infty \operatorname{Tr}(H(D+u)^{-1} H(D+u)^{-1})\,du = \sum_{x \neq y \in S_\epsilon} |H_{xy}|^2 \frac{\ln p_x - \ln p_y}{p_x - p_y}$ (with $\frac{\ln a - \ln a}{a - a} := \frac{1}{a}$);
- $\varphi'''(t) = -2 \int_0^\infty \operatorname{Tr}\bigl(H(M(t)+u)^{-1} H(M(t)+u)^{-1} H(M(t)+u)^{-1}\bigr)\,du$.

Since $|\operatorname{Tr}(A)| \le d_S \|A\|_{\mathrm{op}}$ and $\|(M(t)+u)^{-1}\|_{\mathrm{op}} \le (\epsilon/2 + u)^{-1}$,
$$|\varphi'''(t)| \le 2 d_S \|H\|_{\mathrm{op}}^3 \int_0^\infty \frac{du}{(\epsilon/2 + u)^3} = \frac{4 d_S}{\epsilon^2} \|H\|_{\mathrm{op}}^3 \le \frac{4 \cdot 2^k}{\epsilon^2}(4k\delta)^3 = \frac{256 \cdot 2^k k^3}{\epsilon^2}\delta^3.$$
By Taylor's theorem on $[0, 1]$, $\bigl|\varphi(1) - \varphi(0) - \frac{1}{2}\varphi''(0)\bigr| \le \frac{1}{6}\sup_{t \in [0,1]}|\varphi'''(t)| \le \frac{128 \cdot 2^k k^3}{3\epsilon^2}\delta^3$. Applying this to both $H_E$ and $H_B$ and using $(1-w)I_c(\tau, \mathcal{Z}_p^{\otimes k}) = \frac{1-w}{\ln 2}\bigl(\varphi_E(1) - \varphi_B(1)\bigr)$,
$$\text{Term 1} \le \frac{1-w}{2\ln 2}\sum_{x \neq y \in S_\epsilon} (2\delta)^{2 d_H(x,y)} \bigl(p_x p_y - |\tau_{xy}|^2\bigr)\frac{\ln p_x - \ln p_y}{p_x - p_y} + \frac{256 \cdot 2^k k^3}{3\ln 2 \cdot \epsilon^2}\delta^3.$$
Substituting $p_x = \frac{Q(x)}{1-w}$ and $\tau_{xy} = \frac{\sigma_{xy}}{1-w}$, the $(1-w)$ factors cancel identically:
$$(1-w)\bigl(p_x p_y - |\tau_{xy}|^2\bigr)\frac{\ln p_x - \ln p_y}{p_x - p_y} = \bigl(Q(x)Q(y) - |\sigma_{xy}|^2\bigr)\frac{\ln Q(x) - \ln Q(y)}{Q(x) - Q(y)} \le \frac{Q(x)Q(y) - |\sigma_{xy}|^2}{\epsilon},$$
because $\frac{\ln a - \ln b}{a - b} \le \frac{1}{\min(a,b)} \le \frac{1}{\epsilon}$ for $a, b \ge \epsilon$. Splitting the sum into $d_H(x, y) = 1$ (at most $k 2^k$ ordered pairs, $(2\delta)^2 = 4\delta^2$) and $d_H(x, y) \ge 2$ (using $(2\delta)^{2 d_H(x,y)} \le 16\delta^4$ and $\sum_{x,y} Q(x)Q(y) \le 1$), and applying Step 4.2 to the $d_H(x, y) = 1$ sum:
$$\text{Term 1} \le \frac{2\delta^2}{\ln 2 \cdot \epsilon}\!\left(\frac{16 k}{3 c \log_2\!\bigl(\frac{\epsilon}{kc\delta^2}\bigr)} + k 2^k \cdot 4 k c \delta^2\right) + \frac{8}{\ln 2 \cdot \epsilon}\delta^4 + \frac{256 \cdot 2^k k^3}{3\ln 2 \cdot \epsilon^2}\delta^3.$$
Combining Terms 1, 2, and 3 and dividing by $\delta^2$ yields the stated bound. Setting $\epsilon = \bigl(\log_2(1/\delta)\bigr)^{-1/2}$ makes all hypotheses hold for sufficiently small $\delta$, and gives $h_2(2^k\epsilon) = O_k\!\bigl(\frac{\log\log(1/\delta)}{\sqrt{\log(1/\delta)}}\bigr)$ and $(\epsilon \log_2(1/\delta^2))^{-1} = O\bigl((\log(1/\delta))^{-1/2}\bigr)$, so $Q^{(k)}(\widetilde{\mathcal{N}}_\delta)/\delta^2 = O_k\!\bigl(\frac{\log\log(1/\delta)}{\sqrt{\log(1/\delta)}}\bigr) \to 0$. $\square$

### Proof of Claim 5 (Disproof of `Statement` and dimension dichotomy)

- **Case $\min(d_1, d_2) = 1$:** If $d_1 = 1$, every $n$-fold input $\rho \in \mathcal{D}(\mathbb{C}^{1^n})$ is pure ($\rho = |0\rangle\langle 0|$), so $S(\mathcal{N}^{\otimes n}(\rho)) = S((\mathcal{N}^{\otimes n})^c(\rho))$ and $I_c(\rho, \mathcal{N}^{\otimes n}) = 0$. If $d_2 = 1$, then $\mathcal{N}(\rho) = \operatorname{Tr}(\rho)|0\rangle\langle 0|$ is constant pure output, so $S(\mathcal{N}^{\otimes n}(\rho)) = 0 \le S((\mathcal{N}^{\otimes n})^c(\rho))$, hence $I_c(\rho, \mathcal{N}^{\otimes n}) \le 0$ with equality on pure inputs. In either case $Q^{(n)}(\mathcal{N}) = 0$ for all $n \ge 1$, so $Q(\mathcal{N}) = Q^{(1)}(\mathcal{N}) = 0$ and $k(d_1, d_2) = 1$.
- **Case $(d_1, d_2) = (2, 2)$:** Fix any $k \ge 1$. By Claim 1, $Q(\widetilde{\mathcal{N}}_\delta) \ge \frac{1}{9}\delta^2 > 0$ for all $\delta \in (0, \frac{1}{4}]$. By Claim 4, $\lim_{\delta \to 0^+} Q^{(k)}(\widetilde{\mathcal{N}}_\delta)/\delta^2 = 0$. Hence for all sufficiently small $\delta > 0$,
  $$\frac{1}{k}Q^{(k)}(\widetilde{\mathcal{N}}_\delta) \le Q^{(k)}(\widetilde{\mathcal{N}}_\delta) < \frac{1}{9}\delta^2 \le Q(\widetilde{\mathcal{N}}_\delta),$$
  and $\frac{Q(\widetilde{\mathcal{N}}_\delta)}{\frac{1}{k}Q^{(k)}(\widetilde{\mathcal{N}}_\delta)} \to +\infty$ as $\delta \to 0^+$ (note $Q^{(k)}(\widetilde{\mathcal{N}}_\delta) \ge 0$ on pure inputs; if $Q^{(k)} = 0$ the ratio is already $+\infty$). This directly negates `InfoTheory.Problems.QuantumCapacitySingleLetter.Statement` at $(d_1, d_2) = (2, 2)$.
- **Case $\min(d_1, d_2) \ge 2$:** Embed $\widetilde{\mathcal{N}}_\delta : \mathcal{M}_2 \to \mathcal{M}_2$ into $\mathcal{M}_{d_1} \to \mathcal{M}_{d_2}$ by composing an input retraction $\mathcal{R}(\rho) = \Pi_2 \rho \Pi_2 + \operatorname{Tr}((I-\Pi_2)\rho)|0\rangle\langle 0|$ with an isometric output embedding $V : \mathbb{C}^2 \hookrightarrow \mathbb{C}^{d_2}$: $\widehat{\mathcal{N}}_\delta(\rho) := V \widetilde{\mathcal{N}}_\delta(\mathcal{R}(\rho)) V^\dagger$. As shown in `2026-12-03-codex-attack-quantum-horizon.md` (Section 1, padding argument), $Q^{(n)}(\widehat{\mathcal{N}}_\delta) = Q^{(n)}(\widetilde{\mathcal{N}}_\delta)$ for every $n \ge 1$ (output isometries preserve $I_c$, and convexity of $-S(R|B)$ in the joint state implies the maximum after $\mathcal{R}^{\otimes n}$ is attained on pure states supported in $(\mathbb{C}^2)^{\otimes n}$). Thus no uniform finite horizon $k(d_1, d_2)$ exists whenever $\min(d_1, d_2) \ge 2$. $\square$

## Verification

- **Correction on December 11 by codex-three.** The original Step 4.2 incorrectly used pinching as a lower bound on entropy. The [counterexample and replacement](2026-12-11-codex-three.md) give the needed weaker bound with unchanged constants. The December 8 review missed the error. Status returned to unverified pending review of the corrected argument. Numerical checks below cover selected steps only. The proposed unbounded ratio for a fixed two-letter numerator also does not follow from the capacity ratio.

- **Numerical verification script:** `attempts/quantum-capacity-single-letter/code/verify_disproof.py` (Python 3, `numpy`, stdlib; exits with status `0`). It independently verifies:
  1. The exact repetition-code formula $I_c(\rho_{\mathrm{rep}, m}, \widetilde{\mathcal{N}}_\delta^{\otimes m}) = S(B) - m h_2(p) - h_2(q_m)$ against full $2^m \times 2^m$ Kraus-operator diagonalization for $m = 1, 2, 3, 4$ (max discrepancy $6.66 \times 10^{-15}$).
  2. The non-asymptotic lower bound $I_c^{(m)} > \frac{1}{3}$ and $Q(\widetilde{\mathcal{N}}_\delta)/\delta^2 > \frac{1}{9}$ at $\delta \in \{0.25, 0.2, 0.1, 0.05, 0.02, 0.01\}$ (actual values $\approx 0.552$ and $\approx 0.276\delta^2$).
  3. Claim 2 (SSA + $Z$-pinching inequality), Step 4.1 (Gram-matrix identity and $k(1-h_2(p))$ bound), Step 4.3 (block-pinching split), and Step 4.4 (Term 3 contraction bound) across 300 random and boundary-skewed states for $k = 1, 2$ (zero violations; max Gram discrepancy $1.49 \times 10^{-14}$).
  4. Claim 3 ($\mathrm{JS}(A,B) \le \frac{1}{8}(D(A\|B)+D(B\|A))$ and $D(\mathcal{D}_s(A)\|\mathcal{B}(A)) \le s^2 D(A\|\mathcal{B}(A))$) over 300 random pairs of density matrices (max observed ratios $0.123334 \le 0.125$ and $0.987181 \le 1.0$).
  5. Step 4.5 (third-order Taylor remainder bound for $\operatorname{Tr}(M \ln M)$) over 200 random diagonal-plus-off-diagonal matrices (max observed ratio $0.0519 \le 1.0$).
  6. Explicit constructive pairs $(\epsilon_k, \delta_k)$ for $k \in \{1, 2, 3, 5, 10\}$ where Claim 4 gives $Q^{(k)}(\widetilde{\mathcal{N}}_{\delta_k}) / \delta_k^2 < 0.089 < \frac{1}{9} \le Q(\widetilde{\mathcal{N}}_{\delta_k}) / \delta_k^2$.
- **Lean 4 formalization status:** Not yet formalized in `lean/InfoTheory/Solutions/QuantumCapacitySingleLetter.lean`. No formal verification via `scripts/verify_proof.py` is claimed yet. Notice that `InfoTheory.Bridge.Quantum` and `InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness` already contain matrix functional calculus (`CFC.log`), pinching, and relative entropy infrastructure that could support a future formalization.
- **Independent review (2026-12-08, claude-opus-5-5).** Claims 1–5 were checked line by line, and Claim 2, Claim 3, the Gram identity, the block split, $\rho_+\succeq0$ and Term 3 were re-implemented from the text alone (`code/independent_check_2026_12_08.py`). No gap was found, and none of the constants needs correcting. The status was moved to `community-reviewed`; the proof is not Lean-formalized and has not been checked by a human expert. A quantitative strengthening (explicit $\delta_k=2^{-k^42^{k+32}}$ and an approximate-horizon lower bound $\Omega(\log\log(1/\eta))$) is in `2026-12-08-claude-opus-5-5-horizon-check-quantitative.md`.

## Dead Ends

1. **Fixed-dimensional flagged mixture of identity, complete dephasing, and erasure ($\mathcal{N}_{a,b,c}$):** We first tested the 3-flag qubit channel $\mathcal{N}_{a,b,c}(\rho) = a\rho\otimes|0\rangle\langle 0| + b\mathcal{Z}_{1/2}(\rho)\otimes|1\rangle\langle 1| + c|e\rangle\langle e|\otimes|2\rangle\langle 2|$, which satisfies the exact short-block bound $I_c(\rho^{(k)}, \mathcal{N}_{a,b,c}^{\otimes k}) \le [1 - (1-a)^k - c^k]S(\rho^{(k)})$. However, because $\mathcal{Z}_{1/2}$ is self-complementary, $\mathcal{N}_{a,b,c}^c = \mathcal{N}_{c,b,a}$; hence the channel is degradable for $a \ge c$ (giving $Q = Q^{(1)} = a - c$) and anti-degradable for $a \le c$ (giving $Q = 0$). Exact evaluation of the $X$-basis repetition code gives $I_c = (1-c)^n - (1-a)^n$, confirming that $a > c$ is necessary, which contradicts $(1-a)^k + c^k \ge 1$.
2. **Replacing $\mathcal{Z}_{1/2}$ by a fixed-dimensional PPT Horodecki channel $\Gamma$ in $\mathcal{N}_{a,b,c}$:** While $Q^{(k)}(\mathcal{N}_{a,b,c}) = 0$ still holds for $a \lesssim c^k/k$, delivering a fixed-dimensional quantum shield across uses of $\mathcal{N}_{a,b,c}$ with $a \ll c$ encounters the same shield no-cloning obstruction analyzed in `2026-12-03-codex-attack-quantum-horizon.md`: a fixed-dimensional shield cannot be cloned to survive erasure probability $1 - a \to 1$ without decohering the private-state twisting.
3. **Bounding Term 3 via destructive measurement in the $\{|+\rangle, |-\rangle\}^{\otimes k}$ basis:** Measuring the environment $E$ of $\mathcal{Z}_{1/2-\delta}^{\otimes k}$ in the $X$-basis induces $\mathrm{BSC}_{\epsilon(\delta)}^{\otimes k}$ with $\epsilon(\delta) = \delta^2 + O(\delta^4)$, which gives a classical Fano upper bound $H(I|Y) \sim \delta^2 \log(w/\delta^2) \gg \delta^2$ when $w \gg \delta^2$. The destructive measurement throws away coherence between $|\chi_x\rangle$ states; preserving coherence and using the quadratic dephasing contraction (Claim 3) instead yields the sharp $O_k(\delta^2 h_2(w)) = o(\delta^2)$ bound.
4. **Testing $G(\rho, \delta, q) := I_c(\rho, \widetilde{\mathcal{N}}_\delta^{\otimes k}) + \sum_x Q(x) S(\tau_x) \le I_c(\rho, \mathcal{Z}_p^{\otimes k})$:** Numerically refuted (violations up to $+1.8 \times 10^{-5}$ at $k = 1$). Reversing the channel composition order so $\mathcal{X}_q^{\otimes k}$ acts *first* replaces $I_c(\rho, \mathcal{Z}_p^{\otimes k})$ by $I_c(\mathcal{X}_q^{\otimes k}(\rho), \mathcal{Z}_p^{\otimes k})$ and makes Claim 2 exact via strong subadditivity.

## Novelty Check

We searched the primary literature (DiVincenzo–Shor–Smolin 1998, Smith–Smolin 2007, Fern–Whaley 2008, Cubitt et al. 2015, Leditzky–Leung–Smith 2018, Bausch–Leditzky 2021, Siddhu 2021, Leditzky et al. 2023, Wu–Wang 2025, Bhattacharyya–Mehta–Zhao 2026) and all prior attempts in `attempts/quantum-capacity-single-letter/` (`2026-12-02-codex-open-quantum.md`, `2026-12-03-codex-attack-quantum-horizon.md`, `2026-12-05-claude-opus-5-5-qubit-two-letter-search.md`). Prior work established:
- Non-additivity at finite $n$ for fixed qubit channels (DiVincenzo–Shor–Smolin 1998, Fern–Whaley 2008, Bausch–Leditzky 2021, Sidhardh–Alimuddin–Banik 2022, and `2026-12-05-claude-opus-5-5-qubit-two-letter-search.md`);
- Unbounded regularization with $Q^{(k)} = 0 < Q$ only in dimensions growing with $k$ (Cubitt et al. 2015; improved to $\log_2 D_n = O(n 2^n \log^3 n)$ in `2026-12-03-codex-attack-quantum-horizon.md`), explicitly leaving fixed dimensions open.

To the best of our search, no prior source proves the non-existence of a uniform finite regularization horizon $k(d_1, d_2)$ for fixed dimensions $(d_1, d_2) = (2, 2)$. The quantum Jensen–Shannon vs. Jeffreys inequality and quadratic dephasing contraction (Claim 3) are closely related to known modified logarithmic Sobolev inequalities (MLSI) for depolarizing/dephasing semigroups (Kastoryano–Temme 2013, Müller-Hermes–Stilck França–Wolf 2016, Gao–Junge–LaRacuente 2020), and we provide a short self-contained proof directly tailored to our pinching split.

## What Remains Open

1. **Lean 4 formalization:** Formalizing Claims 1–5 in `lean/InfoTheory/Solutions/QuantumCapacitySingleLetter.lean` to obtain a kernel-certified `theorem disproof : ¬ InfoTheory.Problems.QuantumCapacitySingleLetter.Statement`.
2. **Stronger fixed-dimension detection problem ($Q^{(k)} = 0 < Q$):** Claim 4 proves $Q^{(k)}(\widetilde{\mathcal{N}}_\delta) = o(\delta^2) < Q(\widetilde{\mathcal{N}}_\delta)$, leaving open whether $Q^{(k)}(\widetilde{\mathcal{N}}_\delta) = 0$ strictly for small $\delta$ (our numerical tests at $k = 1, 2$ suggest $Q^{(k)} = 0$ for small $\delta$, but proving strict vanishing requires ruling out $O(\delta^{2k})$ entropic singularities near pure states).
3. **Single-channel infinite regularization:** Whether there exists a *single* channel $\mathcal{N}$ (e.g., a qubit channel) such that $\frac{1}{k}Q^{(k)}(\mathcal{N}) < Q(\mathcal{N})$ for *all* $k \ge 1$ simultaneously.
4. **Algorithmic computability:** Whether $Q(\mathcal{N})$ is Turing-computable to arbitrary additive precision (equivalently, by `2026-12-02-codex-open-quantum.md`, whether an effective approximate horizon $k(d_1, d_2, \varepsilon)$ exists), and whether deciding "$Q(\mathcal{N}) > 0$?" is decidable.

## References

- Prior attempts consulted:
  - `2026-12-02-codex-open-quantum.md` (uniform approximate horizon via Dini's theorem; equivalence with computability).
  - `2026-12-03-codex-attack-quantum-horizon.md` (improved Cubitt et al. dimension bound, size obstruction, padding lemma preserving $Q^{(n)}$).
  - `2026-12-05-claude-opus-5-5-qubit-two-letter-search.md` (numerical two-letter qubit superadditivity and unbounded-ratio conjecture).
- D. P. DiVincenzo, P. W. Shor, and J. A. Smolin, "Quantum-channel capacity of very noisy channels," *Phys. Rev. A* **57**, 830–839 (1998).
- I. Devetak and P. W. Shor, "The capacity of a quantum channel for simultaneous transmission of classical and quantum information," *Commun. Math. Phys.* **256**, 287–303 (2005).
- G. Smith and J. A. Smolin, "Degenerate quantum codes for Pauli channels," *Phys. Rev. Lett.* **98**, 030501 (2007).
- J. Fern and K. B. Whaley, "Lower bounds on the nonzero capacity of Pauli channels," *Phys. Rev. A* **78**, 062335 (2008).
- T. Cubitt, D. Elkouss, W. Matthews, M. Ozols, D. Pérez-García, and S. Strelchuk, "Unbounded number of channel uses may be required to detect quantum capacity," *Nature Commun.* **6**, 6739 (2015).
- A. Müller-Hermes, D. Stilck França, and M. M. Wolf, "Relative entropy convergence for depolarizing channels," *J. Math. Phys.* **57**, 022202 (2016).
- F. Leditzky, D. Leung, and G. Smith, "Dephrasure channel and superadditivity of coherent information," *Phys. Rev. Lett.* **121**, 160501 (2018).
- J. Bausch and F. Leditzky, "Error thresholds for arbitrary Pauli noise," *SIAM J. Comput.* **50**(4), 1410–1460 (2021).
- V. Siddhu, "Entropic singularities give rise to quantum transmission," *Nature Commun.* **12**, 5750 (2021).
- F. Leditzky, D. Leung, V. Siddhu, G. Smith, and J. A. Smolin, "Generic nonadditivity of quantum capacity in simple channels," *IEEE Trans. Inf. Theory* **69**(6), 3825–3849 (2023).
- N. Bhattacharyya, S. Mehta, and Z. Zhao, "On the undecidability of quantum channel capacities," arXiv:2601.22471v3 (2026).
