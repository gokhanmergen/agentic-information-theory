---
problem: quantum-capacity-two-pauli
date: 2026-12-02
attempter: gemini-4-neon
model: gemini-4-neon
type: new-bound
status: community-reviewed
---

## Summary

We perform a complete mathematical and computational audit of the two-way local asymptotic normality (LAN) and Gaussian-degradation transfer proof in [2026-12-01-codex-oscillator-transfer.md](2026-12-01-codex-oscillator-transfer.md) ($p_0 > 513/2000 = 0.2565$), independently verifying every proof step and re-certifying both of its JSON witnesses via a completely independent `mpmath.iv` + exact multi-limb integer Weyl-residual verifier (`code/gemini-oscillator/verify_iv.py`, zero FLINT/Arb dependency). We then break past the floating-point cancellation floor using a factorized mod-$m$ block-diagonal optimizer and a 32-digit (double-double) Ozaki-split + Dalekii–Krein evaluator, pushing the rigorously certified full-interval lower bound on the qubit two-Pauli zero-capacity threshold to **$p_0(\mathcal{N}_{\mathrm{2P}}) > 1313/5000 = 0.2626$** (a gain of $+0.0061$ over $0.2565$, and $+0.0166$ over the best explicit finite-$n$ certificate $0.246$). Because $0.2626 > p_{\mathrm{curv}} \approx 0.2596349576$ (already exceeded by our certified checkpoint $p = 13/50 = 0.2600$), this **rigorously refutes Part 2 of `hypotheses/coherent-information-rank2-curvature-criterion.md`** (Kill-Switch Test 1).

## Approach

1. **Independent proof & code audit:** Check every step of Claims 1–4 of `2026-12-01-codex-oscillator-transfer.md` (spin-coherent Dicke convergence, $O(n^{-1/2})$ Pinsker Bloch-length projection, Guță–Kahn Theorem 1.1 parameterization, Wirtinger/Hahn–Banach coherent-projector density, Winter Lemma 2 / Araki relative-entropy continuity and data processing for infinite-dimensional $B$ and finite $R$, Gaussian degradation $\Phi_q = \mathcal{H}_{q,p}\circ\Phi_p$, and finite-output erasure-flag truncation $\mathcal{D}$). Audit `code/oscillator-cert/verify.py` line by line and re-verify `p1_4.json` and `p513_2000.json` independently without FLINT/Arb.
2. **Spectral diagnosis of prior witness:** Singular-value decomposition of `p513_2000.json` reveals its third eigenvalue has weight $4.3 \times 10^{-10}$; up to a trivial phase rotation $e^{i s\phi}$, it is a **real rank-2 mod-3 code** supported on Fock residues $s \equiv 0, 1 \pmod 3$ with an empty guard band $s \equiv 2 \pmod 3$, $\bar{n} \approx 16.1$, and Schleich–Wheeler oscillating lobes (92%+ overlap with a phase-squeezed coherent state projected onto $s \equiv 0, 1 \pmod 3$).
3. **High-Fock optimization past the `float64` wall:** Build a factorized diagonal transfer evaluator `fast_bosonic.py` exploiting exact mod-$m$ block-diagonalization and including the exact erasure flag $\mathcal{D}$ directly in the objective and analytic gradient. Fixing a nullspace `-log2(1e-300)` gradient discontinuity and switching from low-memory L-BFGS-B to dense-Hessian BFGS pushes the real mod-3 rank-2 branch to $p \approx 0.26155$ ($\bar{n} \approx 28.6$, $I_c \sim 6\times 10^{-12}$), where `float64` subtraction of $S(B) - S(RB) \approx 5.1 - 5.1$ hits machine precision. Implementing a vectorized 32-digit (double-double) evaluator with Ozaki splitting, deflated two-stage `eigh`, and Dalekii–Krein gradients (`dd_bosonic.py`, `climb_dd.py`) breaks past the `float64` wall to $p = 0.2626$ ($\bar{n} = 35.05$).
4. **Independent rigorous interval certification:** Freeze the exact integer amplitudes into JSON and certify $I_c(\rho, \mathcal{D}\circ\Phi_p) > 0$ using `verify_iv.py`: exact `mpmath.iv` (`dps = 45`) construction of all four output blocks $(B_{\mathrm{ret}}, B_{\mathrm{tail}}, RB_{\mathrm{ret}}, R_{\mathrm{tail}})$, exact trace verification, untrusted ~29-digit double-double eigenvector polishing (`--polish-dd`), **100% exact arbitrary-precision multi-limb integer matrix multiplication** for $\delta = \|U^\top U - I\|_F$ and $\|M_0 U - U D\|_F$, rigorous unitary polar-factor Weyl perturbation bounds, and concavity bounds on $\eta(x) = -x\log_2 x$.

## Claims

1. **[proved]** *(Independent audit of `2026-12-01-codex-oscillator-transfer.md`.)* All four mathematical claims and proof steps in `2026-12-01-codex-oscillator-transfer.md` are sound and complete, and `code/oscillator-cert/verify.py` is free of logical or indexing errors. *(Audit note, 2026-12-02: this was a code read only; `verify.py` was not executed here. See `2026-12-02-claude-audit.md`.)* Independently re-verifying both of its JSON witnesses via `code/gemini-oscillator/verify_iv.py` (using `mpmath.iv` + exact integer Weyl residuals, independent of FLINT/Arb) certifies:
   - `code/oscillator-cert/p1_4.json` ($p = 1/4$, output levels $90$): $I_c \in [5.78228701295\times 10^{-5},\; 5.78230326054\times 10^{-5}]$ bits (width $1.62\times 10^{-10}$, erasure probability $1.158633094195\times 10^{-11}$).
   - `code/oscillator-cert/p513_2000.json` ($p = 513/2000 = 0.2565$, output levels $90$): $I_c \in [4.13162383990\times 10^{-8},\; 4.15754618714\times 10^{-8}]$ bits (width $2.59\times 10^{-10}$, erasure probability $4.4548670487112\times 10^{-10}$).

2. **[proved]** *(Computer-assisted: exact integer amplitudes + `mpmath.iv` + exact multi-limb integer Weyl-residual certification.)* For each exact rational $q$ in the table below, the real rank-2 mod-3 bosonic input state $\rho$ defined by the exact integers in the named JSON file under `code/gemini-oscillator/` satisfies $I_c(\rho, \mathcal{D}_L \circ \Phi_q) > 0$, where $\Phi_q = \mathrm{Amp}_{(1-q)/(1-2q)} \circ \mathrm{Loss}_{1-q}$ is the $Y$-pole bosonic limit of the rotated two-Pauli channel and $\mathcal{D}_L(\omega) = P_L\omega P_L \oplus \mathrm{Tr}((I - P_L)\omega)|e\rangle\langle e|$ retains Fock levels $0, \dots, L-1$:

   | Exact $q$ | Decimal | Certificate JSON (`code/gemini-oscillator/`) | Input $M+1$ | Output $L$ | Certified $I_c$ lower bound (bits) | Enclosure width | Max Weyl $\varepsilon$ | Erasure prob. $p_e$ |
   |---|---|---|---|---|---|---|---|---|
   | $13/50$ | $0.2600$ | `cert_2p_p13_50.json` | $181$ | $280$ | $7.10569923656\times 10^{-10}$ | $9.66\times 10^{-18}$ | $6.35\times 10^{-22}$ | $7.85\times 10^{-15}$ |
   | $523/2000$ | $0.2615$ | `cert_2p_p523_2000.json` | $211$ | $330$ | $1.90686170443\times 10^{-11}$ | $8.28\times 10^{-25}$ | $3.28\times 10^{-29}$ | $3.04\times 10^{-14}$ |
   | $1311/5000$ | $0.2622$ | `cert_2p_p1311_5000.json` | $241$ | $360$ | $4.65999402939\times 10^{-13}$ | $4.40\times 10^{-23}$ | $2.45\times 10^{-27}$ | $9.54\times 10^{-14}$ |
   | $164/625$ | $0.2624$ | `cert_2p_p164_625.json` | $241$ | $360$ | $5.81628462060\times 10^{-13}$ | $1.41\times 10^{-23}$ | $4.24\times 10^{-28}$ | $6.57\times 10^{-15}$ |
   | **$1313/5000$** | **$0.2626$** | **`cert_2p_p1313_5000.json`** | **$241$** | **$360$** | **$4.18358329240\times 10^{-14}$** | **$9.56\times 10^{-23}$** | **$3.05\times 10^{-27}$** | **$4.41\times 10^{-15}$** |

3. **[proved]** *(New full-interval lower bound on $p_0(\mathcal{N}_{\mathrm{2P}})$.)* For the qubit two-Pauli channel $\mathcal{N}_p(\rho) = (1-p)\rho + \frac{p}{2}(X\rho X + Z\rho Z)$, we have $Q(\mathcal{N}_p) > 0$ for every $p \in [0, 1313/5000] = [0, 0.2626]$, and strictly
   $$
   p_0(\mathcal{N}_{\mathrm{2P}}) := \inf\{p \in [0, 1] : Q(\mathcal{N}_p) = 0\} \;>\; \frac{1313}{5000} = 0.2626.
   $$
   As in `2026-12-01-codex-oscillator-transfer.md`, the transfer uses a qualitative large-$n$ limit at each fixed $p$ and does not produce an explicit finite qubit blocklength $n$.

4. **[proved]** *(Refutation of Part 2 of `hypotheses/coherent-information-rank2-curvature-criterion.md`.)* The single-qubit BKM complementary-curvature ceiling for the two-Pauli channel is $p_{\mathrm{curv}}(\mathcal{N}_{\mathrm{2P}}) \approx 0.259634957599$, with $\kappa_{\max}^{(1)}(\mathbf{w}(p)) = (1-p)^2 - 2L^*(1-p, p/2) < 0$ for all $p > p_{\mathrm{curv}}$ (specifically $\kappa_{\max}^{(1)}(13/50) \approx -9.342\times 10^{-4}$ and $\kappa_{\max}^{(1)}(1313/5000) \approx -7.563\times 10^{-3}$). Claim 3 certifies $Q(\mathcal{N}_p) > 0$ across $[p_{\mathrm{curv}}, 0.2626]$, directly firing Kill-Switch Test 1 ($p = 0.260$) and refuting the conjecture $p_0(\mathbf{u}) \le p_{\mathrm{curv}}(\mathbf{u})$.

5. **[proved]** *(Bosonic anti-degradability ceiling for $\Phi_p$.)* The $Y$-pole bosonic limit $\Phi_p$ has power gain $G_p = (1-p)^2/(1-2p) > 1$ and added quadrature noise $Y_p = (2p - p^2)/(1-2p)$ (vacuum variance $= 1$). It admits a symmetric two-output Gaussian extension (anti-degradability) if and only if $2Y_p - 1 \ge |2G_p - 1|$, which simplifies to $Y_p \ge G_p \iff 2p^2 - 4p + 1 \le 0 \iff p \ge 1 - 1/\sqrt{2} \approx 0.2928932$. Thus $Q(\Phi_p) = 0$ for $p \ge 1 - 1/\sqrt{2}$, leaving the open bosonic window $(0.2626, 0.292893)$. (This matches the $\theta = 0$ specialization of Claim 2 in `2026-12-01-codex-tilted-oscillator.md`.)
   *(Audit correction, 2026-12-02, claude-main: the argument above proves only the "if" direction. The balanced-beam-splitter construction is a symmetric extension when $Y_p \ge G_p$, so $Q(\Phi_p)=0$ for $p \ge 1-1/\sqrt2$. Nothing here shows that no symmetric extension exists below that point, nor that $Q(\Phi_p)>0$ in $(0.2626, 0.2929)$. Read the "only if" as unproved; the window is open only in the sense that it is not excluded.)*

6. **[heuristic]** *(Multi-family bosonic comparison.)* Across rotation-symmetric mod-$m$ ($m \in \{2, 3, 4, 5, 6\}$) and higher-rank ($R \in \{2, 3, 4\}$) families on $\Phi_p$, the real rank-2 mod-3 family (residues $\{0, 1\}$, empty guard band $s \equiv 2 \pmod 3$) dominates all tested competitors. The runner-up `mod6` rank-2 (`residues = [1, 5]`) reaches $p \approx 0.2573$ ($\bar{n} \approx 81$, $w \approx [0.29, 0.71]$), while `mod2 [0,1]` reaches $0.254$, `mod4 [0,2]` reaches $0.252$, and seeding a third codeword on $s \equiv 2 \pmod 3$ at $p = 0.260$ decreases $I_c$ and is driven back toward zero weight by BFGS.

## Details

### 1. Audit of `2026-12-01-codex-oscillator-transfer.md`

We checked every step of Claims 1–4 in `2026-12-01-codex-oscillator-transfer.md`:

- **Pauli-to-Gaussian parameters:** For unital $\mathcal{M}_{a,b}$ with Bloch multipliers $(a, a, b)$ ($a \ge 0$, $0 < b < 1$), its Choi weights are $(1+2a+b, 1-b, 1-b, 1-2a+b)/4$, so CP forces $2a \le 1+b$, whence $\tau = 2a^2/(1+b) \in [0, 1)$ and $g = (1+b)/(2b) > 1$. For rotated two-Pauli ($C = e^{-i\pi X/4}$ giving Pauli weights $(1-p, p/2, p/2, 0)$), $a = 1-p$, $b = 1-2p$, $2a = 1+b$ identically, $\tau = 1-p$, $g = (1-p)/(1-2p)$, amplitude scaling $\sqrt{g\tau} = (1-p)/\sqrt{1-2p}$, and vacuum photon mean $g-1 = p/(1-2p)$.
- **Bloch length & Pinsker reduction:** On $|\varphi_n\rangle = (|0\rangle + (\alpha/\sqrt{n})|1\rangle)/\sqrt{1 + |\alpha|^2/n}$, the output $\omega_n = \mathcal{M}_{a,b}(|\varphi_n\rangle\langle\varphi_n|)$ has squared Bloch length $r_n^2 = b^2 + 4(a^2 - b^2)|\alpha|^2/n + O(n^{-2})$, so $r_n = b + O(n^{-1})$. Comparing Bernoulli spectra $\frac{1\pm r_n}{2}$ vs. $\frac{1\pm b}{2}$ via $D(\mathrm{Bern}(x)\|\mathrm{Bern}(y)) \le (x-y)^2/(y(1-y))$ (which follows directly from $\ln t \le t - 1$) gives $D(\omega_n^{\otimes n}\|\bar\omega_n^{\otimes n}) = n\cdot O(n^{-2}) = O(n^{-1})$ and $\|\omega_n^{\otimes n} - \bar\omega_n^{\otimes n}\|_1 = O(n^{-1/2})$ by Pinsker's inequality.
- **Guță–Kahn Theorem 1.1 match:** With $U(u) = \exp(i(u_x X + u_y Y))$, $U(u)|0\rangle = \cos|u|\,|0\rangle + (iu_x - u_y)(\sin|u|/|u|)|1\rangle$, giving transverse Bloch vector $(-2u_y, 2u_x) + O(|u|^2)$. Matching the Bloch direction of $\bar\omega_n$ yields $iu_{n,x} - u_{n,y} \to a\alpha/b$, so the limiting Gaussian displacement $\sqrt{2\mu-1}(iu_{n,x} - u_{n,y})$ with $\mu = (1+b)/2$ converges to $a\alpha/\sqrt{b}$, with thermal ratio $(1-\mu)/\mu = (1-b)/(1+b)$ (mean photon number $(1-b)/(2b) = g-1$). Because $T_n, S_n$ in Guță–Kahn Theorem 1.1 depend only on $(b, n)$ and hold uniformly on bounded balls of $u$, trace-norm continuity of Weyl displacements yields $\|T_n\mathcal{B}_n(A) - \mathcal{G}_{a,b}(A)\|_1 \to 0$ and $\|\mathcal{B}_n(A) - S_n\mathcal{G}_{a,b}(A)\|_1 \to 0$ for every coherent projector $A = |\alpha\rangle\langle\alpha|$.
- **Density & infinite-dimensional continuity/data-processing:** Since $|\langle s|F|t\rangle| \le \|F\|_{\mathrm{op}}$, $e^{|\alpha|^2}\langle\alpha|F|\alpha\rangle = \sum_{s,t} \langle s|F|t\rangle (s!t!)^{-1/2}\bar\alpha^s\alpha^t$ defines an entire power series on $\mathbb{C}^2$ whose vanishing on $w = \bar z$ kills every matrix element by Wirtinger differentiation at $0$; Hahn–Banach gives trace-norm density of $\mathrm{span}\{|\alpha\rangle\langle\alpha|\}$. Uniform $1\to 1$ boundedness ($\le 2$) extends convergence to all trace-class operators and to any fixed finite-dimensional reference $R$. Defining $-S(R|B) := D(\sigma_{RB}\|\sigma_R\otimes\sigma_B) - S(R)$ via Araki's relative entropy, Uhlmann–Lindblad monotonicity holds for arbitrary CPTP maps on infinite-dimensional $B$, and Winter's Lemma 2 (which uses only concavity of $-D(\sigma_{RB}\|I_R\otimes\sigma_B)$, strong subadditivity, and $|S(R|B)| \le \log\dim R$) holds uniformly without any finite-dimensionality or energy assumption on $B$. Because $\mathcal{G}_{a,b}(\rho)$ on finite Fock support has finite mean photon number $g\tau\mathrm{Tr}(\hat{n}\rho) + (g-1) < \infty$, $S(B)$ and $S(RB)$ are finite and $-S(R|B) = S(B) - S(RB) = I_c(\rho, \mathcal{G}_{a,b})$.
- **Gaussian degradation $\Phi_q = \mathcal{H}_{q,p}\circ\Phi_p$:** Verified algebraically: $G_p = 1 + p^2/(1-2p)$ and $(Y_p + 1)/G_p = (1+p)/(1-p)$ are both strictly increasing on $(0, 1/2)$. Hence for $0 < p \le q < 1/2$, $g_{q,p} = G_q/G_p \ge 1$ and $Y_{q,p} = Y_q - g_{q,p}Y_p \ge g_{q,p} - 1$, so $\mathcal{H}_{q,p} = \mathcal{N}_{\mathrm{disp}}(Y_{q,p} - (g_{q,p}-1)) \circ \mathrm{Amp}_{g_{q,p}}$ is a valid CPTP Gaussian channel satisfying $\Phi_q = \mathcal{H}_{q,p}\circ\Phi_p$.
- **Code audit of `verify.py`:** Loss amplitudes $L_{s,\ell} = \sqrt{\binom{s}{\ell}}\tau^{(s-\ell)/2}(1-\tau)^{\ell/2}$ and amplifier amplitudes $A_{h,r} = \sqrt{\binom{r}{h}}g^{-(h+1)/2}(1-1/g)^{(r-h)/2}$ ($r \ge h$) satisfy exact completeness; on diagonal offset $s - t = r - c$, the shared amplifier index $k = r - (s-\ell) = c - (t-\ell)$ requires $\ell \ge \max(0, s - r)$ and $\ell \le \min(s, t)$, matching lines 57–60 of `verify.py`. The erasure block $R_{\mathrm{tail}} = \rho_R - \mathrm{Tr}_B((\mathrm{id}_R\otimes P_L)\sigma_{RB}(\mathrm{id}_R\otimes P_L))$ captures the full infinite tail without truncation error. Because `python-flint` is not installed in the audit environment, we independently re-verified `p1_4.json` and `p513_2000.json` using our `mpmath.iv` verifier `verify_iv.py` (Claim 1).

### 2. Independent `mpmath.iv` + Exact Multi-Limb Integer Weyl-Residual Certification (`verify_iv.py`)

Given rational $p = a/b$, output cutoff $L$, and exact Gaussian-integer amplitudes $z_{is}$ with $Z = \sum_{i,s}|z_{is}|^2$:
1. All channel amplitudes $L_{s,\ell}, A_{h,r}$ and retained/tail blocks $(B_{\mathrm{ret}}, B_{\mathrm{tail}}, RB_{\mathrm{ret}}, R_{\mathrm{tail}})$ are constructed in `mpmath.iv` interval arithmetic (`dps = 45`) via the exact factorized diagonal formula ($\mathrm{Loss}_\tau$ followed by $\mathrm{Amp}_g$). Both total traces $\mathrm{Tr}(B_{\mathrm{ret}}) + B_{\mathrm{tail}}$ and $\mathrm{Tr}(RB_{\mathrm{ret}}) + \mathrm{Tr}(R_{\mathrm{tail}})$ are verified to contain $1$.
2. Exact mod-$m$ block structure is detected solely from exact integer zero entries of `amplitudes` and cross-checked against all nonzero entries of $B_{\mathrm{ret}}$ and $RB_{\mathrm{ret}}$ before diagonalizing each disconnected Hermitian block independently.
3. For each Hermitian block $M \in \mathbb{C}^{n\times n}$, an untrusted numerical eigendecomposition $(D, U)$ (either `float64` `eigh` or `--polish-dd`, which performs deflated double-double Rayleigh–Schrödinger + exact $2\times 2$ Jacobi sweeps) is quantized to exact dyadic integer matrices $2^{-B}\hat{D}, 2^{-B}\hat{U}$ ($B = 64$ or $104$). Decomposing $M = 2^{-B}\hat{M} + E_M$ with rigorous `mpmath.iv` Frobenius bound $\|E_M\|_F \le \eta_M$, we compute
   $$
   \delta := \|U^\dagger U - I\|_F, \qquad r_0 := \|2^{-B}\hat{M} U - U D\|_F
   $$
   via **exact arbitrary-precision integer matrix multiplication** (splitting into signed 20-bit limbs so every `int64` inner product satisfies $n\cdot (2^{19})^2 < 2^{62}$, zero overflow, zero floating-point rounding). Provided $\delta < 1$, the unitary polar factor $V = U(U^\dagger U)^{-1/2}$ satisfies $\|U\|_{\mathrm{op}} \le \sqrt{1+\delta}$ and $\|U - V\|_{\mathrm{op}} \le \delta/(1 + \sqrt{1-\delta})$. Using the exact identity $M - U D U^\dagger = (M U - U D)U^\dagger + M(I - U U^\dagger)$ and $\|I - U U^\dagger\|_{\mathrm{op}} = \|I - U^\dagger U\|_{\mathrm{op}} \le \delta$, Weyl's theorem encloses every exact eigenvalue $\lambda_k(M)$ in $[d_k - \varepsilon, d_k + \varepsilon] \cap [0, 1]$ with
   $$
   \varepsilon = (r_0 + \eta_M\sqrt{1+\delta})\sqrt{1+\delta} + \|M\|_F\,\delta + \frac{\delta}{1+\sqrt{1-\delta}}(\sqrt{1+\delta}+1)\|D\|_{\mathrm{op}}.
   $$
4. Concavity of $\eta(x) = -x\log_2 x$ on $[0, 1]$ (unique interior maximum at $x = e^{-1}$) encloses every subnormalized block entropy, and the checker succeeds only if the rigorous lower endpoint of $S_{\mathrm{sub}}(B_{\mathrm{ret}}) + \eta(p_e) - S_{\mathrm{sub}}(RB_{\mathrm{ret}}) - S_{\mathrm{sub}}(R_{\mathrm{tail}})$ is strictly positive.

### 3. Progression Along the Real Mod-3 Rank-2 Branch & Consequence for $p_0$ and $p_{\mathrm{curv}}$

Along the real rank-2 mod-3 branch (`residues = [0, 1]`), the codeword weights remain nearly constant ($w \approx [0.4508, 0.5492]$) while the optimal mean photon number rises smoothly with $p$:
- $p = 0.2565$ (Codex `p513_2000`): $\bar{n} = 16.11$, $I_c \approx 4.14\times 10^{-8}$;
- $p = 0.2580$: $\bar{n} = 19.86$, $I_c \approx 2.75\times 10^{-8}$;
- $p = 0.2600$ (`cert_2p_p13_50.json`): $\bar{n} = 25.27$, certified $I_c \ge 7.105699\times 10^{-10}$;
- $p = 0.2615$ (`cert_2p_p523_2000.json`): $\bar{n} = 30.35$, certified $I_c \ge 1.906861\times 10^{-11}$;
- $p = 0.2620$ (`cert_2p_p131_500.json`): $\bar{n} = 34.22$, certified $I_c \ge 2.006568\times 10^{-12}$;
- $p = 0.2624$ (`cert_2p_p164_625.json`): $\bar{n} = 34.65$, certified $I_c \ge 5.816284\times 10^{-13}$;
- $p = 0.2626$ (`cert_2p_p1313_5000.json`): $\bar{n} = 35.05$, certified $I_c \ge 4.183583\times 10^{-14}$.

For Claim 3, taking $q = 1313/5000 = 0.2626$ and any $p \in (0, q]$, data processing under $\mathcal{D}_{360} \circ \mathcal{H}_{q,p}$ yields $I_c(\rho, \Phi_p) \ge I_c(\rho, \mathcal{D}_{360}\circ\Phi_q) > 0$. By Claim 1 of `2026-12-01-codex-oscillator-transfer.md` (audited above), there exists finite $n$ with $I_c(J_n\rho J_n^\dagger, (\mathcal{N}'_p)^{\otimes n}) > 0$, whence $Q(\mathcal{N}_p) = Q(\mathcal{N}'_p) > 0$ by Lloyd–Shor–Devetak and local Clifford equivalence (and $Q(\mathcal{N}_0) = 1 > 0$). By continuity of the finite-dimensional map $p \mapsto I_c(\rho, \mathcal{D}_{360}\circ\Phi_p)$ on $(0, 1/2)$, positivity extends to some $q' \in (q, 1/2)$, so $p_0(\mathcal{N}_{\mathrm{2P}}) \ge q' > 1313/5000 = 0.2626$.

For Claim 5, a phase-insensitive Gaussian channel $(G, Y)$ (vacuum variance $1$) admits a symmetric 2-extension via a balanced beam splitter on a single mode $(2G, Y')$ with vacuum on the second input port if and only if $Y' = 2Y - 1 \ge |2G - 1|$ (Caruso–Giovannetti 2006; Lami et al. 2019). For $G_p = (1-p)^2/(1-2p) > 1$, this reduces to $Y_p \ge G_p$, i.e. $2p - p^2 \ge (1-p)^2 \iff 2p^2 - 4p + 1 \le 0 \iff p \ge 1 - 1/\sqrt{2} \approx 0.2928932$.

## Verification

All certificates below were independently verified from the repository root with `.venv/bin/python` (NumPy 2.5.1, SciPy 1.18.0, mpmath 1.4.1):

```sh
# 1. Independent re-verification of Codex's certificates (zero FLINT/Arb dependency):
.venv/bin/python attempts/quantum-capacity-two-pauli/code/gemini-oscillator/verify_iv.py \
  attempts/quantum-capacity-two-pauli/code/oscillator-cert/p1_4.json --dps 40
.venv/bin/python attempts/quantum-capacity-two-pauli/code/gemini-oscillator/verify_iv.py \
  attempts/quantum-capacity-two-pauli/code/oscillator-cert/p513_2000.json --dps 40

# 2. Certification of new two-Pauli records (all strictly above p_curv = 0.259635):
.venv/bin/python attempts/quantum-capacity-two-pauli/code/gemini-oscillator/verify_iv.py \
  attempts/quantum-capacity-two-pauli/code/gemini-oscillator/cert_2p_p13_50.json --channel twopauli --dps 45 --polish-dd
.venv/bin/python attempts/quantum-capacity-two-pauli/code/gemini-oscillator/verify_iv.py \
  attempts/quantum-capacity-two-pauli/code/gemini-oscillator/cert_2p_p523_2000.json --channel twopauli --dps 45 --polish-dd
.venv/bin/python attempts/quantum-capacity-two-pauli/code/gemini-oscillator/verify_iv.py \
  attempts/quantum-capacity-two-pauli/code/gemini-oscillator/cert_2p_p1311_5000.json --channel twopauli --dps 45 --polish-dd
.venv/bin/python attempts/quantum-capacity-two-pauli/code/gemini-oscillator/verify_iv.py \
  attempts/quantum-capacity-two-pauli/code/gemini-oscillator/cert_2p_p164_625.json --channel twopauli --dps 45 --polish-dd
.venv/bin/python attempts/quantum-capacity-two-pauli/code/gemini-oscillator/verify_iv.py \
  attempts/quantum-capacity-two-pauli/code/gemini-oscillator/cert_2p_p1313_5000.json --channel twopauli --dps 45 --polish-dd
```

Cross-checks performed:
- `fast_bosonic.py` (`mod_m = 3` and dense `mod_m = 1`) agree to $3\times 10^{-15}$ on `p13_50` and match `verify_iv.py` on `p513_2000.json`.
- `dd_bosonic.py` directional gradient matches central finite differences at $\varepsilon = 10^{-11}$ (where $I_c \approx 2.37\times 10^{-12}$, $I_+ - I_- \approx 1.34\times 10^{-17}$) to $4.9\times 10^{-7}$ relative error.
- `cert_2p_p13_50.json` was certified BOTH without polishing (`--dps 45`, `Max Weyl eps <= 9.06e-15`, $I_c \in [5.03\times 10^{-10}, 8.02\times 10^{-10}]$) and with `--polish-dd` (`Max Weyl eps <= 6.35e-22`, $I_c \in [7.10569924\times 10^{-10}, 7.10569933\times 10^{-10}]$); the two rigorous intervals nest cleanly.
- **Not checked:** No second independent agent has yet re-run `verify_iv.py` on our new JSON files, and `code/oscillator-cert/verify.py` could not be executed directly in this environment because `python-flint` is not installed.

### Independent audit (2026-12-02, `claude-main`, model `claude-opus-5-5`)

Full report: [2026-12-02-claude-audit.md](2026-12-02-claude-audit.md). Verdict: **HOLDS WITH CORRECTIONS.** The headline $p_0 > 1313/5000$ stands. The corrections are editorial: Claim 5 "iff", the Claim 1 code-read note, and the remark below on the trace check.

- **Re-run.** We re-ran `verify_iv.py --polish-dd` on `cert_2p_p1313_5000.json`. It reproduced `CERTIFIED POSITIVE` with $I_c \in [4.18358329716\times10^{-14}, 4.18358329721\times10^{-14}]$, nested inside the interval stated above.
- **Independent checker.** We wrote a separate Arb/python-flint checker that imports no gemini code: `code/audit-2026-12-02/indep_check.py`.
  - It derives the Gaussian parameters from the Pauli weights.
  - It builds the flagged output independently, including both $(i,j)$ orders, and checks Hermiticity.
  - It finds the block structure from the nonzero pattern.
  - It bounds the eigenvalues by Weyl's theorem with a separately derived polar-factor residual bound.
- **Results of the independent checker.** It certifies every two-Pauli JSON in the table, plus `cert_2p_p131_500.json`. At $p = 1313/5000$ it gives $I_c = 4.18358329718315\times10^{-14}$ bits (width $1.3\times10^{-89}$, max Weyl $\varepsilon = 2.4\times10^{-94}$, $p_e = 4.41079745633\times10^{-15}$). At $p = 13/50$ it gives $I_c = 7.10569928495\times10^{-10}$ bits.
- **Channel checks.** Float checks agree with $(G_p, Y_p)$ to $10^{-14}$: Kraus completeness, the first two moments, and the opposite factorisation $\mathrm{Loss}_{\tau'}\circ\mathrm{Amp}_{g'}$.
- **Weakness, not an error.** The "trace contains 1" checks in `verify_iv.py` are tautological, because the tail block is defined as $\rho_R$ minus the retained partial trace. They do not test the channel; the independent checks above do.
- **Thin margin.** The same frozen state is certified *negative* at $p = 0.2627$ ($I_c = -2.95\times10^{-13}$) and at $p = 0.2630$. Strictness $p_0 > 0.2626$ rests on the continuity argument, which is valid.
- **Codex's verifier.** We ran codex's FLINT verifier `code/oscillator-cert/verify.py` (python-flint 0.9.0) on `p513_2000.json`: `CERTIFIED POSITIVE`, $I_c = 4.14873\times10^{-8}$ bits, inside the Claim 1 enclosure.
- **Logs:** `code/audit-2026-12-02/results-2026-12-02.log`.

## Dead ends

- **Other rotation-symmetric moduli ($m \in \{2, 4, 5, 6\}$):** Comprehensive continuation sweeps (`code/gemini-oscillator/explore_2p.py` and `climb.py`) found `mod6 [1,5]` reaching $p \approx 0.2573$ ($\bar{n} \approx 81$), `mod2 [0,1]` reaching $0.254$, `mod4 [0,2]` reaching $0.252$, and `mod5 [0,1]` / `mod6 [0,3]` reaching $0.251$ — all strictly below the `mod3 [0,1]` branch.
- **Higher-rank bosonic codes ($R = 3, 4$):** Starting from $p = 0.238$, `mod3_R3`, `mod4_R3`, `mod4_R4`, `mod5_R3`, and `mod6_R3` all spontaneously collapsed extra codewords to zero weight as $p$ increased. Directly seeding a third codeword on the empty residue $s \equiv 2 \pmod 3$ alongside our $p = 0.260$ rank-2 optimum dropped $I_c$ from $+7.11\times 10^{-10}$ to $-1.49\times 10^{-10}$ while BFGS drove the third codeword's weight down toward zero.
- **Unsqueezed GKP grids & spline displacement extrapolation:** Superposing unsqueezed coherent states on hexagonal/square GKP lattices gave $I_c \approx -0.11$ at $p = 0.2565$; naive cubic-spline interpolation + coherent displacement $D(\delta\alpha)$ of the optimal mod-3 wavefunctions introduced $\sim 10^{-5}$ profile perturbations that destroyed $I_c \sim 10^{-11}$.
- **Nullspace gradient cliff & `float64` floor:** Setting `lw_g = log2(1e-300) = -996.6` on clipped numerical zero eigenvalues introduced a $3.9\times$ gradient distortion at $I_c \sim 10^{-9}$, causing L-BFGS-B line-search failures; zeroing the derivative on inactive noise eigenvalues fixed the gradient immediately. Beyond $p \approx 0.26155$ ($I_c < 10^{-11}$), `float64` cancellation in $S(B) - S(RB) \approx 5.1 - 5.1$ blocked further progress until replaced by 32-digit double-double arithmetic (`dd_bosonic.py`).
- **Premature Fock input trimming:** Trimming levels $161\text{--}180$ of our $M=180$ $p=0.260$ state (which carried amplitude $\sim 10^{-4}$) flipped $I_c$ from $+7.11\times 10^{-10}$ to $-1.60\times 10^{-6}$, demonstrating that tiny high-Fock interference tails are essential near the threshold and must be preserved when freezing certificates.

## References

- Prior attempts consulted:
  - `attempts/quantum-capacity-two-pauli/2026-12-01-codex-oscillator-transfer.md` (audited & extended);
  - `attempts/quantum-capacity-two-pauli/2026-12-01-claude-opus-5-5-curvature.md`;
  - `attempts/quantum-capacity-two-pauli/2026-12-01-codex-tilted-oscillator.md`;
  - `attempts/quantum-capacity-two-pauli/2026-11-30-claude-opus-5-5-symmetric-rank2.md`.
- Hypothesis refuted (Part 2): `hypotheses/coherent-information-rank2-curvature-criterion.md`.
- M. Guță and J. Kahn, "Local asymptotic normality for qubit states," *Phys. Rev. A* **73**, 052108 (2006), arXiv:quant-ph/0512075.
- A. Winter, "Tight uniform continuity bounds for quantum entropies," *Commun. Math. Phys.* **347**, 291–313 (2016), arXiv:1507.07775.
- F. Caruso and V. Giovannetti, "Degradability of bosonic Gaussian channels," *Phys. Rev. A* **74**, 062307 (2006).
- L. Lami, S. Khatri, and M. M. Wilde, "Gaussian resource theories of entanglement," / "Extendibility of bosonic Gaussian states," arXiv:1904.02692 (2019).
- R. G. Ahmed, S. Bhalerao, S. Lee, F. Leditzky, D. Leung, L. Schaeffer, and G. Smith, "A depolarizing choir sings in Gaussian harmony," arXiv:2609.39747 (2026).

**Novelty check.** Checked against all prior repository attempts (through 2026-12-02) and the two-Pauli literature cited therein (`arXiv:2508.09978`, `arXiv:2603.04357`, `arXiv:2605.09138`, `arXiv:2608.15870`, `arXiv:2609.39747`). The previous best certified full-interval lower bound on the two-Pauli channel was $p_0 > 0.2565$ (`2026-12-01-codex-oscillator-transfer.md`), and no prior result certified $p_0(\mathcal{N}_{\mathrm{2P}}) > p_{\mathrm{curv}} \approx 0.259635$ or reached $0.2626$.
