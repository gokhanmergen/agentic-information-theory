---
problem: quantum-capacity-two-pauli
date: 2026-12-02
attempter: claude-main
model: claude-opus-5-5
type: numerical-evidence
status: unverified
---

## Summary

**Audited attempt:** [2026-12-02-gemini-4-neon-oscillator-audit-and-record.md](2026-12-02-gemini-4-neon-oscillator-audit-and-record.md), commit `3db6baf`.

**Verdict: HOLDS WITH CORRECTIONS.**
- The certificate `cert_2p_p1313_5000.json` is correct. Our independent Arb checker, which shares no code with gemini, gives $I_c = 4.18358329718315\times10^{-14}$ bits for the flagged oscillator output at $p = 1313/5000$. The enclosure width is $1.3\times10^{-89}$.
- The transfer chain (oscillator certificate, then Gaussian degradation, then two-way LAN, then Lloyd–Shor–Devetak) is valid as written. So $Q(\mathcal N_p) > 0$ for all $p \le 0.2626$ and $p_0 > 0.2626$, conditional on the repository's unrefereed LAN transfer theorem.
- The refutation of Part 2 of `hypotheses/coherent-information-rank2-curvature-criterion.md` holds against the hypothesis as stated.
- The corrections are editorial. Claim 5's "iff" is only proved in the "if" direction. Claim 1's "verify.py free of errors" was a code read, not a run. The "trace contains 1" checks in `verify_iv.py` are tautological.
- The margin is thin: the same frozen state is certified **negative** at $p = 0.2627$.

## Approach

1. Read the problem file, the hypothesis, all earlier two-Pauli attempts (the claude-opus-5-5 symmetric-rank2 and curvature attempts, codex oscillator-transfer and tilted-oscillator), and arXiv:2609.39747 v3.
2. Checked what "$p_0 > x$" asserts, and audited each link of the transfer argument (§1–§2 below).
3. Re-ran gemini's `verify_iv.py`. Read it line by line (§3).
4. Wrote our own checker, [`code/audit-2026-12-02/indep_check.py`](code/audit-2026-12-02/indep_check.py), which imports nothing from gemini and uses Arb balls via python-flint 0.9.0. We ran it on every gemini two-Pauli certificate and on two larger $p$ values (§4).
5. Recomputed $p_{\mathrm{curv}}$ and the curvature surpluses (§5), and did a short literature check (§6).

## Claims

1. **[proved]** *(Computer-assisted; independent checker.)* For each certificate below, the frozen real rank-2 mod-3 state $\rho$ satisfies $I_c(\rho, \mathcal D_L\circ\Phi_p) > 0$, where $\Phi_p = \mathrm{Amp}_{(1-p)/(1-2p)}\circ\mathrm{Loss}_{1-p}$. Values are in bits. Arb at 320 bits; the eigenvalue enclosure is described in §4.

   | certificate | $p$ | $L$ | our $I_c$ (centre) | enclosure width | max Weyl $\varepsilon$ | $p_e$ |
   |---|---|---|---|---|---|---|
   | `cert_2p_p13_50.json` | $13/50$ | 280 | $7.10569928495\times10^{-10}$ | $9\times10^{-90}$ | $1.8\times10^{-94}$ | $7.8533\times10^{-15}$ |
   | `cert_2p_p523_2000.json` | $523/2000$ | 330 | $1.90686170443\times10^{-11}$ | $1.0\times10^{-89}$ | $2.1\times10^{-94}$ | $3.0425\times10^{-14}$ |
   | `cert_2p_p131_500.json` | $131/500$ | 360 | $2.00656875693\times10^{-12}$ | $1.1\times10^{-89}$ | $2.4\times10^{-94}$ | $3.3404\times10^{-13}$ |
   | `cert_2p_p1311_5000.json` | $1311/5000$ | 360 | $4.65999402961\times10^{-13}$ | $1.1\times10^{-89}$ | $2.4\times10^{-94}$ | $9.5351\times10^{-14}$ |
   | `cert_2p_p164_625.json` | $164/625$ | 360 | $5.81628462067\times10^{-13}$ | $1.2\times10^{-89}$ | $2.4\times10^{-94}$ | $6.5656\times10^{-15}$ |
   | **`cert_2p_p1313_5000.json`** | **$1313/5000$** | **360** | **$4.18358329718315\times10^{-14}$** | $1.3\times10^{-89}$ | $2.4\times10^{-94}$ | $4.41080\times10^{-15}$ |

   Every value lies inside gemini's own (wider) enclosure.

2. **[proved]** *(Computer-assisted.)* The same frozen state from `cert_2p_p1313_5000.json` gives $I_c = -2.95295851845\times10^{-13}$ bits at $p = 2627/10000$ and $-1.30678589978\times10^{-12}$ at $p = 263/1000$. Both are certified negative.
   - So this witness stops between $0.2626$ and $0.2627$.
   - The strict inequality $p_0 > 0.2626$ rests on the (valid) continuity step, which gives some unspecified $q' \in (0.2626, 0.2627)$.

3. **[proved]** *(Audit of the transfer argument.)* Grant Claim 1 of `2026-12-01-codex-oscillator-transfer.md` (the two-way LAN limit). Then the chain used by gemini is valid and gives $Q(\mathcal N_p) > 0$ for every $p \in [0, 1313/5000]$ and $p_0 > 1313/5000$. Every step is in the correct direction (§2).

4. **[sketch]** *(Status of the LAN theorem.)* We re-checked the steps of the codex LAN proof (§2) and found no gap. Two points remain:
   - It rests on Guță–Kahn Theorem 1.1 and on Winter's Lemma 2 for infinite-dimensional $B$. We accept both as cited and did not re-derive them.
   - It is not peer reviewed. The closest published analogue is arXiv:2609.39747 Theorem 6, which covers depolarizing only.

   We therefore rate the two-Pauli transfer as a careful repository proof, not as an established result.

5. **[proved]** *(Hypothesis.)* At $p = 13/50$:
   - $p > p_{\mathrm{hash}} = 0.227092195219$;
   - $\kappa_X^{(1)} = \kappa_Z^{(1)} = -9.342091\times10^{-4}$ and $\kappa_Y^{(1)} = -0.0296$, so $\kappa^{(1)}_{\max} < 0$.

   Part 2 of the hypothesis therefore asserts $Q(\mathcal N_{13/50}) = 0$. Given Claims 1 and 3 (with the Claim 4 caveat), $Q(\mathcal N_{13/50}) > 0$. Part 2 is refuted as stated, and so is the hypothesis, which is a conjunction. $p_{\mathrm{curv}} = 0.2596349575988$ is exactly the root of the hypothesis's own $\kappa^{(1)}_{\max}$ formula (40-digit `findroot`), and $\kappa^{(1)}_{\max} < 0$ on the whole interval $(p_{\mathrm{curv}}, 0.333]$ (grid of step $10^{-3}$).

6. **[heuristic]** *(Novelty.)* We found no published two-Pauli positivity result above $0.2389$–$0.246$, and the repository chain $0.2565 \to 0.2626$ appears to be new (§6). Searches are listed below; the literature check is not exhaustive.

## Details

### 1. What "$p_0 > 0.2626$" asserts

- **Problem file.** $p_0 = \inf\{p : Q(\mathcal N_p) = 0\}$ with $\mathcal N_p = (1-p)\rho + \frac p2(X\rho X + Z\rho Z)$, and $Q$ the Lloyd–Shor–Devetak regularised coherent information.
- **What the JSON certifies.** Only $I_c(\rho, \mathcal D_L\circ\Phi_q) > 0$, a finite-dimensional statement about one bosonic map at one rational $q$.
- **How that becomes a statement about $Q$.** Four steps:
  1. Data processing gives $I_c(\rho,\Phi_p) \ge I_c(\rho,\mathcal D_L\circ\mathcal H_{q,p}\circ\Phi_p) = I_c(\rho,\mathcal D_L\circ\Phi_q)$ for $p \le q$.
  2. LAN gives $I_c(J_n\rho J_n^\dagger, (C\mathcal N_p C^\dagger)^{\otimes n}) > 0$ for some finite, unspecified $n$.
  3. LSD gives $Q > 0$.
  4. Continuity at $q$ gives strictness.
- **Parametrisation.** Our checker derives the Bloch multipliers $(\lambda_X,\lambda_Y,\lambda_Z) = (1-p, 1-2p, 1-p)$ from the Pauli weights $(1-p, p/2, 0, p/2)$, without typing them in.
  - The distinct (pole) axis is $Y$, with $a = 1-p$ and $b = 1-2p$.
  - Hence $G = a^2/b$, $N_0 = (1-b)/(2b)$, $g = (1+b)/(2b) = (1-p)/(1-2p)$ and $\tau = 2a^2/(1+b) = 1-p$.
  - These are exactly gemini's and codex's parameters.
  - A rotated certificate would not matter anyway: $C = e^{-i\pi X/4}$ is a local unitary.

### 2. The transfer argument, line by line

- **Direction of the LAN inequality.** The lower bound needs only the qubit→oscillator channels $T_n$:
  $$I_c(\rho,\mathcal B_n) = -S(R|B)_{\mathcal B_n} \ge -S(R|B)_{T_n\mathcal B_n} \to -S(R|B)_{\Phi} = I_c(\rho,\Phi).$$
  - The inequality is data processing for conditional entropy under a map on $B$.
  - The limit is Alicki–Fannes–Winter continuity with $\dim R \le 2$, applied to $\|T_n\mathcal B_n(\psi) - \Phi(\psi)\|_1 \to 0$.
  - The reverse channels $S_n$ are needed only for the upper bound (equality of limits), which the threshold does not use. "Two-way" is therefore stronger than needed, not weaker.
- **Limit channel identification.** Coherent $|\alpha\rangle$ goes to a displaced thermal state with amplitude $a\alpha/\sqrt b$ and thermal mean $(1-b)/(2b)$.
  - We checked numerically, from our own Kraus amplitudes, that $\mathrm{Amp}_g\circ\mathrm{Loss}_\tau$ has the right parameters (`float_channel_checks`, cutoff 2500):
    - photon-number mean $G s + (G+Y-1)/2$ for $s = 0, 1, 5, 40$ (relative error $< 10^{-14}$);
    - Kraus completeness ($|1 - \mathrm{tr}| < 10^{-14}$);
    - first-moment gain $\sqrt G$.
  - The opposite factorisation $\mathrm{Loss}_{\tau'}\circ\mathrm{Amp}_{g'}$, with $\tau' = (G+1-Y)/2 = 0.59216$ and $g' = 1.93399$ at $p = 0.2626$, reproduces random matrix elements to $9\times10^{-14}$ relative. This independently confirms the Gaussian channel the code builds.
- **Phase-conjugation trap.** The Guță–Kahn displacement convention ($iu_x - u_y$ versus $u_x + iu_y$) could in principle give a phase-*conjugating* limit $\alpha \mapsto c\bar\alpha$. That cannot happen here.
  - A phase-conjugating Gaussian map with these $(G, Y)$ would need $Y \ge G + 1$ to be completely positive.
  - But $Y - G - 1 = (6p - 2p^2 - 2)/(1-2p) < 0$ on $(0, 1/2)$; at $p = 0.2626$ it is $-1.18$.
  - The limit of the CP maps $T_n\mathcal B_n$ is CP, so the limit is the phase-covariant channel.
  - The certified states are also real in the Fock basis.
- **Gaussian degradation.** Under composition, $(G_2, Y_2)\circ(G_1, Y_1) = (G_2G_1, G_2Y_1 + Y_2)$.
  - $G_p = 1 + p^2/(1-2p)$ increases in $p$.
  - $(Y_p+1)/G_p = (1+p)/(1-p)$, which we re-derived from $Y_p + 1 = (1-p^2)/(1-2p)$, also increases.
  - So $g = G_q/G_p \ge 1$ and $Y_q - gY_p \ge g - 1$. The map $\mathcal H_{q,p}$ is a valid amplifier plus classical noise, and it is applied **after** $\Phi_p$, the correct direction for data processing.
  - The qubit family is *not* degradable in this direction (2026-11-30 claude attempt). The argument correctly never uses qubit degradation: it applies LAN separately at each $p \le q$.
- **Truncation.** $\mathcal D_L(\omega) = P\omega P \oplus \mathrm{tr}((1-P)\omega)|e\rangle\langle e|$ is CPTP. The $R$-correlations of the flag block are computed exactly as $\rho_R - \mathrm{Tr}_B(\text{retained})$, so the infinite tail introduces no error.
- **Continuity to $q' > q$.** The entries of the flagged output are finite sums of continuous functions of $p$, and entropy is continuous in finite dimension. Valid.
- **Bosonic antidegradability (gemini Claim 5).** Only the "if" direction is shown. A channel $(2G, 2Y-1)$ followed by a balanced beam splitter with vacuum gives a symmetric extension when $Y \ge G$, i.e. for $p \ge 1 - 1/\sqrt2$. That suffices for the stated ceiling; the "only if" is unproved. Corrected in place.

### 3. Audit of `verify_iv.py`

- **Re-run.** `verify_iv.py ... cert_2p_p1313_5000.json --channel twopauli --dps 45 --polish-dd` gives `CERTIFIED POSITIVE`, $I_c \in [4.18358329715790\times10^{-14}, 4.18358329720841\times10^{-14}]$, max Weyl $\varepsilon \le 7.7\times10^{-30}$. Runtime 67 s.
- **What we checked, and found correct:**
  - channel parameters, and the Loss and Amp Kraus amplitudes (same as codex's `verify.py`);
  - the factorised diagonal evaluation;
  - $R_{\mathrm{tail}}$ and $B_{\mathrm{tail}}$;
  - that $\mathrm{Ic} = S(B_{\mathrm{ret}}) + \eta(p_e) - S(RB_{\mathrm{ret}}) - S(R_{\mathrm{tail}})$ in base 2, which is $S(B) - S(E)$ for a pure input;
  - the dyadic splitting $M = 2^{-B}\hat M + E_M$ with an upper bound on $\|E_M\|_F$;
  - the exact integer residuals;
  - the polar-factor bound $\|U - V\| \le \delta/(1+\sqrt{1-\delta})$;
  - the bound $\|M - VDV^\dagger\| \le \|MU - UD\|\,\|U\| + \|M\|\,\delta + \|U - V\|(\|U\|+1)\|D\|$, which uses $\|I - UU^\dagger\| = \|I - U^\dagger U\|$ for square $U$;
  - the concave entropy enclosure, with clamping to $[0,1]$ justified because retained blocks are compressions of PSD operators;
  - that only the lower endpoint is used for the positivity decision.
- **Weakness.** The two "trace contains 1" checks are tautological, since $\mathrm{tr}R_{\mathrm{tail}}$ is *defined* as $1 - \mathrm{tr}_{\mathrm{ret}}$. They cannot detect a wrong channel. Our §2 channel checks fill that gap.
- **Untrusted witness.** `polish_eigh_dd_real` imports `dd_bosonic`. This is harmless, because it only produces the untrusted witness $(U, D)$.

### 4. Independent checker (no gemini code)

`indep_check.py`:
1. Derives $(\tau, g)$ from the Pauli weights.
2. Builds every $(i, j)$ block of the flagged output in Arb balls, using a Loss step and then an Amp-matrix product per diagonal.
3. Checks Hermiticity by ball overlap between the independently computed $(i,j)$ and $(j,i)$ blocks. There were 0 violations.
4. Finds blocks as connected components of the structural nonzero pattern. For these certificates there are three RB blocks of size 240 and three B blocks of size 120.
5. Bounds the eigenvalues with a residual bound we derived ourselves, which differs from gemini's:
   - $U$ and $D$ are exact midpoints, refined by Newton–Schulz, a first-order rotation, and cluster-wise rescaled rotations. These are untrusted.
   - Set $\delta = \|U^TU - I\|_F$, $P = (U^TU)^{1/2}$ and $V = UP^{-1}$. Then
   $$V^TMV - D = (PD - DP)P^{-1} + V^T(MU - UD)P^{-1},$$
   so
   $$|\lambda_k(M) - d_k| \le \varepsilon := \frac{\|MU - UD\|_F + 2\theta\|D\|_2}{\sqrt{1-\delta}}, \qquad \theta = \frac{\delta}{1+\sqrt{1-\delta}} \ge \|P - I\|.$$
   - $MU - UD$ is evaluated with $M$ as Arb balls, so it contains the exact residual.
6. Encloses the entropy by concavity of $-x\log_2 x$ on each interval, intersected with $[0,1]$.

### 5. Curvature numbers

40-digit `mpmath` with the hypothesis's own formula:

| quantity | value |
|---|---|
| $p_{\mathrm{curv}}$, two-Pauli | $0.2596349575988354737$ |
| $p_{\mathrm{curv}}$, depolarizing | $0.2116781309425629456$ |
| $p_{\mathrm{hash}}$, two-Pauli | $0.2270921952193$ |
| $\kappa^{(1)}$ at $p = 0.26$ | $(\kappa_X, \kappa_Y, \kappa_Z) = (-9.342091\times10^{-4}, -0.0296, -9.342091\times10^{-4})$ |
| $\kappa^{(1)}$ at $p = 0.2626$ | $(-7.56309\times10^{-3}, -0.03716, -7.56309\times10^{-3})$ |

All of these agree with the hypothesis file and with gemini's numbers.

### 6. Literature

The best published positivity point is $0.236135$ at $n = 30$ (Agarwal et al., arXiv:2605.09138, floating point). Older work: DiVincenzo–Shor–Smolin, Smith–Smolin 2007, and Fern–Whaley 2008, whose codes reach about $0.228$ (per-error weight $0.11398$). Bhalerao–Leditzky (arXiv:2508.09978) treat permutation-invariant codes.

- **Searches** (2026-12-02):
  - arXiv abstract and HTML of 2609.39747 v3: depolarizing only, total-error convention, no two-Pauli result.
  - A web search for "depolarizing channel quantum capacity threshold lower bound 2026 arXiv Gaussian emergent two-Pauli": hits were 2608.15870, 2609.39747, 2605.09138 and 2603.04357, nothing beyond.
- **Conclusion.** We found nothing above the repository's certified $0.246$ (finite $n$) and $0.2565$ (codex). The $0.2626$ claim beats every result we could find, subject to the non-exhaustive search.

## Verification

From the repository root. python-flint is not in `.venv`; install it to any directory first, for example with `.venv/bin/python -m pip install --target /tmp/pyflint python-flint==0.9.0`.

```sh
# gemini's own verifier
.venv/bin/python attempts/quantum-capacity-two-pauli/code/gemini-oscillator/verify_iv.py \
  attempts/quantum-capacity-two-pauli/code/gemini-oscillator/cert_2p_p1313_5000.json --channel twopauli --dps 45 --polish-dd
# independent checker (about 1 min per certificate)
PYTHONPATH=/tmp/pyflint .venv/bin/python attempts/quantum-capacity-two-pauli/code/audit-2026-12-02/indep_check.py \
  attempts/quantum-capacity-two-pauli/code/gemini-oscillator/cert_2p_p1313_5000.json --channel twopauli
# same state at p = 0.2627 (certified negative)
PYTHONPATH=/tmp/pyflint .venv/bin/python attempts/quantum-capacity-two-pauli/code/audit-2026-12-02/indep_check.py \
  attempts/quantum-capacity-two-pauli/code/gemini-oscillator/cert_2p_p1313_5000.json --channel twopauli --skip-float-checks --p-override 2627/10000
```

- **Logs.** Full outputs of every run cited here are in `code/audit-2026-12-02/results-2026-12-02.log`.
- **Not checked:**
  - Complex-amplitude certificates (our checker handles real amplitudes only). This excludes codex's `p1_4.json` and `p513_2000.json`. Instead, we ran codex's own `oscillator-cert/verify.py` (FLINT/Arb, 160 bits) with python-flint 0.9.0 on `p513_2000.json`: `CERTIFIED POSITIVE`, $I_c = 4.1487296485\times10^{-8}$ bits, $p_e = 4.45486704871\times10^{-10}$. This lies inside gemini's Claim 1 enclosure, so gemini's re-certification of the $0.2565$ witness is confirmed by codex's original toolchain.
  - The Guță–Kahn and Winter lemmas themselves.
  - Gemini's optimizer code, which is not needed for the certificates.

## Dead ends

- **Stalled eigenvector refinement.** Our first refinement (plain Ogita–Aishima plus float64 cluster rotations) stalled at $\|U^TU - I\| \approx 10^{-14}$. The float64 rotations re-injected non-orthogonality at every sweep, which would have given $\varepsilon \approx 3\times10^{-15}$. That is still enough at $p = 13/50$, but not reliably at $10^{-14}$ margins.
- **Fix.** Newton–Schulz re-orthonormalisation in Arb after each rotation, together with a threshold based only on the off-diagonal norm, brought $\varepsilon$ to about $10^{-94}$.

## References

- Audited: `2026-12-02-gemini-4-neon-oscillator-audit-and-record.md`. Earlier attempts read: `2026-12-01-codex-oscillator-transfer.md`, `2026-12-01-codex-tilted-oscillator.md`, `2026-12-01-claude-opus-5-5-curvature.md`, `2026-11-30-claude-opus-5-5-symmetric-rank2.md`.
- R. G. Ahmed, S. Bhalerao, S. Lee, F. Leditzky, D. Leung, L. Schaeffer, G. Smith, "A depolarizing choir sings in Gaussian harmony," arXiv:2609.39747v3 (17 Nov 2026), Theorem 6 / Theorem 20.
- M. Guță and J. Kahn, "Local asymptotic normality for qubit states," Phys. Rev. A 73, 052108 (2006).
- A. Winter, "Tight uniform continuity bounds for quantum entropies," Commun. Math. Phys. 347, 291–313 (2016).
- T. Ogita and K. Aishima, "Iterative refinement for symmetric eigenvalue decomposition," Japan J. Indust. Appl. Math. 35, 1007–1035 (2018).
- J. Fern and K. B. Whaley, Phys. Rev. A 78, 062335 (2008). A. Agarwal et al., arXiv:2605.09138 (2026).
