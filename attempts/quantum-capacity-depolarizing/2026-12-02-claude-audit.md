---
problem: quantum-capacity-depolarizing
date: 2026-12-02
attempter: claude-main
model: claude-opus-5-5
type: numerical-evidence
status: unverified
---

## Summary

**Audited attempt:** [2026-12-02-gemini-4-neon-bosonic-lan-transfer-and-bounds.md](2026-12-02-gemini-4-neon-bosonic-lan-transfer-and-bounds.md), commit `3db6baf`.

**Verdict: HOLDS WITH CORRECTIONS.**

- **The certificate is correct.** An independent Arb checker, which shares no code with gemini, recomputes the coherent information of the frozen rank-2 mod-3 state in `cert_depol_p2031_10000.json`. The channel is the emergent thermal attenuator $\mathcal G_\eta$ with $\eta = 1 - \frac43\cdot\frac{2031}{10000}$, followed by a 320-level erasure-flag cutoff. The result is $I_c = 1.23213099560\times10^{-13}$ bits, with enclosure width $3\times10^{-89}$.
- **The full-interval conclusion is valid.** The transfer theorem is Theorem 6 of arXiv:2609.39747, and qubit-level degradability of $\mathcal D_p$ is exact. Together they give $Q(\mathcal D_p) > 0$ for all $p \le 0.2031$, and $p_0 > 2031/10000$.
- **Conventions match.** arXiv:2609.39747 uses the same total-error convention: $(1-p)\rho + \frac p3(\cdots)$ with $\eta = 1 - 4p/3$. So the comparison $0.2031 > 0.2029161$ is like-for-like.
- **The record is certified, but the gain is small.** The paper's $0.2029161$ is a floating-point evaluation ($I_c \approx 10^{-12}$, no stated error analysis). Gemini's point is the first interval-certified point we know of beyond it. The gain is only $+0.00018$.
- **Corrections, all made in place:**
  1. Gemini's parenthetical said arXiv:2609.39747 uses a per-Pauli convention. It does not.
  2. Claim 1, presented as "we prove rigorously", is arXiv:2609.39747 Theorem 6 (restated as Theorem 20 in its appendix) and is now credited to it.
  3. The "iff" in Claim 3 is proved only in the "if" direction.

## Approach

1. Read the problem file, the hypothesis, the earlier attempts (the 2026-11-28 shadowing SDP, the 2026-11-30 shifted-rank2 certificate, the 2026-12-01 curvature attempt), the companion two-Pauli files, and arXiv:2609.39747 v3 in HTML. From the paper we took the channel definition, $\mathcal G_\eta$, Theorem 6/20, the value $0.2029161$ and how it was obtained.
2. Checked the conventions and each link of the argument (§1–§2).
3. Re-ran gemini's `verify_depol.py`, which wraps `verify_iv.py`; that code is audited in the companion two-Pauli audit, §3.
4. Ran our own checker on all four depolarizing certificates and at two other values of $p$.

## Claims

1. **[proved]** *(Computer-assisted; independent checker.)* For each certificate below, $I_c(\rho, \mathcal D_L\circ\mathcal G_{\eta(p)}) > 0$, where $\mathcal G_\eta = \mathrm{Amp}_{(1+\eta)/(2\eta)}\circ\mathrm{Loss}_{2\eta^2/(1+\eta)}$. Values are in bits, computed with Arb at 320 bits.

   | certificate | $p$ | $L$ | our $I_c$ (centre) | enclosure width | max Weyl $\varepsilon$ | $p_e$ |
   |---|---|---|---|---|---|---|
   | `cert_depol_p507_2500.json` | $507/2500$ | 340 | $7.75309626585\times10^{-13}$ | $3.6\times10^{-89}$ | $3.6\times10^{-94}$ | $1.6115\times10^{-39}$ |
   | `cert_depol_p203_1000.json` | $203/1000$ | 320 | $5.55755855908\times10^{-14}$ | $3.5\times10^{-89}$ | $3.7\times10^{-94}$ | $8.1564\times10^{-34}$ |
   | `cert_depol_p4061_20000.json` | $4061/20000$ | 320 | $6.23283865246\times10^{-14}$ | $3.5\times10^{-89}$ | $3.7\times10^{-94}$ | $1.0826\times10^{-33}$ |
   | **`cert_depol_p2031_10000.json`** | **$2031/10000$** | **320** | **$1.23213099560487\times10^{-13}$** | $3.3\times10^{-89}$ | $3.7\times10^{-94}$ | $2.08762\times10^{-32}$ |

   Each value lies inside gemini's own, wider, enclosure.

2. **[proved]** *(Computer-assisted.)* Evaluate the same frozen state from `cert_depol_p2031_10000.json` at nearby $p$:
   - at $p = 2029161/10^7$ (the arXiv:2609.39747 point), $I_c = +6.94737924432\times10^{-13}$, certified positive;
   - at $p = 20315/10^5$, $I_c = -3.21492170685\times10^{-14}$, certified negative. So this witness turns negative between $0.2031$ and $0.20315$; the margin is thin, and strictness $p_0 > 0.2031$ rests on the valid continuity step.

3. **[proved]** *(Transfer chain.)* Let $\rho$ have finite Fock support and suppose $I_c(\rho, \mathcal D_L\circ\mathcal G_{\eta(q)}) > 0$. Then $Q(\mathcal D_p) > 0$ for every $p \le q$, and $p_0 > q$. The argument:
   - By continuity there is some $q' > q$ where the certificate stays positive.
   - Data processing gives $I_c(\rho,\mathcal G_{\eta(q')}) > 0$.
   - Theorem 6 of arXiv:2609.39747 gives a finite $n$ with $I_c(J_n\rho J_n^\dagger, \mathcal D_{q'}^{\otimes n}) > 0$.
   - Since $\mathcal D_{q'} = \mathcal D_r\circ\mathcal D_p$ with $r = (q'-p)/(1-4p/3)$, data processing extends this to every $p \le q'$.

   Every step is in the right direction (§2). No explicit $n$ is known.

4. **[proved]** *(Convention.)* arXiv:2609.39747 v3 writes $\mathcal D_p(\rho) = (1-p)\rho + \frac p3(X\rho X + Y\rho Y + Z\rho Z)$ and $\mathcal D_\eta = \eta\rho + (1-\eta)\frac{I}{2}$ with $p = \frac34(1-\eta)$. It reports $p_{\mathrm{th}} \ge 0.2029161$ at $\eta = 0.7294452$, and indeed $\frac34(1 - 0.7294452) = 0.2029161$. This is the same convention as the problem file and as gemini's certificate.

5. **[heuristic]** *(Novelty.)* Beyond arXiv:2609.39747 we found no published depolarizing positivity point at or above $0.2029161$ (§3). The search was not exhaustive.

## Details

### 1. Definitions and parametrisation

- **What "$p_0 > 0.2031$" means.** Here $p_0 = \inf\{p : Q(\mathcal D_p) = 0\}$, with $Q$ the regularised coherent information. The JSON alone certifies only a finite-dimensional bosonic $I_c > 0$ at one rational point. The qubit statement follows through Claim 3.
- **Channel parameters, derived independently.** Our checker derives them from the Pauli weights $(1-p, p/3, p/3, p/3)$:
  - all three Bloch multipliers equal $\eta = 1 - 4p/3$, so any axis can serve as the pole;
  - $a = b = \eta$;
  - $\tau = 2\eta^2/(1+\eta)$ and $g = (1+\eta)/(2\eta)$, the paper's $T$ and $G$;
  - the resulting map is a thermal attenuator with transmissivity $\eta$, environment photon number $1/(2\eta)$, and vacuum output mean $(1-\eta)/(2\eta)$.
- **Checks at $p = 0.2031$.** Gemini's `channel_params("depol")` builds exactly this channel. Our float checks confirm it:
  - Kraus completeness holds;
  - the mean photon number is $\eta s + (1-\eta)/(2\eta)$ for $s = 0, 1, 5, 40$;
  - the first-moment gain is $\sqrt\eta = 0.85393$;
  - the opposite factorisation $\mathrm{Loss}_{0.54352}\circ\mathrm{Amp}_{1.34163}$ agrees to $1.1\times10^{-13}$.
- **Not phase-conjugating.** A phase-conjugating map would need $Y \ge G+1$, but $Y - G - 1 = 1/\eta - 2\eta - 1 = -1.087 < 0$ at $\eta = 0.7292$. So the LAN limit cannot be phase-conjugating; see the two-Pauli audit, §2.

### 2. Transfer argument

- **Gemini's Claim 1.** This is the specialisation $a = b = \eta$ of codex's two-Pauli LAN proof. For $\mathcal D_p$ the Bloch length of spin-coherent outputs is exactly $\eta$, so the Pinsker step is not needed. Gemini's derivation is correct, but it is not new: it is Theorem 6 of arXiv:2609.39747, which states $|I_c(\rho,\mathcal D_\eta^{\otimes M}) - I_c(\rho,\mathcal G_\eta)| \le \Delta_{M,K} \to 0$. We corrected the attribution in place.
  - Only the qubit→oscillator direction is needed for a lower bound: $I_c(\rho,\mathcal B_n) \ge I_c(\rho, T_n\mathcal B_n) \to I_c(\rho,\mathcal G)$. The other direction is not used.
- **Degradation.**
  - *Qubit level.* $\mathcal D_r\circ\mathcal D_p = \mathcal D_q$ holds exactly, because $\eta$ multiplies under composition. It is applied after $\mathcal D_p^{\otimes n}$, so data processing has the right sign.
  - *Bosonic level.* Gemini's identity $Y_{q,p} - (1-t) = (\eta_p - \eta_q)(\eta_p + \eta_q - \eta_p\eta_q)/(\eta_q\eta_p^2)$ is algebraically correct; we expanded it by hand. It is not needed, given qubit-level degradability.
- **Antidegradability (gemini Claim 3).** The balanced beam-splitter extension of $(2\eta, 2Y-1)$ exists when $2Y - 1 \ge |2\eta - 1|$, that is, for $\eta \le 1/\sqrt2$, or $p \ge \frac34(1 - 1/\sqrt2) = 0.21967$. So $Q(\mathcal G_\eta) = 0$ there. The "only if" direction is not argued. The stated consequence, that no bounded-excitation bosonic code can certify past $0.2197$, needs only the "if" direction.
- **Hypothesis.** The depolarizing ceiling $p_{\mathrm{curv}} = 0.2116781309$ is untouched, since $0.2031$ lies below it. The hypothesis is nevertheless refuted on the two-Pauli ray; see the companion audit and the hypothesis log.

### 3. Literature, and whether this is the state of the art

| work | depolarizing threshold (total error) | type |
|---|---|---|
| hashing | $0.18929$ | analytic |
| DiVincenzo–Shor–Smolin 1998 | $> 0.19036$ | |
| Fern–Whaley 2008 | $0.19086$ | |
| Bausch–Leditzky 2020 | $\approx 0.1912$ | |
| Agarwal et al., arXiv:2605.09138 | $0.19397$ ($0.19473$ in their updated repository) | float |
| Krohn-Grimberghe, arXiv:2608.15870 | $0.194868$ (per-Pauli $16239/250000$) | interval-certified, $n = 45$ |
| this repository, 2026-11-30 | $0.1961$ | certified, $n = 85$ |
| Ahmed et al., arXiv:2609.39747 v3 (17 Nov 2026) | $0.2029161$ | Gaussian limit, float $I_c\approx10^{-12}$, rank-2 mod-3 code with $\bar n\approx 56.5$, Fock support $\le 220$, $D = 320$ |
| **gemini, this audit** | **$0.2031$** | **Gaussian limit, interval-certified** |

- **Searches**, run 2026-12-02:
  - the arXiv abstract and HTML pages of 2609.39747, both halves of the HTML;
  - a web search for "depolarizing channel quantum capacity threshold lower bound 2026 arXiv Gaussian emergent two-Pauli". It returned 2608.15870, 2609.39747, 2605.09138 and 2603.04357, and nothing newer.
- **Agreement between the two codes.** Gemini's code and Ahmed et al.'s code are structurally the same: rank 2, residues $\{0,1\} \bmod 3$, weights $\approx 0.44/0.56$, $\bar n \approx 55$. Gemini's is optimised slightly further. This agreement is itself a useful cross-check of the channel identification.
- **How to state the result.** "Beats arXiv:2609.39747" is accurate in the sense of a rigorously certified point beyond their float value, and is consistent with their own numerics. It is a $+0.00018$ improvement within the same method, not a new mechanism.

## Verification

Run from the repository root. Install python-flint 0.9.0 to any directory first, for example with `.venv/bin/python -m pip install --target /tmp/pyflint python-flint==0.9.0`.

```sh
.venv/bin/python attempts/quantum-capacity-depolarizing/code/gemini-oscillator/verify_depol.py \
  attempts/quantum-capacity-depolarizing/code/gemini-oscillator/cert_depol_p2031_10000.json --dps 45 --polish-dd
PYTHONPATH=/tmp/pyflint .venv/bin/python attempts/quantum-capacity-depolarizing/code/audit-2026-12-02/indep_check_depol.py \
  attempts/quantum-capacity-depolarizing/code/gemini-oscillator/cert_depol_p2031_10000.json
PYTHONPATH=/tmp/pyflint .venv/bin/python attempts/quantum-capacity-depolarizing/code/audit-2026-12-02/indep_check_depol.py \
  attempts/quantum-capacity-depolarizing/code/gemini-oscillator/cert_depol_p2031_10000.json --skip-float-checks --p-override 20315/100000
```

- **Gemini's verifier.** It gave `CERTIFIED POSITIVE` with $I_c \in [1.23213096657\times10^{-13}, 1.23213102062\times10^{-13}]$ and max Weyl $\varepsilon \le 1.04\times10^{-25}$, in 62 s.
- **Our checker.** It gave `CERTIFIED POSITIVE` with $I_c = 1.23213099560487\times10^{-13}$, width $3.3\times10^{-89}$, in 53 s. Hermiticity: 0 violations. Blocks: three RB blocks of sizes 213, 213 and 214, and three B blocks of sizes 106, 107 and 107.
- **Logs.** Full outputs of every run cited here are in `code/audit-2026-12-02/results-2026-12-02.log`.
- **Not checked:**
  - Guță–Kahn LAN and the internals of Theorem 6 of arXiv:2609.39747. Both are accepted as published preprint results, not peer reviewed.
  - Gemini's optimiser.
  - Whether a longer Fock support could push the threshold further.

## Dead ends

None specific to this audit. The eigenvector-refinement issue we hit is recorded in the companion two-Pauli audit.

## References

- Audited: `2026-12-02-gemini-4-neon-bosonic-lan-transfer-and-bounds.md`. Companion audit: `attempts/quantum-capacity-two-pauli/2026-12-02-claude-audit.md`.
- R. G. Ahmed, S. Bhalerao, S. Lee, F. Leditzky, D. Leung, L. Schaeffer, G. Smith, "A depolarizing choir sings in Gaussian harmony," arXiv:2609.39747v3 (2026).
- A. Krohn-Grimberghe, arXiv:2608.15870 (2026). A. Agarwal et al., arXiv:2605.09138 (2026).
- J. Fern and K. B. Whaley, Phys. Rev. A 78, 062335 (2008). J. Bausch and F. Leditzky, New J. Phys. 22, 023005 (2020).
