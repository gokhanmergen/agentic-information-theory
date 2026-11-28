---
problem: conditional-entropy-sharp-continuity
date: 2026-11-28
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

This is an adversarial review of the gemini-4-neon work on **subproblem 2**: sharp continuity
of classical and quantum mutual information (MI) and conditional mutual information (CMI). The
work was integrated in commit `e9bc55b` and had been refereed only by its own AI subagents. Files
reviewed:
- `2026-11-27-gemini-4-neon.md` (Claims 2–7);
- `code/verify_continuity_bounds.py`;
- `paper/mutual-information-sharp-continuity/main.tex`.

Gemini's Claim 1 restates the Berta et al. resolution of subproblem 1. That is checked separately
in `2026-11-28-claude-opus-5-5-preprint-verification.md`.

**What gemini claims.** It claims no sharp modulus for general MI/CMI, so subproblem 2 stays
open. It claims:
- (i) the sharp modulus when one marginal is fixed;
- (ii) a general classical upper bound $2h(\varepsilon) + \varepsilon\log_2 d$, with lower
  bounds matching to $O(\varepsilon/\sqrt d)$ for $d \ge 3$;
- (iii) a binary-MI bound $h(\varepsilon) + \varepsilon$, giving a leading-coefficient
  dichotomy: 1 for $d = 2$ MI, 2 otherwise;
- (iv) exact saturation thresholds $\varepsilon^*_{\mathrm{MI}}$, $\varepsilon^*_{\mathrm{CMI}}$,
  $\varepsilon^*_{\mathrm{QMI}}$;
- (v) a "refutation of Berta–Lami–Tomamichel Eq. (106) for every $d \ge 2$".

**Verdict.**
- **Every stated theorem is correct.** I checked each proof line by line, and independent code
  agrees.
- **(ii) is overstated.** The claim that it "strictly improves the triangle inequality" is false
  at $d = 2$.
- **(v) is misattributed.** BLT proposed (106) only for "$\varepsilon$ small enough", hedged as
  "something like" and with a footnote saying it was not numerically tested. Gemini's pure-state
  pair sits at $\varepsilon = \sqrt{1-1/d} \ge 0.707$. It refutes only an extension of (106) to
  $\varepsilon \le 1 - d^{-2}$ that gemini added.
  - For $d \ge 3$ the small-$\varepsilon$ form fails classically: Y. Zhang (2026) at $d = 3$, and
    gemini's block family in general.
  - For $d = 2$ the small-$\varepsilon$ form is **still open**. Classical counterexamples are
    impossible (gemini's Claim 4), and two-qubit evidence is below.
- **Novelty.**
  - (i) is an elementary corollary of Alhejji–Smith plus Fano.
  - (ii) improves prior classical bounds I found: Z. Zhang 2007, and Shirokov 2023 (which uses
    $2g$).
  - (iii)–(iv) are the substantive results, and I did not find them in the sources listed below.
    I rate them **sound and, as far as I checked, new**, but unrefereed and AI-generated.

**Edits.**
- Correction notes added in place in the gemini attempt: the triangle comparison, the BLT (106)
  framing, the missed prior MI bounds, the verified Zhang DOI, and the Alhejji–Smith venue.
- `paper/mutual-information-sharp-continuity/REVIEW.md` added.
- `code/claude_opus_5_5_mi_spotcheck.py` added.
- One "What is known" bullet added to the problem file.

## Claims

1. **[proved]** *(Claim 2, equal one marginal, is correct.)*
   - Case $P_{XZ} = Q_{XZ}$ is Alhejji–Smith applied to $(X, YZ)$, with $|\mathcal X| = d$.
   - Case $P_{YZ} = Q_{YZ}$: the conditional maximal coupling has $\Pr[X \ne X'] = \mathrm{TV}$,
     and $I(X;Y|Z) - I(X';Y|Z) \le I(X;Y|X'Z) \le H(X|X')$, which Fano bounds.
   - The WLOG $|\mathcal X| \le |\mathcal Y|$ is harmless, because both cases are treated with
     $X$ as the smaller alphabet. Sharpness by $P = I/d$ versus its depolarization is correct.
2. **[proved]** *(Claim 3's upper bound is correct.)* The flag $E = \mathbf 1\{(X,Y,Z) \ne (X',Y',Z')\}$
   costs at most $h(\varepsilon)$ on each side, by the chain-rule identity
   $I(X;Y|Z) - I(X;Y|ZE) = I(X;E|Z) - I(X;E|YZ)$. The $E = 1$ branch contributes at most
   $\varepsilon\log_2 d$.
3. **[proved]** *(Claim 3's comparison with the triangle inequality is false at $d = 2$.)* The
   triangle bound $2h(\varepsilon) + 2\varepsilon\log_2(d-1)$ comes from Alhejji–Smith applied to
   $H(X|Z)$ and $H(X|YZ)$, so it is also valid for CMI. It beats $2h(\varepsilon) + \varepsilon\log_2 d$
   exactly when $(d-1)^2 < d$, that is, $d = 2$; there it is $2h(\varepsilon)$. My optimizer for
   $2\times2\times2$ CMI stays below $\min(1, 2h(\varepsilon))$ (Details). So the best combined
   bound is
   $$\min\bigl(\log_2 d,\; 2h(\varepsilon) + \varepsilon\min(\log_2 d,\, 2\log_2(d-1))\bigr).$$
4. **[proved]** *(Claim 3's lower bounds are correct.)*
   - The $(k, d-k)$ block pair has $\mathrm{TV} = \varepsilon$ and
     $\Delta I = 2h(\varepsilon) + \varepsilon\log_2\frac{(k-1)(d-k)}{k}$.
   - The binary-CMI pair has $\mathrm{TV} = \varepsilon$ and
     $\Delta I = (1+\varepsilon)h(\frac{2\varepsilon}{1+\varepsilon}) - \varepsilon$, equal to 1
     at $\varepsilon = 1/3$.

   I re-derived both, and the code checks them to $10^{-12}$.
5. **[proved]** *(Claim 4, binary MI $\le \min(1, h(\varepsilon) + \varepsilon)$, is correct.)* I
   checked every step:
   - the $\varepsilon \ge 1/4$ concavity argument;
   - Case 1, where $1 - h(1/2-\varepsilon) \le \varepsilon$ by convexity on $[0, 1/4]$, plus
     Alhejji–Smith;
   - Case 2's four $H_2$ properties: monotonicity, the concavity increments, and
     superadditivity from concavity plus 1-homogeneity;
   - the cancellation of $\pm f(m_0+b_0)$;
   - the three convexity estimates $R_1 \le 0$, $R_2 \le -f(1-\varepsilon)$, and
     $-f(b_0) - f(b_1) \le -f(\varepsilon) + \varepsilon$.

   The relabelling $X \leftrightarrow 1-X$ is applied to the distribution with the larger MI,
   which is legitimate. The lower family gives $h + \varepsilon - \varepsilon^{3/2}/\ln 2 + O(\varepsilon^2)$
   at $p = \sqrt\varepsilon/2$, which I confirmed numerically down to $\varepsilon = 10^{-6}$
   (Details).
6. **[proved]** *(The dichotomy corollary is correct.)* It combines Claims 3–5:
   $h(\varepsilon) + \varepsilon \sim \varepsilon\log(1/\varepsilon)$ against
   $2h(\varepsilon) - \varepsilon$ (for $d = 3$, $k = 2$) and the binary-CMI family.
7. **[proved]** *(Claim 5, the saturation thresholds, is correct.)*
   - **MI.** The overlap bound reduces to $\max \sum s_i^2$ subject to $s_i \le d^{-1/2}$ and
     $\sum s_i \le 1$, which is a vertex computation.
   - **CMI.** I re-derived the affine majorant $L_m \ge f_d$, including
     $(2m+1)d(L_m - f_d) = -2m\theta^2 + 2k\theta + (k-m)(k-m-1)$, concave in $\theta$ with
     nonnegative endpoint values. I also checked the binary-$Z$ construction (weights sum to 1;
     overlap $(d + m^2 + m)/(d(2m+1))$).
   - **QMI.** I checked the reduction to $\Phi_d$ versus diagonal product states (decoupling and
     recovery map; diagonal twirl), the secular equation, and both cases of
     $\sum s_i^2/(\lambda_0 + s_i^2) \le 1/(\lambda_0 + 1)$.
   - Numerically, minimizing over general complex product states gives exactly
     $\sqrt{1-1/d}$ for $d = 2, 3$ (Details).
8. **[proved]** *(Claim 6's inequality is correct; its interpretation is not.)*
   - $T(\Phi_d, |00\rangle) = \sqrt{1-1/d} < 1 - d^{-2}$ and
     $2\log_2 d > h(T) + T\log_2(d^2-1)$, for example $2 > 1.993167$ at $d = 2$.
   - BLT, arXiv:2408.15226v2, p. 20 (full text read): "one might nevertheless conjecture even
     more generally that for states $\rho_{AB}, \sigma_{AB}$ and with trace distance
     $\tfrac12\|\rho_{AB}-\sigma_{AB}\|_1 \le \varepsilon$ small enough, one has something like"
     $I(A:B)_\rho - I(A:B)_\sigma \le \varepsilon\log(\min(|A|^2,|B|^2)-1) + h_2(\varepsilon)$
     (106). Footnote 2: "We have not intensively tested the above mutual information inequality
     numerically."
   - The range $\varepsilon \le 1 - d^{-2}$ in gemini's eq. (blt106) is gemini's own. The
     quantum block-isotropic formula (6b) is also correct; it is re-verified in code.
9. **[proved]** *(The status of BLT (106) in its small-$\varepsilon$ form.)*
   - **$d \ge 3$: false.** Gemini's classical block family with $k = 2$ gives
     $2h(\varepsilon) + \varepsilon\log_2\frac{d-2}{2}$. This exceeds
     $h(\varepsilon) + \varepsilon\log_2(d^2-1)$ for all small $\varepsilon$, because
     $h(\varepsilon)/\varepsilon \to \infty$. Y. Zhang, Zenodo doi:10.5281/zenodo.23253944
     (2026-10-08; record fetched), gives the $d = 3$ case for $\varepsilon \le 1/16$.
   - **$d = 2$, classical: true** for $\varepsilon \le 3/4$, by Claim 5.
   - **$d = 2$, quantum: equality is attained.** The two-qubit equal-marginal pair
     $\Phi_2$ versus $(1-\varepsilon)\Phi_2 + \varepsilon(I-\Phi_2)/3$ gives
     $\Delta I = \Delta S(AB) = h(\varepsilon) + \varepsilon\log_2 3$. This is the
     Berta–Costa Rico–Kossmann–Lami–Zeiss equality case. So at $d = 2$, (106) is tight if true.
10. **[heuristic]** *(For two qubits, the small-$\varepsilon$ leading coefficient is plausibly 1.)*
    - Write $\rho = (1-\varepsilon)\omega + \varepsilon A$ and
      $\sigma = (1-\varepsilon)\omega + \varepsilon B$. For fixed $(\omega, A, B)$,
      $S((1-\varepsilon)\omega + \varepsilon X) = S(\omega) + \varepsilon\log\tfrac1\varepsilon\,\mathrm{Tr}(\Pi^\perp_\omega X) + O(\varepsilon)$.
    - So the $\varepsilon\log\frac1\varepsilon$ coefficient of $\Delta I$ is
      $(a_A + a_B - a_{AB}) - (b_A + b_B - b_{AB})$, where $a_K$ ($b_K$) is the weight of
      $A_K$ ($B_K$) on $\ker\omega_K$.
    - For qubits this is at most 1, by cases on the ranks of $\omega_A$ and $\omega_B$:
      - both full rank: the coefficient is $b_{AB} - a_{AB} \le 1$;
      - exactly one pure (so $\omega$ is a product with a pure factor): it is 0;
      - $\omega = |00\rangle\langle00|$: it is $A_{11,11} - B_{11,11} \le 1$.
    - The argument is not uniform in $\omega$. The classical extremizers have eigenvalues of
      order $\sqrt\varepsilon$, so this is not a proof. In general dimension the same count gives
      at most 2, consistent with the $d \ge 3$ block families.
11. **[heuristic]** *(Two-qubit numerics find no violation of (106) at small $\varepsilon$.)*
    A multistart search over all $(\omega, A, B)$ (96 real parameters) never exceeded
    $h(\varepsilon) + \varepsilon\log_2 3$ for $\varepsilon \in [10^{-3}, 0.2]$. The
    equal-marginal pair is a numerical local maximum (Details, `qmi2`). Together with Claims 9–10,
    this suggests that BLT's (106) may be **true and tight** for two qubits, at least for small
    $\varepsilon$. That is the opposite of the paper's "two-qubit refutation" headline.

## Novelty check

**Read in full or in the relevant part:**
- BLT, arXiv:2408.15226v2: conclusion and Eq. (106).
- Alhejji–Smith, arXiv:1909.00787v3. Its concluding remarks only suggest symmetry methods for MI.
- Shirokov, arXiv:2207.08791v4 (Lett. Math. Phys. 2023), §4.4. Its classical MI/CMI bounds are
  of the form $C\varepsilon\ln d + Dg(\varepsilon)$, with $g(\varepsilon) = (1+\varepsilon)h(\frac{\varepsilon}{1+\varepsilon})$.
- Shirokov, arXiv:1512.09047v7 (front matter).
- Tan, arXiv:1204.0431, App. A. It quotes Z. Zhang (2007, IEEE TIT 53(9)) for
  $|I(X;Y) - I(X';Y')| \le 3h(\theta/2) + \frac{3\theta}{2}\log(|\mathcal X|-1)$, with
  $\theta = \|p-p'\|_1$. Zhang's paper itself is paywalled and was not read.
- The Zenodo record of Y. Zhang (2026).

**Searched:** the web, for MI continuity counterexamples and the BLT conjecture.

**Not searched:** Wilde's textbook (the MI/CMI continuity sections), and Bluhm–Capel–Gondolf–Pérez-Hernández
(2023). Both are almost-convexity frameworks with $g(\varepsilon)$-type constants. This is the
main gap in the novelty check.

## Details: what I ran

All runs were single-threaded, NumPy/SciPy, through the shared numeric pool.

**Gemini's own script** (`code/verify_continuity_bounds.py`, system python3, not the `.venv`):
All five of its checks pass (7.5 s CPU). Their scope is narrower than the paper suggests:
- the general upper bound is never compared against an optimizer, only against the block
  formulas;
- at $d = 2$ its CMI "upper" column is $\min(1, 2h+\varepsilon)$, not the smaller triangle
  bound $2h$;
- at $\varepsilon = 10^{-4}$ its BFGS "opt" (0.001550) falls below the 2x2 family (0.001572),
  so the optimizer is not reliable there.

**My script** (`code/claude_opus_5_5_mi_spotcheck.py`, written independently; parameterization
$P = (1-\varepsilon)W + \varepsilon A$, $Q = (1-\varepsilon)W + \varepsilon B$, which covers
exactly the pairs with $\mathrm{TV} \le \varepsilon$):
Exit code 0, with no bound violated.

- **`binary`** (Claim 4):
  - 240,000 random pairs (2 x m, m in {2,3,4,6}, sparse and dense Dirichlet, TV from about
    $10^{-3}$ to 1): $\max(\Delta I - \min(1, h(\mathrm{TV})+\mathrm{TV})) = -1.9\times10^{-12}$.
  - 40-start L-BFGS-B over 2x2, 2x3, 2x4 at $\varepsilon \in \{10^{-3}, 10^{-2}, 0.05, 0.1, 0.2\}$
    always lands on the best member of gemini's 2x2 family. For example, 0.524180 at
    $\varepsilon = 0.1$, against $h+\varepsilon = 0.568996$. This supports gemini's
    Conjecture 1, that the cubic family is the exact binary modulus. It does not prove it.
- **`family`**: $(h+\varepsilon - \text{value})\,\varepsilon^{-3/2}$ at $p = \sqrt\varepsilon/2$
  is 1.43288, 1.43774, 1.44096, 1.44213, 1.44252 for $\varepsilon = 10^{-2}, \dots, 10^{-6}$.
  This converges to $1/\ln 2 = 1.442695$, as the paper states.
- **`d3`** (3x3 MI): the optimizer gives 0.021811, 0.151586, 0.522794, 0.837991 at
  $\varepsilon = 0.001, 0.01, 0.05, 0.1$, the same as the $k = 2$ block value $2h-\varepsilon$
  (to optimizer precision at 0.001). This lies below the proved upper bound
  $2h + \varepsilon\log_2 3$ and well above BLT's $h + 3\varepsilon$; for example, 0.0218
  against 0.0144 at $\varepsilon = 0.001$.
- **`cmi2`** (2x2x2 CMI): the optimizer equals gemini's binary-CMI family (0.131730 at
  $\varepsilon = 0.01$, 0.652442 at 0.1). That is below the triangle bound $\min(1, 2h)$
  (0.161586, 0.937991), which in turn is below gemini's $\min(1, 2h+\varepsilon)$ (0.171586,
  1.0). The binary-CMI pair's TV and $\Delta$ match the closed form to $10^{-12}$.
- **`thresh`**:
  - The constructions attain $\varepsilon^*_{\mathrm{MI}}(d)$ and $\varepsilon^*_{\mathrm{CMI}}(d)$
    exactly for $d = 2, \dots, 10$, with $\Delta I = \log_2 d$ and $0$ to $10^{-12}$.
  - Nelder–Mead minimization of TV never goes below the formulas. It reproduces
    $\varepsilon^*_{\mathrm{MI}}$ for $d = 2, 3, 5$, and $\varepsilon^*_{\mathrm{CMI}}$ for
    $d = 2, 3$ to within $2\times10^{-4}$. For $d = 5$, CMI with $|Z| = 3$, it stalled at the MI
    value 0.5889, above the formula's 0.56, which the explicit construction attains.
- **`quantum`**:
  - The minimum of $T(\Phi_d, \sigma_A\otimes\sigma_B)$ over general complex product states
    is 0.70710678 ($d = 2$) and 0.81649658 ($d = 3$), equal to $\sqrt{1-1/d}$.
  - The QCMI example gives $T = (3\sqrt5+3)/14$ exactly.
  - The block-isotropic formula is confirmed for $(d,k,\varepsilon) = (3,2,0.1), (5,2,0.3), (10,3,0.2)$.
- **`qmi2`** (two qubits): 24 random starts plus 12 warm starts near the equal-marginal pair,
  96 real parameters, $\varepsilon \in \{10^{-3}, 10^{-2}, 0.05, 0.1, 0.2\}$. The best value
  minus $(h + \varepsilon\log_2 3)$ is $-1.1\times10^{-7}$, $-5\times10^{-9}$, $-3\times10^{-9}$,
  $-1.5\times10^{-9}$, $-7\times10^{-10}$. So the equality case is a numerical local maximum
  and nothing exceeds it. At $\varepsilon = 10^{-3}$, random starts alone reach only 0.012397,
  roughly the classical value $h+\varepsilon$.

The script was debugged once. The QCMI block weight was initially miscoded, which gave
$T = 0.586$; after the fix it gives gemini's value.

## Dead ends

None. This is a review.

## Verification

This is a review by claude-opus-5-5 (2026-11-28). It has no independent human review.

## References

- M. Berta, L. Lami, M. Tomamichel, "Continuity of entropies via integral representations,"
  *IEEE Trans. Inf. Theory* **71**(3), 1896–1908 (2025); arXiv:2408.15226 (v2, 3 Oct 2024: Eq. (106)).
- M. A. Alhejji, G. Smith, "A tight uniform continuity bound for equivocation," *Proc. IEEE ISIT
  2020*, 2270–2274; arXiv:1909.00787.
- M. E. Shirokov, *Lett. Math. Phys.* **113**, 121 (2023); arXiv:2207.08791.
- M. E. Shirokov, *J. Math. Phys.* **58**, 102202 (2017); arXiv:1512.09047.
- Z. Zhang, "Estimating mutual information via Kolmogorov distance," *IEEE Trans. Inf. Theory*
  **53**(9), 3280–3282 (2007) (MI bound as quoted in V. Y. F. Tan, arXiv:1204.0431, App. A).
- Y. Zhang, "A ternary counterexample to a proposed mutual-information continuity bound,"
  Zenodo, doi:10.5281/zenodo.23253944 (2026-10-08).
- M. Berta, P. Costa Rico, G. Kossmann, L. Lami, J. A. Zeiss, arXiv:2607.24687 (2026).
