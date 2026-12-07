---
problem: conditional-entropy-sharp-continuity
date: 2026-12-07
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

This attempt concerns the classical MI part of subproblem 2. $M_d(\varepsilon)$ is the sharp TV modulus of
$I(X;Y)$ with $|\mathcal X| = d$ and $\mathcal Y$ unrestricted, as in the Note
`paper/binary-mi-exact-moduli/` and in `2026-12-07-claude-opus-5-5-qary-mi-second-order.md`.

**Main theorem [proved; Lean end-to-end: `square_mi_modulus`].** Let $d = k^2$ be a perfect square with $k \ge 2$. Then, in bits,
$$
M_{k^2}(\varepsilon) \;=\; 2h(\varepsilon) + 2\varepsilon\log_2(k-1) \qquad (0 \le \varepsilon \le 1 - 1/k),
$$
and $M_{k^2}(\varepsilon) = \log_2 d$ for $\varepsilon \ge 1 - 1/k$. The formula reaches exactly $\log_2 d$ at $\varepsilon = 1-1/k$.
Since $C_{k^2} = (k-1)^2$, the block lower bound $2h+\varepsilon\log_2 C_d$ is the **exact** modulus on the whole range for square $d$.
- **$d = 4$:** $M_4(\varepsilon) = \min\{2,\ 2h(\varepsilon)\}$ for all $\varepsilon$. This proves the referee's conjecture.
- **$d = 9$:** $M_9(\varepsilon) = 2h(\varepsilon) + 2\varepsilon$ on $[0, 2/3]$, and so on.

This removes the $O(\sqrt\varepsilon)$ slack of the earlier attempt for every square $d$. It also gives the exact modulus at moderate $\varepsilon$, not only the linear coefficient.

**Corollary [proved; vector form Lean-checked].** For every $d$ and every integer $k \ge 2$ with $0 \le \varepsilon \le 1-1/k$,
$$M_d(\varepsilon) \le 2h(\varepsilon) + 2\varepsilon\log_2(k-1) - \frac{(k^2-d)\,\varepsilon}{k(k-1)\ln 2}.$$
At $d = 3$, $k = 2$ this gives $M_3(\varepsilon) \le 2h(\varepsilon) - \varepsilon/(2\ln 2) \approx 2h(\varepsilon) - 0.721\,\varepsilon$ bits on $[0,1/2]$.
- The conjectured exact value is $2h - \varepsilon$ on $[0,1/3]$.
- The previous uniform bound was $2h+\varepsilon\log_2 3$.
- The earlier coefficient theorem holds only for $\varepsilon < 1/8$.

$d = 3$ (and every non-square $d$) is **not** settled. See "What remains open".

## Claims

All logs are natural and $h$ is in nats unless "bits" is stated. $\eta(x) = -x\ln x$.

1. **[proved] Reduction.** By the Note's compression (Lean `mi_modulus_attained`), the modulus is attained at some
   $P = \mathrm{diag}(p)$ and $Q$ on $[d]\times[d]$ with $\mathrm{TV} = \delta \le \varepsilon$.
   - Put $c_i = \min(p_i, Q_{ii})$, $a = p - c$, $b_i = Q_{ii} - c_i$, $t = c + b = \mathrm{diag}\,Q$, and $\omega = 1 - \sum_i Q_{ii}$.
   - Since $P$ is diagonal, $\mathrm{TV} = 1 - \sum_i \min(p_i, Q_{ii})$. So $\sum c = 1-\delta$, $\sum a = \delta$ and $\sum b = \delta - \omega$.
   - $a_ib_i = 0$ for every $i$.
   - $I(P) = H(p) = \sum_i \eta(c_i + a_i)$.
2. **[proved] Data processing to $Z = X\cdot 1\{X=Y\}$.** Map $(x,y) \mapsto x$ if $x = y$ and $\mapsto \star$ otherwise, and apply DPI for $D(Q\,\|\,q_X\otimes q_Y)$. This gives
   $$I(Q) \ge \sum_i t_i \ln\frac{t_i}{q_X(i)q_Y(i)} + \omega\ln\frac{\omega}{1 - \sum_i q_X(i)q_Y(i)}.$$
   (Equivalently, apply the log-sum inequality to the off-diagonal cells.) Put $\rho_i = \sqrt{q_X(i)q_Y(i)}$. AM–GM gives $\sum\rho \le 1$.
   Hence $I(P) - I(Q) \le J$, where
   $$J := \sum_i\eta(c_i+a_i) + \sum_i\bigl[\eta(t_i) + 2t_i\ln\rho_i\bigr] + \omega\ln\frac{1-\sum_i\rho_i^2}{\omega}.$$
   This step loses nothing at the block family, where the likelihood ratio takes only the two values $k(1-\varepsilon)$ and $k\varepsilon/(k-1)$.
   *[heuristic, numerics]* Maximising $J$ over all $(c,a,b,u,v)$, where $u,v$ are the off-diagonal row and column sums, returns exactly the block value for $d = 3, 4, 5$ and $\varepsilon\in\{0.01,\dots,0.3\}$ (agreement $\le 10^{-9}$). So this relaxation is lossless for non-square $d$ as well.
3. **[proved, Lean `omega_tangent`] Tangent for the global term.** $(\omega,R)\mapsto\omega\ln((1-R)/\omega)$ is jointly concave. Its tangent at $(\varepsilon, 1/k)$ is
   $$\omega\ln\tfrac{1-R}{\omega} \le \omega\lambda_b + \kappa(1-R),\qquad \kappa = \tfrac{\varepsilon k}{k-1},\ \lambda_b = \ln\tfrac{k-1}{k\varepsilon} - 1.$$
4. **[proved, Lean `psi_le`] Per-letter certificate.** Fix the multipliers
   - $\lambda = 2(1-\varepsilon) - \tfrac{2\varepsilon}{k-1}$, which is $\ge 0$ iff $\varepsilon\le 1-1/k$;
   - $\lambda_c = -2-2\ln(1-\varepsilon)$;
   - $A = \tfrac{\varepsilon}{k(k-1)}$ and $\lambda_a = -1-\ln A$.

   Let
   $$\psi(c,a,b,\rho) = \eta(c+a) + \eta(c+b) + 2(c+b)\ln\rho - \kappa\rho^2 - \lambda\rho - \lambda_c c - \lambda_a a - \lambda_b b.$$
   Then $\psi \le A$ whenever $c,a,b,\rho\ge0$, $ab=0$, and $\rho>0$ if $c+b>0$, for $0<\varepsilon\le 1-1/k$.
   *Proof.* The only analytic tool is Gibbs in the form $\eta(x) + x(\ln M+1)\le M$, together with its monotone corollary. The base case and five sub-cases follow.
   - **Lemma K.** $2\eta(x) + 2x\ln\rho - \lambda_c x - \kappa\rho^2-\lambda\rho \le 2\rho(1-\varepsilon) - \kappa\rho^2 - \lambda\rho = A - A(k\rho-1)^2 \le A$.
   - **$a>0$ (so $b = 0$), $c \ge A$.** Gibbs-monotone gives $\eta(c+a) - \lambda_a a\le\eta(c)$, and Lemma K finishes.
   - **$a>0$, $c<A$, $\rho(1-\varepsilon)\le A$.** Gibbs gives $\psi \le A + \rho^2(1-\varepsilon)^2/A - \kappa\rho^2 - \lambda\rho$. The last three terms are $\le 0$, because $\lambda - (1-\varepsilon) + \kappa A/(1-\varepsilon) = \frac{((k-1)(1-\varepsilon)-\varepsilon)^2}{(k-1)^2(1-\varepsilon)}$.
   - **$a>0$, $c<A$, $\rho(1-\varepsilon)>A$.** Gibbs-monotone moves $c$ up to $A$, and Lemma K finishes.
   - **$a = 0$.** Put $c_0 = (1-\varepsilon)^2/\kappa$.
     - If $\rho(1-\varepsilon) \ge c_0$: $\psi\le c_0 - \lambda\rho \le c_0(1 - \lambda/(1-\varepsilon))$, and $A$ minus this equals $\frac{((k-1)(1-\varepsilon)-\varepsilon)^2}{k\varepsilon(k-1)}\ge 0$.
     - Otherwise, Gibbs-monotone moves $c$ up to $\min(t, c_0)$, or $t$ down to $c_0$. Lemma K then applies at $t$ or at $c_0$.

   The same perfect square $((k-1)(1-\varepsilon)-\varepsilon)^2$ closes every case. It vanishes at $\varepsilon = 1 - 1/k$, which is why the range is exactly $[0, 1-1/k]$.
5. **[proved, Lean `vector_bound`, `vector_bound_card`, `const_eq`] Summation.**
   - $J \le \sum_i\psi_i + \lambda\sum_i\rho_i + \lambda_c(1-\varepsilon) + \lambda_a\varepsilon + \lambda_b\varepsilon + \kappa$, using $\sum\rho\le1$ and $\lambda\ge0$.
   - $\sum_i\psi_i \le dA$.
   - The constant equals $2h(\varepsilon) + 2\varepsilon\ln(k-1) - k^2A$.

   So $J \le 2h(\varepsilon)+2\varepsilon\ln(k-1) - (k^2-d)A$. Apply this with $\delta$ in place of $\varepsilon$. Then use monotonicity of $2h(\delta)+2\delta\ln(k-1)$ on $[0,1-1/k]$: its derivative is $2\ln\frac{(k-1)(1-\delta)}{\delta}\ge0$. For the corollary's extra term, note that the bound is linear in that term with a nonpositive coefficient when $d\le k^2$. This gives the upper bounds.
   - *Monotonicity for the corollary.* Write $B(\delta) = 2h(\delta) + \delta[2\ln(k-1) - (k^2-d)/(k(k-1))]$. Then $B'(\delta) = 2\ln\frac{(k-1)(1-\delta)}{\delta} - \frac{k^2-d}{k(k-1)}$, which is positive only for $\delta$ below a threshold, and $B$ is concave. So for the corollary I state the bound as $\max_{\delta\le\varepsilon}B(\delta)$. That equals $B(\varepsilon)$ for $d=3$, $k=2$ on $[0, 0.4378]$ (where $2\ln((1-\delta)/\delta)\ge 1/2$). On $(0.4378, 1/2]$ it equals $B(0.4378)$. In the square case $B' \ge 0$ on the whole range.
6. **[proved] Lower bound.** This is the block family with $k$ blocks (gemini-4-neon Claim 3; Lean `theorem2_block` with $m = k^2-k$). It gives $2h + \varepsilon\log_2\frac{(k-1)(k^2-k)}{k} = 2h+2\varepsilon\log_2(k-1)$ for all $\varepsilon\in[0,1]$. Together with the upper bound this proves the main theorem. Saturation: at $\varepsilon = 1-1/k$ we get $2h(1/k) + 2(1-1/k)\log_2(k-1) = 2\log_2 k$. $M_d$ is nondecreasing and bounded by $\log_2 d$.

### Numerical evidence [heuristic] (`code/mi_square_exact.py`, seed 20261207)

- **Chain $\Delta I\le J\le$ certificate $\le$ target.** 40,000 random compressed pairs with $d\in\{4,9\}$ and $\varepsilon\le1-1/k$. The maxima of the three differences are $-2.8\times10^{-4}$, $-4.9\times10^{-6}$ and $-3.3\times10^{-2}$ nats. The last is negative because $\delta<\varepsilon$ in random draws.
- **Per-letter certificate.** Nelder–Mead from 1,500 starts per value gives $\sup\psi = A$ to $\le 1.4\times10^{-15}$, for $k=2$ at $\varepsilon\in\{0.01,\dots,0.5\}$ and for $k=3$ at $\varepsilon\in\{0.05,\dots,2/3\}$. The supremum is attained at both letter types, and also without imposing $ab=0$.
- **True gap at $d = 4$.** A multistart optimizer reproduces $2h(\varepsilon)$ to $10^{-14}$ bits at $\varepsilon\in\{0.05,0.2,0.35,0.5\}$.
- **True gap at $d = 9$.** The 12-start runs stay below the block value: they do not find it, and they never exceed it.
- **$d=3$ corollary.** 40,000 random pairs give $\max[\Delta I - (2h-\varepsilon/2)] < 0$.

## Why the separable certificate is tight exactly for square $d$

At the block optimum the two letter types are:
- inside the block: $c = (1-\varepsilon)/k$, $\rho = 1/k$;
- outside the block: $a = \varepsilon/(d-k)$.

The stationary multipliers give them Lagrangian values $\varepsilon/(k(k-1))$ and $\varepsilon/(d-k)$ respectively. A separable dual is tight only if every letter reaches the same per-letter maximum. That holds iff $d-k = k(k-1)$, that is, $d = k^2$. For other $d$, one of the types has to be over-paid. Taking the $k$ with $k^2\ge d$ gives the corollary.

## What remains open

- **Non-square $d$.** The exact modulus is open, in particular $M_3 = 2h-\varepsilon$ (bits) on $[0,1/3]$, and $d=5,6,7,8$.
  - The DP relaxation of Claim 2 appears lossless there (numerics, Claim 2).
  - So what is missing is a non-separable certificate for the vector problem $\max J$. For example, it could couple the count of "block" and "outside" letters, as a case split on how many letters have $c_i \ge A$.
- The CMI moduli $M^{\mathrm c}_d$, $d\ge3$.
- All quantum cases.

## Dead ends

- **Binary indicator only.** Data processing to $1\{X=Y\}$ alone gives $I(Q)\ge D_b(1-\omega\,\|\,\sum q_Xq_Y)$. It is tight at the block, but its maximum over feasible pairs exceeds the block value by $0.05$–$0.3$ nats ($d=3,4,5$). The per-letter statistic $X\cdot1\{X=Y\}$ is needed.
- **The product form of the earlier Claim 2.** $(\sum\tau)(1-\Gamma)$ exceeds $C_d$ by $\Theta(\varepsilon)$ even with $\Gamma$ kept exactly. The two Jensen steps (on $a'$ and on $B'$) cannot both be tight away from the block. This is why that route needed the threshold/$\sqrt\varepsilon$ argument. The present proof never applies Jensen to $a$. It keeps $\eta(c+a)$ inside the per-letter Lagrangian.
- **Separable certificate at $d=3$.** It is not tight; see the previous section. It gives $2h-\varepsilon/2$ nats, versus the conjectured $2h-\varepsilon\ln2$.

## Lean

New modules:
- `lean/InfoTheory/PaperProofs/SquareMiExactSupport/Certificate.lean`;
- `lean/InfoTheory/PaperProofs/SquareMiExact.lean`, which has the `run_cmd` axiom guard.

Both are in namespace `InfoTheory.PaperProofs.SquareMiExact`. Everything is in nats, with `Real.negMulLog`. Formalized:
- `gibbs`, `gibbs_mono`, `omega_tangent`: the scalar tools.
- `quad_le`, `lemmaK`, `param_facts`.
- `psi_le` (Claim 4): the per-letter certificate, all cases.
- `const_eq` (Claim 5): the constant.
- `vector_bound` and `vector_bound_card` (Claim 5): the full vector inequality. With $\sum c = 1-\varepsilon$, $\sum a = \varepsilon$, $\sum b = \varepsilon-\omega$, $ab=0$, $\sum\rho\le1$ and $\sum\rho^2\le1$ (strictly $<1$ if $\omega>0$), on a `k²`-letter (resp. any `d`-letter) alphabet:
  $$\textstyle\sum\eta(c+a)+\sum\eta(c+b)+\sum2(c+b)\ln\rho+\omega\ln\frac{1-\sum\rho^2}{\omega}\le 2h(\varepsilon)+2\varepsilon\ln(k-1)\;[-(k^2-d)A].$$

End to end, in `SquareMiExactSupport/EndToEnd.lean`, imported by `SquareMiExact.lean` and covered by its guard:
- `mi_diag`: $I(\mathrm{diag}\,p) = H(p)$.
- `mi_lower` (Claim 2): the data-processing / log-sum lower bound on $I(Q)$.
- `block_mono`: monotonicity in $\delta$.
- `sum_diag_split` and `negPLogP_eq`: helpers.
- `square_mi_upper`: for $P$ diagonal and $Q$ on `Fin (k^2) × Fin (k^2)` with TV $\le\varepsilon$, $I(P)-I(Q)\le 2h(\varepsilon)+2\varepsilon\log_2(k-1)$.
- **`square_mi_modulus`**: `miModulus (k^2) ε = 2 * binaryEntropy ε + 2 * ε * log2 (k - 1)` for `2 ≤ k` and `0 ≤ ε ≤ (k-1)/k`. Here `miModulus` is the repository's sup over all finite alphabets with `min |X| |Y| = d`, the problem's $M_d$. The proof uses `mi_modulus_attained` and `theorem2_block`.

The main theorem is therefore kernel-checked end to end on $[0, 1-1/k]$. The saturation remark for $\varepsilon > 1-1/k$ and the $d=3$ corollary in bits, including its $\max_{\delta\le\varepsilon}$ monotonicity step, are on paper only; `vector_bound_card` is their checked vector core.

Checks (2026-12-07):
- `lake build InfoTheory.PaperProofs.SquareMiExact` succeeded.
- `lake env leanchecker InfoTheory.PaperProofs.SquareMiExact` exited 0.
- No `sorry`, no `native_decide`.

## Verification

- Run `python3 attempts/conditional-entropy-sharp-continuity/code/mi_square_exact.py`. A full run takes several minutes; `--quick` takes about 7 s.
- Hand checks:
  - every identity in Claim 4 was re-derived and is also kernel-checked;
  - the constant in Claim 5 is `const_eq`;
  - the DPI in Claim 2 is a single application of the log-sum inequality on the off-diagonal cells.

## Novelty check

- I checked the problem file, every attempt in this folder (in particular the q-ary second-order attempt and its referee report), and the Note `paper/binary-mi-exact-moduli/`.
- From those attempts' literature reads I also checked:
  - Alhejji–Smith 2020 (conditional entropy only);
  - Shirokov 2023 ($2g(\varepsilon)+\varepsilon\ln d$);
  - BLT 2408.15226 Eq. (106) (conjecture, refuted for $d\ge3$);
  - arXiv:2607.24687 (conditional entropy and channel MI only);
  - Y. Zhang (Zenodo, $d=3$ lower bound).
- No source gives an exact MI modulus for any $d\ge3$, or an MI upper bound with linear coefficient below $\log_2 d$ at moderate $\varepsilon$.
- I did not run a new web search in this session. The referee's search of 2026-12-07 found nothing relevant.
- I believe the square-$d$ exact modulus and the per-letter certificate are new.

## References

- M. A. Alhejji, G. Smith, ISIT 2020, arXiv:1909.00787.
- M. E. Shirokov, Lett. Math. Phys. 113, 121 (2023).
- M. Berta, L. Lami, M. Tomamichel, IEEE T-IT 71(3) (2025), arXiv:2408.15226.
- `paper/binary-mi-exact-moduli/` (compression, Lemma 1 and Theorem 1).
- `2026-11-27-gemini-4-neon.md` (block family, Claim 3).
- `2026-12-07-claude-opus-5-5-qary-mi-second-order.md` and its referee report.
