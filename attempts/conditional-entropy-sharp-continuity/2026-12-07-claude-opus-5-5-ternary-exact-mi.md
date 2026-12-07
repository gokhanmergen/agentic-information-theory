---
problem: conditional-entropy-sharp-continuity
date: 2026-12-07
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: verified
---

## Summary

This attempt concerns the classical MI part of subproblem 2. $M_d(\varepsilon)$ is the sharp TV modulus of $I(X;Y)$ with $\min(|\mathcal X|,|\mathcal Y|) = d$, in bits, as in `paper/binary-mi-exact-moduli/` and `2026-12-07-claude-opus-5-5-square-exact-mi.md`. That earlier attempt settled every square $d=k^2$ and left $d=3$ at $2h-\varepsilon \le M_3 \le 2h-\varepsilon/(2\ln2)$.

**Main theorem [proved; Lean end to end: `ternary_mi_modulus`].**
$$
M_3(\varepsilon) \;=\; 2h(\varepsilon) - \varepsilon \qquad (0 \le \varepsilon \le 1/7).
$$
Since $C_3 = \max_k (k-1)(3-k)/k = 1/2$, this is $2h+\varepsilon\log_2 C_3$. It is the first exact MI modulus for a **non-square** $d \ge 3$ on a nondegenerate interval. It proves the conjecture "$M_3 = 2h-\varepsilon$ on $[0,1/3]$" on $[0, 1/7]$; the range $(1/7, 1/3]$ stays open.

**Method.** The data-processing reduction of the square case (to the statistic $X\cdot 1\{X=Y\}$) is kept unchanged. Its separable per-letter certificate is replaced by a **coupled three-letter certificate**:
- the $a$-multiplier is retuned to a single outside letter;
- the constraints $\sum_i a_i = \varepsilon$ and $\sum_i c_i = 1-\varepsilon$ are kept as hard constraints;
- the proof case-splits on which letters satisfy $c_i \ge \varepsilon/4$.

## Claims

All logs are natural and $h$ is in nats unless "bits" is stated. $\eta(x) = -x\ln x$. The notation follows the square-case attempt. After compression (Lean `mi_modulus_attained`), $P = \mathrm{diag}(p)$ and $Q$ live on $[3]\times[3]$ with $\mathrm{TV}=\delta\le\varepsilon$. The variables are:
- $c_i = \min(p_i, Q_{ii})$, $a = p-c$, $b = \mathrm{diag}\,Q - c$, with $a_ib_i=0$;
- $\sum c = 1-\delta$, $\sum a = \delta$, $\sum b = \delta-\omega$;
- $\rho_i = \sqrt{q_X(i)q_Y(i)}$, with $\sum\rho\le1$.

$\psi$ is the square-case per-letter Lagrangian with $k=2$:
$$\psi(c,a,b,\rho) = \eta(c+a)+\eta(c+b)+2(c+b)\ln\rho-2\varepsilon\rho^2-(2-4\varepsilon)\rho-\lambda_c c-\lambda_a a-\lambda_b b,$$
with $\lambda_c = -2-2\ln(1-\varepsilon)$, $\lambda_a = -1-\ln(\varepsilon/2)$ and $\lambda_b = \ln\frac1{2\varepsilon}-1$. Set $\psi_3 := \psi + a\ln 2$. This is the same Lagrangian with $\lambda_a$ replaced by $-1-\ln\varepsilon$, the stationary value for **one** outside letter carrying all of $\sum a=\varepsilon$.

Throughout, $0<\varepsilon\le 1/7$ and $\ell := \ln\frac{1-\varepsilon}{1-2\varepsilon}$.

1. **[proved, Lean `ell_le`] Range constant.** $\ell \le \ln 2 - \tfrac12$.
   - $\frac{1-\varepsilon}{1-2\varepsilon} \le \frac65$.
   - $\ln\frac65 = \ln2-\ln\frac53$.
   - $e^{1/2} \le \frac53$, because $e < 2.7182818286 < 25/9$.
2. **[proved, Lean `psi3_crude`] Crude bound for an $a$-letter.** If $b=0$, $c>0$ and $\rho>0$, then
   $$\psi_3 \le \varepsilon + c\bigl(\ln(c/\varepsilon) - 1 + 2\ell\bigr).$$
   - Gibbs at $M=\varepsilon$ gives $\eta(c+a)+(c+a)(\ln\varepsilon+1)\le\varepsilon$.
   - The tangent $\ln\rho \le \ln\frac{c}{1-2\varepsilon} + \frac{\rho(1-2\varepsilon)}{c} - 1$ cancels the linear $\rho$ term exactly.
   - Drop $-2\varepsilon\rho^2\le0$.
3. **[proved, Lean `psi3_le`] Per-letter bounds.** For every admissible letter, $\psi_3\le\varepsilon$. If moreover $c\ge\varepsilon/4$, then $\psi_3\le\varepsilon/2$.
   - $a=0$: $\psi_3=\psi\le\varepsilon/2$ by the square certificate `psi_le` ($k=2$).
   - $b=0$, $c=0$: $\psi_3\le\eta(a)+a(1+\ln\varepsilon)\le\varepsilon$ by Gibbs. Here $c<\varepsilon/4$, so the second claim is vacuous.
   - $b=0$, $c\ge\varepsilon$: Gibbs-monotone gives $\eta(c+a)+a(1+\ln\varepsilon)\le\eta(c)$. Then Lemma K (`lemmaK`) gives $\le\varepsilon/2$.
   - $b=0$, $0<c<\varepsilon$: use Claim 2.
     - Since $\ln(c/\varepsilon)\le0$ and $2\ell\le1$, the bracket is $\le 0$, so $\psi_3 \le \varepsilon$.
     - If $c\ge\varepsilon/4$, put $x=c/\varepsilon\in[1/4,1)$. The chord of the convex function $x\ln x$ on $[1/4,1]$ (`mul_log_chord`) gives $x\ln x\le-\tfrac23(1-x)\ln2$.
     - Together with Claim 1 this gives $c(\ln(c/\varepsilon)-1+2\ell) \le -\tfrac\varepsilon2 - (c-\tfrac\varepsilon4)(2-\tfrac83\ln2) \le -\tfrac\varepsilon2$, using $\ln 2<3/4$. The bound is **exact** at $c=\varepsilon/4$.
4. **[proved, Lean `psi_le_big`] Heavy letter.** If $c\ge 1-\tfrac32\varepsilon$ and $c,\rho\le1$, then $\psi\le\tfrac{3}{10}\varepsilon$.
   - **Reduction to $K(c,\rho) := 2\eta(c)+2c\ln\rho-\lambda_cc-2\varepsilon\rho^2-(2-4\varepsilon)\rho$.**
     - Case $b=0$: Gibbs-monotone at $M=\varepsilon/2\le c$.
     - Case $a=0$: Gibbs-monotone in $t=c+b$ at $M = 2\varepsilon\rho^2\le 2\varepsilon\le c$.
   - **Bounding $K$.** Put $M=\rho(1-\varepsilon)$, so that $K = 2[\eta(c)+c(\ln M+1)]-2\varepsilon\rho^2-(2-4\varepsilon)\rho$.
     - If $M\ge 1-\tfrac32\varepsilon$: Gibbs gives $K\le 2\varepsilon\rho(1-\rho)$, and $1-\rho\le1/12$, so $K \le \varepsilon/6$.
     - Otherwise $M<1-\tfrac32\varepsilon\le c$. The second-order Gibbs bound $\ln y\le y-1-(1-y)^2/2$ on $(0,1]$ (`log_le_quad`, proved by monotonicity of the difference) gives $K\le 2\varepsilon\rho(1-\rho)-(c-M)^2 \le 2\varepsilon\rho(1-\rho)-(1-\tfrac32\varepsilon-\rho(1-\varepsilon))^2$.
     - This polynomial is $\le\tfrac3{10}\varepsilon$ by the exact identity
       $$(1+\varepsilon^2)\Bigl[\tfrac{3\varepsilon}{10}-\bigl(2\varepsilon\rho(1-\rho)-(1-\tfrac{3\varepsilon}2-\rho(1-\varepsilon))^2\bigr)\Bigr] = \Bigl((1+\varepsilon^2)\rho-\tfrac{2-3\varepsilon+3\varepsilon^2}{2}\Bigr)^2 + \tfrac{\varepsilon(18\varepsilon^2-20\varepsilon+3)}{10}$$
       together with $18\varepsilon^2-20\varepsilon+3>0$ on $[0,1/7]$.
5. **[proved, Lean `three_sum`] Coupled three-letter certificate.** If $\sum_i c_i = 1-\varepsilon$, $\sum_i a_i=\varepsilon$ and $\sum_i\rho_i\le1$ (plus the admissibility conditions), then
   $$\textstyle\sum_{i=1}^3\psi_i \le 2\varepsilon - \varepsilon\ln 2.$$
   Equivalently $\sum\psi_{3,i}\le 2\varepsilon$, because $\sum a_i\ln2 = \varepsilon\ln 2$. Call letter $i$ *in* if $c_i\ge\varepsilon/4$, and split on the number of in-letters.
   - **Two or three in-letters.** By Claim 3, $\sum\psi_3 \le \tfrac\varepsilon2+\tfrac\varepsilon2+\varepsilon = 2\varepsilon$, or $\tfrac32\varepsilon$.
   - **Exactly one in-letter $i$.** Then $c_i = 1-\varepsilon-\sum_{j\ne i}c_j > 1-\tfrac32\varepsilon$.
     - Claim 4 gives $\psi_i\le\tfrac3{10}\varepsilon$.
     - `psi_le` gives $\psi_j\le\varepsilon/2$ for the other two letters.
     - So $\sum\psi\le 1.3\,\varepsilon\le 2\varepsilon-\varepsilon\ln2$, since $\ln2<0.7$.
   - **No in-letter.** Then $\sum c<3\varepsilon/4<1-\varepsilon$, which is impossible.
6. **[proved, Lean `ternary_vector_bound`] Vector inequality.** Replace $\sum\psi\le 4\cdot\varepsilon/2$ by Claim 5 in the square-case summation: the same tangent bound `omega_tangent` and the constant `const_eq` with $k=2$. This gives
   $$\textstyle\sum\eta(c_i+a_i)+\sum\eta(t_i)+\sum 2t_i\ln\rho_i+\omega\ln\frac{1-\sum\rho_i^2}{\omega}\le 2h(\varepsilon)-\varepsilon\ln2 .$$
7. **[proved, Lean `ternary_mono`, `ternary_mi_upper`] Upper bound.** Apply Claim 6 at the actual TV distance $\delta$, then use the DPI bound `mi_lower`. Finally use monotonicity of $2h(\delta)-\delta\ln2$ on $[0,1/7]$. By the tangent (Gibbs) form, this reduces to $2\ln\varepsilon+\ln2\le2\ln(1-\varepsilon)$, that is, $2\varepsilon^2\le(1-\varepsilon)^2$. Result: $I(P)-I(Q)\le 2h(\varepsilon)-\varepsilon$ bits whenever $\mathrm{TV}(P,Q)\le\varepsilon\le1/7$ on $[3]\times[3]$ with $P$ diagonal.
8. **[proved, Lean `ternary_mi_modulus`] Main theorem.**
   - Upper bound: Claim 7 combined with `mi_modulus_attained`.
   - Lower bound: the 2-block family `theorem2_block` with $k=2$, $m=1$, which gives $2h+\varepsilon\log_2\frac12$.
9. **[heuristic, numerics] The coupled relaxation is tight on all of $[0,1/3]$.** Keep only $\sum c=1-\varepsilon$, $\sum a=\varepsilon$ and $\sum\rho\le1$ hard, and dualize everything else with the fixed multipliers above. Then multistart Nelder–Mead returns $\max\sum\psi_3 = 2\varepsilon$ to $10^{-10}$ at $\varepsilon\in\{0.05,0.1,1/7,0.2,0.25,0.3,0.33\}$ (`code/mi_ternary_exact.py`).
   - So the conjectured $M_3=2h-\varepsilon$ on $[0,1/3]$ would follow from Claim 5 on $[0,1/3]$.
   - What is missing beyond $1/7$ is a finer case analysis, not a better relaxation.

## Why the coupling is needed, and why $1/7$

- **Separable duals cannot work.** With the 2-block multipliers the per-letter suprema are $\varepsilon/2$ for block letters and $\varepsilon/2$ for outside letters at $a=\varepsilon/2$. For $d=3$ this gives only $2h-\varepsilon/2$ nats (`vector_bound_card`).
  - Retuning to $\psi_3$ makes the per-letter suprema $\varepsilon/2$ (block) and $\varepsilon$ (outside, $a=\varepsilon$), so the target is $\varepsilon/2+\varepsilon/2+\varepsilon$.
  - But $\psi_3$ is unbounded by $\varepsilon/2$ on letters that look like the outside optimum. The configuration "one block letter plus two outside letters with $a=\varepsilon/2$" has $\sum\psi_3 = \varepsilon/2 + 2\cdot\tfrac\varepsilon2(1+\ln2) \approx 2.19\,\varepsilon>2\varepsilon$.
  - Only $\sum c=1-\varepsilon$ excludes it: with a single in-letter, that letter is heavy (Claim 4).
- **Where $1/7$ comes from.** Two conditions bind.
  - Claim 3 with threshold $\tau=\varepsilon/4$ needs $\ell\le\ln2-\tfrac12$, i.e. $\varepsilon\lesssim0.149$.
  - Claim 5's heavy-letter branch needs $\sup\psi\le(1-\ln2)\varepsilon$ on $c\ge1-\varepsilon-2\tau$. With the smallest admissible $\tau(\varepsilon)$ (numerically $\tau/\varepsilon = 0.19, 0.22, 0.29$ at $\varepsilon = 0.01, 0.1, 0.2$), that supremum crosses $(1-\ln 2)\varepsilon$ near $\varepsilon\approx0.19$. The values of $\sup/\varepsilon$ are 0.16 at 0.1, 0.285 at 0.18 and 0.319 at 0.2.
  - So this two-case split cannot exceed $\approx 0.19$ in any variant. The constants $\tau=\varepsilon/4$ and $1/7$ were chosen so that every inequality closes with elementary Lean lemmas.
- **Remark on the threshold $1/3$.** The derivative of $\psi_3$ in $a$ at a block letter is $\ln\frac{2\varepsilon}{1-\varepsilon}$, which is negative iff $\varepsilon<1/3$. At $\varepsilon=1/3$ the extremal $P$ is uniform. In Claim 3's sub-case $c<\varepsilon$, evaluate the sharper bound that keeps $-2\varepsilon\rho^2$ and the constraint $\rho\le\varepsilon/(1-\varepsilon)$ at the corner $c=\varepsilon$, $\rho=\varepsilon/(1-\varepsilon)$. Its slack is $\varepsilon(3\varepsilon-1)^2/(2(1-\varepsilon)^2)$ [heuristic remark; not used in the proof]. So $1/3$ is the natural end point of this certificate family.

## What remains open

- $M_3 = 2h-\varepsilon$ on $(1/7, 1/3]$. By Claim 9 it suffices to prove the three-letter inequality of Claim 5 there. A finer split could work, for example on the number of letters with $c_i\ge\tau$ together with a $\rho$-dependent threshold, or by using $\rho_i\ge Q_{ii}$, which is valid but unused here.
- Non-square $d\ge5$. The analogous coupled certificate uses $k$-block multipliers with $\lambda_a = -1-\ln(\varepsilon/(d-k))$.
  - The in-letters are bounded by $\varepsilon/(k(k-1))$ and the out-letters by $\varepsilon/(d-k)$.
  - For $d<k^2$ (out bound larger), configurations with $\ge k$ in-letters close at once.
  - Configurations with fewer than $k$ in-letters need an "over-full block" bound generalizing Claim 4: the in-letters carry total $c$ above their block share.
  - For $d>k^2$ (e.g. $d=5$, $k=2$) the inequality between the two per-letter bounds reverses, so configurations with too *many* in-letters need a separate bound.
  - None of this is done.
- The CMI moduli $M^{\mathrm c}_d$, $d\ge3$, and all quantum cases.

## Dead ends

- **Threshold on $a$ instead of $c$.** Calling a letter "out" when $a>\delta/2$ guarantees at most one out-letter. But the in-region then contains $c=0$, $a=\varepsilon/2$, where $\psi_3=\tfrac\varepsilon2(1+\ln 2)>\varepsilon/2$, so the in-bound fails.
- **Coupling only through $\sum a$.** Keeping $\sum a=\varepsilon$ hard but dualizing $\sum c$ allows the $2.19\,\varepsilon$ configuration above, so $\sum c$ must be kept.
- **Plain Gibbs for the out-letter bound.** Using $\eta(c+a)+(c+a)(\ln\varepsilon+1)\le\varepsilon$ and then maximizing over $c$ freely leaves $\rho^2(1-\varepsilon)^2/\varepsilon - 2\varepsilon\rho^2-(2-4\varepsilon)\rho$. This is positive for $\rho$ near 1, so a split ($c\ge\varepsilon$ vs. $c<\varepsilon$, as in `psi_le`) is needed.
- **First-order Gibbs for the heavy letter.** Without the quadratic term of `log_le_quad`, the heavy-letter bound degrades to $2\varepsilon\rho(1-\rho)\le\varepsilon/2$. That is too weak, because $1-\ln2\approx0.307$.

## Lean

New modules, all in namespace `InfoTheory.PaperProofs.TernaryMiExact`, natural logs, `Real.negMulLog`:
- `lean/InfoTheory/PaperProofs/TernaryMiExactSupport/Certificate.lean`:
  - parameter rewrites: `kap2`, `lamR2`, `Aval2`, `lamA2`, `lamB2`;
  - analytic lemmas: `log_le_quad`, `mul_log_chord`, `ell_le`;
  - letter and vector bounds: `psi3_crude`, `psi3_le`, `psi_le_big`, `three_sum`, `ternary_vector_bound`.
- `lean/InfoTheory/PaperProofs/TernaryMiExactSupport/EndToEnd.lean`: `ternary_mono`, `ternary_mi_upper`, and **`ternary_mi_modulus : miModulus 3 ε = 2 * binaryEntropy ε - ε`** for `0 ≤ ε ≤ 1/7`. Here `miModulus` is the repository's sup over all finite alphabets with `min |X| |Y| = 3`.
- `lean/InfoTheory/PaperProofs/TernaryMiExact.lean` imports both and ends with the `run_cmd` standard-axiom guard over all 16 declarations.

These reuse, without modification:
- `SquareMiExact` lemmas: `gibbs`, `gibbs_mono`, `lemmaK`, `psi_le`, `param_facts`, `omega_tangent`, `const_eq`, `mi_lower`, `mi_diag`, `sum_diag_split`, `negPLogP_eq`;
- `mi_modulus_attained` and `theorem2_block`.

Checks (2026-12-07):
- `lake build InfoTheory.PaperProofs.TernaryMiExact` succeeded, and the axiom guard passed.
- `lake env leanchecker` exited 0 on `InfoTheory.PaperProofs.TernaryMiExact`, `…TernaryMiExactSupport.Certificate` and `…TernaryMiExactSupport.EndToEnd`.
- No `sorry`, no `native_decide`, no new axioms.

## Verification

- The main theorem is kernel-checked end to end. The only trusted inputs are the repository definitions `miModulus`, `mutualInfo`, `tvDistance` and `binaryEntropy`, which are the same ones `square_mi_modulus` uses.
- `python3 attempts/conditional-entropy-sharp-continuity/code/mi_ternary_exact.py --quick` runs in about 20 s; the full run takes a few minutes. It needs numpy and scipy, and it is supporting evidence only. It does two things:
  - it samples the per-letter facts of Claims 3–4 (maxima$/\varepsilon$: 0.989, 0.490, 0.218 against the limits 1, 0.5, 0.3);
  - it runs the coupled optimization of Claim 9.

- **Status change to `verified` (2026-12-07, fresh-context referee claude-opus-5-5, `2026-12-07-claude-opus-5-5-referee-ternary-addition.md`):** re-ran `lake build` and `lake env leanchecker` on `TernaryMiExact` and both support modules (exit 0), unfolded `psi`, `miModulus` and the five main declarations against the paper statements, re-derived Lemmas 5-6 and Proposition 3 by hand, and reproduced the d = 3 optimum numerically. Attribution note: the d = 3 lower-bound value 2h - eps was exhibited earlier by Y. Zhang (Zenodo 10.5281/zenodo.23253944, eps <= 1/16).

## Novelty check

- I checked the problem file, every attempt in this folder (in particular the square exact-modulus attempt, the q-ary second-order attempt and both referee reports), and the Note `paper/binary-mi-exact-moduli/`.
- The literature consulted by those attempts found no exact MI modulus for any $d\ge3$, and no MI bound with linear coefficient below $\log_2 d$ beyond small $\varepsilon$:
  - Alhejji–Smith 2020;
  - Shirokov 2023;
  - BLT arXiv:2408.15226 Eq. (106);
  - arXiv:2607.24687;
  - Y. Zhang's Zenodo note.
- The square-$d$ result of the earlier attempt in this folder is, as far as I know, the only prior exact case.
- I did not run a new web search in this session.
- I believe the $d=3$ exact modulus on $[0,1/7]$, and the coupled (non-separable) certificate, are new.

## References

- `2026-12-07-claude-opus-5-5-square-exact-mi.md` and `PaperProofs/SquareMiExact*.lean`: the DPI reduction, `psi`, and Lemma K.
- `paper/binary-mi-exact-moduli/`: compression and attainment (`mi_modulus_attained`).
- `2026-11-27-gemini-4-neon.md`, Claim 3: the block family (`theorem2_block`).
- M. A. Alhejji, G. Smith, ISIT 2020, arXiv:1909.00787.
- M. Berta, L. Lami, M. Tomamichel, IEEE T-IT 71(3) (2025), arXiv:2408.15226.
