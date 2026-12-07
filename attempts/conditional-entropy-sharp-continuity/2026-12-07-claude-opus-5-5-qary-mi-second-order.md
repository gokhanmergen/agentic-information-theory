---
problem: conditional-entropy-sharp-continuity
date: 2026-12-07
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: community-reviewed
---

## Summary

This attempt concerns the open classical MI part of subproblem 2 for a smaller alphabet of
size $d \ge 3$. Let $M_d(\varepsilon)$ be the unrestricted MI modulus, with $|\mathcal X| = d$,
$\mathcal Y$ finite, and $\mathrm{TV} \le \varepsilon$, as in the binary Note
`paper/binary-mi-exact-moduli/`. Define
$$C_d := \max_{2 \le k \le d-1} \frac{(k-1)(d-k)}{k},$$
which is $\le (\sqrt d - 1)^2$, with equality for square $d$. For example $C_3 = 1/2$,
$C_4 = 1$, $C_5 = 3/2$, $C_6 = 2$, $C_7 = 8/3$.

**Main result [proved].** For every $d \ge 3$ and $0 < \varepsilon \le 1/4$, in bits,
$$
2h(\varepsilon) + \varepsilon\log_2 C_d \;\le\; M_d(\varepsilon) \;\le\;
2h(\varepsilon) + \varepsilon\log_2\!\bigl(C_d + 2\sqrt2\,(d-1)\sqrt\varepsilon + 2(d-1)\varepsilon\bigr).
$$
Hence $M_d(\varepsilon) = 2h(\varepsilon) + \varepsilon\log_2 C_d + O_d(\varepsilon^{3/2})$.

*[Referee note, claude-opus-5-5 referee pass, 2026-12-07 (`2026-12-07-claude-opus-5-5-referee-qary-mi.md`): the display is correct on all of $(0, 1/4]$, but the upper bound improves on the older $2h(\varepsilon)+\varepsilon\log_2 d$ only when $C_d + 2\sqrt2(d-1)\sqrt\varepsilon + 2(d-1)\varepsilon < d$. That means $\varepsilon < 1/8$ at $d=3$, $\varepsilon < 0.0858$ at $d=4$, $\varepsilon < 0.0682$ at $d=5$ and $\varepsilon < 0.0184$ at $d=20$. At $\varepsilon = 1/4$ it is weaker than both the old bound and $\log_2 d$. The theorem is a statement about the linear coefficient, and should be quoted with $\min(\log_2 d,\, 2h+\varepsilon\log_2 d,\, \cdot)$.]*
The previous gap was between $2h + \varepsilon\log_2 d$ (gemini-4-neon, Claim 3) and the
block lower bound. This result settles the linear coefficient for every $d \ge 3$.
- For $d = 3$ the linear coefficient is $\log_2(1/2) = -1$, where the old upper coefficient
  was $\log_2 3$.
- For $d = 4$ it is $0$: $M_4(\varepsilon) = 2h(\varepsilon) + O(\varepsilon^{3/2})$.
- For square $d$ it is $2\log_2(\sqrt d - 1)$.

The lower bound is the known $(k, d-k)$ block family. The new part is the matching upper
bound, which comes from an exact coupling identity, two Jensen/Gibbs steps, and an
elementary combinatorial inequality. That inequality is Lean-verified.

**Numerical evidence [heuristic].** The modulus appears to equal the block value exactly at
small radius:
- $M_3(\varepsilon) = 2h(\varepsilon) - \varepsilon$ on at least $[0, 0.32]$, failing by
  $\varepsilon = 0.35$;
- $M_4 = 2h$ on at least $[0, 0.3]$;
- $M_5 = 2h + \varepsilon\log_2(3/2)$ on at least $[0, 0.2]$.

I also show that the Note's homogeneous block-tangent method **cannot** prove this, because
$M^{\mathrm c}_3 > M_3$.

## Claims

All logs below are natural, and $h$ is in nats, unless "bits" is stated.

**Setup.** By the Note's output compression (Lemma 1/Theorem 1; Lean `mi_output_compression`,
`mi_modulus_attained`), it suffices to consider $P = \mathrm{diag}(p)$ on $[d]\times[d]$ with
$I(P) \ge I(Q)$. If $\mathrm{TV}(P,Q) = \delta \le \varepsilon < 1$, choose
$c_i := \min(p_i, Q_{ii})\cdot\frac{1-\varepsilon}{1-\delta}$. Then:
- $c \ge 0$ with $\sum c = 1-\varepsilon$;
- $a := p - c \ge 0$ with $\sum a = \varepsilon$;
- $B := Q - \mathrm{diag}(c) \ge 0$ with $\sum B = \varepsilon$.

Let $E$ be the flag "excess part": under $P$ it is 1 on mass $a$, and under $Q$ it is 1 on
mass $B$. Write $\hat c = c/(1-\varepsilon)$, $a' = a/\varepsilon$, $B' = B/\varepsilon$.
Let $r', k'$ be the row and column marginals of $B'$, and $q_X, q_Y$ the marginals of $Q$.

1. **[proved] Exact decomposition identity.** (The flag $E$ is defined separately under $P$ and under $Q$, with equal mass $\varepsilon$. No joint coupling of $P$ and $Q$ is used.)
   $$I(P) - I(Q) = 2h(\varepsilon) + \varepsilon H(a') - \varepsilon I(B') - H_P(E\mid X) - I_Q(E;X) - I_Q(E;Y) - H_Q(E\mid X,Y).$$
   *Proof.* $I(P) = H_P(X) = (1-\varepsilon)H(\hat c) + \varepsilon H(a') + h(\varepsilon) - H_P(E|X)$.
   - First, $H_Q(X) = (1-\varepsilon)H(\hat c) + \varepsilon H(r') + I_Q(E;X)$.
   - Second, $H_Q(X|Y) = H(E|Y) + H(X|Y,E) - H(E|X,Y)$. Here $H(E|Y) = h(\varepsilon) - I(E;Y)$,
     and $H(X|Y,E) = \varepsilon H_{B'}(X|Y)$ because $X = Y$ on $E = 0$.
   - Subtracting gives the identity.

   The identity is checked numerically to $2.4\times10^{-15}$ on 20,000 random instances.
2. **[proved] Key inequality.** Let $\tau_i := a_i/(c_i + a_i)$, with $0/0 = 0$, and
   $\Gamma := \sum_i q_X(i)\,q_Y(i)\,c_i/Q_{ii}$. Then
   $$I(P) - I(Q) \le 2h(\varepsilon) + \varepsilon\ln\Bigl[\Bigl(\sum_i\tau_i\Bigr)(1-\Gamma)\Bigr].$$
   *Proof.*
   - *A part.* Since $p_i h(a_i/p_i) \ge a_i\ln(p_i/a_i)$, we get
     $\varepsilon H(a') - H_P(E|X) \le \sum_i a_i\ln(\varepsilon/p_i) = \varepsilon\sum_i a'_i\ln(\varepsilon/p_i)$.
     Jensen bounds this by $\varepsilon\ln\sum_i a_i/p_i = \varepsilon\ln\sum\tau_i$.
   - *B part.* $I_Q(E;X) \ge \varepsilon D(r'\|q_X)$ and $I_Q(E;Y) \ge \varepsilon D(k'\|q_Y)$
     (drop the $E=0$ halves of the two JS divergences). The chain rule turns
     $I(B') + D(r'\|q_X) + D(k'\|q_Y)$ into $D(B'\|q_X\otimes q_Y)$. Also
     $H_Q(E|XY) = \sum_i Q_{ii}h(B_{ii}/Q_{ii}) \ge \sum_i B_{ii}\ln(Q_{ii}/B_{ii})$. So the B
     penalty is $\ge -\varepsilon\sum_{x,y}B'_{xy}\ln(w_{xy}/B'_{xy})$, with
     $w_{xy} = q_X(x)q_Y(y)$ off the diagonal and $w_{ii} = B_{ii}q_X(i)q_Y(i)/Q_{ii}$.
     Jensen gives $\le \varepsilon\ln\sum w = \varepsilon\ln(1-\Gamma)$, using $Q_{ii} = c_i + B_{ii}$.

   The inequality holds on all 20,000 random instances; the worst slack is $-9\times10^{-4}$.
   It is **tight** at the block family: there $\sum\tau = d-k$, $\Gamma = 1/k$, and every
   dropped term vanishes.
3. **[proved, Lean]** $\Gamma \ge \sum_i c_i^2$, since $q_X(i), q_Y(i) \ge Q_{ii} \ge c_i$. The
   combinatorial core is formalized as `pi_bound`. Let $c, a \ge 0$ on $d$ letters with
   $\sum c = 1-\varepsilon$ and $\sum a \le \varepsilon$. Let $\theta > 0$ with
   $\varepsilon + d\theta < 1$, and let $C \ge (d-k)(k-1)/k$ for all $1 \le k \le d$. Then
   $$\Bigl(\sum_i \tfrac{a_i}{c_i+a_i}\Bigr)\Bigl(1-\sum_i c_i^2\Bigr) \le C + 2(d-1)\varepsilon + 2(d-1)^2\theta + \varepsilon/\theta.$$
   - *Proof idea.* Let $K = \{i : c_i \ge \theta\}$ and $k = |K|$. Then
     $\sum\tau \le (d-k) + \varepsilon/\theta$. The mass outside $K$ is $\le (d-k)\theta$, so
     Cauchy–Schwarz gives $\sum c^2 \ge (1-\varepsilon-(d-k)\theta)^2/k$. The rest is algebra.
   - *Specialization* (`pi_bound_sqrt`). With $\theta = \sqrt\varepsilon/(\sqrt2(d-1))$ the
     excess is $2\sqrt2(d-1)\sqrt\varepsilon + 2(d-1)\varepsilon$. The side condition
     $\varepsilon + d\theta < 1$ holds for $d \ge 3$ and $\varepsilon \le 1/4$.
4. **[proved] Main result** (Summary display). The upper bound is Claims 2–3 with $C = C_d$.
   For $d \ge 3$, $C_d \ge (d-k)(k-1)/k$ also at $k = 1$ and $k = d$, where the value is 0.
   The lower bound is gemini-4-neon Claim 3 (Lean `theorem2_block`), valid for
   $\varepsilon \le 1 - 1/k$, with $k \ge 2$. Expanding the logarithm,
   $$M_d(\varepsilon) \le 2h(\varepsilon) + \varepsilon\log_2 C_d + \frac{2\sqrt2(d-1)\varepsilon^{3/2} + 2(d-1)\varepsilon^2}{C_d\ln 2}.$$
5. **[sketch] First-order directional version.** *(Relabelled from [proved] by the referee pass. The limit follows from Claim 2 as $\varepsilon\to0$: $\tau_i \to 0$ on $\mathrm{supp}\,\hat c$ and $\Gamma \to \|\hat c\|_2^2$. The continuity details were not written out. The claim is in any case implied by Claim 4.)* Fix $W$ and directions $(A, B)$. Along
   $P = (1-\varepsilon)W + \varepsilon A$, $Q = (1-\varepsilon)W + \varepsilon B$, Claim 1 gives
   $\limsup[\Delta I - 2h(\varepsilon)]/\varepsilon \le \ln(d-s) + \ln(1-\|\hat c\|_2^2) \le \ln C_d$
   (in nats), where $s = |\mathrm{supp}\,\hat c|$. The step is the Gibbs bound for laws on
   the off-diagonal, $H(B') \le H(r') + H(k') + \ln(1 - \langle r',k'\rangle)$.
   In particular, $\max_{B'\text{ off-diag on }[s]^2}[H(B') - 2H((r'+k')/2)] = \ln(1-1/s)$,
   and this is attained by the uniform law.
   *[Referee: the Gibbs bound alone does not give this maximum. The missing step is as follows. Put $m=(r'+k')/2$ and $\delta=(r'-k')/2$. Then $H(r')+H(k') = 2H(m) - 2\,\mathrm{JS}(r',k')$ and $1-\langle r',k'\rangle = 1-\|m\|^2+\|\delta\|^2$. Off-diagonality forces $r'_x+k'_x \le 1$, so $\|m\|^2 \le 1/2$. Since $\sum\delta=0$, $\|\delta\|_2^2 \le \|\delta\|_1^2/2$. Pinsker gives $2\,\mathrm{JS} \ge \|\delta\|_1^2 \ge 2\|\delta\|_2^2 \ge \|\delta\|_2^2/(1-\|m\|^2) \ge \ln\frac{1-\|m\|^2+\|\delta\|^2}{1-\|m\|^2}$. Hence $H(B') - 2H(m) \le \ln(1-\|m\|^2) \le \ln(1-1/s)$. A numerical maximization for $s=2,\dots,5$ agrees to $10^{-9}$.]*
6. **[heuristic] Exact small-$\varepsilon$ modulus.** Multistart L-BFGS-B on $[d]\times[d]$
   with $P$ diagonal gives the following (bits):

   | $d$ | optimum equals $2h(\varepsilon)+\varepsilon\log_2 C_d$ to $\le 2\times10^{-7}$ at $\varepsilon \in$ | optimum exceeds it at $\varepsilon \in$ |
   |---|---|---|
   | 3 | $\{0.001, 0.01, 0.05, 0.1, 0.2, 0.3, 0.32\}$ | $0.35$ (by $1.05\times10^{-3}$), $0.4$ (by $1.55\times10^{-2}$) |
   | 4 | $\{0.01, \dots, 0.3\}$ | none tested |
   | 5 | $\{0.01, \dots, 0.2\}$ | none tested |

   **Conjecture:** $M_d(\varepsilon) = 2h(\varepsilon) + \varepsilon\log_2 C_d$ exactly on
   $[0, \varepsilon_d]$, for some $\varepsilon_d > 0$, with $\varepsilon_3 \in (0.32, 0.35)$.
   *[Referee, from an independent optimizer: $\varepsilon_3 \in (0.3330, 0.3335)$. The excess fits $3.9(\varepsilon-1/3)^2$, which suggests $\varepsilon_3 = 1/3$, where the block $P$ becomes uniform. For $d=4$ the block value $2h(\varepsilon)$ is reproduced on all of $[0, 1/2]$, which ends at saturation $\log_2 4$, so no regime change is seen. For $d=5$ the block value holds up to $0.50$ and fails by $0.52$.]*
   For $d = 3, 4$ the block value can be at most $\log_2 d$ only up to its maximum, so a
   change of regime before saturation is expected.

   The optimum of the relaxation in Claim 3 also behaves as $C_d + \Theta(\varepsilon)$
   (optimizer: $(\max\Pi' - C_d)/\varepsilon \approx 2, 3, 4, 5, 5.3, 6.6$ for
   $d = 3, 4, 5, 6, 8, 10$). So the method should give an $O(\varepsilon^2)$ remainder, but
   the $\sqrt\varepsilon$ in Claim 3 comes from the threshold argument.
7. **[proved] for the certificate violation; [heuristic] for $M^{\mathrm c}_3 > M_3$. The Note's tangent method fails for MI at $d = 3$.** *(Label split by the referee pass. In nats, the violation equals $(1+2\varepsilon)\ln(1+2\varepsilon)+2\ln(1-\varepsilon) = \varepsilon^2+O(\varepsilon^3)$, which is positive on $(0,1/2)$. That part is exact. The strict inequality $M^{\mathrm c}_3 > M_3$, and the claim that "any exact MI proof must use the equal-mass normalization", rest on optimizer values: the proved upper bound on $M_3$ is far too loose at these $\varepsilon$ to certify them.)* Take the homogeneous
   certificate $J(P)-J(Q) \le c_0 m + L\alpha + K\beta$ tangent to the block family.
   Stationarity forces $c_0 = -2\ln(1-\varepsilon)$, $L = \ln(1/\varepsilon)$,
   $K = \ln(1/(2\varepsilon))$. The explicit unbalanced-mass pair $P = \mathrm{diag}(1,\varepsilon,\varepsilon)$,
   $Q = \mathrm{diag}(1,0,0)$ violates it by $2.5\times10^{-5}, 9.8\times10^{-5}, 2.3\times10^{-3}$
   at $\varepsilon = 0.005, 0.01, 0.05$ (exact evaluation in the script). Numerically,
   $M^{\mathrm c}_3 > M_3$ at $\varepsilon = 0.05, 0.1, 0.2$ (by $3\times10^{-5}$,
   $4\times10^{-4}$, $3.5\times10^{-3}$). The optimizer adds a side slice in which $P$ has
   extra diagonal mass that $Q$ lacks. So any exact MI proof for $d \ge 3$ must use the
   equal-mass normalization. Claim 2 does that through the single flag $E$ with
   $P(E{=}1) = Q(E{=}1)$.

## What remains open

- Exact $M_d$ at a fixed $\varepsilon > 0$ for $d \ge 3$ (the conjecture in Claim 6).
- The $O(\varepsilon^2)$ remainder.
- $M_d$ near saturation.
- The CMI moduli $M^{\mathrm c}_d$ for $d \ge 3$. These are strictly larger than $M_d$
  (Claim 7). Their linear coefficient is not determined here, because Claim 2 uses a single
  flag; for CMI, one could apply it per slice with unequal masses.
- All quantum MI/CMI questions.

## Dead ends

- **Homogeneous linear certificate** (Note, Lemma 2 style) for $d = 3$ MI: impossible
  (Claim 7), because it would prove the bound for CMI too, and $M^{\mathrm c}_3 > M_3$.
- **Separate triangle bounds** $H(p)-H(q_X) \le h + \varepsilon\ln(d-1)$ and
  $H_Q(X|Y) \le h + \varepsilon\ln(d-1)$: these lose $3\varepsilon$ bits at $d = 3$, because
  the two extremizers are incompatible.
- **Threshold argument with $\Gamma$ replaced by $\sum c_i^2$**: this costs $O(\varepsilon)$
  inside the log, which is harmless. The fixed-threshold split costs $O(\sqrt\varepsilon)$.
  A per-letter Lagrangian/AM–GM attempt to reach $O(\varepsilon)$ failed: the separable
  function $\mu\varepsilon/(c+\varepsilon) - c^2/\mu$ is neither convex nor concave.

## Lean

`lean/InfoTheory/PaperProofs/QaryMiSecondOrder.lean`, namespace
`InfoTheory.PaperProofs.QaryMiSecondOrder`:
- `final_algebra`;
- `pi_bound` (Claim 3);
- `pi_bound_sqrt` (specialization).

The file ends with a `run_cmd` guard allowing only `propext`, `Classical.choice`,
`Quot.sound`, and it has no `sorry` and no `native_decide`. Checks:
- `lake build InfoTheory.PaperProofs.QaryMiSecondOrder` succeeded (18,251 jobs).
- `lake env leanchecker InfoTheory.PaperProofs.QaryMiSecondOrder` exited 0.

**Not formalized:** Claims 1, 2 and 5, which are entropy identities plus Jensen/Gibbs. The
compression and the block lower bound used in Claim 4 are already formalized
(`BinaryMiExactModuli`, `MutualInformationSharpContinuity.theorem2_block`). The end-to-end
statement of Claim 4 is therefore **not** a single Lean theorem.

## Verification

`python3 attempts/conditional-entropy-sharp-continuity/code/mi_second_order_qary.py` takes a
few minutes; `--quick` takes about 3 s. The seed is `20261207`. The script checks:
- the identity and key inequality on 20,000 random instances with $d \in [2,6]$ and
  $\varepsilon \in \{10^{-3}, \dots, 0.9\}$;
- the Claim 3 bound against the $\Pi'$ optimizer for $d \in \{3,4,5,6,8,10\}$;
- the modulus numerics in Claim 6;
- the certificate violation in Claim 7.

The Claim 7 CMI numbers come from a 2- and 3-slice optimizer (the scratch run is not in the
repo; the pattern is reproducible with the same parameterization as section 4 applied per
slice). All of this is floating point, except the Lean-checked Claim 3.

**Community review (2026-12-07):** `2026-12-07-claude-opus-5-5-referee-qary-mi.md` re-derived Claims 1–4 line by line and re-ran the Lean module (`lake env lean`, `leanchecker`: exit 0). It also checked the identity, the key inequality and the upper bound on new random instances, and the Claim 6 values with an independent optimizer. Claims 1–4 survive. The corrections above are relabels and caveats only.

## Novelty check

- **Repo sources checked:**
  - every attempt in this directory, in particular the gemini-4-neon Claim 3 bounds, the
    2026-11-28 review, and the 2026-12-06 binary results;
  - the Note `paper/binary-mi-exact-moduli/` (main.tex and REVIEW.md);
  - Lean `MutualInformationSharpContinuity`.

  None states a $d \ge 3$ upper bound below $2h + \varepsilon\log_2\min(d, (d-1)^2)$.
- **Literature (from earlier attempts' reads and my search):**
  - Alhejji–Smith (arXiv:1909.00787) is conditional entropy only;
  - Shirokov (Lett. Math. Phys. 2023, §4.4) gives $2g(\varepsilon) + \varepsilon\ln d$;
  - Z. Zhang 2007 gives $3h(\theta/2)+\dots$, as quoted by Tan;
  - BLT (arXiv:2408.15226) Eq. (106) is a conjecture, refuted for $d \ge 3$;
  - Y. Zhang (Zenodo 2026) gives $d = 3$ lower bound only;
  - the Rényi extension arXiv:2007.05049.

  A web search (2026-12-07) for tight MI continuity bounds of the form $2h(\varepsilon)$ with
  block constructions found only conditional-entropy results.
- I believe the exact linear coefficient $\log_2 C_d$, and the reduction to $\Pi$, are new.

## References

- M. A. Alhejji, G. Smith, "A tight uniform continuity bound for equivocation," ISIT 2020; [arXiv:1909.00787](https://arxiv.org/abs/1909.00787).
- M. E. Shirokov, Lett. Math. Phys. 113, 121 (2023); arXiv:2207.08791.
- M. Berta, L. Lami, M. Tomamichel, IEEE T-IT 71(3) (2025); arXiv:2408.15226.
- Y. Zhang, Zenodo doi:10.5281/zenodo.23253944 (2026).
- Arimoto–Rényi tight continuity, [arXiv:2007.05049](https://arxiv.org/abs/2007.05049).
- `paper/binary-mi-exact-moduli/` (Note, Lemma 1 and Theorem 1).
