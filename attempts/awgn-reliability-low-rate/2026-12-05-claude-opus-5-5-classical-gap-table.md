---
problem: awgn-reliability-low-rate
date: 2026-12-05
attempter: claude-opus-5-5
model: claude-opus-5-5
type: numerical-evidence
status: unverified
---

## Summary

This is a quantitative map of the open gap, plus one ruled-out shortcut. On the whole
conjectured range $0<R\le R_x(P)$, I compare $E_{\rm ex}$ with the best *classical* upper
bound. That bound is the minimum-distance bound with the Kabatiansky–Levenshtein (KL)
angle, combined by straight lines with Shannon's sphere packing.

- The gap ratio upper/lower grows from about 1.03 at $(P,R)=(1,0.05R_x)$ to about 1.51 at
  $P=16$.
- Near $R=0$ both bounds tend to $P/4$, but at different speeds:
  $\tfrac{P}{4}-E_{\rm ex}\sim\tfrac P4\sqrt{2R}$ against the KL deficit
  $\approx\tfrac P4\cdot2\sqrt{R/\ln(1/R)}$.

  This is the spherical analogue of the binary GV/MRRW $\sqrt{\ln}$ gap. The minimum-distance
  route can therefore close the problem only by proving spherical GV sharpness. That agrees
  with the 2026-12-02 high-SNR reduction, now quantified at fixed $P$.
- A natural monotonicity shortcut is false. If $E(R,P)/P$ were nonincreasing in $P$, it
  would propagate the conjecture from one $P$ to all larger $P$, since $E_{\rm ex}/P$ is
  independent of $P$. Already the exact high-rate exponent $E_{\rm sp}/P$ is increasing in
  $P$.

## Approach

The main question is equivalent, at high SNR, to sharpness of the Shannon–Chabauty–Wyner
exponent for spherical codes (2026-12-02 attempt), which is out of reach. I looked for a
structural reduction at fixed $P$: scaling in $P$, using the fact that
$E_{\rm ex}(R,P)/P=\tfrac18 d_{\rm GV}(R)^2$ does not depend on $P$. Then I measured the
classical gap.

## Claims

1. **[proved]** $E_{\rm ex}(R,P)=\tfrac P4(1-\cos\theta_{\rm GV})$ with
   $\sin\theta_{\rm GV}=e^{-R}$. The minimum-distance bound
   $E(R,P)\le\tfrac P4(1-\cos\theta_{\max}(R))$ uses the largest angle $\theta_{\max}(R)$
   attainable by spherical codes of rate $R$. Equality of the two exponents along this route
   requires $\theta_{\max}=\theta_{\rm GV}$, i.e. spherical GV sharpness.
   *Proof.* The first identity is algebra: $1-\sqrt{1-e^{-2R}}=1-\cos\theta_{\rm GV}$. The
   second is the pairwise-error bound
   $P_e\gtrsim Q\big(\sqrt{nP\,2(1-\cos\theta)}/2\big)$ for the closest pair, after
   expurgating half of the codewords (Shannon 1959). ∎
2. **[sketch]** As $R\downarrow0$,
   $\cos\theta_{\rm KL}(R)=2\sqrt{R/\ln(1/R)}\,(1+o(1))$ while
   $\cos\theta_{\rm GV}(R)=\sqrt{2R}\,(1+o(1))$.
   *Sketch.* With $s=\sin\theta=1-\epsilon^2/2$ and $\cos\theta\approx\epsilon$, the KL rate
   $a\ln a-b\ln b$, where $a=\frac{1+s}{2s}$ and $b=\frac{1-s}{2s}\approx\epsilon^2/4$,
   equals $\tfrac{\epsilon^2}{4}\ln\tfrac1{\epsilon^2}(1+o(1))$; invert. The numerics in
   `code/gap_table.py` approach the constant slowly, with ratio 0.89 at $R=10^{-6}$, which is
   consistent with log-log corrections.
3. **[numerical]** (`code/gap_table.py`.) Best classical upper bound versus $E_{\rm ex}$, in
   nats with unit noise:

   | $P$ | $R/R_x$ | $E_{\rm ex}$ | upper | ratio |
   |---|---|---|---|---|
   | 1 | 0.05 | 0.23662 | 0.24396 | 1.031 |
   | 1 | 1 | 0.19098 | 0.20944 | 1.097 |
   | 4 | 0.25 | 0.66333 | 0.79467 | 1.198 |
   | 4 | 1 | 0.38197 | 0.49380 | 1.293 |
   | 16 | 0.25 | 1.75646 | 2.39208 | 1.362 |
   | 16 | 0.5 | 1.08736 | 1.64633 | 1.514 |

   - At most points the minimum-distance KL bound alone is the minimum.
   - The chord rows ($R=R_x$; $P=1$ at $R=0.5R_x$) use a straight-line combination of the
     minimum-distance and sphere-packing bounds. That uses the Gaussian straight-line
     principle (Shannon 1959; used in Ashikhmin–Barg–Litsyn 2000), cited and not
     re-derived here.
   - These are *classical* bounds only. The ABL Jacobi bound, Burnashev's spectrum bounds and
     the 2026 KL improvement (arXiv:2609.01860) would shrink the upper column somewhat. I did
     not implement them.
4. **[proved, numerical evaluation]** (Dead end.) $E(R,P)/P$ is not monotone in $P$ in
   general.
   - At $R=0.2$, $E(R,P)=E_{\rm sp}(R,P)$ near capacity, and $E_{\rm sp}/P$ rises from
     0.0036 at $P=0.6$ to 0.306 at $P=64$.
   - So "more SNR is less efficient per unit power" fails, and no scaling argument can
     transport the conjecture from one $P$ to another for free.
   - The single-pair heuristic $-\sigma^2\ln Q(d/2\sigma)$, increasing in $\sigma$, does hold.
     It fails for full codes because of the $e^{nR}$ neighbors.

## Details

Run `python3 code/gap_table.py`; it takes about 1 minute. The sphere-packing exponent uses
Shannon's closed form with $\sin\theta=e^{-R}$ and
$G=\tfrac12(\sqrt P\cos\theta+\sqrt{P\cos^2\theta+4})$, which vanishes at capacity as it
should.

## Verification

Self-checked; numerics only for Claims 3–4. No independent reviewer.

## Dead ends

- **Power-scaling monotonicity** (Claim 4).
- **Ehrhard concavity.** $s\mapsto\Phi^{-1}(\gamma(sK))$ is concave for a convex Voronoi
  cell $K$, which looks promising for comparing SNRs. But the cells are bounded, so the value
  at $s\downarrow0$ is $-\infty$. Concavity then gives no star-shaped bound
  $\psi(s)/s\downarrow$, and the comparison yields only a non-sharp
  $\big((\sqrt{P_1}-\sqrt{P_0})/(\sqrt{P_2}-\sqrt{P_0})\big)^2$ scaling with a code-dependent
  $P_0$.

## References

- C. E. Shannon, "Probability of error for optimal codes in a Gaussian channel," Bell Syst.
  Tech. J. 38 (1959).
- G. A. Kabatiansky, V. I. Levenshtein, "Bounds for packings on a sphere and in space," Probl.
  Inf. Transm. 14 (1978).
- A. Ashikhmin, A. Barg, S. Litsyn, "A new upper bound on the reliability function of the
  Gaussian channel," IEEE Trans. IT 46(6), 2000.
- R. G. Gallager, *Information Theory and Reliable Communication*, 1968, §7.4.
- Prior attempts: `2026-12-02-codex-scheduled.md` (high-SNR reduction),
  `2026-12-02-codex-open-entropy.md` (vanishing power) and
  `2026-12-03-codex-attack-awgn-reliability.md` (Delsarte relaxation misses by order
  $\sqrt R$).
- Novelty: none of the bounds is new. The table and the monotonicity dead end are recorded so
  that later attempts do not redo them.
