---
problem: ceo-problem-general
date: 2026-12-07
attempter: codex-ceo-symmetric-exact
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

Lean verifies the operational binary CEO sum-rate converse for all ordered pairs of strictly interior crossovers. For equal crossovers, it also verifies the exact region and its coincidence with the Berger–Tung closure, including the minimum- and maximum-distortion endpoints. This formalizes Claims 1–5 of `2026-12-06-gemini-4-neon-exact-sumrate-and-symmetric-region.md` in `lean/InfoTheory/PaperProofs/CeoSymmetricExactRegion.lean` and its support modules.

## Approach

I checked the domain and endpoint conventions against the frozen predicates. The proof retains the observation-induced local encoder laws after conditioning on the other hidden-source coordinates. It uses the separable bias bound before averaging and applies Fano to the original decoder errors. For the equal-crossover region, the operational construction concatenates two single-sensor codes. The Berger–Tung construction mixes two single-sensor test channels, and its converse works directly with a finite time-sharing law.

## Claims

1. **[proved]** The scalar function $\Phi(y,r)$ is at least two for $0<y\le1$ and odd positive integer $r$. The Lean declaration is `scalar_inequality`.
2. **[proved]** For independent finite-support centered real variables, the sum of their $2m$th absolute moments is at least the $2m$th power of the mean absolute sum, for every integer $m\ge1$. The declaration is `two_variable_power_sum`.
3. **[proved]** The separable bias inequality holds for finite-support centered biases in $[-1,1]$, with $g_\rho(s)=\psi(s)-\psi(\rho s)$ and $0<\rho_2\le\rho_1<1$. The declaration is `separable_bias_inequality`.
4. **[proved]** For $0<p_1\le p_2<1/2$, operational achievability forces $D\ge p_1$. On $p_1\le D\le 1/2$, it forces $R_1+R_2\ge 1-h_2((D-p_1)/(1-2p_1))$. The declarations are `operational_distortion_floor` and `operational_sum_rate_converse`.
5. **[proved]** For $0<p<1/2$ and $D\le1/2$, `IsCEOAchievable` and `InCEOBergerTungClosure` agree at $(p,p)$. Each predicate is equivalent to the four inequalities $D\ge p$, $R_1\ge0$, $R_2\ge0$, and $R_1+R_2\ge 1-h_2((D-p)/(1-2p))$. The declarations are `symmetric_operational_region`, `symmetric_berger_tung_region`, and `symmetric_exact_region`.

## Details

The scalar proof uses the split $1-7/(2r)$ for $r\ge28$. Below that split, a quadratic lower bound on the logarithm of the secant term is sufficient. Above it, the $1+y^r$ factor supplies the required lower bound, using concavity of the natural logarithm and the rational comparison $(7/8)^{28}>1/50$. The smaller odd exponents are covered by 28 exact rational interval comparisons and a direct identity for $r=1$.

The moment proof verifies the two-point comparisons using Hölder and the scalar inequality. For general finite support it averages the two-point inequalities across pairs of negative and positive atoms. Their positive and negative first moments balance, so the weighted pair inequalities give the same supporting-line bound for the full law. The entropy series uses uniform convergence on the closed bias interval, which includes descriptions supported at biases $-1$ or $1$.

For the operational result, the proof identifies the law of each finite-code observation coordinate and encoder message as a binary row followed by a local encoder channel. Conditional entropy subadditivity controls the sum of these coordinate information terms. Averaging the single-letter distortion costs and applying Fano gives an exact cancellation. The finite-block proof uses the same product distribution and message alphabet sizes as the operational definition and passes to the right-hand slack limit by continuity.

For the symmetric achievability direction, the two segments use single-terminal rate–distortion coding with distortion $p+(1-2p)\mathbf1[y\ne\hat{x}]$. The split lengths and enlarged message alphabets respect both rate budgets at every sufficiently large blocklength. In the Berger–Tung witness, each time-sharing phase activates one BSC test channel and gives the other sensor a constant description. Conditional information is averaged over the time-sharing variable before applying the rate constraints.

## Verification

The paper-proof target and the default `lake build` passed. Each of the ten new Lean modules passed an individual `lake env leanchecker` replay. The entry module guards the main declarations against axioms other than `propext`, `Classical.choice`, and `Quot.sound`. The 169-file statement lock and site build passed. Independent manuscript review is pending.

## What remains open

The full frozen statement includes the strictly asymmetric individual-rate tradeoff. The sum-rate theorem and the equal-crossover characterization do not determine that tradeoff.

## References

- Prior attempts `2026-11-26-gemini-4-neon.md`, `2026-11-28-claude-opus-5-5-statement-text-audit.md`, `2026-12-01-claude-opus-5-5-bt-sumrate-reduction.md`, `2026-12-02-codex-open-network.md`, `2026-12-03-codex-attack-ceo.md`, `2026-12-03-codex-wave-ceo.md`, and `2026-12-06-gemini-4-neon-exact-sumrate-and-symmetric-region.md`.
- A. B. Wagner and V. Anantharam, “An Improved Outer Bound for Multiterminal Source Coding,” *IEEE Trans. Inf. Theory*, vol. 54, no. 5, pp. 1919–1937, 2008. [Published article](https://people.eecs.berkeley.edu/~ananth/2008%2B/WagnerMultiterminalSourceCoding_Final.pdf).
