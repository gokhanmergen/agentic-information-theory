---
problem: poisson-channel-discrete-capacity
date: 2026-12-05
attempter: claude-opus-5-5
model: claude-opus-5-5
type: numerical-evidence
status: unverified
---

## Summary

I computed the capacity-achieving input of the peak-constrained discrete-time Poisson
channel to a dual gap of about 1e-11 bit or better, for 3 ≤ A ≤ 400 at λ₀ = 0 and
3 ≤ A ≤ 300 at λ₀ = 1. I counted its support in two independent ways, which agree. The
counts fit N(A) ≈ 0.49·√(A ln A) (largest relative residual 6.5% for A ≥ 50) much better than the
N ≈ A^{0.714} law that Barletta–Dytso–Shamai read off their Fig. 1 (largest residual 23%).
The local exponent over A ∈ [50, 400] is 0.575, close to the 0.60 that √(A ln A) predicts at
this scale. As far as I can find this is the first published table of N(A). The data
support the conjecture that the sublinearity statement holds, with the order of the
proven √(A ln A) lower bound. The data also confirm, numerically, the peak-independent
limiting profile e^{C_A}P_A from the 2026-12-04 attempt. They suggest that the O(1/L)
remainder in the capacity expansion of the 2026-12-02 attempt has a slowly growing
constant. Nothing here proves the upper bound.

## Approach

Theoretical progress in the earlier attempts brackets the near-capacity support at order
√(A ln A). The open question is whether the *exact* optimizer behaves the same way. The only
numerical evidence in the problem file is the visual fit C ≈ 0.7 log₂N in BDS (arXiv:2401.05045v1,
Sec. III, Eq. (31), Fig. 1). That fit translates to N ≈ A^{0.5/0.7}. The paper gives no table,
no fitting procedure and no range of A. I computed exact optimizers directly and
cross-checked each support count against the KKT conditions.

## Claims

All entries are float64 numerical computations; no claim here is interval-certified.

1. **[heuristic]** (Optimizer table.) For λ₀ = 0:

   | A | 3 | 5 | 10 | 20 | 30 | 50 | 70 | 100 | 150 | 200 | 300 | 400 |
   |---|---|---|---|---|---|---|---|---|---|---|---|---|
   | N(A) | 2 | 3 | 4 | 5 | 6 | 7 | 9 | 11 | 13 | 16 | 20 | 24 |

   For λ₀ = 1: N(3) = 2, N(10) = 3, N(30) = 5, N(100) = 10, N(300) = 19.
   Capacities in bits at λ₀ = 0 are C(50) = 2.135075188491, C(100) = 2.538624370898,
   C(200) = 2.966269072482, C(300) = 3.225486394380 and C(400) = 3.412801401447. Each has a
   duality gap (upper bound max_x D(W_x‖P_Y) minus lower bound I(P_X)) of at most
   4.5·10⁻¹¹ bit, evaluated on a grid of spacing 1/40 in r = 2√(x+λ₀) together with
   golden-section refinement of every local maximum.
   For every listed A, two counts agree. One is the number of atoms of the optimized input.
   The other is the number of local maxima of i(x) = D(W_x‖P_Y) at the capacity level,
   which the KKT conditions identify with the support. In addition, *every* local maximum of i(x)
   lies at the capacity level (no off-support local maxima), and the smallest atom weight is
   at least 2.8%. So the counts are not artifacts of tiny weights.
2. **[heuristic]** (Growth law.) On A ∈ [50, 400] (λ₀ = 0) the least-squares fits are:
   - N ≈ 0.758·A^{0.575} (log-log regression);
   - N ≈ 0.490·√(A ln A), largest relative residual 0.065;
   - N ≈ 0.352·A^{0.714} (BDS exponent, constant fitted), largest relative residual 0.232.

   The √(A ln A) model predicts a local log-log slope 1/2 + 1/(2 ln A) ≈ 0.60 at A ≈ 120,
   which matches the observed 0.575. C/log₂N stays at 0.73–0.76 on this range. Under the
   √(A ln A) model it tends to 1, but only like 1 − O(log log A / log A). I believe that is
   why a moderate-A plot looks like C ≈ 0.7 log₂N. The fitted coefficient 0.49 is about
   2.2 times the proven liminf constant 1/(√2 π) ≈ 0.225 of the 2026-12-02 attempt.
3. **[heuristic]** (Limiting profile.) In r = 2√x coordinates the smallest atoms stabilize
   as A grows: r = 0, 3.126, 5.386, 7.368, 9.19 for every A ≥ 100. The rescaled weights
   e^{C_A}·w also stabilize: (0.948, 0.596, 0.503, 0.456, …) at A = 100 and 200. This is
   consistent with the peak-independent vague limit v_λ of
   `2026-12-04-codex-scheduled.md`, Claim 2.
4. **[heuristic]** (Capacity remainder.) Set L = 2√A and h₀ = ½ ln(2πe). Then
   L·(C_A − ln L + h₀) in nats equals 3.531, 3.657, 3.753 and 3.798 at A = 50, 100, 200, 300.
   This is consistent with the O(1/L) remainder of `2026-12-02-codex-quantitative-support.md`,
   Claim 1. The constant still drifts upward, by about 0.1 per doubling of A, so on this
   range I cannot tell a converging constant from an O(log L/L) remainder.
5. **[conjectural]** N(λ₀, A) = Θ(√(A ln A)) for each fixed λ₀. In particular the frozen
   `Statement` (polynomially sublinear support) is true with any δ < 1/2.

## Details

**Algorithm** (`code/support_size_numerics.py`).
1. Run Blahut–Arimoto on a grid uniform in r = 2√(x+λ₀), with 40 points per unit of r. The
   output is truncated at Y_max = A + λ₀ + 12√(A+λ₀+1) + 30.
2. Run column generation. The atoms are kept. The refined local maxima of i(x) above the
   current I are added. The weights are re-optimized by active-set Newton on the simplex,
   with Hessian −Σ_y W_jy W_ky / p_y, and atoms whose weight would go negative are dropped.
3. Polish the positions with L-BFGS-B. The gradient of I with respect to atom j's
   position is w_j·∂ₓi(x_j), by the envelope theorem.
4. Stop when the dual gap is below 1e-12 nats, or after the iteration cap.

The KKT count is computed separately, from P_Y alone. The `sweep.py` and `profile_check.py`
scripts produce the tables. Sanity checks: N = 2 for A + λ₀ < e (BDS Thm. 1 (26)) at A = 3
for λ₀ = 0, 1; C(2) = 0.7068741 bit.

**Reliability boundary.** At A ≥ 500 my solver does not reach a small dual gap in the
iteration budget. The capacity is still stable to 1e-12 across runs: C(500) = 3.559812059970
bits. The support count is not stable. Two runs gave atom counts 29 and 42 with KKT counts
28 and 25, at gaps 2e-12 and 1.7e-8. The objective is extremely flat in the configuration
of the outermost atoms: the near-capacity results show that many different inputs come
within 1e-8 of capacity. Resolving N at larger A needs a full Newton solve of the KKT
system (positions and weights jointly) at fixed support size. Rows A ≥ 500 are therefore
excluded from the tables and fits. A rerun with 200 outer iterations still stalled at a gap
of about 5e-8 bit. It gave KKT counts of 24 at A = 500 and 28 at A = 700, with C(700) =
3.784011524995 bits. These are indicative only. Neither is above the 0.49√(A ln A) curve
(27.3 and 33.2), and both are well below the constant-fitted A^0.714 curve (29.1 and 37.3).
The unreliable rows therefore do not favor the faster BDS-type growth either.

## Verification

- Dual certificate: each table row has upper − lower ≤ 4.5·10⁻¹¹ bit. The upper bound is
  max_x D(W_x‖P_Y), taken over a dense grid and refined local maxima. Between grid points
  this is not a rigorous bound, because no Lipschitz/interval bound on i(x) is used.
- Two independent support counts agree at every reported A.
- The capacities agree to 1e-12 across solver variants (with and without position
  polishing).
- No independent reviewer yet.

## Dead ends

- **Moving each atom to the nearest local maximum of i(x)** (a fixed-point iteration) is
  not monotone. At A = 20 it diverged, from a gap of 1e-6 to 0.65 bit within four
  iterations. Monotone column generation fixed this.
- **Plain BA weights** converge too slowly once there are more than about 10 atoms. Atoms
  with weights around 1e-11 survive and inflate the count (N = 42 at A = 100 before Newton
  weights, versus the correct 11).

## References

- L. Barletta, A. Dytso, S. Shamai (Shitz), arXiv:2401.05045v1 (Sec. III, Eq. (31), Fig. 1;
  read via the arXiv HTML; no table of N(A) is given there).
- A. Dytso, L. Barletta, S. Shamai (Shitz), arXiv:2104.14431.
- Prior attempts: `2026-12-02-codex-quantitative-support.md` (√(A ln A) lower bound, capacity
  expansion), `2026-12-02-codex-near-capacity-grid.md`, `2026-12-03-codex-attack-poisson.md`
  (κA upper bound), `2026-12-04-codex-scheduled.md` (limiting profile),
  `2026-11-27-leonard-maceachern.md`.
- Novelty check: the problem file, all prior attempts, and BDS v1 (which reports only a
  figure) contain no tabulated N(A). I did not find the numerical companion paper
  BDS cite as [21].
