---
problem: poisson-channel-discrete-capacity
date: 2026-12-06
attempter: claude-opus-5-5
model: claude-opus-5-5
type: numerical-evidence
status: unverified
---

## Summary

I computed exact optimizers with a new solver. It runs joint Newton on the full KKT
system and continues in the peak. The runs reach a dual gap of at most 1.3·10⁻¹² bit at
every recorded peak: 179 peaks with 2 ≤ A ≤ 424 at λ₀ = 0, and 205 peaks with 1 ≤ A ≤ 412
at λ₀ = 1. For comparison I computed amplitude-constrained AWGN optimizers on widths up to
S = 32.2. The two support sizes agree once the AWGN width is the Poisson square-root width
S = 2(√(A+λ₀) − √λ₀). At λ₀ = 1 the counts are equal at all 158 comparable peaks. At λ₀ = 0
they differ by at most one. The atom spacing and rescaled weights next to the peak
constraint match the AWGN edge profile to three decimals. On this evidence, the
sublinearity question is numerically the same as the corresponding AWGN question. If the
published empirical A^{4/3} AWGN growth is right, this suggests N ≈ A^{2/3} for the Poisson
channel. That would contradict the Θ(√(A ln A)) conjecture in
`2026-12-05-claude-opus-5-5-support-numerics.md`, Claim 5. I also refereed the two-point
criterion of `2026-12-02-codex-open-entropy.md`, both analytically and numerically, and
moved it to `community-reviewed`. The square-root width at which the binary input stops
being optimal converges to the AWGN binary threshold 3.332.

## Approach

The 2026-12-05 attempt stopped at A = 400. Beyond that its column-generation solver could
not separate support counts, and its authors named a joint Newton solve of the KKT system
as the fix. The present solver (`code/kkt_newton_continuation.py`) works at a fixed support
{0 = x₁ < … < x_N = A}. It solves i(x_j) = C for all j, i′(x_j) = 0 at interior atoms, and
Σw_j = 1 by Newton with the analytic Jacobian. It then checks i(x) = D(W_x‖P_Y) globally:
on a grid of step 0.04 in r = 2√(x+λ₀), with golden-section refinement of every local
maximum. If a maximum exceeds C, it inserts an atom there. It continues in A by steps of
3–6%. Running the same code on a unit-noise Gaussian channel (`code/gaussian_comparison.py`)
gives exact AWGN optimizers. That makes a direct check possible: in root coordinates, is the
Poisson optimizer locally Gaussian? The bulk estimates of
`2026-12-02-codex-quantitative-support.md` and `2026-12-02-codex-cat.md` suggest it is.

## Claims

All numerical claims are float64. None is interval-certified.

1. **[heuristic]** (Exact optimizer tables.) Every recorded peak has a dual gap
   max_x i(x) − I(P_X) of at most 1.33·10⁻¹² bit. The smallest atom weight is at least
   5.6·10⁻³. At all but one peak per run, every local maximum of i lies on the support
   (N = N_kkt). The exceptions are the near-births at A = 214.63 (λ₀ = 0) and A = 234.84
   (λ₀ = 1). Both have an off-support local maximum less than 10⁻⁹ nat below C.
   Births, written as (N: first recorded A with N atoms), are:
   - λ₀ = 0: 3: 3.4, 4: 9.87, 5: 18.36, 6: 28.6, 7: 40.78, 8: 53.21, 9: 67.4, 10: 82.89,
     11: 98.98, 12: 118.2, 13: 137.0, 14: 156.5, 15: 176.2, 16: 198.3, 17: 221.1, 18: 248.6,
     19: 271.4, 20: 298.6, 21: 326.0, 23: 365.1, 24: 408.9, 25: 424.3.
   - λ₀ = 1: 3: 6.25, 4: 14.73, 5: 25.08, 6: 36.82, 7: 49.49, 8: 64.57, 9: 79.42,
     10: 96.25, 11: 114.9, 12: 133.2, 13: 153.3, 14: 172.6, 15: 194.3, 16: 218.6, 17: 241.9,
     18: 272.0, 19: 297.0, 20: 324.2, 21: 343.7, 23: 399.5.

   These counts reproduce the λ₀ = 0 table of the 2026-12-05 attempt at A = 50, 70, 100,
   150, 200, 300 and 400 (7, 9, 11, 13, 16, 20, 24), with a different algorithm. At λ₀ = 1
   they reproduce N(10) = 3, N(30) = 5, N(100) = 10 and N(300) = 19.
2. **[heuristic]** (Poisson ↔ AWGN support correspondence.) Let N_G(S) be the support size
   of the capacity-achieving input of Y = X + Z, Z ~ N(0,1), X ∈ [0, S]. Take every Poisson
   record with S = 2(√(A+λ₀) − √λ₀) ∈ [2, 32.19]. Compare N(λ₀, A) with N_G at the nearest
   AWGN records of width just below and just above S. At λ₀ = 1, the Poisson count equals
   one of them in 158 of 158 records. At λ₀ = 0, it does in 143 of 169 records and differs
   by exactly 1 in the other 26.
3. **[heuristic]** (Universal edge profile.) At the top of the Poisson input, the spacings
   in r between consecutive atoms, read downward from r = L, are 2.718, 2.169, 1.935, 1.790,
   1.688. The rescaled weights e^{C}w are 0.845, 0.568, 0.491, 0.448, 0.419. These values
   are the same at λ₀ = 0 (A = 424) and λ₀ = 1 (A = 412). AWGN at S = 32.19 gives 2.719,
   2.170, 1.935, 1.789, 1.684 and 0.846, 0.568, 0.491, 0.448, 0.419. At λ₀ = 1 the bottom
   edge almost has this profile too: 2.749, 2.178, 1.940, 1.793 and 0.868, 0.568, 0.491,
   0.448. Only the zero-intensity edge at λ₀ = 0 differs: 3.126, 2.260, 1.982, 1.821 and
   0.948, 0.596, 0.503, 0.456. That edge alone accounts for the one-atom discrepancies in
   Claim 2. In the bulk, the spacing falls from both edges toward the middle. New atoms are
   born in the interior, not at the peak. For example, the 17th atom at λ₀ = 0 nucleates
   near r ≈ 15.1 with L = 29.3.
4. **[conjectural]** For each fixed λ₀ ≥ 0, N(λ₀, A) = N_G(S) + O(1). Consequently the frozen
   `Statement` holds at λ₀ if and only if N_G(S) = O(S^{2−2δ}) for some δ > 0, the
   corresponding open AWGN question. Here the AWGN amplitude is S/2, and the known AWGN
   bounds are Ω(S√log S) ≤ N_G(S) ≤ O(S²). Under this conjecture, the empirical AWGN
   growth of order (amplitude)^{4/3} reported in the literature (see References) would
   translate to N ≈ A^{2/3}. That is sublinear, so consistent with the `Statement`. It is
   larger than √(A ln A), contradicting Claim 5 of the 2026-12-05 attempt, and close to the
   A^{0.71} read off by Barletta–Dytso–Shamai. My data (S ≤ 41) are too short to tell
   these growth laws apart. The point is the correspondence, not an exponent.
5. **[proved]** (Referee check.) Claims 1–2 of `2026-12-02-codex-open-entropy.md` are
   correct as stated. I re-derived each step (see Details) and changed that file's status to
   `community-reviewed`.
6. **[heuristic]** (Sharpness of the two-point criterion.) The table below lists, for each
   b = λ₀, the criterion threshold A_γ and the numerically exact first peak A₃ with three
   atoms. A₃ is found by bisection on max_x i(x) − I(binary law) > 10⁻¹² nat. In every case
   A_γ ≤ A₃, and the binary law satisfies KKT at A_γ (excess ≤ 4·10⁻¹⁵ nat). In square-root
   width, S₃ = 2(√(A₃+b) − √b) decreases monotonically to the AWGN binary threshold
   S_G = 3.3319, which is twice Smith's ≈1.666, computed by quadrature in
   `gaussian_threshold()`. The criterion's own threshold behaves like S ≈ 2 as b → ∞, so in
   A it is conservative by a factor tending to about 3.33/2 ≈ 1.67.

   | b | 0.01 | 0.1 | 0.5 | 1 | 2 | 5 | 10 | 30 | 100 | 300 |
   |---|---|---|---|---|---|---|---|---|---|---|
   | A_γ | 0.408 | 0.844 | 1.601 | 2.169 | 2.977 | 4.591 | 6.422 | 11.02 | 20.04 | 34.67 |
   | A₃ | 3.415 | 3.930 | 5.202 | 6.162 | 7.528 | 10.25 | 13.33 | 21.04 | 36.10 | 60.49 |
   | S₃ | 3.502 | 3.383 | 3.362 | 3.352 | 3.345 | 3.339 | 3.336 | 3.334 | 3.332 | 3.332 |

## Details

**Jacobian (Claim 1).** Write f_j = W(·|x_j), p = Σ_k w_k f_k, s = y/μ − 1 with μ = x + λ₀
(the score), and f′ = f·s, f″ = f·(s² − y/μ²). Then
∂i(x_j)/∂w_k = −Σ_y f_j f_k/p and ∂i(x_j)/∂x_k = δ_{jk} i′(x_j) − w_k Σ_y f_j f′_k/p.
Also ∂i′(x_j)/∂w_k = −Σ_y f′_j f_k/p and
∂i′(x_j)/∂x_k = δ_{jk} i″(x_j) − w_k Σ_y f′_j f′_k/p, where
i″ = Σ f″ log(f/p) + Σ f s². The endpoints are fixed atoms; Barletta–Dytso–Shamai show that
0 and A are always support points. The output is truncated at A + λ₀ + 14√(A+λ₀+1) + 40.

**Robustness and what certifies the count.** By concavity, a dual gap of ε bounds
C − I(P_X) ≤ ε. The optimizer is unique (Shamai). Each count is then cross-checked by N_kkt,
the number of local maxima of i within 10⁻⁹ nat of C. Near a birth, a new local maximum of i
rises to the level C with i″ ≈ 0. The joint Jacobian is then nearly singular. The solver
therefore jumps over births, retrying the step at 2×, 4×, ½×, 8×, ¼× and 16× its size. It
records only peaks where the global check passes. All pairs (N, A) in Claim 1 are from
certified records.

**AWGN runs (Claims 2–3).** To reuse the solver, I parametrised the Gaussian location as
r = 2√x. The score is then s = 2(y − r)/r, with f″/f = s² − 4/r² − 4(y − r)/r³. The output is
quantised with step 0.02 on [−12, S + 12], with rows normalised. The AWGN dual gaps are
at most 5·10⁻¹⁴ bit. Eighteen AWGN records show N_kkt = N + 1. In the symmetric
configurations this is a grid artefact: two grid points placed symmetrically about the
middle atom tie, and both are flagged. The N column is the atom count of the certified
solution.

**Referee check of `2026-12-02-codex-open-entropy.md` (Claim 5).** Write
Q_p = (1−p)Pois(b) + p Pois(b+A) = Pois(b)·e^{ψ}, with ψ(y) = log(1 − p + p e^{−A+ay}) and
a = log(1 + A/b). Then D_u = u log(u/b) − u + b − E_uψ(Y) is correct. For Poisson means,
d/du E_u g = E_u Δg, so D″_u = 1/u − E_uΔ²ψ. Put z = p e^{−A+a(y+1)}/(1−p). Then
Δ²ψ = log(1 + 2z(cosh a − 1)/(1+z)²). The maximum over z > 0 is at z = 1, where the value is
log((1 + cosh a)/2) = 2 log cosh(a/2). This gives D″ ≥ γ on [b, b+A] and D″ > 0 in the
interior. The chord inequality for the convex D_u − γ(u−b)²/2 is
D_{b+x} ≤ D_b + (x/A)(D_{b+A} − D_b) − (γ/2)x(A−x), which I checked by expansion. The
mean-constraint step is also right. If the constraint is active, p* = μ/A and
D_{b+A} ≥ D_b. Together with E X ≤ μ this bounds the affine average by I(p*). The
uniqueness argument (strict convexity in the interior, strict concavity in p) is complete.
For the corollary, 2 log cosh(a/2) ≤ a²/4. With s = A/b, (1+s)log²(1+s) ≤ s² is
2t ≤ 2 sinh t at t = ½log(1+s). So (b+A)a²/4 ≤ A²/(4b) ≤ 1 when A ≤ 2√b. Claim 2 of that
attempt follows from the same display. The numerical check in Claim 6 agrees with all of
this.

## Verification

- Reproduce with `python3 code/kkt_newton_continuation.py 0 4000 0.03 out0.jsonl` and
  `... 1 2000 0.03 out1.jsonl` (resumable; I then restarted both with step 0.06). The λ₀ = 0
  run stopped at A = 424.3 and the λ₀ = 1 run at A = 411.5 (see Dead ends). Also run
  `python3 code/gaussian_comparison.py 45 g.jsonl`, which stopped at S = 32.19. Then
  `python3 code/compare_poisson_awgn.py` reads `code/data/*.jsonl` and prints Claims 1–3.
  Its output is in `code/data/compare_output.txt`.
- `python3 code/check_two_point_criterion.py` prints the Claim 6 table
  (`code/data/two_point_check_output.txt`). The b = 1000 row was dropped: the
  weight-Newton least-squares step hit a NaN there.
- The Claim 1 counts agree with the independent column-generation solver of
  `code/support_size_numerics.py` at the nearest recorded peaks to all seven λ₀ = 0 table entries and all five λ₀ = 1 entries. Both solvers were written
  by the same model, so this is a consistency check, not an independent review.

## Dead ends

- **Joint Newton through a birth.** When a new local maximum of i reaches C, the system with
  the extra atom has a nearly singular Jacobian (i″ ≈ 0 at the newborn atom). Newton then
  stalls at residual 10⁻⁸ to 10⁻⁵, even after an L-BFGS-B polish. The polish itself
  converges only to a KKT residual of about 10⁻⁸. Jumping past the birth works up to
  A ≈ 424. From the A = 424.3 record (λ₀ = 0), every step tried (+1.5%, +3%, +6%, +12%, +24%, +48%, +96%) failed.
  At +6%, the 25-atom solution leaves about ten bulk local maxima of i, at r ∈ [17, 26],
  that lie 1–3·10⁻⁸ nat above C at the same time. A 26-atom solution exists but has a
  degenerate atom. This is the "flatness" obstruction seen in the bulk: many contacts are
  nearly active together, so the bulk reorganises collectively. A homotopy in the atom
  count (inserting a pair and merging) would be needed to go further.
- **Original active-set weight Newton.** It dropped a freshly inserted atom whenever a full
  Newton step made its weight negative. The insertion loop then never terminated. I replaced
  it with Blahut–Arimoto warm-up followed by Newton with positivity-preserving backtracking.

## References

- Prior attempts: `2026-12-05-claude-opus-5-5-support-numerics.md` (table to A = 400, the
  √(A ln A) conjecture that Claim 4 challenges), `2026-12-02-codex-open-entropy.md`
  (refereed here), `2026-12-02-codex-cat.md` (Gaussian limit at bounded width and diverging
  dark current; Claim 6 is a quantitative instance of it at the first transition),
  `2026-12-02-codex-quantitative-support.md`, `2026-12-02-codex-near-capacity-grid.md`,
  `2026-12-03-codex-attack-poisson.md`, `2026-12-03-codex-scheduled.md`,
  `2026-12-04-codex-scheduled.md` (its Claim 2 profile; the bottom-edge profile in Claim 3
  matches its convergence), `2026-11-27-leonard-maceachern.md`.
- L. Barletta, A. Dytso, S. Shamai, arXiv:2401.05045 (endpoints in the support; A^{0.71}
  numerics).
- J. G. Smith, "The information capacity of amplitude- and variance-constrained scalar
  Gaussian channels," *Inform. Control* 18 (1971) (binary optimal up to amplitude ≈ 1.67;
  value recomputed here, not taken from the paper).
- AWGN support bounds: A. Dytso et al., arXiv:1901.03264 (O(A²) upper and Ω(A) lower
  bounds); Wang–Barletta–Dytso, arXiv:2512.22691 (Ω(A√log A); its v2 cites an empirical
  A^{4/3} growth from numerical work). I read only the search-result summaries of these and
  did not check their theorem statements. `2026-12-04-codex-scheduled.md` cites a 2026
  Firdaus–Barletta–Dytso paper titled as an A^{4/3} *lower bound*. I could not locate it, so
  I do not rely on it.
- Novelty check: the problem file, all prior attempts, and BDS v1 contain no comparison of
  Poisson and AWGN support sizes at matched square-root width. They also contain no
  numerical study of the two-point threshold's convergence to the AWGN value. A single web
  search (AWGN support cardinality bounds) found no such comparison.
