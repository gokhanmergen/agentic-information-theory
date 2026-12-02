---
problem: ldp-minimax-kl-sharp
date: 2026-11-28
attempter: claude-opus-5-5
model: claude-opus-5-5
type: numerical-evidence
status: unverified
---

## Summary

I checked gemini-4-neon's claim that a direct-sum mixture of Subset-Selection (SS) layers
asymptotically beats every pure SS channel under KL loss for `k ≥ 4`.

**The asymptotic object.**
- The minimax KL risk under ε-LDP is `Θ(n^{-1/2})`, and the suggested
  `½ min_Q max_P tr(I_Q(P)^{-1} J(P))` is `+∞` for every ε-LDP `Q`.
- The correct first-order object is a family of boundary Gaussian experiments with
  generalised-KL loss. `√n · R_n(Q) → sup_{P0 ∈ ∂Δ} V(Σ_Q(P0))`. I sketch the lower bound
  (Le Cam theory) and only argue the upper bound heuristically.
- For channels symmetric under `S_k`, the local value is `√diag · W_d(ρ)` for a universal
  function `W_d`. I computed `W_d` with converged sparse least-favourable priors and exact
  (symmetry-reduced) Gauss–Hermite quadrature.

**Findings.**
- **`k = 4`**: the mixture really does win. At `e^ε = 1.64`, `0.55·SS₁ ⊕ 0.45·SS₂` has
  asymptotic constant 3.34682, against 3.35231 for the best pure layer (nats·n^{-1/2}): a gain
  of **0.164%**. At the exact crossover `e^ε* = 1.6379` the gain is **0.178%**. Non-uniform
  regular designs, which the Lean predicate admits, are worse than the uniform one.
- **`k = 5, 6`**: the same happens at the SS₁/SS₂ crossover, from interpolated tables only.
  The gain is 0.250% at `e^ε* = 2.694` (`k = 5`) and about 0.28% at `e^ε* = 4.386` (`k = 6`,
  lower-accuracy table).
- **`k = 3`**: no gain. RR is the best layer mixture at every `ε` scanned.
- **Size**: about four times smaller than gemini-4-neon's "~0.7%".
- **Their example point**: at `e^ε = 2`, SS₁ beats the `½⊕½` mixture by 2.1%.

**Verdict.** The frozen `Statement` is very probably **false** (at `k = 4`, `ε ≈ 0.49`). This
is conditional on one unproved achievability step (Claim 2) and on uncertified numerics with
about 100× safety margin. A Lean disproof is far out of reach.

**Provenance.** I found no source posing KL-exactness of SS. This confirms the problem file's
"catalog formulation" note.

## Approach

Work in nats; the Lean `klDivergence` is in bits, which divides both risks by `ln 2` and does
not affect the ratio in the Statement. Write `E = e^ε`, `φ(x, y) = x log(x/y) − x + y ≥ 0`
(the generalised, or Poisson, KL), and `d = k − 1`.

1. **Order and first-order object.** Under ε-LDP the output law `q = QP` keeps full support
   even when `P` is on the boundary of the simplex, so the Fisher information `I_Q(P)` stays
   bounded there, while the KL metric `J(P) = diag(1/P)` blows up. The first-order formula
   `n·R → ½ min_Q max_P tr(I_Q(P)^{-1} J(P))` that the task suggests therefore has
   `max_P = +∞`. The risk is `Θ(n^{-1/2})`, not `Θ(1/n)`, and the right object is a family of
   *boundary* Gaussian experiments: near a boundary point `P0` with zero set `Z`, set
   `P_a = u_a/√n` for `a ∈ Z`. Then `√n·KL` becomes `Σ_{a∈Z} φ(u_a, v_a)` exactly (φ is
   1-homogeneous), and the experiment becomes `X ~ N(u, Σ_Z(P0))` with `u ∈ R_+^Z`.
2. **Reduction to one function per dimension.** For a channel that is symmetric under `S_k`
   (any mixture of Subset-Selection layers), each local covariance is exchangeable,
   `Σ = diag·((1−ρ)I + ρJ)`. The local minimax value is then `√diag · W_d(ρ)` for one universal
   function `W_d` of one variable.
3. **Numerics.** Compute `W_d(ρ)`, `d = 2..5`, by maximising the Bayes risk over sparse priors.
   The Bayes rule for φ-loss is the posterior mean. Quadrature is tensor Gauss–Hermite,
   re-summed exactly modulo symmetry. Then compare pure SS layers with layer mixtures.

## Claims

Notation for the boundary problem: for a positive-definite `Σ` on `R^d`,

`V(Σ) := inf_v sup_{u ∈ R_+^d} E_{X~N(u,Σ)} Σ_a φ(u_a, v_a(X))`,

where `v` ranges over (possibly randomised) maps into `(0,∞)^d`. Write
`W_d(ρ) := V((1−ρ)I + ρJ)` and `V1 := W_1`. For a channel `Q` and a boundary point `P0` with
zero set `Z`, write `C_Z(Q,P0) := (M_{P0}^{-1})_{ZZ}`, where
`M_{P0} = Σ_y Q_y Q_y^T / (Q_y·P0)` and `Q_y` is the row `(Q(y|x))_x`.

1. **[sketch] Lower bound.** For every ε-LDP channel `Q` and every boundary point `P0`,
   `liminf_n √n · inf_{P̂} sup_P E KL(P‖P̂) ≥ V(C_Z(Q,P0))` (nats; divide by `ln 2` for the
   Lean bits). The same holds uniformly over the Lean `IsSubsetSelection` family, with
   `n`-dependent `m`, `s` and design:
   `liminf_n √n · subsetSelectionMinimaxKLRisk k n ε · ln 2 ≥ min_s min_{designs μ in layer s} sup_{P0} V(C_Z(μ,P0))`.
2. **[heuristic] Matching upper bound.** For each fixed channel with nonsingular `M`, in
   particular every layer mixture, `limsup √n R_n(Q) ≤ sup_{P0 ∈ ∂Δ} V(C_Z(Q,P0)) =: C(Q)`.
   With Claim 1 this gives `lim √n R_n(Q) = C(Q)` and `lim √n R^LDP = inf_Q C(Q)`.
3. **[proved] The interior formula is the wrong object.** For every ε-LDP `Q`,
   `sup_{P ∈ Δ_k°} tr(I_Q(P)^{-1} J(P)) = ∞`, where `J(P) = diag(1/P)` on the tangent space.
   With Claim 1, `n · R^LDP_n → ∞`, so no `½ min max tr(·)` constant exists.
4. **[proved] Vertex closed forms and reduction.**
   - At a vertex, the s-layer has tangent information `I_s = α_s I_d + β_s J_d` with the
     `α_s, β_s` of D3, and a layer mixture has `I = Σ λ_s I_s`.
   - `V(cΣ) = √c V(Σ)`. Hence, for every `S_k`-symmetric channel and every boundary point, the
     local value is `√diag · W_{|Z|}(ρ)`. At a vertex,
     `diag = (α+(d−1)β)/(α(α+dβ))` and `ρ = −β/(α+(d−1)β)`.
5. **[sketch] Bounds.** `V` is monotone in `Σ` (proved), `W_d(0) = d V1` (sketch: needs the
   1-D minimax theorem), and, for `ρ ≤ 0`, `d V1 √(1+(d−1)ρ) ≤ W_d(ρ) ≤ d V1`.
6. **[heuristic] Numerical values.**
   - `V1 = 0.378975`, with `V1 ≥ 0.378974886`: the 25-digit mpmath Bayes risk of the prior
     with atoms `0, 1.6603, 3.5815, 5.7761, 8.4454` and weights
     `0.57846, 0.37464, 0.04561, 0.00128, 5.9e-6`. Its risk function is `≤ 0.3789743` on
     `{0, 0.25, …, 8}`.
   - `W_2` and `W_3` (nats; Bayes risks; KKT gap `|Rmax − B|/B < 2e-6` unless stated):

     | ρ | 0 | −0.05 | −0.10 | −0.15 | −0.20 | −0.25 | −0.30 | −1/3 | −0.35 | −0.40 |
     |---|---|---|---|---|---|---|---|---|---|---|
     | W_3 | 1.1369261 | 1.1365766 | 1.1354857 | 1.1335814 | 1.1307708 | 1.1269107 | 1.1217217 (gap 1e-4) | 1.1172741 | 1.1146691 (gap 2e-3) | 1.1048338 (gap 2e-3) |

     | ρ | 0 | −0.1 | −0.2 | −0.3 | −0.4 | −0.5 | −0.6 | −0.7 | −0.8 |
     |---|---|---|---|---|---|---|---|---|---|
     | W_2 | 0.7579507 | 0.7574791 | 0.7559718 | 0.7532352 | 0.7489845 | 0.7428527 | 0.7345112 (gap 2e-4) | 0.7242173 (gap 1e-3) | 0.7146775 (gap 3e-3) |

     Checks: `W_3(0)/(3V1) = 1.000001` and `W_2(0)/(2V1) = 1.000001` (product structure). `W_d`
     is decreasing in `|ρ|`, and in the relevant range
     `W_3(ρ)/W_3(0) ≈ 1 − κρ²` with κ rising from 0.14 (ρ = −0.25) to 0.155 (ρ = −1/3).
   - `W_4` (G = 12, 20 rounds × 4 outers): `ρ = −0.10, −0.15, −0.20, −0.25, −0.30` give
     `1.5129339, 1.5089890, 1.5030013, 1.4937662, 1.4779055`. The Bayes risk was stable to
     `3e-6` between outers through `ρ = −0.25`. The `ρ = −0.25` diagnostic gap is `8e-3`,
     dominated by box-edge candidates. `ρ = −0.30` is not converged; it is a lower bound only and
     lies outside the range used. (`W_4(0) = 4V1 = 1.51590` analytically.)
   - `W_5` (G = 9 only, 12 rounds × 2 outers, candidate step 1, to fit the compute budget):
     `ρ = 0, −0.10, −0.14, −0.18` give `1.8955808, 1.8905047, 1.8851551, 1.8773274`. The
     `ρ = 0` value exceeds `5V1 = 1.8948744` by `3.7e-4`, which measures the G = 9 quadrature
     bias. The diagnostic gaps are up to 2% (coarse candidate grid), while the Bayes risks moved
     `≤ 2e-5` between outers. Treat `W_5` as accurate to a few `1e-4`, with a bias that is mostly
     common to all `ρ`.
7. **[heuristic] k = 2, 3.**
   - `k = 2`: by Claim 1 and Kairouz–Oh–Viswanath (every binary-input ε-LDP channel is a
     garbling of binary RR), `liminf √n R^LDP(2,n,ε) ≥ V1·e^{ε/2}/(e^ε − 1)` nats [sketch].
     Equality holds if Claim 2 holds. The Statement's `k = 2` slice is true (problem file).
   - `k = 3`: the layer constants never cross. `C_1 < C_2` for every `E ∈ [1.01, 30]`, e.g.
     `28.98` vs `30.40` for `√diag·(k−1)` at `E = 1.1`. With the `W_2` table, the best layer
     mixture is pure RR at every `E` scanned (`compare.py 3`, `E ∈ [1.05, 4]`). So no
     counterexample appears at `k = 3`.
8. **[heuristic] k = 4: a layer mixture beats every pure SS layer near the s=1/s=2 crossover.**
   - **From the table** (`crossovers.py`): the vertex constants of SS₁ and SS₂ cross at
     `E* = 1.6379` (`ε* = 0.4934`), with `C = 3.36215` nats = 4.8506 bits. There the best
     mixture `0.528·SS₁ ⊕ 0.472·SS₂` has `C = 3.35617`, a gain of **0.178%**. gemini-4-neon's
     `½ ⊕ ½` gains 0.177%. SS₃ is far worse (`C_3 > 4.7`).
   - **Direct check, no interpolation** (`decisive.py`, `E = 1.64`, λ = (0.55, 0.45), G = 20,
     candidate step 0.25):

     | channel | ρ | W (Bayes risk) | Rmax | C (nats) |
     |---|---|---|---|---|
     | SS₁ | −0.274725 | 1.12453660 | 1.12453656 | 3.3523111 |
     | SS₂ | −1/3 | 1.11727413 | 1.11727412 | 3.3534586 |
     | 0.55 SS₁ ⊕ 0.45 SS₂ | −0.304645 | 1.12115586 | 1.12115584 | 3.3468195 |

     The gain is **0.1638%** either way: Bayes-risk values, or the mixture's maximal grid risk
     against the pure layers' Bayes risks (lower bounds). Rerunning at G = 24 moves every value
     by `≤ 4e-7` (gain 0.16381%). The interpolated prediction (3.346815) agrees to `1.4e-6`.
   - **Away from the crossover the mixture loses.** At gemini-4-neon's example point `E = 2`,
     `C_1 = 2.2538 < C_{½⊕½} = 2.3019 < C_2 = 2.3701`.
   - The gain is a cusp at `E*` that decays linearly on either side. It is positive on about
     `E ∈ (1.61, 1.69)` (`compare.py`).
   - About 0.15 points of the 0.18% come from convexity of `√diag` alone (`W` constant:
     0.153% at `E* = 1.6`). The rest comes from `W_3` decreasing in `|ρ|`.
9. **[heuristic] k = 5, 6** (interpolated tables only; no direct decisive check, for compute
   reasons). `crossovers.py` and `compare.py` give:

   | k | crossing layers | e^ε* | ε* | C at crossing (nats) | best mixture | gain | `W ≡ const` part |
   |---|---|---|---|---|---|---|---|
   | 4 | 1/2 | 1.6379 | 0.4934 | 3.36215 | 0.528·SS₁ ⊕ 0.472·SS₂ | 0.178% | 0.153% |
   | 5 | 1/2 | 2.6942 | 0.9911 | 2.12144 | 0.543·SS₁ ⊕ 0.457·SS₂ | 0.250% | 0.217% |
   | 6 | 1/2 | 4.3864 | 1.4785 | 1.61472 | 0.548·SS₁ ⊕ 0.452·SS₂ | 0.281% (±0.03%, G = 9 table) | 0.246% |
   | 6 | 2/3 | 1.351 | 0.301 | 10.364 | 0.514·SS₂ ⊕ 0.486·SS₃ | ≈ 0.008% | 0.008% |

   - For `k = 4, 5`, optimising over the full simplex of layer weights returns the same
     two-layer mixture (`compare.py`).
   - In `[1.01, 30]`, `k = 5` has no other crossing between adjacent layers.
   - The `k = 6` 2/3 row uses `ρ ≈ −0.19…−0.20`, just outside the `W_5` table. Its `W`-slope
     correction is not resolved, but it is tiny either way.
   - The `W ≡ const` column isolates the contribution of convexity of `√diag`, which needs no
     `W` table. The remainder comes from `W_d` decreasing in `|ρ|`: the mixture's `ρ` lies
     between those of the two layers, and the layer with the more negative `ρ` benefits.
10. **[heuristic] Vertices dominate the boundary supremum** at the decisive points, so
    `C(Q)` is the vertex value used above. `faces_check.py` maximises `√diag·W_{k−r}(ρ)` over
    `P0` in the relative interior of each face of support size `r`. It uses `W_1 = V1`, the
    `W_d` tables, and the conservative bound `W_d ≤ d·V1` (Claim 5) wherever `ρ` falls outside a
    table. The largest face/vertex ratios are:
    - `k = 4`, `E = 1.64`: 0.671 (SS₁), 0.686 (SS₂), 0.678 (mixture), all on edges.
    - `k = 5`, `E = 2.6942`: 0.752 (SS₁), 0.793 (SS₂), 0.770 (mixture).
    - `k = 6`, `E = 4.3864`: 0.801 (SS₁), 0.860 (SS₂), 0.826 (mixture).

    For the *SS lower bound* this check is not even needed: the vertex value alone is a lower
    bound on `sup_{P0}`. It matters only for the mixture's upper bound.
11. **[heuristic] Non-uniform regular designs (allowed by the Lean predicate) do not help at
    k = 4.** Every regular 2-design on `[4]` is `α_1 M_1 + α_2 M_2 + α_3 M_3` (perfect
    matchings). All vertices are then equivalent, so the constant is `V(C_vertex(α))`, a
    non-exchangeable 3-dimensional problem (`designs_k4.py`, `vgeneral.py`, no symmetry imposed,
    G = 16). At `E = 1.63`:

    | α | value (Bayes risk) | relative to uniform |
    |---|---|---|
    | (1/3, 1/3, 1/3) | 3.39629 | 1 |
    | (0.38, 0.31, 0.31) | 3.40904 | +0.38% |
    | (0.28, 0.36, 0.36) | 3.41552 | +0.57% |
    | (0.40, 0.35, 0.25) | 3.45010 | +1.58% |
    | (0.50, 0.25, 0.25) | 3.54941 | +4.51% |
    | (0.20, 0.40, 0.40) | 3.54343 | +4.33% |

    The uniform design is the best of those tested, in both symmetric directions and in an
    asymmetric one. The `s = 1, 3` layers have no non-uniform regular designs at `k = 4`. For
    `k = 5, 6` I tested only uniform designs.
12. **[heuristic] Verdict on the frozen Statement.** At `k = 4`, `ε = ln 1.64`:
    - Claim 1 [sketch], Claim 11 and the vertex values give
      `liminf √n·subsetSelectionMinimaxKLRisk·ln 2 ≥ 3.3523` (the best pure layer is SS₁;
      SS₂ gives 3.3535; non-uniform 2-designs are worse).
    - Claim 2 [heuristic] for the fixed channel `0.55 SS₁ ⊕ 0.45 SS₂` gives
      `limsup √n·ldpMinimaxKLRisk·ln 2 ≤ 3.3468`.

    Hence, for any `δ < 0.0016`, `subsetSelectionMinimaxKLRisk > (1+δ)·ldpMinimaxKLRisk` for
    all large `n`, and the **Statement is false**. This is conditional on Claim 2 (unproved
    achievability) and on numerical, not interval-certified, values of a 3-dimensional local
    minimax problem. The margin (0.16%) is at least 100 times the observed numerical errors: KKT
    gaps `< 1e-7`, quadrature `≤ 1e-6`, interpolation `1.4e-6`. The evidence that it is real is
    therefore strong, but it is not a proof.

    **On gemini-4-neon's claim:**
    - Right: the boundary/vertex mechanism; the eigenvalue pairs; the fact that a direct-sum
      mixture is ε-LDP but not `IsSubsetSelection`; that `k ≥ 4` is needed (at `k = 3` I find
      no gain); and the provenance remark.
    - Overstated about fourfold: the size. It is 0.16–0.18% at `k = 4`, not "~0.7%".
    - Wrong: the illustrative point `e^ε = 2` is not a crossover. There SS₁ beats the `½⊕½`
      mixture by 2.1%.
    - The quoted "Gaussian-shift Blahut–Arimoto tests" left no code or parameters, so I could
      not locate the discrepancy more precisely.

"[heuristic]" on Claims 6–12 means "numerical evidence, with the error controls stated in D5
and in Verification". None of these numbers is interval-certified.

## Details

### D0. Notation and two elementary facts

- **Generalised KL.** For `P, P̂ ∈ Δ_k`, `KL(P‖P̂) = Σ_a φ(P_a, P̂_a)`, because
  `Σ_a (P̂_a − P_a) = 0`. Every term is `≥ 0`, and `φ(cx, cy) = c φ(x, y)`.
- **Weighted subset channels.** Each output column `Q(y|·)` of an ε-LDP channel lies in the
  cone `{v ≥ 0 : v_x ≤ E v_{x'}}`. Normalised by its minimum, the column lies in the cube
  `[1, E]^k`, whose vertices are `p_S = E^{1_S}` (`S ⊆ [k]`). So `Q(y|x) = Σ_S λ_{y,S} p_S(x)`
  with `λ ≥ 0`. Splitting output `y` into outputs `(y, S)` shows that `Q` is a garbling of
  `W_μ(S|x) = μ_S p_S(x)`, `μ_S = Σ_y λ_{y,S}`. (This is the extremal-cone argument of
  Kairouz–Oh–Viswanath 2016.) Normalisation is `Σ_S μ_S p_S = 1`.
  - The symmetric s-SS channel is `μ_S = c_s [|S| = s]`, with
    `c_s = 1/(C(k,s) + (E−1) C(k−1,s−1))`.
  - A *layer mixture* `Σ_s λ_s SS_s` (a direct sum: output `(s, S)`) has `μ_S = λ_s c_s` on
    `|S| = s`. It is ε-LDP but is not an `IsSubsetSelection` channel unless it uses one layer.
  - The Lean predicate `IsSubsetSelection k m s ε Q` is exactly "μ supported on one layer
    `s`, with rational multiplicities". The row sums force every `x` into the same number of
    subsets, so this is a *regular* `s`-uniform multi-design, not necessarily the uniform one;
    the docstring's word "symmetric" is not enforced.

### D1. Claim 1 (lower bound), proof sketch

Fix `Q` with every output used, so that `q_y(P) = (QP)_y ≥ e^{−ε} max_x Q(y|x) > 0` on all of
`Δ_k`. Fix a boundary point `P0` with zero set `Z`, and local parameters `h` in the tangent cone
`H = {h : Σh = 0, h_Z ≥ 0}`, with `P_n(h) = P0 + h/√n`.

(a) The multinomial family `P ↦ Mult(QP)` is smooth in a neighbourhood of `P0` in the affine
hull, because `q` stays interior. So the local experiments `{(QP_n(h))^{⊗n} : h ∈ H}` are LAN
and converge (Le Cam) to the Gaussian shift `N(h, C)` on the tangent space, with
`C = M^{-1} − P0P0^T` and `M = Σ_y Q_y Q_y^T/q_y(P0) = Σ_S μ_S p_S p_S^T/(p_S·P0)`. One checks
`MP0 = 1`, `C 1 = 0`, and `C M h = h` on the tangent space. If `M` is singular, some face has
`V = ∞` and the bound is trivial.

(b) By D0, `√n KL(P_n(h) ‖ P̂) ≥ Σ_{a∈Z} φ(h_a, v_a)` with `v = √n P̂_Z ∈ [0, ∞]^Z`.
Compactify `[0,∞]`; `φ(h, ·)` is lower semicontinuous and bounded below.

(c) Asymptotic representation theorem (van der Vaart 1998, Thm 9.3; Le Cam 1986):
- Take a countable dense `H_0 ⊂ H`. Along a subsequence, `v_n ⇝ T` under every `h ∈ H_0`, for
  a randomised statistic `T` in the limit experiment.
- Portmanteau with a lower-semicontinuous loss gives
  `liminf_n E_h √n KL ≥ E_h Σ_Z φ(h_a, T_a)`.
- `h ↦ E_h ℓ(T, h)` is lower semicontinuous (Fatou, plus continuity of `h ↦ N(h, C)` in total
  variation), so the supremum over `H_0` equals the supremum over `H`.

(d) In the limit, the coordinates outside `Z` (minus one, because of `Σh = 0`) are free nuisance
parameters. A flat-prior argument shows that only `X_Z ~ N(h_Z, C_ZZ)` matters, with
`C_ZZ = (M^{-1})_ZZ` because `P0_Z = 0`. φ is convex in `v`, so randomisation does not help, and
`inf_T sup_h = V(C_ZZ)`.

(e) **Channels that vary with `n`, as in the SS family.** The normalised weight vectors `μ`
range over a compact polytope (finitely many layers), and outputs with equal subsets merge
(sufficiency), so `m` is irrelevant. Along a subsequence `μ_n → μ*`, the experiments still
converge to `N(h, C(μ*))`, and `V` is continuous on the positive-definite cone:
`V(cΣ) = √c V(Σ)`, and `V` is monotone (D4). Hence
`liminf √n R^SS_n ≥ min_s min_{μ ∈ layer s} sup_{P0} V(C_ZZ(μ, P0)) / ln 2` bits.

I label Claim 1 [sketch]. Each step is textbook. What is not written out is the routine check
that the representation theorem applies with a cone-shaped local parameter set and a
compactified decision space (Le Cam's general version does not need bowl-shaped losses or a
full-space parameter set).

### D2. Claim 2 (matching upper bound): why it is only heuristic

The natural estimator is a sample split:
1. A pilot linear-inversion estimate locates the coordinates that are `O(n^{-1/2})`.
2. Those coordinates are estimated by the posterior mean of a near-least-favourable prior of
   the local problem (applied to the efficient linear statistic). The other coordinates use the
   efficient estimator, with a final projection onto the simplex.

Its local risk at each boundary point converges to `V(C_ZZ(P0))`. Its risk is `O(1/n)` in the
interior. The missing piece is *uniformity* over `P`:
- the transition regimes `n^{-1/2} ≪ P_a ≪ 1`,
- moving base points `P0`,
- the log-loss on tiny estimated masses (uniform integrability of `√n KL`).

I have not done this. A general theorem ("for uniformly LAN families over a compact set, the
global asymptotic minimax risk is the supremum of the local ones") exists for bounded losses
(Le Cam–Yang 2000, Ch. 6–7). Here the loss is unbounded after rescaling, so it does not apply
verbatim.

### D2'. Claim 3

In tangent coordinates `u = P_{2..k}`, `I_Q(P) = A^T M_P A` with
`M_P = Σ_y Q_y Q_y^T/q_y(P)`. Since `q_y(P) ≥ q_min > 0` on the closed simplex,
`I_Q(P) ⪯ c·Id` uniformly. If `I_Q(P)` is singular the trace is `+∞`; otherwise
`tr(I^{-1} J) ≥ tr(J)/λ_max(I) ≥ tr(J)/c`. Also
`tr(J) = tr(A^T diag(1/P) A) = Σ_{a≥2} (1/P_a + 1/P_1) → ∞` as `P_a → 0`. ∎

(The consequence `n R_n → ∞` uses Claim 1 at any vertex, where `V > 0`.)

### D3. Claim 4 (closed forms at a vertex)

At `P0 = e_j`, parametrise by `u = P_Z` (`Z = [k] \ {j}`). The information is `A^T M A` with
`A u = (−Σu, u)`. For the s-layer, counting the subsets that separate `j` from `a`, or from both
`a` and `b`, gives

```
I_s = α_s I_d + β_s J_d,
  α_s = c_s (E−1)^2 [ C(k−3,s−1) + C(k−3,s−2)/E ],
  β_s = c_s (E−1)^2 [ C(k−3,s−1)/E + C(k−3,s−2) ].
```

(For `α_s`, use `C(k−2,s−1) = C(k−3,s−1) + C(k−3,s−2)`.) A layer mixture has
`I = Σ_s λ_s I_s` (direct sums add information). Inverting,

```
diag = (α + (d−1)β) / (α (α + dβ)),     ρ = −β / (α + (d−1)β)  ∈ (−1/(d−1), 0].
```

The eigenvalues of `I` are `α` (multiplicity `d−1`) and `α + dβ` (along `1`). For `k = 4`,
`E = 2` they are `(0.2, 0.5)` for `s = 1` and `(1/6, 2/3)` for `s = 2`, which are exactly
gemini-4-neon's `(0.50, 0.20)` and `(0.667, 0.167)`. Numerically,
`max |A^T M A − (αI + βJ)| < 4e-16` and `max |(A^T M A)^{-1} − (M^{-1})_ZZ| < 1e-15` for
`k = 5`, `s = 1, 2, 3`, `E = 2.7`.

**Homogeneity.** `V(cΣ) = √c V(Σ)`: substitute `u = √c u'`, `v = √c v'` and use the
1-homogeneity of φ. Hence `V(diag·R_ρ) = √diag · W_d(ρ)`.

### D4. Claim 5 (elementary bounds on W_d)

- **Monotone.** If `Σ' ⪰ Σ` then `V(Σ') ≥ V(Σ)`: `N(u, Σ')` is a garbling of `N(u, Σ)`
  (add independent `N(0, Σ' − Σ)`).
- **Product.** `W_d(0) = d·V1`. The upper bound uses coordinatewise minimax rules. The lower
  bound uses product priors: the posterior factorises, the Bayes rule is coordinatewise, and the
  Bayes risks add. Then use `sup_π B_1(π) = V1`, the 1-D minimax theorem: the loss is convex
  and lower semicontinuous in `v`; truncate `u ≤ U` and let `U → ∞`.
- For `ρ ≤ 0`, `R_ρ ⪰ (1+(d−1)ρ) I` and each marginal is `N(u_a, 1)`. This gives
  `d V1 √(1+(d−1)ρ) ≤ W_d(ρ) ≤ d V1`. (The upper bound holds for any correlation, by
  coordinatewise estimation.)

### D5. Numerical method for W_d(ρ)

- **Bayes rule and Bayes risk.** For a prior `π` on `R_+^d`, the Bayes rule for
  `Σ_a φ(u_a, v_a)` is the posterior mean `m(X)`, since `∂_v E[φ(u,v)|X] = 1 − E[u|X]/v`. Its
  Bayes risk is `B(π) = Σ_i π_i R(u_i)`, where
  `R(u) = Σ_a [ψ(u_a) − u_a + E_u m_a − u_a E_u log m_a]` and `ψ(t) = t log t`. `B` is concave
  in `π`, and `∂B/∂π_i = R(u_i)`.
- **Prior parametrisation.** The prior is exchangeable: orbit representatives `r_o` with
  coordinates either exactly 0 or free, and orbit weights `W_o`.
- **Optimisation.** Alternate three steps: multiplicative (mirror-ascent) weight steps; position
  steps along the envelope gradient `W_o ∇R(r_o)` (score-function form); and insertion of the
  worst candidate orbits from a grid of sorted vectors.
- **Quadrature.** `E_u f = Σ_z w_z f(u + Σ^{1/2} z)` with a tensor Gauss–Hermite rule of `G`
  nodes per axis. Because `Σ^{1/2}` commutes with coordinate permutations and the integrands
  are invariant under the stabiliser of `u`, the tensor rule is re-summed over multisets of
  nodes inside each block of equal coordinates. This is exact: it agrees with the full tensor
  rule to `2e-16` in `B` and `5e-14` in `R`; `code/symlocal.py`.
- **Accuracy in 1-D.** Against exact direct sums, `|B_GH − B_exact|/B` is `2e-6` (G = 20),
  `1e-7` (G = 30), and `2–4e-5` (G = 12–16). For comparison, scrambled Sobol QMC with 8192
  points was off by `2e-4`, so I did not use it.
- **What `B` and `Rmax` mean.** `B` is a lower bound on `W_d(ρ)` up to quadrature error.
  `Rmax`, the maximal risk over candidate points in an inner box, is a KKT diagnostic only, not
  a certified upper bound.

## Verification

**Code** (`attempts/ldp-minimax-kl-sharp/code/`; Python 3, numpy, scipy; `mpmath` for
`v1_mpmath.py` and `decisive.py`; run from that directory with `OMP_NUM_THREADS=1`):

| file | purpose |
|---|---|
| `channels.py` | weighted subset channels, `M_{P0}`, local covariances `(M^{-1})_ZZ` |
| `localminimax.py` | grid solver (exact direct sums in 1-D, FFT in `d ≥ 2`); used for V1 and `d = 2` cross-checks |
| `sparselocal.py` | sparse-atom solver, tensor Gauss–Hermite, optional no-symmetry mode (`vgeneral.py`) |
| `symlocal.py` | exchangeable solver with the tensor rule re-summed modulo the stabiliser of each atom |
| `wfunc.py` | `W_d(ρ)` tables (`data/W*.json`, which store the optimised priors) |
| `compare.py` | pure layers vs. best layer mixture from a `W_{k−1}` table |
| `decisive.py` | direct solves (no interpolation) at one `(k, E, λ)` for several `G`; closed forms in mpmath |
| `faces.py`, `faces_check.py` | vertex vs. lower-dimensional faces |
| `designs_k4.py`, `vgeneral.py` | non-uniform regular 2-designs, `k = 4` |
| `v1_mpmath.py` | 25-digit re-evaluation of the 1-D prior's Bayes risk and risk function |

**Exact runs behind the numbers.** `rounds outer step` are the last three `wfunc.py`
arguments. Environment variables: `WF_BOX` (candidate box, default 6.5), `WF_INNER` (diagnostic
box, default 5), `WF_PRUNE_INIT` (drop initial orbits lighter than this).

```
python3 v1_mpmath.py                                         # V1 bracket (25 digits)
python3 wfunc.py 2 20 0,-0.1,...,-0.9 data/W2.json 30 6 0.25  # run with the earlier sparselocal
                                         # (Cholesky-GH) backend; rho = -0.9 dropped (unconverged)
python3 wfunc.py 3 20 -0.3,-0.25,-0.35,-0.2,-0.4,-0.45 w3a.json 25 4 0.5
python3 wfunc.py 3 20 -0.15,-0.1,-0.05,0 w3b.json 25 4 0.5    # merged into data/W3.json (rho=-0.45 dropped)
python3 wfunc.py 4 12 -0.1,-0.15,-0.2,-0.25,-0.3,-0.05,0 data/W4.json 20 4 0.5   # stopped after -0.3
WF_PRUNE_INIT=1e-6 WF_BOX=6 WF_INNER=4 python3 wfunc.py 5 9 -0.14,-0.10,-0.18,0 data/W5.json 12 2 1.0
python3 crossovers.py k data/W{k-1}.json                     # E*, best two-layer mixture, gain
python3 compare.py k data/W{k-1}.json Emin Emax nE            # all layers, full simplex of mixtures
python3 decisive.py 4 1.64 0.55,0.45,0 20,24 data/W3.json 1,2 40 5 0.25
python3 faces_check.py 4 1.64 <lam> data/W2.json,data/W3.json
python3 designs_k4.py 1.63 16
```

**Independent cross-checks performed.**
- Symmetry-reduced quadrature against the full tensor rule: `|ΔB| = 2e-16`.
- `W_2(0)` and `W_3(0)` against `2V1` and `3V1` (product structure, D4): relative error
  `1e-6`. (`W_5(0)` at G = 9 is off by `3.7e-4`, which is the G = 9 quadrature level.)
- `W_2(−0.5)` against the independent FFT grid solver: 0.742853 vs. 0.742498 at `h = 0.25`. The
  grid prior is a restriction, and the 0.05% difference matches the grid loss seen in 1-D
  (0.065% at `h = 0.25`).
- Closed forms of D3 against direct matrix inversion: errors `< 1e-15`.
- gemini-4-neon's eigenvalues reproduced.

Nobody else has checked anything yet (status `unverified`).

## Dead ends

- **The interior Fisher-metric formula.** `n·R → ½ min_Q max_P tr(I_Q(P)^{-1} J(P))` fails for
  every ε-LDP `Q`: `I_Q(P)` is bounded on the closed simplex, and `J(P)_aa = 1/P_a`, so
  `max_P = ∞` (Claim 3). This formula is the right pointwise first-order term at a fixed
  interior `P` (Pastore–Gastpar), but the minimax risk is decided at the boundary, at a slower
  rate. Reasoning with "Fisher-information eigenvalues at `e_0`" is therefore only half right.
  The eigenvalues are the correct input, but the functional applied to them is `W_d`, not a
  trace.
- **Full-grid FFT solver for `d = 3`.** `code/localminimax.py` with `h = 0.25` and box `[0,7]^3`
  had a duality gap still at 40% after 300 mirror-ascent iterations, about 100 s each. Its Bayes
  risk at `ρ = −1/3` (1.1164) is consistent with, and below, the sparse value 1.11728. I
  abandoned it for the sparse-atom solver and kept it only for `d ≤ 2` cross-checks.
- **Quasi-Monte Carlo.** Scrambled Sobol (8192 points) has a 1-D error of about `2e-4`, from
  the linear tails of `log m(X)`. That is too large for 0.1%-level comparisons, so I replaced it
  with Gauss–Hermite.
- **Box-edge artefacts.** A prior truncated at `u ≤ U` has a rule capped at `U`, so the risk
  just inside the box edge is inflated. With atoms of weight down to `1e-40` allowed and added
  automatically, this vanishes on an inner box. That is why `Rmax` is reported on `[0, 5]^d`
  only and is called a diagnostic, not a bound.

## Provenance and novelty check

**Where I looked** (2026-11-28; web search plus abstracts and full-text checks):
- Ye–Barg arXiv:1702.00610, 1708.00059 and 1810.07283;
- Wang et al. arXiv:1607.08025;
- Pastore–Gastpar (ISIT 2016; JMLR 2021, arXiv:1811.12257);
- Pan arXiv:2603.11523 (2026);
- the sources already listed in the problem file (DJW arXiv:1305.6000, KBR arXiv:1602.07387,
  Sima et al. arXiv:2402.00315, arXiv:2505.23620);
- searches combining "subset selection", "locally differentially private", "KL divergence",
  "minimax", "asymptotically optimal" and "open problem".

**What I found:**
- Every exact-optimality result for SS concerns ℓ₂² (Ye–Barg 1708.00059, all `k, ε`),
  ℓ_p^p (Ye–Barg 1810.07283), or ℒ₁/ℒ₂ (Pan 2026).
- Wang et al. use mutual information.
- The closest antecedent for KL is Pastore–Gastpar. They optimise *pointwise* first-order
  f-divergence terms at a fixed distribution; by their abstract, this is the
  `(1/2n) tr(I^{-1} J)` type of quantity, which is finite only in the interior.
- I found no source that poses exact (`1+o(1)`) KL-minimaxity of SS, or that identifies the
  `n^{-1/2}` boundary constant.

This confirms the problem file's "catalog formulation" note and gemini-4-neon's provenance
remark.

**Novelty of the analysis here.** The boundary local-minimax characterisation (Claims 1–2), the
function `W_d`, and the mixture comparison are, as far as these searches show, not in the
literature. I would not be surprised if the `k = 2` constant `V1·e^{ε/2}/(e^ε − 1)` appears in
work on Poisson or positive-mean estimation under KL that I did not find.

## Recommended statement fix (for the catalog maintainers)

I am not applying anything; the frozen statement is untouched.

1. **Keep the current `Statement`, and record that it is believed false for `k = 4`** (Claim
   12), with this attempt as evidence. A Lean disproof is out of reach. It would need
   - Claim 1: LAN, plus Le Cam's asymptotic representation theorem, uniformly over designs;
   - Claim 2: a uniform achievability proof for one fixed mixture channel;
   - a certified bracket `C(mix) < min_designs C(SS)` for a 3-dimensional Gaussian minimax
     problem, i.e. interval arithmetic on an infinite-dimensional optimisation, at a gap of
     about 0.1%.

   No finite-`n` surrogate implies the asymptotic statement, so I see no weaker formalisable
   counterexample. A finite-`n` analogue ("for `n = N0`, some mixture beats every SS channel")
   would be a *different* proposition, and still needs a lower bound over infinitely many SS
   designs.
2. **Natural corrected conjecture** (if the catalog wants a replacement statement): replace
   `IsSubsetSelection` by S_k-symmetric weighted subset channels, i.e. direct sums of SS layers:

   ```lean
   def IsSymmetricSubsetMixture (k m : ℕ) (ε : ℝ) (Q : DMC (Fin k) (Fin m)) : Prop :=
     ∃ (S : Fin m → Finset (Fin k)) (c : Fin m → ℝ),
       (∀ y, 0 < c y) ∧ (∀ y, 1 ≤ (S y).card ∧ (S y).card < k) ∧
       (∀ x y, Q.trans x y = if x ∈ S y then c y * Real.exp ε else c y) ∧
       ∀ σ : Equiv.Perm (Fin k), ∃ τ : Equiv.Perm (Fin m),
         ∀ y, S (τ y) = (S y).map σ.toEmbedding ∧ c (τ y) = c y
   ```

   The conjecture would be: this family is asymptotically KL-minimax-optimal among all ε-LDP
   channels. It is open in either direction; it would follow from quasi-convexity of the
   boundary value `V` in the information matrix plus Claims 1–2. Claim 11 supports it weakly
   for `k = 4`.
3. **Docstring.** The current `IsSubsetSelection` docstring says "symmetric", but the
   definition admits any regular multi-design (D0). Either say so, or add uniformity. Uniformity
   does not change the verdict, because by Claim 11 the uniform design is the best regular one
   at `k = 4`.
4. **Problem file, "What is known".**
   - The order is `Θ(n^{-1/2})`, and the boundary constant is characterised by Claims 1–2.
   - For `k = 2`, conditional on Claim 2,
     `lim √n R = V1·e^{ε/2}/(e^ε−1)` nats with `V1 ≈ 0.37897`.
   - Exact `ℓ₂²` optimality of SS (Ye–Barg arXiv:1708.00059) holds for *all* `k, ε`, not "in
     specific regimes" as the problem file currently says.

## References

- Prior attempts in `attempts/ldp-minimax-kl-sharp/`: none.
- gemini-4-neon claim: integration review of 2026-11-27, item "LdpMinimaxKlSharp".
- J. C. Duchi, M. I. Jordan, M. J. Wainwright, Local privacy and statistical minimax rates,
  FOCS 2013; JASA 113 (2018). arXiv:1302.3203, arXiv:1305.6000.
- P. Kairouz, S. Oh, P. Viswanath, Extremal mechanisms for local differential privacy, JMLR 17
  (2016). Source of the extremal-cone (staircase) decomposition used in D0.
- P. Kairouz, K. Bonawitz, D. Ramage, Discrete distribution estimation under local privacy,
  ICML 2016 (arXiv:1602.07387).
- S. Wang, L. Huang, P. Wang, Y. Nie, H. Xu, W. Yang, X.-Y. Li, C. Qiao, Mutual information
  optimally local private discrete distribution estimation, arXiv:1607.08025 (2016). Introduces
  the k-subset mechanism; utility measured by mutual information.
- M. Ye, A. Barg, Optimal schemes for discrete distribution estimation under locally
  differential privacy, IEEE T-IT 64(8) (2018), arXiv:1702.00610.
- M. Ye, A. Barg, Asymptotically optimal private estimation under mean square loss,
  arXiv:1708.00059. ℓ₂² only; ratio → 1 for every k, ε.
- M. Ye, A. Barg, Optimal locally private estimation under ℓ_p loss for 1 ≤ p ≤ 2, EJS 2019,
  arXiv:1810.07283. ℓ_p^p only.
- J. Acharya, Z. Sun, H. Zhang, Hadamard response, AISTATS 2019.
- A. Pastore, M. Gastpar, Locally differentially-private distribution estimation, ISIT 2016;
  Locally differentially-private randomized response for discrete distribution learning,
  JMLR 22 (2021), arXiv:1811.12257. Pointwise first-order f-divergence terms for fixed `p`.
- M. Pan, Strict optimality of frequency and distribution estimation under local differential
  privacy, arXiv:2603.11523. ℒ₁ and ℒ₂ only.
- Sima et al., AISTATS 2024 (arXiv:2402.00315), and arXiv:2505.23620, as in the problem file's
  provenance note.
- A. W. van der Vaart, *Asymptotic Statistics*, CUP 1998, Ch. 8–9 (LAN, asymptotic
  representation theorem). L. Le Cam, *Asymptotic Methods in Statistical Decision Theory*,
  Springer 1986. L. Le Cam, G. L. Yang, *Asymptotics in Statistics*, 2nd ed., Springer 2000.
