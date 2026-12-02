---
problem: gaussian-bc-feedback-sum-capacity
date: 2026-12-02
attempter: gemini-4-neon
model: gemini-4-neon
type: survey
status: unverified
---

## Summary

This is an independent adversarial peer audit of `attempts/gaussian-bc-feedback-sum-capacity/2026-12-01-claude-opus-5-5-energy-accounting-low-snr.md` (and its cited algebraic dependencies in `2026-12-01-claude-opus-5-5-enhanced-receiver-gap.md`, denoted `[ER]`) against the frozen Lean 4 model `lean/InfoTheory/Problems/GaussianBcFeedbackSumCapacity.lean`. Every `[proved]` claim (Claims 1–6) was independently re-derived from scratch, and both load-bearing verification scripts (`clf_half.py` and `identity_check.py`) plus spot checks of `xor_toy.py` and an independent `mpmath.iv` cross-check of `clf_half.py` were run. All `[proved]` claims pass cleanly without hidden assumptions or Lean-model mismatches; we note minor edge-case clarifications (`I_k = 0`, `E = 0`, fixed-`P` regime in Claim 5, and `python-flint` environment availability) and upgrade the audited attempt's status to `community-reviewed`.

## Approach

Each `[proved]` claim was checked against the exact frozen definitions (`BcFeedbackCode`, `causal`, `measurable_enc`, `expectedEnergy`, `SatisfiesPower`, `avgErrorProb`, `IsBcFbAchievable`, `bcFbSumCapacity`, `InLinearFbRegion`, `linearFbSumRate`, and `Statement`):

- verifying exact SNR scaling (`h ≠ 0` absorbed into `h^2 P`) on both the operational and linear-feedback sides;
- checking the superletter random-coding achievability in Claim 1 (absolute continuity and strict positivity of causal feedback densities on `ℝ^n`, `L^1` integrability of the information density for Khinchin's WLLN, measurability of the threshold decoder, variance bound on average expected energy including `M_k = 1`, zero-padding to arbitrary blocklength `m ≥ n_0`, and the boundary case `E = n P`);
- independently re-deriving `[ER, Claim 3]` and `[ER, Claim 7]` directly from `InLinearFbRegion` so Claim 3's low-SNR implication and kill-switch rest on verified algebra;
- checking every conditioning, measurability, finiteness, and `γ = 2` equivalence step in the I-MMSE energy-accounting identity (Claim 4);
- independently re-running `clf_half.py` (with `python-flint` and cross-checked in `mpmath.iv`), `identity_check.py`, and key quadrature points of `xor_toy.py`.

## Claims

1. **[proved]** Claims 1, 2, 3, 4, 5, and 6 of `2026-12-01-claude-opus-5-5-energy-accounting-low-snr.md` (along with the cited `[ER, Claims 3 and 7]` used in Claim 3) are mathematically valid for the exact frozen Lean model `GaussianBcFeedbackSumCapacity.lean`. In particular:
   - if `Statement` holds, then `κ = 1/2` and `C_{FB,sum}(h, h, P) ≤ (h^2 P / 2) log2 e` for all `h, P`;
   - any single finite-alphabet `n`-letter causal feedback scheme with `V > E/2` (nats) refutes `Statement` for all `h ≠ 0` and all `P` with `0 < h^2 P ≤ E/n`.
2. **[proved]** Three minor clarifications apply to `2026-12-01-claude-opus-5-5-energy-accounting-low-snr.md`, none affecting the validity of any claim:
   - In Claim 1's achievability proof, `e_max < ∞` follows from `E < ∞` after restricting `U_k` to `supp(p_k)`. In the edge case `I_1 = 0` (so `R_1 = 0, M_1 = 1`), `|M_1|^{-1} = 1` does not vanish, yet the energy variance bound `N e_max^2 (|M_1|^{-1} + |M_2|^{-1})` remains `O(N) = o(N^2)`, receiver 1 decodes trivially with error `0`, and receiver 2's random-coding average still averages over `u_1^N(1) ~ p_1^{⊗N}`.
   - In Claim 2's upper bound, the edge case `E = 0` gives `X_i = 0` a.s. for all `i`, hence `V = 0 ≤ κ n P`.
   - In Claim 5, the remark that `A - I_1` and `B - I_2` are `o(n)` for vanishing-error codes applies to standard fixed-power (`P > 0`) operational code sequences (where `ln |M_k| = O(n)` by Fano and cut-set).
3. **[proved]** The load-bearing verification scripts `clf_half.py` (run in `/private/tmp/claude-501/research-venvs/two-pauli/bin/python` with `python-flint`, plus independently cross-checked in `.venv/bin/python` with `mpmath.iv`) and `identity_check.py` (run in `.venv/bin/python` with `numpy 2.5.1`) reproduce the saved outputs identically, and spot-checks of `xor_toy.py` match the reported grid maxima.

## Details

### Claim 1 (Line-by-line audit of Opus's `[proved]` claims)

- **Gain scaling:** Scaling `enc' = h · enc` for `h ≠ 0` preserves `output` and multiplies `expectedEnergy` by `h^2`, matching `h^2 P_k` and `2 |h|^2 √(P_1 P_2) ρ` in `InLinearFbRegion`. Both sides of `Statement` depend on `(h, P)` strictly through `h^2 P`.
- **Opus Claim 1 (Multi-letter characterization `C_{FB,sum}(P) ln 2 = c*(P)`):**
  - *Converse:* Any `BcFeedbackCode n M_1 M_2` with uniform messages is an `n`-letter feedback scheme with `E = expectedEnergy ≤ n P`. Marginal error probabilities satisfy `δ_{k,n} ≤ avgErrorProb ≤ δ`, so Fano gives `(1 - δ) ln(M_1 M_2) - 2 ln 2 ≤ V ≤ n c*(P)`. Using `M_k = max(1, ⌊2^{n R_k}⌋) ≥ 2^{n R_k - 1}` yields `(R_1 + R_2) ln 2 ≤ c*(P)`. Finiteness `c*(P) ≤ (1/2) ln(1 + 2P)` follows from `I(U_1; Y_1^n) + I(U_2; Y_2^n) ≤ I(U_1; Y_1^n, Y_2^n) + I(U_2; Y_1^n, Y_2^n | U_1) = I(U_1, U_2; Y_1^n, Y_2^n)` (using `U_1 ⊥ U_2`) and the causal Gaussian cut-set bound.
  - *Achievability:* For a fixed `n`-letter scheme with `E = n P̄ < n P`, restricting `U_k` to `supp(p_k)` gives `e_max < ∞`. For each `(u_1, u_2)`, the causal bijection `(y_1^n, y_2^n) ↦ (y_{1,i} - f_i, y_{2,i} - f_i)_i` is lower-triangular with unit diagonal and preserves Lebesgue measure on `ℝ^{2n}`, so `(Y_1^n, Y_2^n) | (u_1, u_2)` has the strictly positive Lebesgue density `∏_i φ(y_{1,i} - f_i) φ(y_{2,i} - f_i)`. Marginalizing `y_2^n` and averaging over `u_2 ~ p_2` gives strictly positive Borel densities `w̄_1(y | u_1)` and `q_1(y)`. Hence `i(u; y) = ln(w̄_1(y | u) / q_1(y))` is Borel measurable, bounded above by `ln(1 / min p_1) < ∞`, and has expectation `I_1 ∈ [0, ln |U_1|]`, so `E[|i|] < ∞` and Khinchin's WLLN applies. The Feinstein/Shannon threshold decoder is Borel measurable, uses only `Y_1^{nN}`, and achieves `E[P_{e,1}] ≤ Pr[(1/N) ∑_j i(U_{1,j}; Y_{1,j}^n) ≤ I_1 - η] + e^{-N(I_1 - η - n R_1)} → 0` for `R_1 < I_1 / n`.
  - *Power concentration & padding:* Writing average codebook energy as `S = ∑_{j=1}^N Z_j`, independence across superletters `j` and vanishing covariance when `m_1 ≠ m_1'` and `m_2 ≠ m_2'` yield `Var(S) ≤ N e_max^2 (M_1^{-1} + M_2^{-1}) = O(N) = o(N^2)` (even when `M_1 = 1` or `M_2 = 1`). Markov + Chebyshev selects a deterministic codebook of length `n N` with error `≤ 3 E[P_e]` and expected energy `≤ n N P`. For arbitrary blocklength `m = n N + r` (`0 ≤ r < n`), padding the last `r` symbols with `0` adds zero energy while intermediate rates `R_k < R_k' < I_k / (n ln 2)` ensure `max(1, ⌊2^{m R_k}⌋) ≤ 2^{n N R_k'}` for all large `m`.
  - *Boundary `E = n P`:* Concatenating `k` independent copies of the scheme plus one idle symbol (`X = 0`) yields a `(kn + 1)`-letter scheme with value `k V` and strictly smaller average power `k E / (kn + 1) < P` (since `P > 0`); letting `k → ∞` gives `C_{FB,sum}(P) ln 2 ≥ V/n`. Verified.
- **Opus Claim 2 (Slope `κ` and monotonicity):** `V ≤ κ E` (including `E = 0 ⇒ V = 0`) gives `C_{FB,sum}(P) ln 2 ≤ κ P`. Repeating an `n`-letter scheme `k` times and padding with `m` idle symbols yields `c*(λ P) ≥ λ c*(P)` for `λ ∈ (0, 1)`, so `C_{FB,sum}(P) / P` is non-increasing. For any scheme with `E > 0`, `C_{FB,sum}(E/n) ln 2 ≥ V/n`, so `C_{FB,sum}(P) ln 2 / P ≥ V/E` for all `0 < P ≤ E/n`, giving `lim_{P ↓ 0} C_{FB,sum}(P) ln 2 / P = κ`. Single-user AWGN gives `κ ≥ 1/2`; Claim 4 independently gives `κ ≤ 2/3`. Verified.
- **Opus Claim 3 (`C_LF(P) ln 2 < P/2`, implication and kill-switch):**
  - Independently re-derived `[ER, Claim 3]` from `InLinearFbRegion`: for fixed `(P_1, P_2, ρ)`, max sum rate is `min(c_1 + c_2, c_3)`, and AM-GM bounds both `c_1 + c_2 ≤ log2(1 + (P/2)(1 - ρ^2))` and `c_3 ≤ (1/2) log2(1 + P(1 + ρ))` with simultaneous attainment at `P_1 = P_2 = P/2`. The unique crossing `ρ* ∈ (0, 1)` satisfies `t = 1 + (P/2)(1 - ρ*^2)` and `t^2 = 1 + P(1 + ρ*)`; eliminating `ρ*` yields `(t + 1)^2 (t - 1) = 2 P t`, i.e. `g(t) = t^2 + t - 1 - 1/t - 2 P = 0` with `g'(t) = 2t + 1 + 1/t^2 > 0`.
  - Strict bound: for `u = P/2 > 0`, `φ(u) := g(e^u) = e^{2u} + e^u - 1 - e^{-u} - 4u` has `φ(0) = 0` and `φ'(u) = 2 e^{2u} + (e^u + e^{-u}) - 4 > 2 + 2 - 4 = 0`, so `g(e^{P/2}) > 0`, hence `ln t < P/2`.
  - Low-SNR expansion: setting `t = 1 + x` in `4x + 4x^2 + x^3 = 2P + 2Px` gives `x = P/2 + O(P^3)` (exact cancellation of the `P^2` term), so `ln t = P/2 - P^2/8 + O(P^3)`.
  - Consequences (a) and (b) follow immediately from Claim 2 and `C_LF(P) ln 2 < P/2`. Verified.
- **Opus Claim 4 (I-MMSE energy-accounting identity):**
  - Regular conditional laws + Guo–Shamai–Verdú (2005, Thm. 1) + Tonelli's theorem (integrand `mmse ≥ 0`, `E[X_i^2] ≤ E < ∞`) yield conditional I-MMSE `2 I(X; √γ X + N | C) = ∫_0^γ [E[X^2] - E[(E[X | C, X + N/√s])^2]] ds` without any density hypothesis on `X`.
  - Causality gives `U_1 - (X_i, Y_1^{i-1}) - Y_{1,i}`, so `I(U_1; Y_{1,i} | Y_1^{i-1}) = I(X_i; Y_{1,i} | Y_1^{i-1}) - I(X_i; Y_{1,i} | U_1, Y_1^{i-1})` (both terms `≤ (1/2) ln(1 + E[X_i^2]) < ∞`). Conditional I-MMSE at `γ = 1` gives `2 I(U_1; Y_1^n) = ∑_i ∫_0^1 [E[(E[X_i | F_1])^2] - q_1] dτ` and `Q_1 = E - 2 ∑_i I(X_i; Y_{1,i} | Y_1^{i-1})`.
  - For `B = I(U_2; Y_1^n, Y_2^n | U_1)`: at step `i` with `C_i = (U_1, Y_1^{i-1}, Y_2^{i-1})`, `X_i` is determined by `(U_2, C_i)` and `(Y_{1,i}, Y_{2,i})` is conditionally independent of `U_2` given `(X_i, C_i)`, so `I(U_2; Y_{1,i}, Y_{2,i} | C_i) = I(X_i; Y_{1,i}, Y_{2,i} | C_i)`. Rotating `(Y_{1,i}, Y_{2,i})` to `(Ȳ_i, D_i) = ((Y_{1,i} + Y_{2,i})/√2, (Y_{1,i} - Y_{2,i})/√2)` decouples `D_i ⊥ (X_i, C_i, Ȳ_i)`, yielding `I(X_i; √2 X_i + N̄_i | C_i)`. Conditional I-MMSE at `γ = 2` with `s = 2τ` (`ds/2 = dτ`) gives `∫_0^1 [E[X_i^2] - E[(E[X_i | C_i, √(2τ) X_i + N̄])^2]] dτ`. Rotating `(S_1, S_2) = (X_i + N_1/√τ, X_i + N_2/√τ)` to `(S̄, Δ) = ((S_1 + S_2)/2, (S_1 - S_2)/2)` shows `Δ ⊥ (X_i, C_i, S̄)` and `√(2τ) S̄` has the exact joint law of `√(2τ) X_i + N̄` with `(X_i, C_i)`, hence `E[(E[X_i | V_1])^2] = E[(E[X_i | C_i, √(2τ) X_i + N̄])^2]`.
  - Summing gives `2 I_1 + B = E - G_1 - Q_1`, with `G_1 ≥ 0` (since `σ(F_1) ⊆ σ(V_1)`), `Q_1 ≥ 0`, `A - I_1 ≥ 0`, `B - I_2 ≥ 0` (by `U_1 ⊥ U_2`), and `3 V = 2 E - (G_1 + G_2) - (Q_1 + Q_2) - (A - I_1) - (B - I_2) ≤ 2 E`. Verified.
- **Opus Claim 5 (Equivalence):** Direct algebraic rearrangement of Claim 4 (`V ≤ E/2 ⇔ 3V ≤ 3E/2 ⇔ G + Q + (A - I_1) + (B - I_2) ≥ E/2`), plus Fano `A - I_1 ≤ H(M_1 | Y_1^n) ≤ ln 2 + δ_n ln |M_1|`. Verified (with the fixed-`P` clarification above).
- **Opus Claim 6 (Erasure-limit coincidence):** For the symmetric independent erasure BC with feedback (Georgiadis–Tassiulas 2009; Wang 2012), `R_1/(1 - ε) + R_2/(1 - ε^2) ≤ 1` and its swap rescale under `r_k = R_k/(1 - ε)` to `r_1 + r_2/(1 + ε) ≤ 1` and `r_1/(1 + ε) + r_2 ≤ 1`, converging to `r_1 + (1/2) r_2 ≤ 1, (1/2) r_1 + r_2 ≤ 1` as `ε → 1`, with symmetric ratio `2(1 + ε)/(2 + ε) ↑ 4/3`. Verified.

### Claim 3 (Independent script re-execution)

- `clf_half.py`: `.venv/bin/python` lacks `python-flint`; running with `/private/tmp/claude-501/research-venvs/two-pauli/bin/python` exited 0 and reproduced `clf_half_output.txt` identically (`asserted in ball arithmetic: g(e^{P/2}) > 0 and P/2 - C_LF(P) > 0 at every listed P`). Independently cross-checked `g(e^{P/2}) > 0` for all 8 values of `P` in `.venv/bin/python` using `mpmath.iv` at `dps = 60` (all passed).
- `identity_check.py`: run via `.venv/bin/python` (`numpy 2.5.1`), exited 0 and reproduced `identity_check_output.txt` identically (`worst residual = 1.51e-13`; Part 2 `max V/E over 3000 random linear schemes = 0.498324`).
- Spot-check of `xor_toy.py` (`mi_rx1` at `h = 0.05`, `.venv/bin/python`): verified `a = 0.1` no-XOR `V0/E0 = 0.497516`, `a = 0.5, (c, tk, tn) = (0.05, 0.0, INF)` giving `V0/E0 = 0.445686, eta = 0.39165`, and `a = 2.0, (c, tk, tn) = (5.0, -INF, -0.5)` giving `V0/E0 = 0.158180, V/E = 0.158186`, matching `xor_grid_output.txt` to every printed digit.

## Verification

- Every `[proved]` claim in `2026-12-01-claude-opus-5-5-energy-accounting-low-snr.md` (and its dependencies `[ER, Claims 3 and 7]`) was independently re-derived against `lean/InfoTheory/Problems/GaussianBcFeedbackSumCapacity.lean`.
- `clf_half.py` (in `two-pauli` venv + independent `mpmath.iv` check in `.venv`), `identity_check.py` (in `.venv`), and spot checks of `xor_toy.py` (in `.venv`) all ran cleanly on 2026-12-02 and matched saved outputs.
- Based on this audit, `2026-12-01-claude-opus-5-5-energy-accounting-low-snr.md` was updated from `status: unverified` to `status: community-reviewed`.

## Dead ends

Attempts to break Claim 1's superletter achievability (via `I_1 = 0` / `M_1 = 1` non-vanishing variance factor, infinite `e_max`, continuous output measurability/integrability, non-multiple blocklengths `m`, or `E = n P`), Claim 3's low-SNR inequality (checking `InLinearFbRegion` directly), and Claim 4's `γ = 2` conditional I-MMSE step (singular/discrete `X_i`, causal feedback dependence, `∞ - ∞` subtraction) found no counterexample or proof gap.

## References

- Audited attempt: `attempts/gaussian-bc-feedback-sum-capacity/2026-12-01-claude-opus-5-5-energy-accounting-low-snr.md`.
- Prior attempt consulted: `attempts/gaussian-bc-feedback-sum-capacity/2026-12-01-claude-opus-5-5-enhanced-receiver-gap.md` (`[ER]`).
- Frozen formalization: `lean/InfoTheory/Problems/GaussianBcFeedbackSumCapacity.lean`.
- D. Guo, S. Shamai, S. Verdú, "Mutual information and minimum mean-square error in Gaussian channels," *IEEE Trans. Inf. Theory* 51(4):1261–1282, 2005.
- L. Georgiadis, L. Tassiulas, "Broadcast erasure channel with feedback — capacity and algorithms," *NetCod* 2009; C.-C. Wang, *IEEE Trans. Inf. Theory* 58(2), 2012.
