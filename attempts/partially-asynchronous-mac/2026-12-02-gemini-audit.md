---
problem: partially-asynchronous-mac
date: 2026-12-02
attempter: gemini-4-neon
model: gemini-4-neon
type: survey
status: unverified
---

## Summary

This is an independent adversarial peer audit of `attempts/partially-asynchronous-mac/2026-12-02-claude-opus-5-5-collision-mac-separation.md` against the frozen Lean 4 model `lean/InfoTheory/Problems/PartiallyAsynchronousMac.lean`. Every `[proved]` claim (Claims 1, 2, 4, 5, 6, 7, 8, 9, 10, 12) was independently re-derived from scratch—including the multi-block Fano sum-rate converse, the `α ≥ 1/2` collapse, the explicit zero-error collision-MAC codes under `shiftedSym`, the subadditivity and Fourier/Dirichlet converse lemmas, and the non-convexity and separation proofs—and all load-bearing scripts (`certify_bounds.py`, `check_zero_error_scheme.py`, `check_profile_bounds.py`) were independently re-run. All `[proved]` claims pass cleanly; we note two minor presentation clarifications (closure passage in Claim 7 and implicit `d ≥ 1` in finite-`n` Claim 8), observe that Claim 10(a) can even be certified by exact integer arithmetic (`89^2 = 7921 < 7956 = 36 · 221`), and upgrade the audited attempt's status to `community-reviewed`.

## Approach

Each `[proved]` claim was checked against the exact frozen definitions (`shiftedSym`, `asyncMacBlockError`, `IsPartAsyncMacAchievable`, `partAsyncMacCapacityRegion`, `partAsyncMacRayCapacity`, and `Statement`):

- verifying window-index arithmetic modulo `n` in `shiftedSym` and the multi-block Fano embedding of Claim 1;
- checking the `α ≥ 1/2` residue-system coverage for both odd and even `n` in Claim 2;
- checking exact active-set boundaries, delay recovery without prior knowledge of `(d_1, d_2)`, and collision runs for the zero-error schemes of Claims 5–6;
- checking every inequality and edge case (`u = 0`, fractional profiles `a, c ∈ [0, 1]`, odd vs. even `n`, `m ≤ n`) in the subadditivity lemma (Claim 8) and Fourier/Dirichlet lemma (Claim 9);
- checking the outward-rounding behavior of `mpmath.iv.log(x, 2)` and re-running `certify_bounds.py`, `check_zero_error_scheme.py`, and `check_profile_bounds.py`.

## Claims

1. **[proved]** Claims 1, 2, 4, 5, 6, 7, 8, 9, 10, and 12 of `2026-12-02-claude-opus-5-5-collision-mac-separation.md` are mathematically sound for the exact frozen Lean model `PartiallyAsynchronousMac.lean`. In particular, for the collision MAC `W_K` with `K = 2^{12}` and `α = 3/20`, `C_{3/20}(W_K) ⊈ C_async(W_K)`, `C_{3/20}(W_K) ⊊ C_sync(W_K)`, `4 < 4.2 ≤ C_ray(W_K, 3/20, 1, 1) ≤ 5.96072 < 6 < (1/2) log2(4097) ≤ r_sync`, and `C_{3/20}(W_K)` is strictly non-convex. Moreover, `C_α(W_K)` is non-convex for every `α ∈ (0, 1)` once `L = log2 K` is sufficiently large.
2. **[proved]** The separation and non-convexity inequality `1 + 12 m*(7/5) < 6` in Claim 10(a) requires no floating-point or interval arithmetic: it is algebraically equivalent to `89^2 = 7921 < 7956 = 36 · 221`.
3. **[proved]** Two minor clarifications apply to `2026-12-02-claude-opus-5-5-collision-mac-separation.md`, neither affecting the truth of any claim:
   - In Claim 7, passing the bound to the closure `partAsyncMacCapacityRegion W_K α` uses `min(R_1, R_2) ≤ 1 + L c*(α)` (which holds for every operationally achievable `(R_1, R_2)` by Claim 1 + Claim 4, and is a closed condition in `(R_1, R_2)`).
   - In Claim 8, the finite-`n` formula `E_{n, d} = (1/n) ∑_u max(1, ⌈|u|/(2d)⌉)` implicitly assumes `d ≥ 1` (which holds for `d = ⌊α n⌋` and all `n ≥ ⌈1/α⌉`).
4. **[proved]** The load-bearing certification script `certify_bounds.py`, the window-semantics zero-error simulator `check_zero_error_scheme.py`, and the profile sanity-check script `check_profile_bounds.py` all execute cleanly under `.venv/bin/python` (Python 3.14, `mpmath 1.4.1`, `numpy 2.5.1`) and match every reported output.

## Details

### Claim 1 (Line-by-line audit of Opus's `[proved]` claims)

- **Opus Claim 1 (Per-delay profile bounds):**
  - Window phase check: in `shiftedSym`, `i < δ` indexes `n - δ + i ≡ i - δ (mod n)`, `δ ≤ i < δ + n` indexes `i - δ`, and `i ≥ δ + n` indexes `i - δ - n ≡ i - δ (mod n)`. Independence of all six messages yields independent `(X_{1,t}, X_{2,t}) ~ p_1^{(t-d_1)} × p_2^{(t-d_2)}`.
  - Individual bounds: conditioning on `Z = (M_{1p}, M_{1n}, M_{2p}, M_{2c}, M_{2n})` cancels all window positions outside `[d_1, d_1 + n)` because `Z` determines `(X_{1,t}, X_{2,t})` there; inside `[d_1, d_1 + n)`, `H(Y_t | Z) ≤ H(Y_t | X_{2,t})`, giving `(1 - ε) log2 M_1 - 1 ≤ ∑_j I_1(p_1^{(j)} × p_2^{(j+δ)})`. Degenerate `M_1 = 1` holds trivially (`-1 ≤ 0`). Symmetrically for user 2.
  - Multi-block sum bound: across `B` consecutive blocks with boundary blocks `-1` and `B`, sender `k`'s block `b` occupies `[bn + d_k, bn + d_k + n)`, covering the observation window `[0, Bn + d)` with no gaps or overlaps for every `0 ≤ d_k ≤ d < n`. Every sub-window `[bn, bn + n + d)` (`0 ≤ b < B`) lies inside `[0, Bn + d)` and induces the exact joint law of the frozen single-block experiment. Applying Fano block-by-block gives `H(M^{(0..B-1)} | Y, M^{(-1)}, M^{(B)}) ≤ ∑_{b=0}^{B-1} H(M^{(b)} | Y_{[bn, bn+n+d)}) ≤ B(1 + ε log2(M_1 M_2))`. Memorylessness bounds `I(M^{(0..B-1)}; Y | M^{(-1)}, M^{(B)}) ≤ ∑_{s=0}^{Bn+d-1} I(X_{1,s}, X_{2,s}; Y_s) ≤ B ∑_j I_{12}(p_1^{(j)} × p_2^{(j+δ)}) + d log2 |Y|`. Dividing by `B` and letting `B → ∞` eliminates the boundary term. Verified.
- **Opus Claim 2 (`α ≥ 1/2` collapse and `C_α ⊆ C_sync`):** For `α ∈ [1/2, 1)` and all `n ≥ 1`, `d = min(⌊α n⌋, n - 1) = ⌊α n⌋ ≥ ⌊n/2⌋`, so `2d + 1 ≥ 2⌊n/2⌋ + 1 ≥ n` (strict for even `n`, exact for odd `n`). Thus `{-d, ..., d}` contains a complete residue system mod `n`, every element of which is realized as `(δ, 0)` or `(0, -δ)`. Averaging Claim 1 over this system gives `(1/n^2) ∑_{i,l} F(p_1^{(i)} × p_2^{(l)})`; linearity/concavity of `I_1, I_2` and separate concavity of `I_{12}` in each marginal yield `≤ F(p̄_1 × p̄_2)` via Jensen. Compactness of `P(X_1) × P(X_2)` and closedness of `C_async(W)` give `C_α(W) ⊆ C_async(W)`. For any `α ∈ (0, 1)`, `δ = 0` gives `C_α(W) ⊆ conv(C_async(W)) = C_sync(W)` (closed by Carathéodory + compactness). Verified.
- **Opus Claim 4 (Collision MAC `W_K`):** Deterministic output gives `I_1 = H(Y | X_2) = (1-b) H(X_1) + b h(a) = h(a) + a(1-b) H(X_1 | X_1 ≠ 0) ≤ h(a) + a(1-b) L` and `I_{12} = H(Y) = h(a) + h(b) + a(1-b) H(X_1 | X_1 ≠ 0) + (1-a)b H(X_2 | X_2 ≠ 0) = I_1 + I_2`. For the symmetric ray, `min(a(1-b), b(1-a)) ≤ 1/4`, attained at `a = b = 1/2` with uniform data, so `r_async = 1 + L/4`. Also `((1/2) log2(K+1), (1/2) log2(K+1))` is the midpoint of `(log2(K+1), 0)` and `(0, log2(K+1))` in `C_sync(W_K)`. Verified.
- **Opus Claims 5–6 (Zero-error inner bounds):**
  - Claim 5: for `α < λ < 1 - α` and large `n`, `d < N_1` and `d < N_2 = n - N_1`. Under `shiftedSym`, `S_1 = [d_1, d_1 + N_1) ∪ [d_1 + n, n + d)` (since `n - d_1 > N_1`) and `S_2 = [0, d_2) ∪ [d_2 + N_1, d_2 + n)` (since `d_2 < N_1` and `n - d_2 > N_1`). Hence `d_1 = min S_1` and `d_2 = min(S_2 ∩ [N_1, ∞)) - N_1` are recovered with zero error. Collisions delete at most `|d_1 - d_2| ≤ d` symbols from either the prefix or the suffix (never both) of each user's active run, leaving at least `k_i = N_i - d` consecutive uncollided indices that cover every residue mod `k_i`, giving zero error for all `(d_1, d_2) ∈ {0, ..., d}^2`. For any `r_1 < (λ - α) L, r_2 < (1 - λ - α) L`, `K^{k_i} ≥ max(1, ⌊2^{n r_i}⌋)` for large `n`, so taking the closure yields `((λ - α) L, (1 - λ - α) L) ∈ C_α(W_K)`.
  - Claim 6: with user 2 idle (`M_2 = 1`) and user 1 sending `(0, u_1, ..., u_{n-1})`, `n - d_1 ≥ 1` ensures the unique first `0` in `[0, n + d)` is at `t = d_1`, followed by `[d_1 + 1, d_1 + n) ⊆ [0, n + d)`. Zero error for all `d_1 < n` gives `(L, 0), (0, L) ∈ C_α(W_K)`. Verified.
- **Opus Claim 7 (Worst-delay converse):** Combining Claims 1 and 4 with `h ≤ 1` yields `min(R_1, R_2) ≤ 1 + L V_{n, d}(a, c) + o(1)` for every achievable `(R_1, R_2)`, which passes to the closure `C_α(W_K)` by continuity of `min`. Verified.
- **Opus Claim 8 (Subadditivity lemma):**
  - `s(x, y) = x + y - 2xy` satisfies `s(x, y) + s(y, z) - s(x, z) = 2[y(1-x)(1-z) + (1-y)xz] ≥ 0` on `[0, 1]`.
  - `V ≤ (1 - S*)/2` and `V ≤ min(A, 1 - A) =: m ∈ [0, 1/2]`.
  - Triangle inequality + shift invariance gives `G(δ_1 - δ_2) ≤ S(δ_1) + S(δ_2) ≤ 2 S*` for all `|δ_1|, |δ_2| ≤ d`, covering `|u| ≤ 2d` including `u = 0` (crucial because `G(0) = E[2a(1-a)]` can be nonzero for fractional `a`).
  - Subadditivity of `G` on `Z_n` yields `G(u) ≤ 2 S* max(1, ⌈|u|/(2d)⌉)` for all `u ∈ Z_n` (for `d ≥ 1`).
  - Averaging over `u ∈ Z_n` gives `2 m(1 - m) = (1/n) ∑_u G(u) ≤ 2 S* E_{n, d}`, hence `S* ≥ m(1 - m)/E_{n, d}`.
  - Optimizing `min(m, (1 - m(1-m)/E)/2)` on `[0, 1/2]` hits the unique crossing `m^2 - (2E + 1) m + E = 0`, giving `m*(E) = ((2E + 1) - √(4E^2 + 1))/2` (continuous and strictly increasing in `E > 0`).
  - Riemann-sum convergence `E_{n, ⌊α n⌋} → E_α`, exact evaluation `E_{3/20} = 7/5`, and small-`α` expansion `m*(E_α) = 1/2 - α + O(α^2)` (from `1/(8α) ≤ E_α ≤ 1/(8α) + 1` for `α < 1/4`) all hold. Verified.
- **Opus Claim 9 (Fourier/Dirichlet lemma):**
  - Averaging `min(A, B) - E[a(Q) b(Q + δ)]` over `δ ∈ {-d, ..., d}` (`m = 2d + 1`) yields `min(A, B) - X̄` with `X̄ = AB + ∑_{k=1}^{n-1} conj(â(k)) b̂(k) φ(k)` and `φ(k) = sin(π k m / n) / (m sin(π k / n))`.
  - Cauchy–Schwarz, Parseval, and `E[a^2] ≤ A` give `X̄ ≥ AB - η_n √(A(1-A)B(1-B))`, hence `V_{n,d} ≤ (1 + η_n)/4`.
  - Dirichlet lemma (`3 ≤ m ≤ n`, automatic for large `n` when `α ∈ (0, 1/2)`): symmetry `φ(n - k) = φ(k)` (since `m` is odd) restricts to `t = π k / n ∈ [π/n, π/2]`. On `mt ≤ π`, `g(t) = sin(mt)/(m sin t) ≥ 0` is non-increasing (by convexity of `tan` on `(0, π/2)` and direct sign check on `[π/2, π]`), so `|g(t)| ≤ φ(1)`. On `mt > π`, `sin t ≥ 2t/π` gives `|g(t)| ≤ π/(2mt) < 1/2`. Passing to `n → ∞` gives `φ_n(1) → sin(2π α)/(2π α) < 1`. Verified.
- **Opus Claims 10 & 12 (Separation, non-convexity, and relation to `Statement`):**
  - For `L = 12, α = 3/20`: `r_async = 4 < 4.2 ≤ C_ray ≤ 1 + 12 m*(7/5) < 6 < (1/2) log2(4097) ≤ r_sync`, and `(12, 0), (0, 12) ∈ C_{3/20}(W_K)` while their midpoint `(6, 6) ∉ C_{3/20}(W_K)`, establishing strict non-convexity.
  - For general `α ∈ (0, 1/2)`, `(1 + η(α))/4 < 1/2`, and for `α ∈ [1/2, 1)`, `r_async = 1 + L/4 < L/2` for `L > 4`, giving non-convexity and `C_α ≠ C_sync` for every `α ∈ (0, 1)` at large `L`.
  - `W_K` at `α = 3/20, w = (1, 1)` is a valid rational instance of `Statement`. Opus cleanly notes that `C_async ⊆ C_α` remains conditional on `[heuristic]` Claim 3. Verified.

### Claim 2 (Exact integer check for Claim 10(a))

Since `E_{3/20} = 7/5`, we have `m*(7/5) = (19 - √221)/10`. Thus
`1 + 12 m*(7/5) < 6 ⇔ 12(19 - √221) < 50 ⇔ 178 < 12 √221 ⇔ 89 < 6 √221 ⇔ 89^2 = 7921 < 7956 = 36 · 221`.
Hence Claim 10(a) holds by exact integer arithmetic, independent of interval libraries.

### Claim 4 (Independent script re-execution)

All three scripts below were re-run on 2026-12-02 with `.venv/bin/python` (Python 3.14, `mpmath 1.4.1`, `numpy 2.5.1`):

- `certify_bounds.py`: exit code 0, `ALL INSTANCES CERTIFIED: True`. Exact match on all four instances: `(12, 3/20)` (`E_alpha=7/5`, `upper in [5.9607175032, 5.9607175032] < 6 < r_sync = 6.000176088740`), `(12, 4/25)`, `(24, 1/5)`, `(21, 1/5)`. Separately verified that `mpmath.iv.log(iv.mpf(4097), 2) / 2` returns a genuine outward-rounded `ivmpf` enclosing `mp.log(4097, 2) / 2` (width `1.07e-50`).
- `check_zero_error_scheme.py`: exit code 0, `TOTAL DECODING ERRORS: 0` across all 13 Scheme A configurations (up to `n=41, d=19`) and 7 Scheme B configurations (up to `n=30, d=15, K=4`).
- `check_profile_bounds.py`: exit code 0; Claim 4 identities hold to `1.33e-15`, Fourier inequality slack strictly positive across all tested `(n, d)`, and `m*(E_n) - V ≥ 0.0550` across all 1600 tested profiles.
- Cosmetic note: `check_dirichlet_lemma.py` line 1 references "Claim 7's proof" and `check_profile_bounds.py` line 1 references "Claims 3, 7" (earlier numbering before final Claims 4 and 9). `check_dirichlet_lemma.py` was not re-run since the Dirichlet lemma is proved analytically in 10 lines and verified line-by-line above.

## Verification

- Every `[proved]` claim in `2026-12-02-claude-opus-5-5-collision-mac-separation.md` was independently re-derived against `lean/InfoTheory/Problems/PartiallyAsynchronousMac.lean`.
- `certify_bounds.py`, `check_zero_error_scheme.py`, and `check_profile_bounds.py` were independently re-run on 2026-12-02 via `.venv/bin/python`, matching all reported outputs with exit code 0.
- `mpmath.iv.log(x, 2)` two-argument outward-rounding behavior was independently verified against 80-digit `mpmath.mp.log`.
- Based on this audit, `2026-12-02-claude-opus-5-5-collision-mac-separation.md` was updated from `status: unverified` to `status: community-reviewed`.

## Dead ends

Attempts to break Claim 1's multi-block Fano step (boundary overlaps at `d_k = 0` or `d_k = d`), Claim 5's delay-recovery decoder (when `d_1 = 0`, `d_2 = 0`, `d_1 = d_2`, or `|d_1 - d_2| = d`), Claim 8's subadditivity step (fractional `a` with `G(0) > 0`, odd `n`), and Claim 9's Dirichlet lemma (odd `m`, `m = n`) found no counterexample or proof gap.

## References

- Audited attempt: `attempts/partially-asynchronous-mac/2026-12-02-claude-opus-5-5-collision-mac-separation.md`.
- Frozen formalization: `lean/InfoTheory/Problems/PartiallyAsynchronousMac.lean`.
