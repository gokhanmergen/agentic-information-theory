---
problem: mac-deterministic-maximal-error-capacity
date: 2026-12-02
attempter: gemini-4-neon
model: gemini-4-neon
type: survey
status: unverified
---

## Summary

This is an independent adversarial peer audit of `attempts/mac-deterministic-maximal-error-capacity/2026-12-02-claude-opus-5-5-linear-switching-mac.md` against the frozen Lean 4 specification `lean/InfoTheory/Problems/MacDeterministicMaximalErrorCapacity.lean`. Every `[proved]` claim (Claims 1, 2, 3, 5, 6, 7, 8) was re-derived from scratch and all three verification scripts were independently re-run. All `[proved]` claims pass without mathematical gaps; we record two minor remark-level caveats (non-degeneracy conditions for the Gibbs crossing in Details §5(iv).6 and the trivial `|X| = 1` case in Claim 6) and a cosmetic docstring numbering shift in the scripts, and upgrade the audited attempt's status to `community-reviewed`.

## Approach

Each `[proved]` claim was checked against the exact frozen operational definitions (`macMsgPairError`, `IsMacMaxErrorAchievable`, `macMaxErrorRayCapacity`, `macOfWeights`, and `Statement`) with particular attention to:

- exact floor codebook sizes `max(1, ⌊2^{n R_i}⌋)` and `∀ n ≥ N` quantifiers;
- edge cases (`q = 2`, prime powers `q = p^r`, `d_s = 0`, `k = 0`, `|S| = 1`, `a(Q) = 0`, `H(Q) = 0`, `ε ≥ 1`, and boundary rates);
- the random linear-code expurgation step, uniformity over `F_q`, Chebyshev tail bound, and translation invariance for noisy channels;
- the external AKKN (2018) Theorem 1 citation and the BAC average-error region;
- independent re-execution of all three scripts in `attempts/mac-deterministic-maximal-error-capacity/code/linear-switching-mac/`.

## Claims

1. **[proved]** Claims 1, 2, 3, 5, 6, 7, and 8 of `2026-12-02-claude-opus-5-5-linear-switching-mac.md` are mathematically valid for the exact frozen Lean model `MacDeterministicMaximalErrorCapacity.lean`. In particular, the main theorem (Claim 5) that `cl C_max(W) = C_avg(W) = R_lin` for every `F_q`-linear switching MAC holds without hidden assumptions, including for prime powers `q = p^r`, zero-rank controller letters `d_s = 0`, and degenerate rates (`k = 0` or `|S| = 1`).
2. **[proved]** Two minor remark-level imprecisions exist in `2026-12-02-claude-opus-5-5-linear-switching-mac.md`, neither of which invalidates any numbered claim:
   - In Details §5(iv).6, the remark that along `(1, 1)` the maximum of `min(a(Q), H(Q))` lies on the Gibbs family `Q_λ ∝ 2^{λ c}` at the crossing `a(Q_λ) = H(Q_λ)` requires the non-degeneracy conditions `a(Unif) < log2 |S|` and `max_s c_s > log2 |argmax_s c_s|` (otherwise the optimum is achieved at `λ = 0` or on `argmax c` without a crossing). All four examples in `certified_ray_capacities.py` satisfy this condition and explicitly assert `g(0) < 0 < g(hi)` in interval arithmetic.
   - In Claim 6, the trivial case `|X| = 1` does not satisfy `m ≥ 1` of Claim 5 (since `q^m ≥ 2`), though `R_m = R* = R_a = R_r = {0} × [0, log2 |Y|]` holds trivially.
3. **[proved]** All three scripts in `attempts/mac-deterministic-maximal-error-capacity/code/linear-switching-mac/` execute cleanly under `.venv/bin/python` (Python 3.14, `mpmath 1.4.1`) and reproduce every reported numerical value and pass assertion.

## Details

### Claim 1 (Line-by-line audit of Opus's `[proved]` claims)

- **Opus Claim 1 (deterministic MACs = zero error):** For `W ∈ {0, 1}`, `∏_i W(y_i | f_1(m_1)_i, f_2(m_2)_i)` equals `1` on the unique output `f^n(f_1(m_1), f_2(m_2))` and `0` elsewhere, so `macMsgPairError ∈ {0, 1}`. Hence `≤ ε < 1` forces `0`. Verified.
- **Opus Claim 2 (downward closure, approximate time-sharing, ray-closure invariance, convexity of `cl C_max`):**
  - (a) Shrinking `Fin M_i` to `Fin M_i'` (with `M_i' ≥ 1`) and mapping out-of-range decoder outputs to `(0, 0)` never increases `macMsgPairError` on retained pairs.
  - (b) Concatenating length-`n_1 = ⌊λ n⌋` and length-`n_2 = n - n_1` codes of max error `≤ ε/2` gives max error `1 - (1 - e_1)(1 - e_2) ≤ e_1 + e_2 ≤ ε` by memorylessness. Using `⌊x⌋ ≥ x/2` for all `x ≥ 1`, `M_1 M_1' ≥ 2^{n_1 R_1 + n_2 R_1' - 2} ≥ 2^{n(λ R_1 + (1-λ) R_1') - R_1 - 2}`, which covers `max(1, ⌊2^{n(λ R_1 + (1-λ) R_1' - η)^+}⌋)` once `n η ≥ R_1 + 2` (and trivially `≥ 1` when the target rate is `0`).
  - (c)–(d) Coordinatewise domination `t v ≤ p` for `p ∈ C_max` sufficiently close to `t' v ∈ cl C_max` handles zero coordinates (`v_i = 0 ⇒ 0 ≤ p_i`) cleanly. Convexity of `cl C_max` follows directly from (b). Verified.
- **Opus Claim 3 (axis rays):** Achievability freezes user 2 (`M_2 = 1`) to `x_2^*` attaining `C_1^†` and applies the single-user maximal-error coding theorem (expurgation). The converse fixes `s^n = f_2(0)`, observes `M_1 = max(1, ⌊2^{n R}⌋) ≥ 2^{n R - 1}`, and combines Fano's inequality with `I(X_1^n; Y^n) ≤ ∑_t I(X_{1,t}; Y_t) ≤ n C_1^†`. Verified.
- **Opus Claim 5 (`F_q`-linear switching MACs):**
  - Convexity and closedness of `R_lin` follow from linearity of `a(Q)`, concavity of `H(Q)`, and compactness of `P(S)`.
  - Outer bound `C_max ⊆ C_avg ⊆ R_lin`: for independent `X ~ P, X_2 ~ Q`, `I(X; Y | X_2) = ∑_s Q(s)(H(L_s X + N_s) - H(N_s)) ≤ a(Q)` and `I(X_2; Y | X) ≤ H(Q)`. Since `R_lin` is convex and closed, `C_avg ⊆ R_lin`.
  - Inner bound: For any `Q ∈ P(S)` and `n ≥ 1`, rounding `⌊n Q(s)⌋` and incrementing `n - ∑ ⌊n Q(s)⌋` coordinates with positive fractional part yields a nonempty `n`-type `Q_n` with `‖Q_n - Q‖_∞ < 1/n`.
  - Translation invariance: because `Φ_{y^n}` is additive on `F_q^k` and the noise `N` is additive on `F_q^{D_n}`, the decoding event `N ∈ T(y^n)` and `∀ v ≠ 0, N + Φ_{y^n}(v) ∉ T(y^n)` is strictly independent of the transmitted message `u ∈ F_q^k`.
  - Uniformity over any prime power `q`: for `v ∈ F_q^k \ {0}`, picking `j` with `v_j ≠ 0` (invertible in the field `F_q`), `G_t v` is strictly uniform on `F_q^m`, and surjectivity of `L_{y_t}` implies every fiber has size `q^{m - d_{y_t}}`, so `Φ_{y^n}(v)` is uniform on `F_q^{D_n}` independently of `N`. This also holds when `d_{y_t} = 0` (`F_q^0 = {0}`).
  - Chebyshev + union bound: `Var(-log2 P_{y^n}(N)) ≤ n σ^2` gives `Pr(N ∉ T(y^n)) ≤ 16 σ^2 / (n δ^2)`. Since `|T(y^n)| ≤ 2^{H_n + n δ/4}`, for `k ≥ 1`, `(q^k - 1) |T(y^n)| q^{-D_n} ≤ 2^{n(a(Q) - a(Q_n)) - 3 n δ/4} ≤ 2^{-n δ/2}` for large `n` uniformly in `y^n ∈ T_n` (using `n|a(Q) - a(Q_n)| ≤ |S| max_s c_s`). For `k = 0`, the union over `v ≠ 0` is empty.
  - Expurgation: Markov + linearity of expectation yields a deterministic `G` with `|A| ≥ |T_n|(1 - ε_n / ε) ≥ |T_n|/2` once `ε_n / ε ≤ 1/2` (and when `|S| = 1`, `|T_n| = 1`, so `#{bad} ≤ 1/2` forces `#{bad} = 0` and `|A| = 1`). For `ε ≥ 1` the bound is trivial; for `ε < 1`, non-injectivity of `G` would give `v ≠ 0` with `Φ_{y^n}(v) = 0`, forcing `β(G, y^n) = 1 > ε` for all `y^n` and contradicting `|A| ≥ 1/2`.
  - Sizes match `max(1, ⌊2^{n R_i}⌋)` via `q^k ≥ 2^{n(a(Q) - 2δ)}` (for `a(Q) > 2δ`) and the type-class lower bound `|T_n| ≥ (n+1)^{-|S|} 2^{n H(Q_n)}` (for `H(Q) > 2δ`). Shrinking by Claim 2(a) and taking closure gives `cl C_max = C_avg = R_lin`, and Claim 2(c) yields `t*(W, α, β) = max_Q min(a(Q)/α, H(Q)/β)` (with `x/0 = +∞` even for `x = 0`, which correctly gives `max_Q H(Q)/β` at `α = 0` and `max_s c_s / α` at `β = 0`). Verified.
- **Opus Claim 6 (`F_q`-linear sd-MACs and `|X| ≤ 5`):** Subspace coset partitions correspond bijectively to surjective linear maps `L_y`, reducing to Claim 5 with zero noise (`c_y = log2 l(y)`). For `|X| ∈ {2, 3, 5}`, regular partitions have block size `1` or `|X|` (`L_y = id` or `0` over `F_{|X|}`). For `|X| = 4`, all three 2+2 partitions are the coset partitions of the three 1-dimensional subspaces under any single bijection `X ≅ F_2^2`. For `|X| = 6`, `{012|345}` and `{01|23|45}` cannot be coset partitions of subgroups `H_2, H_3` of any group of order 6 (shifting `0` to the identity would give `H_2 ⊂ H_3`, violating Lagrange's theorem). Verified (noting trivial `|X| = 1` caveat).
- **Opus Claim 7 (tiny-alphabet deterministic MACs and BAC ray `(2, 1)` gap):**
  - (a) For `|Y| = 2`, `C_avg ⊆ {R_1 ≤ c_1, R_2 ≤ c_2, R_1 + R_2 ≤ 1}` with `c_i ∈ {0, 1}`, and the corner points `(c_1, 0), (0, c_2)` are in `C_max`, so convexity of `cl C_max` gives `cl C_max = C_avg`.
  - (b) Exhaustive case split on `|im(f)| ∈ {1, 2, 3, 4}` for `f: {0, 1}^2 → Y` leaves only Vanroose's binary switching MAC (covered by Claim 5) and the BAC class at `|im(f)| = 3`.
  - (c) Independently verified `C_avg(BAC) = {R_1 ≤ 1, R_2 ≤ 1, R_1 + R_2 ≤ 3/2}` (so `t*_avg(2, 1) = 1/2`), verified the `A = {0, 1}^n ⇒ |B| = 1` lemma (given `b ≠ b'`, setting `a_i = 1` iff `(b_i, b'_i) = (0, 1)` gives `a' = a + b - b' ∈ {0, 1}^n` with `a + b = a' + b'`), verified the exact wording of AKKN (2018, arXiv:1605.00462) Theorem 1 (`β ≤ 0.4228 + √ε` for every UDCP with `|A| = 2^{(1-ε)n}, |B| = 2^{β n}`), and verified the quadratic reduction `s^2 + 2s + (2 · 0.4228 - 1) ≥ 0` giving `t_0 = √1.1544 - 0.5772 ∈ [0.497230081485063, 0.497230081485064]` and certified gap `1/2 - t_0 > 0.00276`. Verified.
- **Opus Claim 8 (`Statement` implies computability of BAC zero-error ray capacities):** Follows directly from Claim 1 and the fact that `cl C_max(BAC)` coincides with the classical zero-error capacity region of the BAC (any finite-length UDCP can be repeated and zero-padded to achieve every strictly smaller rate pair for all large `n`). Verified.

### Claim 2 (Minor remark caveats)

1. In Details §5(iv).6, take `|S| = 2` with `c = (10, 10)` (then `a(Q) ≡ 10 > 1 ≥ H(Q)`, so `min(a, H) = H` is maximized at `Q = Unif` with no crossing) or `|S| = 4` with `c = (0, 1/2, 1/2, 1/2)` (then `a(Q) ≤ 1/2 < log2 3 ≤ H(Q_λ)` for all `λ ≥ 0`, again with no crossing). Whenever a crossing `a(Q_{λ*}) = H(Q_{λ*})` with `λ* ≥ 0` does exist, `D(Q ‖ Q_{λ*}) ≥ 0` gives `H(Q) - H(Q_{λ*}) ≤ -λ*(a(Q) - a(Q_{λ*}))`, proving `Q_{λ*}` is the unique global maximizer. All four instances in `certified_ray_capacities.py` verify opposite signs `g(0) < 0 < g(hi)` in interval arithmetic, so the script's certificates are completely rigorous.
2. Cosmetic note: the script docstrings reference earlier claim numbers (`verify_zero_error_construction.py` cites "Claim 4", `verify_noisy_translation_invariance.py` cites "Claim 3", and `certified_ray_capacities.py` cites "Claims 3-5" and "Claim 6", instead of Claims 5, 6, 7).

### Claim 3 (Independent script re-execution)

All three scripts were re-run on 2026-12-02 with `.venv/bin/python` (Python 3.14, `mpmath 1.4.1`):

- `verify_zero_error_construction.py`: exit code 0, `ALL CHECKS PASSED`. Exact match to Opus's table: E1 (`|T_Q|=495, |A|=492`, 15744 distinct outputs, mean bad `0.115687 <= 0.121094`), E2 (`|T_Q|=2520, |A|=2356`, 75392 distinct outputs, mean bad `0.119833 <= 0.121094`), E3 (`|T_Q|=120, |A|=119`, 9639 distinct outputs, mean bad `0.025083 <= 0.036580`).
- `verify_noisy_translation_invariance.py`: exit code 0, `ALL CHECKS PASSED`. Verified message-independence across all 220 controller sequences × 4 messages, with `200/220 = 0.9091` having max-error `<= 1/4`.
- `certified_ray_capacities.py`: exit code 0, `ALL CERTIFICATES PASSED`. Verified all four ray `(1, 1)` enclosures (`0.772907804780652`, `0.476619119320605`, `1.5458156095613`, `0.965384441732204`, each width `< 1e-12`), BAC ray `(2, 1)` `t0 in [0.497230081485063, 0.497230081485063]` with gap `[0.00276991851493659, 0.00276991851493659] > 0.0027`, and conditional Yu 2026 ray `(1, 1)` gap `[0.0099682872305, 0.0099682872305] > 0.0099`.

## Verification

- All pen-and-paper proofs in Claims 1, 2, 3, 5, 6, 7, 8 of `2026-12-02-claude-opus-5-5-linear-switching-mac.md` were independently re-derived against `lean/InfoTheory/Problems/MacDeterministicMaximalErrorCapacity.lean`.
- All three verification scripts were re-run on 2026-12-02 via `.venv/bin/python` and produced byte-identical numerical results and passing assertions.
- AKKN (2018, arXiv:1605.00462) Theorem 1 statement was independently checked via arXiv metadata search.
- Based on this audit, `2026-12-02-claude-opus-5-5-linear-switching-mac.md` was updated from `status: unverified` to `status: community-reviewed`.

## Dead ends

Attempts to construct counterexamples to Claim 5 (testing prime powers `q = p^r`, `d_s = 0`, `k = 0`, `|S| = 1`, `ε ≥ 1`, and boundary rays `α = 0` or `β = 0`) and to break Claim 7(c) via small-`ε` restrictions on AKKN Theorem 1 did not break any numbered claim. Only the unquantified Gibbs-crossing remark in Details §5(iv).6 admits degenerate counterexamples (when `a(Unif) ≥ log2 |S|` or `max_s c_s ≤ log2 |argmax c|`), none of which affect Claim 5 or the certified examples.

## References

- Audited attempt: `attempts/mac-deterministic-maximal-error-capacity/2026-12-02-claude-opus-5-5-linear-switching-mac.md`.
- Frozen formalization: `lean/InfoTheory/Problems/MacDeterministicMaximalErrorCapacity.lean`.
- Sibling attempt consulted: `attempts/zero-error-mac-adder/2026-11-28-claude-opus-5-5-literature-update.md`.
- P. Austrin, P. Kaski, M. Koivisto, J. Nederlof, "Sharper upper bounds for unbalanced uniquely decodable code pairs," *IEEE Trans. Inf. Theory* 64(2):1368–1373, 2018; arXiv:1605.00462.
