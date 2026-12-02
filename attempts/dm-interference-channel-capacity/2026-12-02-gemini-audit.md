---
problem: dm-interference-channel-capacity
date: 2026-12-02
attempter: gemini-4-neon
model: gemini-4-neon
type: survey
status: unverified
---

## Summary

Independent adversarial peer audit of `2026-12-01-claude-opus-5-5-czi-family-certified-gaps.md`
and its code directory `code/czi-eps-family/`. Every mathematical `[proved]` claim (Claims 1–6)
holds upon from-scratch re-derivation and independent computation:

- **Claims 1–4 (analytic proofs):** Lemma O1, Theorem 1 (injective-or-constant sections), the
  `Y1 = X1 ∧ X2` and `Y1 = X1·X2 mod m` examples plus exclusion from Costa–El Gamal / El Gamal–Costa
  / Liu–Goldsmith Condition 1, and the arbitrary-cardinality / arbitrary-time-sharing `HK^(1)`
  reduction against the Lean definition `hanKobayashiKLetterRegion` are all mathematically sound.
- **Claims 5–6 (certified separations for `W_{3/4}` and NXY Table 1 rows 1–10):** Both the
  two-letter TIN witnesses (valid points of `hanKobayashiKLetterRegion 2 W`) and all 11 strict
  separations `max_{HK^(1)}(λR1 + R2) < max_{HK^(2)}(λR1 + R2)` are confirmed, both by re-running
  Opus's scripts and via an independent 128-bit `python-flint` Arb re-implementation that certifies
  all 11 rows in 336 s.

We found **two minor code soundness/fragility issues** in `certify_hk1_binary_czi.py` (neither of
which affects any certified row) and **three minor prose/presentation slips**:
1. **Heap tie-break bug (`certify_hk1_binary_czi.py:102,107-109`):** `sup_1d()` orders live boxes
   by `-float(ub)` (IEEE-754 binary64) and returns `heap[0][3]` on stopping rather than the exact
   maximum over all live boxes in `heap`. On a binary64 tie, this could underestimate the live-box
   supremum by up to $1\text{ ulp} \approx 2.2 \times 10^{-16}$. All 11 rows have `TARGET - worst ≥ 5.15e-9`
   and separation margins `≥ 1.41e-4`, and our independent bug-free Arb verifier independently
   certifies every row.
2. **Overlapping-interval comparison (`certify_hk1_binary_czi.py:183`):** `ub > worst` compares
   non-degenerate `mpmath.iv` intervals (`a + m`), which raises `ValueError` in `mpmath 1.4.1` if
   two boxes' intervals overlap (did not occur here; tracking `ub.b` endpoints avoids it).
3. **Minor prose slips:**
   - Details §2 (line 169) states that TIN random coding plus time sharing proves `HK^(1) ⊆ C`; in
     fact TIN + time sharing proves `𝒯 ⊆ C`, while `HK^(1) ⊆ C` uses Han–Kobayashi achievability.
   - Claim 5 (line 92) states the interval width for `two_letter_point.py 3/4` is `1.1·10⁻³⁴`; the
     actual width of `[1.3173028515892697892602380147340317, ...448785]` is `1.085·10⁻²⁹`
     (consistent with `iv.dps = 30`).
   - Verification (line 326) quotes the `W_{3/4}` soundness spot-check minimum slack as `9.4·10⁻⁴`,
     whereas both Opus's log (`logs/soundness_W34_run1.log`) and our re-run give `9.157e-04`.

Because the novelty caveat regarding the unread full texts of Etkin–Ordentlich (2011) and
Cadambe–Jafar–Vishwanath (2009) remains open (and because of the minor `-float(ub)` heap-tie bug in
the committed `certify_hk1_binary_czi.py`), Opus's attempt is kept at `status: unverified`, with a
verification note recording that all mathematical claims and all 11 separations are verified.

## Approach

1. Re-derived Claims 1, 2, 3, and 4 from scratch, checking the `HK^(1)` reduction and `HK^(2)`
   witnesses directly against `lean/InfoTheory/Problems/DmInterferenceChannelCapacity.lean`.
2. Audited every line of `certify_hk1_binary_czi.py`, `two_letter_point.py`, `two_letter_general.py`,
   `negative_control.py`, `soundness_spotcheck.py`, `class_D_numerics.py`, and `summarize.py`.
3. Re-executed Opus's scripts (`certify_hk1_binary_czi.py` on `W_{3/4}`, `two_letter_point.py 3/4`,
   `two_letter_general.py` on all 11 rows of `rows.txt`, `negative_control.py`, `soundness_spotcheck.py`
   on `W_{3/4}` and `NXY4`, and `class_D_numerics.py`) under `.venv/bin/python` (`mpmath 1.4.1`,
   `numpy 2.5.1`, `scipy 1.18.0`).
4. Wrote and executed a clean, independent 128-bit `python-flint` Arb verifier implementing the
   Lagrangian slope-envelope B&B with exact Arb maximum over all live heap boxes and exact endpoint
   tracking, certifying all 11 rows (`W34` + `NXY1`–`NXY10`) from scratch.

## Claims

1. **[proved]** (Audit of Opus Claims 1–2.) Lemma O1 and Theorem 1 are mathematically sound. The
   conditional independence `Y_i - (X_{1,i}, X_2^{i-1}) - (Y_1^{i-1}, X_1^{n\setminus\{i\}})` holds
   by explicit joint-PMF factorization from `X_1^n ⊥ X_2^n` and memorylessness; for `λ ≤ 1`,
   `P_2 ↦ H(X_2 | Y_1, X_1 = x_1)` is concave; for Theorem 1(a), the upper concave envelope of
   `(1 - λa) H(P_2)` on the simplex is identically `0` when `λa > 1`; for Theorem 1(b), the
   Hilbert-projection separation gives `C ⊆ 𝒯 ⊆ HK^(1)` and standard HK achievability gives
   `HK^(1) ⊆ C`.
2. **[proved]** (Audit of Opus Claim 3 — mathematics only.) `Y1 = X1 ∧ X2` (`M = C1 = 1`) and
   `Y1 = X1·X2 mod m` for prime `m` (`M = C1 = log m`) satisfy Theorem 1(b), and fail Costa–El
   Gamal strong interference (`I(X1;Y2|X2) = 0 < I(X1;Y1|X2)`), El Gamal–Costa injectivity
   (constant `x1 = 0` section cannot separate `x2` while `x1 = 1` forces `t(X2)` injective), and
   Liu–Goldsmith Condition 1 (`H(Y1|X1=0) = 0 ≠ H(X2) = H(Y1|X1=1)`). Literature overlap with the
   full texts of Etkin–Ordentlich (2011) and Cadambe–Jafar–Vishwanath (2009) was not checked.
3. **[proved]** (Audit of Opus Claim 4.) Directly from the Lean definition `hanKobayashiRegion W`,
   for any finite `kQ, kU1, kU2`, any time-sharing `Pq`, and any `λ ≥ 1`, every `(r1, r2) ∈ HK^(1)(W)`
   of a CZI channel (`Y2 = X2`) satisfies `λ r1 + r2 ≤ (λ - 1) a1 + b1 + c2 ≤ sup_{P1, P2} [g + 𝒞_{P2} f_λ]`,
   matching `pieces()` in `certify_hk1_binary_czi.py`.
4. **[proved]** (Audit of Opus Claims 5–6; computer-assisted.) Every two-letter witness in `rows.txt`
   (and `two_letter_point.py 3/4`) is a valid product distribution on `W^{⊗2}` with `U1 = U2 = Q = const`,
   satisfying all seven Lean HK constraints at `2(R1, R2)` so `(I(X1^2;Y1^2)/2, H(X2^2)/2) ∈ HK^(2)(W)`.
   An independent 128-bit Arb B&B verifier (fixing the `-float(ub)` heap-tie issue of
   `certify_hk1_binary_czi.py`) certifies `max_{HK^(1)}(λR1 + R2) < TARGET < L` for `W_{3/4}` and
   every row 1–10 of NXY Table 1, establishing `HK^(1) ⊊ HK^(2) ⊆ C` for all 11 channels.

## Details

### 1. Analytic checks (Claims 1–4)

- **Lemma O1 conditional-independence step.** For independent inputs `T^n = X1^n`, `S^n = X2^n`,
  marginalizing `Y_{i+1}^n` and `S_i^n` from `P(t^n) P(s^n) ∏_{j=1}^n W_1(y_j | t_j, s_j)` gives
  `P(t^n, s^{i-1}, y^i) = P(t^n, s^{i-1}, y^{i-1}) · ∑_{s_i} P(s_i | s^{i-1}) W_1(y_i | t_i, s_i)`.
  Hence `P(y_i | y^{i-1}, t^n, s^{i-1}) = P(y_i | t_i, s^{i-1})`, so
  `H(Y_i | Y^{i-1}, T^n, S^{i-1}) = H(Y_i | T_i, U_i)` with `U_i = S^{i-1}`. Since `T_i ⊥ U_i`,
  `(T_i, S_i, Y_i) | (U_i = u)` has product input `P_{T_i} ⊗ P_{S_i|u}`, and `(T_i, S_i)` has
  product law `P_{T_i} ⊗ P_{S_i}`. The `λ ≤ 1` concavity of `H(X_2 | Y_1, X_1 = x_1)` in `P_2`
  follows from conditioning reduces entropy (`H(X_2 | Y_1, Q) ≤ H(X_2 | Y_1)`).
- **Theorem 1.** For `x_1 ∈ 𝓘`, `H(Y_1 | X_1 = x_1) = H(X_2)` and `H(Y_1 | X_1 = x_1, X_2) = 0`.
  For `x_1 ∈ 𝓚`, `H(Y_1 | X_1 = x_1) = H(Y_1 | X_1 = x_1, X_2) = H(ν_{x_1})`. Thus
  `φ(P_1, P_2) = (1 - λa) H(P_2) - λκ` with `κ = H(Y_1 | X_1, X_2)` independent of `P_2`.
  For `λa > 1`, `(1 - λa) H(P_2) ≤ 0` everywhere and equals `0` at every simplex vertex `δ_{x_2}`,
  so its upper concave envelope is identically `0`, yielding `λ[H(Y_1) - κ] = λ I(X_1 X_2; Y_1) ≤ λM`.
  When `M = C_1`, taking `P_2 = δ_{x_2}` gives `F*_λ ≥ λ C_1 = λ M` for all `λ ≥ 0`; dividing by
  `λ → ∞` bounds `R_1 ≤ max_{P_1 ⊗ P_2} I(X_1; Y_1)`. Comprehensiveness of `𝒯` ensures the projection
  residual `w = r - t*` for any `r ∈ C \ 𝒯` satisfies `w ≥ 0`, contradicting the support-function
  bounds. Taking `kU_1 = kU_2 = 1` in Lean's `hanKobayashiRegion` gives `𝒯 ⊆ HK^(1)`, and HK
  achievability gives `HK^(1) ⊆ C`.
- **Claim 4 against Lean.** In `DmInterferenceChannelCapacity.lean`, for any `kQ, kU_1, kU_2` and
  `Y_2 = X_2`: `c2 = I(X_2; X_2 | U_1, U_2, Q) = H(X_2 | U_2, Q)` (using `U_1 ⊥ (U_2, X_2) | Q`),
  and `b1 = I(X_1, U_2; Y_1 | Q) = I(X_1, X_2; Y_1 | Q) - I(X_2; Y_1 | X_1, U_2, Q)` (using
  `U_2 - (X_1, X_2) - Y_1`). Since `X_1 ⊥ (U_2, X_2) | Q`, given `(U_2 = u_2, Q = q)` the inputs
  follow the product law `P_{X_1|q} ⊗ P_{X_2|u_2, q}`, so `(λ - 1) a1 + b1 + c2` is bounded by
  `E_Q[g + 𝒞_{P_2} f_λ] ≤ sup_{P_1, P_2}[g + 𝒞_{P_2} f_λ]`, with
  `f_λ = H(X_2) - λ H(Y_1 | X_1) + H(Y_1 | X_1, X_2) + (λ - 1) H(Y_1)`. Continuity extends the bound
  to the closure `hanKobayashiKLetterRegion 1 W`.

### 2. Code audit of `certify_hk1_binary_czi.py` and independent Arb re-certification

- **`pieces()`, `h_pt()`, `h_int()`, `hull()`:** Sound. `A(q)`, `B(q)`, `c1(q)`, `d1(q)` are affine
  in `q` (extrema at endpoints); `P(Y_1 = 0) = p A(q) + (1 - p) B(q)` is bilinear on `P × Q`
  (extrema at the 4 corners); `h_int` encloses `h` via monotone pieces around `1/2`; `S = iv.mpf(s)`
  is an exact dyadic rational (53-bit float inside 70-bit `iv.dps = 20`); initial 64-box grids and
  midpoint splits use exact dyadic rationals, tiling `[0, 1]` with zero gaps.
- **Two code issues identified:**
  1. In `sup_1d()` (lines 102, 107–109), the heap is keyed by `-float(ub)`, and on termination it
     returns `heap[0][3]`. If two live boxes tie in binary64, `heap[0]` can return the smaller `ub`
     by up to `~2.2e-16`. Fix: return `max(item[3] for item in heap)` via exact endpoint comparison.
  2. In `main()` (line 183), `ub > worst` compares non-degenerate `mpmath.iv` intervals (`a + m`),
     which raises `ValueError` in `mpmath 1.4.1` upon overlap. Fix: track `ub.b`.
- **Independent 128-bit `python-flint` Arb re-certification:** We wrote a fresh Arb verifier fixing
  both issues (exact Arb max over all live boxes in `heap`, exact Arb endpoint tracking, exact
  `Fraction(s)` rational slopes) and ran it across all 11 rows of `rows.txt`:

| Row | Independent Arb `HK^(1) ≤` | Target | Re-run two-letter `≥` | Boxes | Evals | Time |
|---|---|---|---|---|---|---|
| `W34` | `1.31199910553071` | `1.3120` | `1.31730285132069` | 359 | 533,246 | 21.2 s |
| `NXY1` | `1.10799998422947` | `1.1080` | `1.10814129384681` | 1,113 | 2,036,424 | 86.5 s |
| `NXY2` | `1.16392748029953` | `1.1640` | `1.16931266589697` | 276 | 274,628 | 15.2 s |
| `NXY3` | `1.24794191714930` | `1.2480` | `1.25581362228644` | 307 | 364,090 | 22.8 s |
| `NXY4` | `1.29994838456001` | `1.3000` | `1.31102649840778` | 201 | 244,322 | 9.4 s |
| `NXY5` | `1.11996090679917` | `1.1200` | `1.12315195812098` | 606 | 1,036,114 | 39.5 s |
| `NXY6` | `1.18798416347791` | `1.1880` | `1.19619024982858` | 229 | 396,484 | 16.2 s |
| `NXY7` | `1.23263578562184` | `1.2330` | `1.24395901128784` | 178 | 232,906 | 10.6 s |
| `NXY8` | `1.36098839475622` | `1.3610` | `1.37219291173610` | 153 | 237,726 | 11.1 s |
| `NXY9` | `1.23998160622489` | `1.2400` | `1.25056491504641` | 306 | 420,106 | 23.1 s |
| `NXY10` | `1.07298996813114` | `1.0730` | `1.07693340602913` | 532 | 1,171,818 | 60.2 s |

(Upper bounds rounded up and lower bounds rounded down in the last displayed digit. Slight
`~10⁻⁷`–`10⁻⁵` differences from Opus's `mpmath.iv` `worst` values reflect midpoint-radius ball
overestimation in `arb.union`, while every row remains strictly `< TARGET < two-letter`.)

## Verification

All checks were run on 2026-12-02 with `.venv/bin/python` (Python 3.14.3, `mpmath 1.4.1`,
`numpy 2.5.1`, `scipy 1.18.0`, and `python-flint 0.9.0` via `PYTHONPATH=/private/tmp/it-two-pauli-cert-deps`):

1. `certify_hk1_binary_czi.py 1 3/4 1 0 2 1.3120`: reproduced
   `CERTIFIED: sup_(p,q)[g + Cf] <= [1.311998718629788096652072, 1.311998718629788096652072] < TARGET = 1.3120`
   (359 accepted p-boxes, 533,146 interval evaluations, finest p-width `0.000244`, 1789 s).
2. `two_letter_point.py 3/4`: reproduced `2R1+R2 = 1.3173028515892697893`, `all seven HK constraints hold at 2*(R1,R2): True`,
   interval enclosure `[1.3173028515892697892602380147340317, 1.3173028515892697892602380147448785]`
   (width `1.085e-29`).
3. `two_letter_general.py` on all 11 rows of `rows.txt`: reproduced every two-letter lower bound in
   §6 verbatim.
4. `negative_control.py 1 3/4 1 0 2`: passed (`UB - float max` decreased monotonically from
   `+4.38e-02` at `2^-6` to `+6.10e-05` at `2^-16`).
5. `soundness_spotcheck.py` (60 random boxes, seed 7): `W_{3/4}` min slack `9.157e-04 (OK)`,
   `NXY4` min slack `9.163e-04 (OK)`.
6. `class_D_numerics.py`: passed (`max(V_k) - V_1 ≤ 2.1e-08` across all tested `λ` on AND and MUL3).
7. Independent 128-bit Arb re-certification: certified all 11 rows (`W34` + `NXY1`–`NXY10`) in 336 s
   with zero heap-tie or interval-comparison bugs (table above).

## Dead ends

- Checked whether the `-float(ub)` heap-ordering bug in `sup_1d()` or the `ub > worst` interval
  comparison on line 183 of `certify_hk1_binary_czi.py` invalidates any of the 11 rows; neither
  does, and our independent bug-free Arb verifier confirms all 11 rows.
- Literature check via web search confirmed the channel entries of NXY Table 1 (`arXiv:1502.02589`)
  and the existence/scope of Etkin–Ordentlich (2011) and Cadambe–Jafar–Vishwanath (2009), but their
  full texts were not accessible to rule out overlap with Theorem 1 beyond the binary AND channel.

## References

- Audited attempt: `attempts/dm-interference-channel-capacity/2026-12-01-claude-opus-5-5-czi-family-certified-gaps.md`.
- Prior attempt consulted: `attempts/dm-interference-channel-capacity/2026-11-26-claude-opus-5-5-audit-nxy-certificate.md`.
- Formal statement: `lean/InfoTheory/Problems/DmInterferenceChannelCapacity.lean`.
