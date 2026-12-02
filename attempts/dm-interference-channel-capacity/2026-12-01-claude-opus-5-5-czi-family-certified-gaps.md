---
problem: dm-interference-channel-capacity
date: 2026-12-01
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

We study clean-Z-interference (CZI) channels, where `Y2 = X2`, and add four things to
`2026-11-26-claude-opus-5-5-audit-nxy-certificate.md`.

1. **A tight class.** We give an elementary single-letter outer bound for every CZI channel and
   every weight `λ ≥ 0` (Lemma O1). Two conditions make it equal to single-letter TIN for every
   `λ`: every `x1`-section of the interfering link `x2 → y1` is either an injective deterministic
   map or independent of `x2`; and `max I(X1X2;Y1) = max_{x2} C(x1 → y1 | x2)`. Under them
   `C = HK^(1)` (Theorem 1), so the frozen statement holds with `k = 1`. This class contains the binary channel
   `Y1 = X1 ∧ X2` (prior art, see Novelty) and the multiplicative channels `Y1 = X1·X2 (mod m)`.
2. **A one-parameter family that crosses the boundary.** We embed NXY's channel in the binary
   family `W_ε`, `P(Y1=0|x1,x2) = [[1, ε],[1, 0]]`. NXY's channel is `ε = 1/2`, and `Y1 = X1∧X2`
   is `ε = 1`, which is `k = 1` by Theorem 1.
3. **A certified gap 22 times larger.** At `ε = 3/4` we certify
   `max_{HK^(1)}(2R1+R2) ≤ 1.3119988 < 1.3173028 ≤ max_{HK^(2)}(2R1+R2)`. The two-letter scheme
   is explicit and simple: repetition on `X1^2`, and `X2^2` never `00`. The certified two-letter
   margin is `5.3·10⁻³`, against `2.4·10⁻⁴` for NXY's channel.
4. **All of NXY's Table 1 certified.** With the same interval code (a generic envelope
   certificate, needing no channel-specific lemma) we certify `HK^(1) ⊊ HK^(2)` for every channel
   in NXY Table 1. NXY proved only the first row.

Numerically, the two-letter gain at `λ = 2` grows from `3·10⁻⁶` (`ε = 0.1`) to `7.7·10⁻³`
(`ε ≈ 0.725`), then drops to below grid resolution for `ε ≥ 0.825`.

We did **not** improve the outer side of NXY's bracket `[1.1102, 1.2290]`. The Dead ends section
records why the natural single-letterisations cannot beat the old bound 1.2290.

## Approach

The frozen question is whether `C = HK^(k)` for some finite `k`. There are two kinds of useful
evidence: channels where `k = 1` provably suffices, and channels where `k = 1` provably fails,
ideally with margins large enough to survive later scrutiny.

The converse in Lemma O1 single-letterises `λ I(X1^n;Y1^n) + H(X2^n)` using the auxiliary
`U_i = X2^{i-1}`. Each term then becomes a concave envelope over the law of `X2`. The envelope is
trivial exactly when, for each `x1`, the conditional output entropy `H(Y1 | X1=x1, U)` is affine
in `H(X2|U)`. That is the "injective or constant section" condition. NXY's channel violates it:
its `x1 = 0` section is a Z-channel. So we deformed that section through the family `W_ε` and
mapped where the multi-letter gain lives.

For the certificates we replaced NXY's channel-specific Lemma 2, the closed-form envelope, with
a Lagrangian affine-majorant bound. Any slope gives a valid bound, so one interval code covers any
binary CZI channel and any `λ ≥ 1`.

Notation: `T = X1`, `S = X2`, `Y = Y1`, `p = P(X1=0)`, `q = P(X2=0)`, and `h` is the binary
entropy in bits. `F*_λ := max_{P1⊗P2} [λ I(X1;Y1) + H(X2)]` is the single-letter value of
treating interference as noise (TIN). `HK^(k)` is `hanKobayashiKLetterRegion k W`, and `C` is
`icCapacityRegion W`.

## Claims

1. **[proved]** (Lemma O1: single-letter outer bound for every CZI channel.) For every DM-IC with
   `Y2 = X2` and every `λ ≥ 0`,
   `max_C(λR1 + R2) ≤ max_{P1,P2} [ λ H(Y1) + 𝒞_{P2}[ H(X2) − λ H(Y1|X1) ](P1,P2) ]`.
   Here `H(Y1)` and `H(Y1|X1)` are evaluated at the product input `P1⊗P2`, and `𝒞_{P2}` is the
   upper concave envelope over the law of `X2` with `P1` fixed. For `λ ≤ 1` the bracket is
   already concave in `P2`, so the bound equals `F*_λ`. This gives a three-line proof of NXY
   Prop. 2 (TIN is optimal for `λ ≤ 1`).
2. **[proved]** (Theorem 1: injective-or-constant sections.) Suppose the alphabet `𝒳1` splits as
   `𝓘 ⊔ 𝓚`. For `x1 ∈ 𝓘`, `y1 = φ_{x1}(x2)` with `φ_{x1}` injective. For `x1 ∈ 𝓚`, `W1(·|x1,x2) = ν_{x1}`
   does not depend on `x2`. Let `M := max_{P1⊗P2} I(X1X2;Y1)` and
   `C1 := max_{x2} max_{P1} I(X1;Y1 | X2 = x2)`. Then:
   (a) for all `λ ≥ 0`, `max_C(λR1+R2) ≤ max{F*_λ, λM}`;
   (b) if `M = C1`, then `C(W) = conv-closure of ∪_{P1⊗P2} [0, I(X1;Y1)]×[0, H(X2)] = HK^(1)(W)`.
   So the frozen statement holds with `k = 1`, modulo the standard achievability of TIN with time
   sharing.
3. **[proved]** (Examples.) Theorem 1(b) applies to `Y1 = X1 ∧ X2` (binary; `= W_1`) and to
   `Y1 = X1·X2 mod m` for prime `m`. Neither is a strong-interference channel. Neither is
   El Gamal–Costa injective deterministic. Neither satisfies Liu–Goldsmith's Condition 1. For the
   binary AND channel, the capacity region was already known (see Novelty check).
4. **[proved]** (HK^(1) reduction for any CZI channel and `λ ≥ 1`; this is NXY Lemma 1, "≤" direction,
   re-derived against the Lean region.) Every `r ∈ HK^(1)(W)` satisfies
   `λ r1 + r2 ≤ sup_{P1,P2} [ g + 𝒞_{P2} f_λ ]`. Here `g = I(X1X2;Y1)` and
   `f_λ = H(X2) − I(X2;Y1|X1) + (λ−1) I(X1;Y1)`, both at the product input `P1⊗P2`.
5. **[proved]** (Computer-assisted: a new certified separation.) For `W_{3/4}` (`P(Y1=0|x1,x2) = [[1, 3/4],[1, 0]]`),
   `max_{HK^(1)}(2R1+R2) ≤ 1.3119988 < 1.3173028 ≤ max_{HK^(2)}(2R1+R2)`.
   The float value of the left-hand side is `1.3102154`.
   Hence `HK^(1)(W_{3/4}) ⊊ HK^(2)(W_{3/4}) ⊆ C(W_{3/4})`, with certified margin `5.3·10⁻³`.
   The two-letter point (`two_letter_point.py`) is `P(X1^2=00) = 0.43626`,
   `P(X1^2=11) = 0.56374`; `P(X2^2=01) = P(10) = 0.338824`, `P(11) = 0.322352`, `P(00) = 0`.
   It gives `R1 = 0.2625092119`, `R2 = 0.7922844278` and
   `2R1+R2 = 1.31730285158926978926…`, enclosed in an interval of width `1.1·10⁻³⁴`.
   All seven Lean HK constraints hold on `W^{⊗2}`.
6. **[proved]** (Computer-assisted: NXY Table 1, rows 2–10.) For each of the nine channels and
   weights in rows 2–10 of NXY Table 1, we certify `max_{HK^(1)}(λR1+R2) ≤ U < L`, where `L` is
   the interval-enclosed value of an explicit two-letter TIN point in `HK^(2)`. So
   `HK^(1) ⊊ HK^(2) ⊆ C` for each of these channels, with certified margins `L − U` between
   `3.2·10⁻³` and `1.14·10⁻²` (Details §6). NXY state these rows as numerical findings and prove
   only row 1, which the 2026-11-26 attempt certified (`≤ 1.1078`). As an independent cross-check,
   the generic code here certifies row 1 at the looser threshold `≤ 1.1080 < 1.1081412`.
7. **[heuristic]** (Numerical evidence: map of the family `W_ε` at `λ = 2`.) Table in Details §7. The best two-letter
   gain over `HK^(1)` is positive and increasing on `ε ∈ [0.1, 0.725]`, peaking near
   `7.7·10⁻³`. It is `3.6·10⁻⁴` at `ε = 0.8`, and for `ε ∈ {0.825, …, 0.95}` it is
   indistinguishable from the HK^(1) grid error (`< 10⁻⁶`). At `ε = 1` it is exactly 0
   (Claim 2). The `ε ≥ 0.825` entries do **not** rule out gains at `k ≥ 4` or with other structures.
8. **[conjectural]** For `W_ε` and `λ = 2` there is a threshold `ε* ∈ (0.80, 0.825)` with
   `max_C(2R1+R2) = max_{HK^(1)}(2R1+R2)` for `ε ≥ ε*`. Our only evidence is Claim 7. Lemma O1
   cannot prove it. Its bound is always `≥ λ = 2`: take `p = 0`, where the envelope of
   `(1−λ)h` is 0, and `q = 1/2`. Numerically, `F*_2(ε) < 2` for every tested `ε < 1`
   (Dead ends).
9. **[heuristic]** (Numerical evidence from two dead-end searches on NXY's channel `W_{1/2}`, `λ = 2`.) (i) Repetition
   codes `X1^k ∈ {0^k, 1^k}` with optimised `X2^k` give `1.10814, 1.11020, 1.10889, 1.10889,
   1.10609, 1.10360, 1.10137` for `k = 2..8`. So `k = 3` is the best repetition length, and longer
   blocks of this type do not raise the lower bound `1.1102046`. (ii) A non-trivial `U2`
   (`|U2| ≤ 3`) in the three-letter HK region found nothing above the three-letter TIN value.

## Details

### 1. Lemma O1

Take a length-`n` code. Let `T^n = X1^n`, `S^n = X2^n` (independent), and `Y^n = Y1^n`. Fano gives
`n(λR1 + R2) ≤ λ I(T^n;Y^n) + H(S^n) + nε_n`, since `Y2^n = S^n` and `I(S^n;S^n) = H(S^n)`.

Put `U_i := S^{i-1}`. Then:

* `H(S^n) = Σ_i H(S_i|U_i)`.
* `H(Y^n) ≤ Σ_i H(Y_i)`.
* `H(Y^n|T^n) = Σ_i H(Y_i|Y^{i-1},T^n) ≥ Σ_i H(Y_i|Y^{i-1},T^n,S^{i-1}) = Σ_i H(Y_i|T_i,U_i)`.

The last equality holds because, given `(T^n, S^{i-1})`, `Y^{i-1}` depends only on the channel noise of
letters `< i`, and `(S_i, noise_i)` is independent of `T^{n∖i}`. Since `U_i ⊥ T_i`,
`H(Y_i|T_i,U_i) = Σ_u P(U_i=u) H(Y1|X1)|_{P_{T_i} ⊗ P_{S_i|U_i=u}}`. Therefore

`λ I(T^n;Y^n) + H(S^n) ≤ Σ_i [ λ H(Y_i) + E_u φ(P_{T_i}, P_{S_i|U_i=u}) ]`, with `φ(P1,P2) := H(X2) − λ H(Y1|X1)`.

Next, `E_u φ(P_{T_i}, P_{S_i|u}) ≤ 𝒞φ(P_{T_i}, P_{S_i})`, because `E_u P_{S_i|u} = P_{S_i}`. Also
`H(Y_i)` is evaluated at `P_{T_i}⊗P_{S_i}`. Each summand is therefore at most the stated maximum.

For `λ ≤ 1`, write `φ = (1−λ)H(X2) + λ Σ_{x1} P1(x1)[H(X2|Y1,X1=x1) − H(Y1|X2,X1=x1)]`. Every
term is concave in `P2` (a conditional entropy for a fixed channel is concave in the input law,
and `H(Y1|X2,x1)` is linear). So `𝒞φ = φ`, and the bound is
`λ H(Y1) − λ H(Y1|X1) + H(X2) = λ I(X1;Y1) + H(X2)`. This is NXY Prop. 2. ∎

### 2. Theorem 1

For `x1 ∈ 𝓘`, `H(Y1|X1=x1, U=u) = H(S|U=u)` (injective map). For `x1 ∈ 𝓚`,
`H(Y1|X1=x1, U=u) = H(ν_{x1})`. With `a := P1(𝓘)` and `κ := Σ_{x1∈𝓚} P1(x1) H(ν_{x1}) = H(Y1|X1,X2)`,
the function `φ(P1, P2) = (1 − λa) H(P2) − λκ` is affine in `H(P2)`.

* If `λa ≤ 1`, `φ` is concave in `P2`, so `𝒞φ = φ`. The summand becomes
  `λ H(Y1) − λ a H(X2) − λκ + H(X2) = λ I(X1;Y1) + H(X2) ≤ F*_λ`.
* If `λa > 1`, then `φ + λκ = (1−λa)H(P2)` is `≤ 0` and vanishes at every vertex of the simplex.
  Its concave envelope is therefore `0`, and the summand is `λ[H(Y1) − κ] = λ I(X1X2;Y1) ≤ λM`.

This proves (a).

For (b), first take `P2 = δ_{x2}`. This gives `F*_λ ≥ λ I(X1;Y1|X2=x2)` for every `x2` and `P1`. So
`F*_λ ≥ λ C1 = λ M`, and `max_C(λR1+R2) ≤ F*_λ` for every `λ ≥ 0`. For the direction `(1,0)`,
`max_C R1 ≤ F*_λ/λ ≤ max_{P1⊗P2} I(X1;Y1) + log|𝒳2|/λ`, which tends to the single-letter maximum.

Let `𝒯` be the TIN region (closed convex hull of the rectangles). `𝒯` is compact, convex and
comprehensive. If `r ∈ C ∖ 𝒯`, let `t*` be the nearest point of `𝒯` to `r` and set `w = r − t*`.
Then `w ≥ 0`: if `w1 < 0`, then `t*_1 > r_1 ≥ 0`, and moving `t*` left inside `𝒯` would strictly
decrease the distance. Also `w·r > max_𝒯 w·x`. This contradicts the support-function bounds above.
So `C ⊆ 𝒯`.

Conversely, `𝒯 ⊆ HK^(1)`: take `U1 = U2 = const` and use `Q` for time sharing. All seven Lean
constraints reduce to `R1 ≤ I(X1;Y1|Q)`, `R2 ≤ H(X2|Q)` and their sums. Finally `HK^(1) ⊆ C` by HK
achievability, or more elementarily by TIN random coding plus time sharing. ∎

### 3. Examples (Claim 3)

* **`Y1 = X1 ∧ X2`.** `𝓘 = {1}` (identity), `𝓚 = {0}` (`ν = δ_0`). `M = max h(P(X1=1)P(X2=1)) = 1`,
  and `C1 = 1` at `x2 = 1`.
* **`Y1 = X1 X2 mod m`.** `𝓘 = 𝒳1 ∖ {0}`, `𝓚 = {0}`. `M ≤ log m = C1` at `x2 = 1`.

Why the known classes do not cover these channels:

* **Strong interference** would need `I(X1;Y1|X2) ≤ I(X1;Y2|X2) = 0`, which fails.
* **El Gamal–Costa** would need `Y1 = f(X1, t(X2))` with `t ↦ f(x1,t)` injective for every `x1`.
  Because the `x1 = 1` section is injective, `t` must separate all `x2`, and then the `x1 = 0`
  section (constant) is not injective.
* **Liu–Goldsmith Condition 1** asks that `H(Y1|X1=x1)` not depend on `x1`. Here it is `0` for
  `x1 = 0` and `H(X2)` for `x1 = 1`.

Code `code/czi-eps-family/class_D_numerics.py` confirms numerically that no `k ≤ 3` (AND) or
`k ≤ 2` (MUL3) TIN scheme beats `V_1`. This is a sanity check only, not part of the proof.

### 4. Reduction (Claim 4)

In the Lean region, `a1 = I(X1;Y1|U2,Q)`, `b1 = I(X1,U2;Y1|Q)`, and
`c2 = I(X2;Y2|U1,U2,Q) = H(X2|U2,Q)`. The last equality uses `Y2 = X2` and `U1 ⊥ (U2,X2) | Q`.

For `λ ≥ 1`, `λr1 + r2 = (λ−1) r1 + (r1+r2) ≤ (λ−1) a1 + b1 + c2`. The chain rule
`I(X1,U2;Y1|Q) = I(X1X2;Y1|Q) − I(X2;Y1|X1,U2,Q)` (because `U2 – (X1,X2) – Y1`) gives

`(λ−1)a1 + b1 + c2 = E_Q[ g(P_{X1|Q}, P_{X2|Q}) + Σ_{u2} p(u2|Q) f_λ(P_{X1|Q}, P_{X2|u2,Q}) ]`.

The inner sum is at most `𝒞 f_λ` at the mean `P_{X2|Q}`. Taking the supremum over `Q` and the
closure does not change the value.

For a binary CZI channel with matrix `[[α, β],[γ, δ]]` (rows `x1`, columns `x2`, entries
`P(Y1=0|·)`), let `A = qα + (1−q)β` and `B = qγ + (1−q)δ`. Then:

* `H(Y1) = h(pA + (1−p)B)`;
* `H(Y1|X1) = p h(A) + (1−p) h(B)`;
* `H(Y1|X1,X2) = p[q h(α) + (1−q)h(β)] + (1−p)[q h(γ) + (1−q) h(δ)]`;
* `g = H(Y1) − H(Y1|X1X2)`;
* `f_λ = h(q) − λ H(Y1|X1) + H(Y1|X1X2) + (λ−1) H(Y1)`.

For `W_ε`, `f_2 = (2p−1)h(q) − 2p h((1−q)(1−ε)) + p(1−q)h(ε) + h((1−q)(1−pε))`. At `ε = 1/2` this
is NXY's eq. (13).

### 5. The certificate (Claims 5 and 6)

The key observation needs no structural envelope lemma. For any real `s`, the affine function
`q ↦ s q + sup_{q'} [f(p,q') − s q']` majorises `f(p,·)`, hence also `𝒞f(p,·)`. So for a
`p`-interval `P` and any slope `s_P`:

`sup_{p∈P,q} [g + 𝒞f] ≤ sup_{p∈P, q∈[0,1]} [g + s_P q] + sup_{p∈P, q'∈[0,1]} [f − s_P q']`.

How `certify_hk1_binary_czi.py` evaluates this:

* **Slope choice.** `s_P` is chosen numerically, in floats: it is the slope of the grid envelope
  at the grid maximiser for the midpoint of `P`. Any value is valid.
* **Inner bounds.** Each of the two sups is bounded by a 1-D best-first interval branch-and-bound
  in `q`. It starts from 64 boxes, prunes against interval lower bounds at box midpoints, and stops
  when (max upper bound − best lower bound) `< max(10⁻⁵, 2|P|)` or the top box is narrower than
  `max(10⁻⁷, |P|/4)`.
  It returns the max upper bound over the live boxes.
* **Outer loop.** `P` is bisected (64 initial boxes) until the sum is below the target.
* **Arithmetic.** Everything is in `mpmath.iv` at 20 digits with outward rounding.
* **Enclosures.** `h` on an interval is enclosed through its monotone pieces. `P(Y1=0)` is bilinear
  in `(p,q)`, so its range is the hull of the four corner values. `A`, `B`, `H(Y1|X1,X2)` are
  affine in `q`, so they are evaluated at the endpoints. The matrix entries, `λ` and the target are
  read as exact rationals.

This replaces the closed-form NXY Lemma 2 used in the 2026-11-26 attempt.

The two-letter lower bounds come from `two_letter_general.py`. A float search (seed 0, 40 random
plus 2 structured starts) is rounded to exact rationals with 6-decimal entries. The result is
still a distribution, so it is a rigorous point. Its value `(λ I(X1^2;Y1^2) + H(X2^2))/2` is
enclosed in `mpmath.iv` (30 digits). All points use `U1 = U2 = Q = const`, so they lie in
`{r : 2r ∈ R_HK(icPower W 2)} ⊆ HK^(2)`. For `W_{3/4}`, `two_letter_point.py` independently builds
all eight Lean quantities `a1…d2` on `W^{⊗2}` in 50 digits and checks all seven constraints.

### 6. Results

The certificate runs (`logs/certify_*.log`) and the two-letter enclosures
(`logs/two_letter_*.log`) give the following. The "NXY" columns are the numbers printed in NXY Table 1.

| row | channel `[[α,β],[γ,δ]]` | λ | NXY `max_Rhk` | our float HK1 | **certified HK1 ≤** | **two-letter point ≥** | margin | NXY `max_Rtwo` |
|---|---|---|---|---|---|---|---|---|
| `W_{3/4}` | [[1, 3/4],[1, 0]] | 2 | – | 1.310216 | **1.3119988** | **1.3173028** | 5.30e-3 | – |
| NXY 1 | [[1, 0.5],[1, 0]] | 2 | 1.107516 | 1.107516 | **1.1080000** | **1.1081412** | 1.41e-4 | 1.108141 |
| NXY 2 | [[0.204581, 0.364813],[0.030209, 0.992978]] | 2.5 | 1.159383 | 1.159384 | **1.1639047** | **1.1693126** | 5.41e-3 | 1.169312 |
| NXY 3 | [[0.591419, 0.865901],[0.004021, 0.898113]] | 3 | 1.241521 | 1.241521 | **1.2479943** | **1.2558136** | 7.82e-3 | 1.255814 |
| NXY 4 | [[0.356166, 0.073253],[0.985504, 0.031707]] | 3 | 1.292172 | 1.292172 | **1.2999397** | **1.3110264** | 1.11e-2 | 1.311027 |
| NXY 5 | [[0.287272, 0.459966],[0.113711, 0.995405]] | 3 | 1.117253 | 1.117253 | **1.1199589** | **1.1231519** | 3.19e-3 | 1.123151 |
| NXY 6 | [[0.429804, 0.147712],[0.948192, 0.002848]] | 4 | 1.181392 | 1.181392 | **1.1879677** | **1.1961902** | 8.22e-3 | 1.196189 |
| NXY 7 | [[0.068730, 0.443630],[0.011377, 0.954887]] | 4 | 1.223409 | 1.223409 | **1.2325956** | **1.2439590** | 1.14e-2 | 1.243958 |
| NXY 8 | [[0.969199, 0.564440],[0.954079, 0.061409]] | 5 | 1.351229 | 1.351230 | **1.3609521** | **1.3721929** | 1.12e-2 | 1.372191 |
| NXY 9 | [[0.943226, 0.447252],[0.950791, 0.024302]] | 5 | 1.231254 | 1.231271 | **1.2399794** | **1.2505649** | 1.06e-2 | 1.250564 |
| NXY 10 | [[0.943292, 0.045996],[0.589551, 0.202487]] | 6 | 1.069405 | 1.069407 | **1.0729899** | **1.0769334** | 3.94e-3 | 1.076932 |

Certified upper bounds are rounded up and two-letter lower bounds rounded down, both in the last
digit shown. The two-letter distributions, given as exact rationals, are in `rows.txt`. Every one
uses repetition on `X1^2` (`P(01) = P(10) = 0`), as NXY's §2.2 intuition suggests.

Our float HK1 for row 9 is `1.7·10⁻⁵` above NXY's printed `max_Rhk`, so NXY's value appears to be
a slight underestimate. The certified bound is unaffected. Wall times under heavy machine load
(11 runs in parallel) were 450–2300 s per row; the bounds are deterministic, and the second runs
reproduced them digit for digit.

### 7. The family `W_ε` at `λ = 2` (`eps_scan.py 2 …`, float, not certified)

`HK1` is from NXY Lemma 1 on a `801 × 2001` grid, so it is slightly low, by about `10⁻⁶`. `V_k`
is the best `k`-letter TIN value found. `B*` is the Lemma O1 bound.

| ε | HK1 | V2 | V3 | V2−HK1 | V3−HK1 | B* |
|---|---|---|---|---|---|---|
| 0.1 | 1.003634 | 1.003637 | 1.003640 | 3.2e-6 | 6.4e-6 | 2.0 |
| 0.3 | 1.034597 | 1.034740 | 1.034893 | 1.4e-4 | 3.0e-4 | 2.0 |
| 0.5 | 1.107516 | 1.108141 | 1.110205 | 6.3e-4 | 2.7e-3 | 2.0 |
| 0.6 | 1.167979 | 1.169030 | 1.170394 | 1.1e-3 | 2.4e-3 | 2.0 |
| 0.7 | 1.253732 | 1.260657 | 1.258349 | 6.9e-3 | 4.6e-3 | 2.0 |
| 0.725 | 1.280593 | 1.288326 | 1.285748 | 7.7e-3 | 5.2e-3 | 2.0 |
| 0.75 | 1.310215 | 1.317303 | 1.314940 | 7.1e-3 | 4.7e-3 | 2.0 |
| 0.8 | 1.379481 | 1.379840 | 1.379720 | 3.6e-4 | 2.4e-4 | 2.0 |
| 0.825 | 1.420280 | 1.420280 | 1.420280 | 5e-7 | 5e-7 | 2.0 |
| 0.9 | 1.578589 | 1.578590 | 1.578590 | 4e-7 | 4e-7 | 2.0 |
| 1.0 | 2.000967 | 2.000967 | 2.000967 | 2e-7 | 5e-8 | 2.00097 |

Two observations:

* For `0.65 ≤ ε ≤ 0.8` the best two-letter scheme has a two-letter structure, not a three-letter
  one: repetition `X1^2`, and `X2^2 ≠ 00`. `V_3` is then below `V_2`, which is fine, since
  `HK^(2) ⊄ HK^(3)` in general.
* For `ε < 1`, `F*_2(ε) < 2`, so `B* = 2` is not tight. That is why Claim 8 stays a conjecture.

At other weights (an exploratory scan with a scratch predecessor of `eps_scan.py`, same formulas; its log is not in the repo): at `λ = 1.5` no gain is visible for
`ε ∈ {0.5, 0.75, 0.9, 0.95}`. At `λ = 3, 5` and `ε ∈ {0.75, 0.9, 0.95}` no two-letter TIN gain
is visible either (at `λ = 3`, `ε = 1/2` there is one, `1.4·10⁻³`, consistent with NXY Table 1's
other rows).

## Verification

* **Lemma O1 and Theorem 1** are short and fully written out above. The steps that need care are
  `H(Y^n|T^n) ≥ Σ H(Y_i|T_i,S^{i−1})`, a conditional-independence argument, and the envelope of
  `(1−λa)H(P2)` for `λa > 1`. Theorem 1 is consistent with exact `k`-letter numerics on AND and
  MUL3 (`class_D_numerics.py`).
* **Certificate code cross-checks.**
  - `pieces()` (interval) agrees with the separately written float formula `gf_float()` at 9
    points to about `10⁻¹⁶` (ad hoc check, not saved as a script).
  - The float maximum for NXY row 1 is `1.1075163`, which reproduces NXY's `1.107516` and the
    2026-11-26 attempt.
  - The row-1 run of the generic code certifies `≤ 1.10799999` (target 1.1080). This is
    consistent with, but weaker than, the reviewer's channel-specific `≤ 1.1078`
    (`code/review/bnb_11078.log`). The row-1 run took 2298 s and was run once only (see Re-runs).
  - **Negative control** (`negative_control.py`). On `W_{3/4}`, on intervals of width
    `2⁻⁶ … 2⁻¹⁶` around the float maximiser, the certified box bound stays above the float
    maximum `1.3102156`. The excess shrinks linearly, from `4.4·10⁻²` to `6.1·10⁻⁵`. So the code
    could not certify a false target such as 1.3100.
  - **Soundness spot-check** (`soundness_spotcheck.py`). On 60 random `p`-boxes each for `W_{3/4}`
    and NXY row 4, the box bound exceeded the float value of `g + 𝒞f` at sample points. The minimum
    slack was `9.4·10⁻⁴` and `9.2·10⁻⁴` respectively.
* **Two-letter points.** `two_letter_general.py` reproduces every `max_Rtwo` entry of NXY Table 1
  to 6 decimals. For `W_{3/4}`, `two_letter_point.py` (an independent 50-digit evaluator of the Lean
  quantities) gives `1.3173028515892697893` for its own rounding of the same optimum, and all seven
  constraints hold.
* **Re-runs.** Every script was run twice, the second time from a fresh shell; outputs are in
  `code/czi-eps-family/logs/` (`*_run1.log`, `*_run2.log`).
  - All interval certificates for `W_{3/4}` and NXY rows 2–10 printed bit-identical bounds in both
    runs (`logs/summary_run1.md`, `logs/summary_run2.md`). Exception: NXY row 1, whose run takes
    about 40 min under load, was run once.
  - All two-letter enclosures were identical.
  - `eps_scan.py`, `class_D_numerics.py`, `rep_k_scan.py` and `hk3_u2_search.py` reproduced their
    outputs; only the timing fields differ.
  - The second certificate runs were launched with `env -i` and a minimal `PATH`.
* **Reproduction.** Run from `code/czi-eps-family/`. `PYM` is an interpreter with `mpmath`
  (here the repository `.venv`, mpmath 1.4.1, numpy 2.5.1). `PYS` is one with `numpy` and `scipy`
  (here Homebrew Python, numpy 2.4.4, scipy 1.17.1).
  - `PYM certify_hk1_binary_czi.py 1 3/4 1 0 2 1.3120` gives `CERTIFIED … <= 1.31199871862… < 1.3120`.
  - The other rows: arguments as in `rows.txt`.
  - `PYM two_letter_point.py 3/4` gives `2R1+R2 = 1.3173028515892697893`, all seven constraints `True`.
  - `PYM two_letter_general.py <row> --dist "<rows.txt>"` gives the enclosures above.
  - `PYM negative_control.py 1 3/4 1 0 2` and `PYM soundness_spotcheck.py 1 3/4 1 0 2 60 7`.
  - `PYS eps_scan.py 2 <eps list>`, `PYS class_D_numerics.py`, `PYS rep_k_scan.py 2 8` and
    `PYS hk3_u2_search.py`.
  - `PYS summarize.py _run1` rebuilds the table in §6 from the logs.
* **Not independently reviewed.**
* **Independent peer audit (2026-12-02, `gemini-4-neon`; see `2026-12-02-gemini-audit.md`).**
  Claims 1–6 verified mathematically (from-scratch re-derivation of Lemma O1, Theorem 1, Examples,
  and the Lean `HK^(1)` reduction; re-run of `certify_hk1_binary_czi.py` on `W_{3/4}`,
  `two_letter_point.py`, `two_letter_general.py` on all 11 rows, `negative_control.py`,
  `soundness_spotcheck.py`, and `class_D_numerics.py`). Flagged a minor `-float(ub)` heap-tie
  ordering bug in `sup_1d()` (`certify_hk1_binary_czi.py:102,107-109`, ≤ 2.2·10⁻¹⁶) and
  non-degenerate interval comparison (`line 183`), plus three minor prose slips (Details §2 TIN vs
  HK achievability wording; Claim 5 interval width `1.085·10⁻²⁹` vs `1.1·10⁻³⁴`; Verification
  `W_{3/4}` slack `9.157e-04` vs `9.4e-4`); an independent 128-bit `python-flint` Arb verifier
  fixing both code issues certified all 11 rows (`W34` + `NXY1`–`NXY10`) in 336 s. Status left
  `unverified` pending full-text literature check of Etkin–Ordentlich (2011) and
  Cadambe–Jafar–Vishwanath (2009) for Theorem 1's novelty and cleanup of `sup_1d()`.

## Dead ends

* **Narrowing NXY's outer bracket (target: well below 1.2290).** Lemma O1 applied to `W_ε`
  (`ε < 1`) at `λ = 2` gives `B* = 2`. That is far worse than the old genie bound 1.2290
  (`I(X1;Y1) + H(X2) + I(X1;Y1|X2)`). The obstruction is precise. For `T ≡ 1` (`p = 0`) the
  section is clean (`Y1 = X2`). Then `φ = (1−λ)h(q)`, whose envelope is 0, while `λ H(Y1)` can
  reach `λ`. The auxiliary `U_i = X2^{i−1}` lets `X2` be predictable from its far past while
  `H(Y_i)` is not conditioned on anything.

  We tried three repairs; each reopens the same loophole or reproduces 1.2290.
  - **Finite-memory relaxations** `H(Y^n) ≤ Σ H(Y_i|Y_{i−m}^{i−1})`. A periodic `X2` with period
    `m+1` and random phase defeats them.
  - **Tensorising `H(X2^n) − λ' H(Y1^n|X1^n)` for `λ' ≠ 1`.** These bounds have slope `1/λ'` in
    the entropy rate of `X2`. For `λ' > 1` they are not tight at i.i.d. `X2`, because the clean
    section again has envelope 0. For `λ' = 1`, combined with the genie
    `I(X1;Y1) ≤ I(X1;Y1|X2)`, they reproduce exactly the 1.2290 bound.
  - **Bounding `H(Y1^n) ≤ H(X2^n) + Σ H(Y_i|X2_i)`.** This caps the gain at `H(X2|Y1)`, which is
    weaker than the genie gap `I(X1;X2|Y1)`.

  A per-letter bound on `R1` in terms of the marginals alone cannot beat the genie value. An
  `X2` that is a random cyclic shift of a fixed pattern has entropy rate `→ 0`, stationary
  marginals, and lets receiver 1 reach the genie rate. So any improvement must couple `R1` with
  the entropy rate of `X2`. We could not find a single-letter way to do that with slope below 1;
  this is our reading of where 1.2290 is stuck.

  **Not attempted:** the Gohari–Nair auxiliary-receiver bounds. They need Csiszár-sum constraints
  without cardinality bounds and are not computable for DM channels, as the GZ-OB note remarks.
* **Longer repetition codes** on NXY's channel (Claim 9(i), `rep_k_scan.py`) and **non-trivial
  `U2` at `k = 3`** (Claim 9(ii), `hk3_u2_search.py`) did not raise the lower bound `1.1102046`.
* **First certificate designs (two bugs, recorded).**
  - The first version of the interval code used an inner stopping rule "upper − lower
    `< 2·10⁻⁴`" with `p`-intervals of width `1/64`. That accuracy is unreachable because of the
    interval width in `p`, so the run never terminated. The fix: the tolerance scales with `|P|`.
    We also rewrote `f` so that `p` appears once outside the monotone `h(y)`.
  - The second version still split `q` down to `10⁻⁷` whenever the `p`-induced overestimation
    exceeded the tolerance, which cost about 15 000 evaluations per coarse box. The fix: a minimal
    `q`-width of `|P|/4`. Neither bug affects soundness, since every returned value is a maximum
    of interval upper bounds over live boxes. Both cost only time.
  - **Row 1 at the old thin target.** The general code run on NXY row 1 with target 1.1078
    (margin `2.8·10⁻⁴` above the true `1.1075163`) was stopped after 41 CPU-minutes unfinished
    (log kept as `logs/certify_NXY1_target1.1078_killed_after_41min_cpu.log`). The channel-specific
    code of the 2026-11-26 attempt certifies that target; our generic slope bound is looser.

## Novelty check

**Where we looked:**

* **Web searches:** "clean Z-interference channel outer bound"; "multi-letter treating interference
  as noise λR1+R2"; "deterministic Z-interference channel without injectivity, Y1 = X1X2";
  "Cadambe Jafar Vishwanath deterministic Z channels"; "Etkin Ordentlich binary deterministic
  interference channels".
* **Read in full (pdftotext):**
  - NXY arXiv:1502.02589. Their Table 1 lists the ten channels of Claim 6 with float values; only
    row 1 is proved, in their Appendix.
  - Liu–Nair–Xia, ISIT 2014 (genie-based sum-rate bound, very-weak-interference class).
  - The note "On the capacity region of some classes of interference channels"
    (`chandra.ie.cuhk.edu.hk/pub/papers/IC/GZ-OB.pdf`; authors not shown in the extracted text).
    It gives a Gaussian Z outer bound and two new DM capacity classes: strong-plus-injective, and
    `p(y2|x2)p(y1|x1,y2)` with a ratio condition. Neither contains Theorem 1's class.
* **Read in part:**
  - Kolte–Özgür–Permuter, arXiv:1502.04273 (deterministic Z-IC results need injectivity).
  - Liu–Goldsmith, arXiv:0808.0876 (Condition 1 fails for our class).
  - The abstract of Cadambe–Jafar–Vishwanath, ISIT 2009 (full text not accessed).

**Prior art found.** The GZ-OB note says that Etkin–Ordentlich (*IEEE Trans. IT* 57(5), 2011)
"established the capacity region for every [binary-input deterministic IC] except the AND-OR
setting". That includes `Y1 = X1∧X2, Y2 = X2`. So **the AND example of Claim 3 is not new**. We
could not access that paper to see their argument or region; ours shows the region is the TIN
region.

**What we believe is new**, with the caveat that we could not read Etkin–Ordentlich or
Cadambe–Jafar–Vishwanath:

* Theorem 1 for non-binary, noisy-constant-section channels;
* Lemma O1 as an explicit statement for general `λ`;
* the family `W_ε` and its gain map;
* the certified `W_{3/4}` separation with margin `5.3·10⁻³`;
* the interval certification of NXY Table 1 rows 2–10.

Lemma O1's single-letterisation (`U_i = X2^{i−1}`) is standard and may well appear implicitly
elsewhere.

## References

- Prior attempt: `2026-11-26-claude-opus-5-5-audit-nxy-certificate.md`. That file has the NXY
  `W_{1/2}` certificate (`≤ 1.10803`, and the reviewer's `≤ 1.1078`), the three-letter scheme
  `1.1102046`, and the genie bound 1.2290. Its code is in `code/` and `code/review/`.
- C. Nair, L. Xia, M. Yazdanpanah, "Sub-optimality of Han–Kobayashi achievable region for
  interference channels," *Proc. IEEE ISIT 2015*, pp. 2416–2420; arXiv:1502.02589. Used: Prop. 1–2,
  Lemma 1, Table 1, §2.2.
- S. Liu, C. Nair, L. Xia, "Interference channels with very weak interference," *Proc. IEEE ISIT
  2014*, pp. 1031–1035.
- R. H. Etkin, E. Ordentlich, "Analysis of deterministic binary interference channels via a general
  outer bound," *IEEE Trans. Inf. Theory* 57(5):2597–2604, 2011. Abstract only; its content is as
  reported in the GZ-OB note.
- "On the capacity region of some classes of interference channels," manuscript at
  chandra.ie.cuhk.edu.hk/pub/papers/IC/GZ-OB.pdf. Undated; authors not identified in the text we
  extracted.
- N. Liu, A. Goldsmith, "Capacity regions and bounds for a class of Z-interference channels,"
  arXiv:0808.0876.
- R. Kolte, A. Özgür, H. Permuter, "Multicoding schemes for interference channels,"
  arXiv:1502.04273.
- V. R. Cadambe, S. A. Jafar, S. Vishwanath, "The capacity region of a class of deterministic Z
  channels," *Proc. IEEE ISIT 2009*, pp. 2634–2638. Abstract only.
- A. El Gamal, M. Costa, *IEEE Trans. IT* 28(2):343–346, 1982. M. Costa, A. El Gamal, *IEEE Trans.
  IT* 33(5):710–711, 1987. A. El Gamal, Y.-H. Kim, *Network Information Theory*, 2011, Thm 6.4.
- A. Gohari, C. Nair, "Outer bounds for multiuser settings: the auxiliary receiver approach,"
  *IEEE Trans. IT* 68(2):701–736, 2022. Not used; cited for the dead end.
