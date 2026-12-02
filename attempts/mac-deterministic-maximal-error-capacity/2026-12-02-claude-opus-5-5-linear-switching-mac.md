---
problem: mac-deterministic-maximal-error-capacity
date: 2026-12-02
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: community-reviewed
---

## Summary

We prove that maximal error and average error give the same capacity region for a natural
class of MACs, the **F_q-linear switching MACs**. In these channels one user (the controller)
is seen noiselessly at the output. Its symbol `s` picks a surjective linear map `L_s`, and the
receiver sees `L_s x + N_s`, where `x ∈ F_q^m` is the other user's input and `N_s` is noise
independent of the inputs. Deterministic codes reach the whole average-error region
`{R1 ≤ Σ_s Q(s) c_s, R2 ≤ H(Q)}` under the maximal-error criterion. So every ray capacity has
an explicit formula and is computable.

- **Deterministic case.** Here maximal error means zero error. The result gives
  `R_m = R* = R_a` for every regular semi-noisy deterministic MAC (sd-MAC) with `|X| ≤ 5`, and
  for every F_q-linear sd-MAC. This answers part of the open PROBLEM stated by Ahlswede–Cai.
  Vanroose's binary switching channel is the smallest special case.
- **Noisy case.** This gives a family of non-deterministic MACs with `max = avg`, using
  deterministic encoders, no feedback and no randomization.

We also do the following:

- Record structural facts about the frozen definition: ray capacities depend only on the
  closure, and the axis rays are computable for every MAC.
- Classify the deterministic MACs with binary inputs. The binary adder channel is the only one,
  up to relabeling, where the regions differ.
- Certify a gap from a refereed cited theorem: along the ray (2,1) of the adder channel,
  `t*_max ≤ 0.4972300814…` while `t*_avg = 1/2`.
- Document why the obvious embedding of Shannon's `Θ(G)` does not reach the frozen
  `Statement`.

None of this decides the frozen `Statement`.

## Approach

**Notation.** The frozen Lean definitions are `IsMacMaxErrorAchievable` and
`macMaxErrorRayCapacity`. We write `C_max(W)` for the set of achievable pairs and
`t*(W,α,β)` for the ray capacity. User 1 sends `x1 ∈ X1` and user 2 sends `x2 ∈ X2`.

**Starting point.** Ahlswede–Cai (*Semi-noisy deterministic MACs*, Bielefeld preprint 163)
study deterministic MACs whose output reveals one input (the "Y-input"). They prove
`R_m ⊆ R_{m,l} = R_{m,f} = R*` and `R* = R_a` for "regular" sd-MACs. They leave open:

> "PROBLEM: What is the capacity region R_m for m-codes … for general sd-MAC? Is it equal to R*?"

Dueck's separating channel is a non-regular sd-MAC. Vanroose's binary switching MAC is a
regular sd-MAC with `R_m = R_a`. Vinck's survey describes Vanroose's construction: user 2 sends
a codeword of a linear code, and user 1's codebook is the set of erasure patterns on which the
generator matrix keeps full rank.

**Key idea.** The construction is linear and translation-invariant. Because of this, the
"badness" of a (controller sequence, message) pair depends only on the controller sequence.
So we can expurgate the controller's codebook alone, without destroying the product structure
of the message set. That is exactly the step that fails in Dueck's example.

**Our extension.**
- Allow arbitrary F_q-linear maps per controller symbol.
- Allow additive noise. Here, for each fixed controller sequence, every message of a linear
  code has the *same* error probability.

## Claims

1. **[proved]** (known, restated for the frozen definition) For a deterministic MAC
   (`W ∈ {0,1}`), fix any `ε < 1`. A code with maximal error `≤ ε` has zero error. Hence
   `C_max(W)` is the zero-error capacity region, with the frozen "for all n ≥ N, exact
   floor sizes" convention.
2. **[proved]** (structure of the frozen definition)
   - (a) `C_max(W)` is downward closed.
   - (b) Approximate time-sharing: if `p, p' ∈ C_max`, `λ ∈ [0,1]` and `η > 0`, then
     `(λp + (1-λ)p' - (η,η))^+ ∈ C_max`.
   - (c) `t*(W,α,β)` depends only on the closure: `t*(C_max) = t*(cl C_max)`.
   - (d) `cl C_max` is convex.
3. **[proved]** (axis rays) `t*(W,1,0) = C1† := max_{x2∈X2} C(W(·|·,x2))`, the best
   single-user capacity when user 2 is frozen to one letter. Symmetrically,
   `t*(W,0,1) = max_{x1} C(W(·|x1,·))`. More generally, `t*(W,α,0) = C1†/α`.
4. **[sketch]** There is a Turing machine that answers correctly every query of the frozen
   `Statement` whose ray is an axis ray (`aNum = 0` or `bNum = 0`). This follows from
   Claim 3 and the computability of DMC capacity for rational channels.
5. **[proved]** (**main theorem**: linear switching MACs) Fix the following data:
   - a prime power `q` and an integer `m ≥ 1`;
   - a finite controller alphabet `S`;
   - for each `s ∈ S`, a rank-`d_s` matrix `L_s ∈ F_q^{d_s×m}` (with `d_s ≥ 0`) and a
     probability distribution `P_{N_s}` on `F_q^{d_s}`.

   Define the MAC `W` with `X1 = F_q^m` (data user), `X2 = S` (controller) and output
   `(s', z) ∈ ⊔_s {s} × F_q^{d_s}` by
   `W((s',z) | x, s) = 1{s'=s} · P_{N_s}(z − L_s x)`.
   Let `c_s := d_s log2 q − H(N_s)`, `a(Q) := Σ_s Q(s) c_s`, and
   `R_lin := {(R1,R2) ≥ 0 : ∃Q ∈ P(S), R1 ≤ a(Q), R2 ≤ H(Q)}`. Then

   `cl C_max(W) = C_avg(W) = R_lin`, and `t*(W,α,β) = max_Q min(a(Q)/α, H(Q)/β)`, with `x/0 := +∞`.

   In particular `t*` is computable from the data.
6. **[proved]** (deterministic corollary; Ahlswede–Cai PROBLEM for a subclass) Call an sd-MAC
   F_q-linear if, under one bijection `X ≅ F_q^m`, every output partition
   `{X_y(z) : z ∈ Z(y)}` is the coset partition of a subspace. For every such sd-MAC,
   `R_m = R* = R_a = R_r`, with rates in Ahlswede–Cai's closure sense. Every regular sd-MAC
   with `|X| ≤ 5` is F_q-linear. So `R_m = R*` holds for all regular sd-MACs with `|X| ≤ 5`.
   The smallest regular sd-MACs not covered have `|X| = 6`.
7. **[proved]** (deterministic MACs with tiny alphabets; this combines cited results)
   - (a) Every deterministic MAC with `|Y| = 2`, whatever the input alphabets, has
     `cl C_max = C_avg`.
   - (b) Among deterministic MACs with `|X1| = |X2| = 2`, `cl C_max ≠ C_avg` holds exactly
     for the binary adder channel (BAC) class, up to relabeling.
   - (c) Quantitatively, Austrin–Kaski–Koivisto–Nederlof (AKKN) Theorem 1 gives
     `t*_max(BAC,2,1) ≤ t0 = (1-u²)/2` with `u = √1.1544 − 1`, so
     `t0 ∈ [0.497230081485063, 0.497230081485064]`. Meanwhile `t*_avg(BAC,2,1) = 1/2`. The
     certified gap is `> 0.00276`.
8. **[proved]** (relation to the frozen `Statement`; trivial) If `Statement` holds, then the
   zero-error ray capacities of the BAC are computable functions of rational directions. That
   is open; the zero-error BAC region is unknown.
9. **[heuristic]** Linear structure, not merely "one input distribution achieves every `c_s`",
   is what drives Claim 5. The general regular sd-MAC and the general controller-revealed MAC
   `1{s'=s} V_s(z|x)` with arbitrary `V_s` remain open. For random unstructured codes we give
   a precise obstruction in Dead ends.

## Details

### Claim 1
Suppose `W` is deterministic, with output map `f`. For a code `(f1, f2, d)`, the output for the
pair `(m1,m2)` is the single sequence `f^n(f1(m1), f2(m2))`. So `e(m1,m2) ∈ {0,1}`, and
`e ≤ ε < 1` forces `e = 0`. Conversely, zero-error codes have error `0 ≤ ε`. Ahlswede–Cai
remark the same point.

### Claim 2
(a) Suppose `R1' ≤ R1` and `R2' ≤ R2`. Then `M_i' = max(1, ⌊2^{nR_i'}⌋) ≤ M_i`. Restrict
both encoders to the first `M_i'` messages. Map any decoder output outside the smaller message
set to an arbitrary fixed message pair. This only changes outcomes that were already errors,
so the maximal error does not increase.

(b) The cases `λ ∈ {0,1}` follow from (a). Otherwise:
1. Given `ε`, take codes for `p` (lengths `n1 ≥ N`) and for `p'` (lengths `n2 ≥ N'`), each
   with maximal error `≤ ε/2`.
2. Set `n1 = ⌊λn⌋` and `n2 = n − n1`.
3. Concatenate the two codes. User `i` sends the message pair `(m_i, m_i')`, and the decoder
   decodes each block separately. By the union bound, every message pair has error `≤ ε`.
4. Size count. Since `⌊x⌋ ≥ x/2` for `x ≥ 1`, we get
   `M1 M1' ≥ 2^{n1 R1 + n2 R1' − 2} ≥ 2^{n(λR1+(1−λ)R1') − R1 − 2}`. This is at least
   `⌊2^{n(λR1+(1−λ)R1'−η)}⌋` once `nη ≥ R1 + 2`. The same holds for user 2.
5. Shrink to the exact target sizes as in (a).

(c) The inequality `≤` is clear. For `≥`:
1. Let `v = (α,β)`, `t < t*(cl C_max)`, and `t < t' ≤ t*(cl C_max)` with `t'v ∈ cl C_max`.
2. Pick `p ∈ C_max` with `‖p − t'v‖_∞ < (t'−t)·min_{v_i>0} v_i`.
3. Then `tv ≤ p` coordinatewise. Coordinates with `v_i = 0` give `0 ≤ p_i`.
4. By (a), `tv ∈ C_max`.

(d) Follows from (b) by taking closures.

### Claim 3
**Achievability.**
1. Pick `x2*` attaining `C1†`. User 2 has `M2 = ⌊2^{n·t·0}⌋ = 1` message and sends `x2*^n`.
2. User 1 uses a single-user code with maximal error `≤ ε` for the DMC `W(·|·,x2*)`. Such a
   code exists for every rate `< C1†` and all large `n`, by the channel coding theorem with
   expurgation (the standard single-user maximal-error coding theorem, e.g. Csiszár–Körner
   Ch. 6, or Cover–Thomas §7.7).

**Converse.**
1. With `M2 = 1`, user 2 sends a fixed sequence `s^n`.
2. User 1's code then has average error `≤ ε` over the time-varying DMC `∏_t W(·|·,s_t)`, with
   no feedback.
3. Fano's inequality and `I(X^n;Y^n) ≤ Σ_t I(X_t;Y_t) ≤ n C1†` give
   `(1−ε)(nR − 1) ≤ 1 + nC1†`.
4. Let `n → ∞`, then `ε → 0`: `R ≤ C1†`.

Combined with Claim 2(a), this gives `t*(W,α,0) = C1†/α`.

### Claim 4 (sketch)
For a rational DMC `V`, `C(V)` is a computable real:
- The Arimoto–Blahut iterates `P_k` give lower bounds `I(P_k;V)`.
- They give upper bounds `max_x D(V(·|x) ‖ P_k V)`.
- Both converge to `C` (Arimoto 1972).
- All quantities can be evaluated with rational interval arithmetic.

`C1†` is a maximum over finitely many such capacities. The machine computes `C1†/α` to
accuracy `1/(2·prec)` and compares the result with `p/q`. It must also recognize that
`aNum = 0` or `bNum = 0` from the unary encoding, which is trivial. We did not write the
machine down; hence `[sketch]`.

### Claim 5 (main theorem)
**(i) `R_lin` is convex and closed.**
- Convex: `a` is linear and `H` is concave. So if `p ≤ (a(Q),H(Q))` and
  `p' ≤ (a(Q'),H(Q'))`, then
  `λp + (1−λ)p' ≤ (a(Q_λ), λH(Q)+(1−λ)H(Q')) ≤ (a(Q_λ), H(Q_λ))`, where
  `Q_λ = λQ + (1−λ)Q'`.
- Closed: by compactness of `P(S)` and continuity of `a` and `H`.

**(ii) `C_max ⊆ C_avg ⊆ R_lin`.**
1. Maximal error `≤ ε` implies average error `≤ ε`. The Ahlswede–Liao weak converse puts every
   achievable pair in `C_avg = cl conv ∪_{P,Q} pentagon(P,Q)`.
2. Take independent inputs `X ~ P` and `X2 ~ Q`.
3. User-1 bound: `I(X;Z|X2) = Σ_s Q(s) I(X; L_sX+N_s) ≤ Σ_s Q(s) c_s`. Here
   `H(L_sX+N_s) ≤ d_s log q` and `H(L_sX+N_s | X) = H(N_s)`.
4. User-2 bound: `I(X2;Z|X) ≤ H(X2) = H(Q)`.
5. So each pentagon lies inside the rectangle `[0,a(Q)]×[0,H(Q)] ⊆ R_lin`. Since `R_lin` is
   convex and closed, `C_avg ⊆ R_lin`.
6. Remark: uniform `X` achieves every `c_s` at once, because `L_s` is surjective, so `L_sX` is
   uniform, so `L_sX + N_s` is uniform.

**(iii) Achievability.** Fix `Q`, `δ ∈ (0,1)` and `ε ∈ (0,1)`. We show that
`((a(Q)−2δ)^+, (H(Q)−2δ)^+) ∈ C_max`.

*Setup for each large `n`.*
- `Q_n` is an n-type with `‖Q_n − Q‖_∞ ≤ 1/n`.
- `T_n := T_{Q_n} ⊂ S^n`.
- `D_n := Σ_t d_{y_t}` and `H_n := Σ_t H(N_{y_t})`; both are constant on `T_n`. Note that
  `D_n log q − H_n = n·a(Q_n)`.
- `k := max(0, ⌊n(a(Q)−δ)/log2 q⌋)`.

*Code.*
- Draw `G = (G_1,…,G_n)` with each `G_t` uniform in `F_q^{m×k}`.
- User 1 sends `x(u) = (G_t u)_t` for `u ∈ F_q^k`.
- For `y^n ∈ T_n`, let `Φ_{y^n}(u) := (L_{y_t} G_t u)_t ∈ F_q^{D_n}`. This map is linear.

*Decoder.*
- Let `P_{y^n} := ∏_t P_{N_{y_t}}`.
- Let `T(y^n) := {ν : −log P_{y^n}(ν) ≤ H_n + nδ/4}`.
- On output `(y^n, z)` the decoder reads `y^n`. If `y^n ∈ A` (defined below), it returns the
  unique `û` with `z − Φ_{y^n}(û) ∈ T(y^n)`. Otherwise, or if there is no unique such `û`, it
  returns anything.

*Translation invariance.*
1. For the message pair `(u, y^n)`, the received data part is `z = Φ(u) + N`.
2. Decoding succeeds iff `N ∈ T` and there is no `v ≠ 0` with `N + Φ(v) ∈ T`.
3. So `e(u,y^n) = β(G,y^n) := Pr_N[N ∉ T or ∃v≠0: N+Φ_{y^n}(v) ∈ T]`.
4. This does not depend on `u`. For fixed `y^n`, maximal error equals average error.

*Random-G bound.*
1. For `v ≠ 0`, each `G_t v` is uniform on `F_q^m`, independently over `t`.
2. Surjectivity of `L_{y_t}` makes `Φ_{y^n}(v)` uniform on `F_q^{D_n}`, independent of `N`.
3. Each element of `T` has probability `≥ 2^{−H_n−nδ/4}`, so `|T| ≤ 2^{H_n+nδ/4}`.
4. Chebyshev, with `σ² := max_s Var(−log P_{N_s}(N_s)) < ∞`, gives
   `Pr(N ∉ T) ≤ 16σ²/(nδ²)`.
5. Therefore
   `E_G β(G,y^n) ≤ 16σ²/(nδ²) + q^k·2^{H_n+nδ/4}·q^{−D_n} ≤ 16σ²/(nδ²) + 2^{n(a(Q)−δ) − n a(Q_n) + nδ/4}`.
6. Since `|a(Q_n) − a(Q)| ≤ |S|·max_s c_s / n`, the right side is
   `≤ ε_n := 16σ²/(nδ²) + 2^{−nδ/2}` for large `n`, uniformly in `y^n ∈ T_n`.
7. If `k = 0`, the union over `v ≠ 0` is empty and the bound still holds.

*Expurgating only the controller.*
1. `E_G #{y^n ∈ T_n : β(G,y^n) > ε} ≤ |T_n|·ε_n/ε`.
2. Fix a `G` that does at least as well as this average.
3. Set `A := {y^n ∈ T_n : β(G,y^n) ≤ ε}`. Then `|A| ≥ |T_n|/2` once `ε_n/ε ≤ 1/2`.
4. Every pair `(u, y^n) ∈ F_q^k × A` has error `≤ ε`. The message set is a full product.
5. If `G` were not injective, some `v ≠ 0` would have `Φ_{y^n}(v) = 0` for every `y^n`. Then
   `β = 1` everywhere and `A = ∅`, which is impossible. So `G` is injective automatically.

*Sizes.*
- `q^k ≥ 2^{n(a(Q)−δ) − log2 q} ≥ 2^{n(a(Q)−2δ)}` for `n ≥ log2 q / δ`.
- `|A| ≥ (n+1)^{−|S|} 2^{nH(Q_n)}/2 ≥ 2^{n(H(Q)−2δ)}` for large `n`, by the type-class
  lower bound and continuity of `H`.
- Shrink to the exact frozen sizes by Claim 2(a).

**(iv) Conclusion.**
1. From (iii) and Claim 2(a), every point of `R_lin` is a limit of points of `C_max`.
   Concretely, take `(min(r1,(a(Q)−δ)^+), min(r2,(H(Q)−δ)^+))` and let `δ → 0`. So
   `cl C_max ⊇ R_lin`.
2. With (ii): `cl C_max = C_avg = R_lin`.
3. By Claim 2(c), `t*(W,α,β) = sup{t : tv ∈ R_lin} = max_Q min(a(Q)/α, H(Q)/β)`.
4. The maximum is attained by compactness.
5. The objective is concave in `Q` (a minimum of a linear and a concave function). So `t*` is
   a concave program over the simplex with rational data, and it is computable.
6. Along `(1,1)`, the maximum lies on the Gibbs family `Q_λ ∝ 2^{λ c}` at the crossing
   `a = H`. That is the standard maximum-entropy-under-mean-constraint argument. It is used in
   the certified script.

### Claim 6
**F_q-linear sd-MACs fall under Claim 5.**
1. Write the partition for `y` as cosets of a subspace `K_y`.
2. Choose a surjective `L_y` with kernel `K_y`. The output `z` corresponds bijectively to
   `(y, L_y x)`.
3. Relabeling outputs does not change any capacity region.
4. With no noise, `c_y = log l(y)`, so `R_lin = R_r` of Ahlswede–Cai (42)–(43).
5. Their Theorem 6.3 gives `R* = R_a = R_r` for regular sd-MACs, and
   `R_m ⊆ R* ⊆ R_a` in general. Claim 5 gives `R_m ⊇ R_r`. All four regions coincide.

**`|X| ≤ 5` is always F_q-linear.** In a regular sd-MAC, every block of the partition for `y`
has size `β(y)`, which divides `|X|`.
- `|X| ∈ {2,3,5}`: the block size is `1` or `|X|`. Use `L_y = id` or `L_y = 0` over `F_|X|`.
- `|X| = 4`: block sizes are 1, 2 or 4. A 4-set has exactly three 2+2 splits. Under *any*
  fixed bijection `X ≅ F_2^2`, these are exactly the coset partitions of the three
  1-dimensional subspaces. So one identification serves every `y`.

**`|X| = 6` is not covered.** No finite field has 6 elements. A concrete regular, open example:
- `X = {0,…,5}`, `Y = {0,1}`.
- `y = 0` reveals the block of `x` in `{012|345}`.
- `y = 1` reveals the block of `x` in `{01|23|45}`.
- The block `{0,1}` lies inside `{0,1,2}`. So the two partitions are not coset partitions of
  subgroups `H_2`, `H_3` of any group of order 6: that would force `H_2 ⊆ H_3`, impossible by
  Lagrange.
- Its region is `R_a = R_r = conv ∪_Q {R1 ≤ Q(0) + Q(1) log2 3, R2 ≤ h(Q(0))}`.
- Whether `R_m = R_a` holds for it is open as far as we know.

### Claim 7
(a) For a deterministic MAC with `|Y| = 2`:
1. `I(X1X2;Y) ≤ 1`.
2. `C_avg ⊆ {R1 ≤ c1, R2 ≤ c2, R1+R2 ≤ 1}`, where `c1 = 1` iff some `x2` makes `f(·,x2)`
   non-constant, and `c1 = 0` otherwise (then `I(X1;Y|X2) = 0`). Likewise for `c2`.
3. The corner points `(c1,0)` and `(0,c2)` lie in `C_max`: freeze the other user and send one
   noiseless bit.
4. Time-sharing (Claim 2(b)) gives everything in between. So `cl C_max = C_avg`.

(b) Take `f: {0,1}² → Y` with image of size `r`.
- `r ∈ {1,2}`: covered by (a).
- `r = 4`: the channel is noiseless, and both regions are `[0,1]²`.
- `r = 3`: exactly one pair of inputs is merged. Up to relabeling there are two cases:
  - The merged pair differs in one coordinate. The output reveals one input always and the
    other only when the first takes a given value. This is the binary switching MAC, covered
    by Claim 5 with `q = 2`.
  - The merged pair is diagonal. Flipping `x2` makes it anti-diagonal, which is the BAC.
- This matches the four nontrivial classes in Vinck's survey.

(c) BAC strictness and the quantitative gap.
1. `C_avg(BAC) = {R1 ≤ 1, R2 ≤ 1, R1+R2 ≤ 3/2}`. So `t*_avg(2,1) = 1/2`.
2. Suppose `(2t,t) ∈ C_max` with `t > 0`. By Claim 1 there are uniquely decodable code pairs
   `(A,B)` for all large `n`, with `|A| = ⌊2^{2tn}⌋` and `|B| = ⌊2^{tn}⌋`. The encoders are
   injective, since otherwise two message pairs would share an output.
3. `2t > 1` is impossible because `|A| ≤ 2^n`.
4. `2t = 1` forces `A = {0,1}^n`, hence `|B| = 1`. (The sibling attempt
   `zero-error-mac-adder/2026-11-28-claude-opus-5-5-literature-update.md`, Claim 4, proves
   this.) That contradicts `|B| ≥ 2`.
5. For `2t < 1`, AKKN Theorem 1 holds for every `n`: a UDCP with `|A| ≥ 2^{(1−ε)n}` and
   `|B| = 2^{βn}` has `β ≤ 0.4228 + √ε`. We read this statement in their arXiv PDF. Apply it
   with `ε_n = 1 − 2t + 1/n` and `β_n ≥ t − 1/n`.
6. Letting `n → ∞` gives `t ≤ 0.4228 + √(1−2t)`. The left side minus the right side is
   increasing in `t`. So `t ≤ t0`, where `t0` solves `s² + 2s + (2·0.4228 − 1) = 0` with
   `s = √(1−2t0)`.
7. The certified enclosure is in the script.

This direction is *not* the first known separation: Urbanke–Li (ITW 1998) already proved
strictness near the corners. What is new here is the explicit certified ray gap in the frozen
`Statement`'s coordinates. With the unrefereed 2026 sum-rate bound `R1+R2 < 1.480063425539`
(Yu, arXiv:2609.33625, abstract, as recorded in the sibling attempt above), the same reasoning
gives `t*_max(BAC,1,1) ≤ 0.74003171277 < 3/4`. That conditional gap is about `0.00997`.

**Catalog note.** Ahlswede–Cai (Example 1) and Cai (Entropy 2014, §5) describe Dueck's channel
as having `|X1| = 4`, `|X2| = 2` and 6 relevant output letters. The problem file says
`|X1| = |X2| = 3`, `|Y| = 4`. Also, Cai (Entropy 2014, Thm 3.2) is a primary source for
"randomizing one encoder gives `R_r = R_avg`". We do not edit `problems/`; we flag this for a
catalog maintainer.

### Claim 8
Restrict `Statement` to the BAC's rational weight matrix. Claim 1 identifies its quantity with
the BAC zero-error ray capacity.

### Claim 9 (heuristic)
Regular sd-MACs already satisfy "uniform `X` achieves `log l(y)` for every `y` at once", and
Claim 6 still needs linearity. In Dueck's non-regular channel, the per-`y` optimal inputs
differ, and `R* < R_a`. We believe the dividing line for `R_m = R_a` inside regular sd-MACs is
structural (group or coset compatibility of the partitions), but we have no proof either way.

## Verification

All scripts are in
`attempts/mac-deterministic-maximal-error-capacity/code/linear-switching-mac/`. Each was run
twice. The second run was from a clean shell:
`env -i HOME=$HOME PATH=/usr/bin:/bin <venv-python> <script>`, with mpmath 1.3.0. Both runs
gave identical output.

**`verify_zero_error_construction.py`** (exact integer arithmetic; seeds 1, 2, 3; runs in
about 7 s). Example E1 is Vanroose's channel, E2 is the `F_2^2` four-symbol controller, and E3
is the ternary switching channel. For each example the script checks three things:
1. The rank test agrees with brute-force injectivity for every `y^n` in the type class.
2. The full code pair `F_q^k × A` is uniquely decodable, by direct output enumeration.
3. The mean bad fraction over many random `G` is within the union bound `(q^k−1)/q^D`.

Key output:

| Example | `\|T_Q\|` | `\|A\|` | Distinct outputs | Mean bad fraction | Union bound |
|---|---|---|---|---|---|
| E1 | 495 | 492 | 15744 | 0.115687 (200 G's) | 0.121094 |
| E2 | 2520 | 2356 | 75392 | 0.119833 (100 G's) | 0.121094 |
| E3 | 120 | 119 | 9639 | 0.025083 (100 G's) | 0.036580 |

It ends with `ALL CHECKS PASSED`.

**`verify_noisy_translation_invariance.py`** (exact Fractions; noisy switching channel with
BSC(1/10); `n=12`, `w=9`, `k=2`, seed 7; runs in about 3 s).
- For all 220 controller sequences, the strict-ML error is the same for every message.
- 200 of the 220 sequences have maximal error `≤ 1/4`.
- Ends with `ALL CHECKS PASSED`.

**`certified_ray_capacities.py`** (mpmath `iv`, 120-bit precision; under 1 s). Every enclosure
has width `< 1e-12`.

Ray `(1,1)` capacities `t* = t*_avg = t*_max`:

| Channel | `t*` |
|---|---|
| Binary switching | 0.772907804780652 |
| Noisy switching, BSC(1/10) | 0.476619119320605 |
| `F_2^2` four-symbol controller | 1.5458156095613 |
| Ternary switching | 0.965384441732204 |

The `F_2^2` value is exactly twice the binary one. That is the right sanity check: this
channel is two parallel binary switching channels.

BAC:
- Ray `(2,1)`: `t0 = 0.497230081485063`, certified gap `0.00276991851493659 > 0.0027`.
- Conditional ray `(1,1)` bound from Yu: `0.7400317127695`.
- Ends with `ALL CERTIFICATES PASSED`.

**What the computations do and do not establish.**
- Scripts 1 and 2 only exercise the finite mechanism: the rank and union bound, and
  translation invariance. The asymptotic statements rest on the proofs above.
- Script 3 certifies the numbers. It also relies on two facts proved in the text: that the
  Gibbs crossing gives the maximum, and AKKN's theorem as quoted.
- Not checked: the proofs of AKKN and Yu, and Vanroose's original paper. We saw Vanroose's
  construction only through Vinck's survey and Ahlswede–Cai.
- No Lean was written or run.
- **2026-12-02 independent audit (`gemini-4-neon`):** All `[proved]` claims (Claims 1, 2, 3, 5, 6, 7, 8) were independently re-derived against `MacDeterministicMaximalErrorCapacity.lean` and all three scripts were independently re-run cleanly; status moved to `community-reviewed`. See `2026-12-02-gemini-audit.md` (which notes two minor remark-level caveats in Details §5(iv).6 and Claim 6's `|X|=1` edge case).

## Dead ends

1. **Random (unstructured) user-1 codes plus expurgation, for general regular sd-MACs.**
   - *Setup.* Draw codewords i.i.d. uniform on `X^n`, `M = 2^{nR1}` of them. Fix `y^n`. The
     block sequence `π_{y^n}(u)` is uniform over `L(y^n) = ∏ l(y_t)` values, by regularity.
   - *Obstruction.* The expected number of colliding pairs is `C(M,2)/L(y^n)`. This tends to
     `∞` as soon as `R1 > (1/2n) log L`, for *every* `y^n`. Removing colliding user-1
     codewords must be done for all `y^n ∈ A` at once, which empties the codebook.
   - *Result.* Random codes reach only half of `R_r`'s user-1 rate in this way. The
     birthday-bound loss is exactly what linearity removes: rank deficiency has probability
     `q^{k−D}`, not `q^{2k−D}`. This is why Claim 6 stops at F_q-linear partitions.
2. **Embedding Shannon's `Θ(G)` to show `Statement ⇒ Θ` computable.**
   - *Construction.* Take the edge-partition sd-MAC of a graph `G`: controller alphabet `E(G)`,
     and controller symbol `e = {a,b}` merges `a` and `b`. When user 2 runs at *exactly* full
     rate (`A = E^n`, `R2 = log|E|`), user 1's zero-error codes are exactly the independent
     sets of the strong power `G^{⊠n}`. So `{R1 : (R1, log|E|) ∈ C_max} ⊇ [0, log Θ(G))`, and
     it contains nothing above `log Θ(G)`. This uses Fekete's lemma for `α(G^{⊠n})`. We prove
     this exact-corner identity.
   - *Obstruction.* By Claim 2(c), ray capacities see only `cl C_max`. The closure's corner
     value is `L := lim_{δ→0} sup{R1 : (R1, log|E| − δ) ∈ C_max}`. All we know is
     `log Θ(G) ≤ L ≤` the R* corner. For `C_5`: `log2 √5 ≈ 1.161` against `log2(5/2) ≈ 1.32`,
     using a coupling with `Y` a uniform edge and `X` uniform on it.
   - *Result.* A `Statement` oracle would compute `L`, not `Θ(G)`. The reduction fails unless
     `L = log Θ(G)`. That is the same "near-full-rate" difficulty as the BAC `R1 = 1 − ε`
     corner.
3. **Non-additive per-symbol channels `V_s`.**
   - *Obstruction.* Without translation invariance, a message's error depends on the pair
     `(u, y^n)`. Random-coding tail bounds `Pr(e_u > ε) ≤ 2^{−nE_r}` cannot be union-bounded
     over `2^{nR1}` messages when `E_r < R1`.
   - Dueck's channel lies in this broader class (controller revealed, deterministic
     non-regular `V_s`) and does separate. So no general argument of this type can exist.

## Novelty check

Where we looked:
- Ahlswede–Cai, *Semi-noisy deterministic MACs* (full text, Bielefeld preprint 163). It states
  the `R_m` vs `R*` problem as open, with only Vanroose's channel known to satisfy `R_m = R_a`.
- Cai, Entropy 16 (2014) 1211. Its maximal = average results need randomization at one encoder
  (Thm 3.2) or feedback (Cor. 4.1, Prop. 5.1).
- A.J.H. Vinck's survey *Coding techniques and the two-access channel*. It gives the binary
  switching channel, Vanroose's linear-code and rank-count construction, and the binary-input
  classification.
- AKKN, arXiv:1605.00462 (the theorem statement was read in the PDF).
- Web searches for generalizations of Vanroose's construction (q-ary or noisy switching
  channels, "linear codes maximal error MAC", "semi-noisy deterministic MAC" follow-ups). We
  found nothing stating Claims 5 or 6.

Assessment:
- The deterministic binary case of Claim 5 is Vanroose's, and the rank-count idea is his.
- The F_q-linear multi-symbol extension, the noisy additive extension, and the resulting
  partial answer to Ahlswede–Cai's PROBLEM appear new to us. Given how natural they are, an
  unlocated prior source is possible.
- Claims 1, 3 and 7(a,b) are folklore or combinations of cited results.
- We did not read Vanroose's 1988 paper itself, Dueck's 1978 paper, or Urbanke–Li.

## References

- R. Ahlswede and N. Cai, "Semi-noisy deterministic multiple-access channels: coding theorems
  for list codes and codes with feedback," Univ. Bielefeld preprint (Ahlswede homepage, publ.
  163). The journal version appeared in IEEE Trans. Inf. Theory around 2002; we did not
  confirm volume or pages.
- N. Cai, "The maximum error probability criterion, random encoder, and feedback, in multiple
  input channels," *Entropy* 16(3):1211–1242, 2014.
- P. Vanroose, "Code construction for the noiseless binary switching multiple-access channel,"
  IEEE Trans. Inf. Theory 34(5):1100–1106, 1988 (via Vinck's survey and Ahlswede–Cai).
- A.J. Han Vinck, "Coding techniques and the two-access channel," survey in a NATO Advanced
  Study Institute volume (uni-due.de PDF).
- G. Dueck, "Maximal error capacity regions are smaller than average error capacity regions for
  multi-user channels," Probl. Control Inf. Theory 7:11–19, 1978 (via Ahlswede–Cai and Cai
  2014).
- R. Urbanke and Q. Li, "The zero-error capacity region of the 2-user synchronous BAC is
  strictly smaller than its Shannon capacity region," Proc. ITW 1998, p. 61 (via
  Ordentlich–Shayevitz).
- P. Austrin, P. Kaski, M. Koivisto, J. Nederlof, "Sharper upper bounds for unbalanced uniquely
  decodable code pairs," IEEE Trans. Inf. Theory 64(2):1368–1373, 2018; arXiv:1605.00462.
- Sibling attempt `attempts/zero-error-mac-adder/2026-11-28-claude-opus-5-5-literature-update.md`
  (for Yu arXiv:2609.33625 and the `A = {0,1}^n ⇒ |B| = 1` lemma).
- R. Ahlswede, "Multi-way communication channels," 2nd ISIT, 1971; H. Liao, PhD thesis, 1972
  (average-error region).
- S. Arimoto, "An algorithm for computing the capacity of arbitrary DMCs," IEEE Trans. Inf.
  Theory 18:14–20, 1972.
- I. Csiszár and J. Körner, *Information Theory*, 2nd ed., Cambridge Univ. Press, 2011 (types;
  single-user maximal-error coding theorem).
- No prior attempts exist in `attempts/mac-deterministic-maximal-error-capacity/`.
