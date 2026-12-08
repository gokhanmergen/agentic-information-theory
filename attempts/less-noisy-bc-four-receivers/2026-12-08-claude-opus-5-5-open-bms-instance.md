---
problem: less-noisy-bc-four-receivers
date: 2026-12-08
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

The problem is not decided. This file does four things.

1. **Correction.** `2026-12-06-claude-opus-5-5-bms-certificate-limits.md` says the last open
   BEC/BSC shape is BEC ⪰ BSC ⪰ BSC ⪰ BSC. That shape is already solved: its middle pair is
   degraded, so the chain is Wang–Nair interleavable. So **every** less-noisy four-receiver chain
   whose receivers are each a BEC or a BSC is solved. The problem-file bullet copied from that
   file is wrong in the same way.
2. **One converse that contains both known methods.** Wang–Nair interleavability and the codex
   proportional-profile certificate are special cases of one weighted converse. Each adjacent pair
   is closed either by a sandwiched virtual history or by a profile-cone cancellation.
3. **Explicit open instances.** Two binary-input symmetric chains are certified to lie outside
   this combined converse, and so outside every known sufficient condition:
   - E = (EBSC(7/20, 1/3), BEC(7/20), BSC(1/10), BSC(21/200));
   - E′ = (EBSC(16/25, 12/25), BEC(16/25), BSC(1/5), BSC(119/500)).

   EBSC is defined below. The certificate uses exact rationals and is also checked in Lean 4.
   Before this file, no explicit chain was recorded that escapes every known sufficient
   condition. The earlier non-interleavable chains A′ and B are solved by the codex result.
4. **Quantitative limit.** In these instances the possible capacity gain over superposition is
   tiny. Known bounds give at most about 6·10⁻⁵ for E and 3·10⁻³ for E′ in the directions sampled.
   In this family, any chain proved non-interleavable by this dual bound has gap at most
   2λ₂(J* − (1−e)).

## Approach

The strongest open thread was the 2026-12-06 "open shape". I first tried to settle it, and found
that it was already settled (Claim 1). The question then became which binary-input symmetric (BMS)
chains are really beyond all known converses.

- Case (a) of `2026-12-01-claude-opus-5-5-reductions-and-two-letter-test.md` settles every chain
  whose middle pair is degraded.
- The codex attempt settles every chain with a proportional end pair.
- So an open BMS chain needs a non-degraded middle pair and non-proportional end pairs. The
  simplest non-degraded middle pair is BEC(e) ⪰ BSC(p₃) with 2p₃ < e ≤ 4p₃(1−p₃).
- Over BEC(e), Y₁ must keep an atom of mass ≥ 1−e at the perfect channel, and it must not be
  proportional to BEC(e). The simplest choice is **EBSC(e, r)**: the output is the input with flag 0
  with probability 1−e, and BSC(r) of the input with flag 1 otherwise. So Y₁ is the BEC with its
  erasures replaced by noisy observations.

## Claims

Notation as in the 2026-12-06 file. Here ν is the BSC-mixture measure of a BMS channel, and
K = {c·J_D : c ≥ 0, D a finite channel} is the cone of mutual-information profiles. Weights lie in
the open cone 0 < λ₁ < λ₂ < λ₃ < λ₄. Outside that cone everything is settled by Claim 3 of the
2026-12-01 reductions file.

1. **[proved]** *(Correction.)* If Y₃ is stochastically degraded with respect to Y₂, the chain is
   Wang–Nair interleavable, using V₁ = Y₂, V₂ = Y₃, V₃ = Y₃. Hence the chain
   BEC(e₁) ⪰ BSC(p₂) ⪰ BSC(p₃) ⪰ BSC(p₄) is solved for all admissible parameters. With Claim 2 of
   the 2026-12-06 file and Claim 2 of the codex file, **every less-noisy 4-chain made of BECs and
   BSCs satisfies C = R_sup.**
2. **[proved]** *(Mixed-history converse.)* Fix λ. Suppose there are virtual channels with
   X → T₂ → T₃ → T₄ stochastically degraded. Suppose that for each l ∈ {1,2,3} the channel
   T := T_{l+1} satisfies one of the following:
   - (i) Y_l ⪰ T ⪰ Y_{l+1};
   - (ii) Y_{l+1} ⪰ T and λ_l J_l − λ_{l+1} J_{l+1} ∈ K + affine;
   - (iii) T ⪰ Y_l and λ_{l+1} J_{l+1} − λ_l J_l ∈ K + affine.

   Then h_C(λ) = h_S(λ). Special cases:
   - (i) at every l is Wang–Nair interleavability.
   - T₂ = T₃ = T₄ = Y₃ (respectively Y₂) is the exact (zero-oscillation) case of codex Claim 1.
3. **[proved; finite part computer-assisted in exact arithmetic and in Lean]** Chains E and E′ are
   less-noisy chains. For each of them:
   - (a) the chain is not interleavable;
   - (b) no end pair is proportional, so codex Claim 2 does not apply;
   - (c) at every λ in the open cone, options (ii) and (iii) of Claim 2 fail at all three pairs.

   Hence Claim 2 cannot certify any open-cone direction. This leaves no applicable known
   sufficient condition in any direction that is not already settled.
4. **[proved]** *(Family statement.)* For 0 < p₃ < p₄ < ½, 2p₃ < e ≤ 4p₃(1−p₃) and r ∈ (0, ½), the
   chain (EBSC(e,r), BEC(e), BSC(p₃), BSC(p₄)) is not interleavable whenever
   J*(e,p₃,p₄) > (1−e) + e(1−2r)². Here J* is the quantity of Claim 2 in
   `2026-12-01-claude-opus-5-5-bec-bsc-interleavability.md`. The chain is interleavable when
   e·r ≤ p₃, by case (b) of the reductions file.
5. **[proved]** *(Thin gap.)* In this family, codex Claim 4 with q = 1 gives
   h_C(λ) − h_S(λ) ≤ 2λ₂·e(1 − h(r)) ≤ 2λ₂·e(1−2r)².
   So every member proved non-interleavable through the dual bound L > (1−e) + e(1−2r)² has
   h_C − h_S < 2λ₂(L − (1−e)) ≤ 2λ₂(J* − (1−e)).
6. **[numerical]** The oscillation-LP bounds and the Claim 5 bound together give the following
   (`code/chainE_gap_lp.log`; values are grid optima):
   - E: h_C − h_S ≤ 6·10⁻⁵ on six open-cone directions (h_S ≈ 0.69–2.07). The bottom pair
     BSC(0.1)/BSC(0.105) is nearly proportional.
   - E′: h_C − h_S ≤ 1.5·10⁻³ to 3.0·10⁻³ (h_S ≈ 0.37–0.88).

   Any counterexample in this family must therefore be found at the 10⁻³ scale or below.

## Details

### Claim 1
- **Interleavability.** Wang–Nair interleavability (Definition 3 of arXiv:1001.1799) asks for
  X → V₁ → V₂ → V₃ with Y₁ ⪰ V₁ ⪰ Y₂ ⪰ V₂ ⪰ Y₃ ⪰ V₃ ⪰ Y₄. Take V₁ = Y₂ and V₂ = V₃ = Y₃.
  - The less-noisy relations are reflexivity and the chain hypotheses.
  - The Markov chain exists because Y₃ is a degraded version of Y₂, and a degraded version of
    that is Y₃ itself.
  - This is case (a) of the 2026-12-01 reductions file.
- **BEC ⪰ BSC ⪰ BSC ⪰ BSC.** For this shape, BSC(p₃) is degraded from BSC(p₂) since p₂ ≤ p₃ ≤ ½.
- **Every BEC/BSC chain.** By Claim 2 of the 2026-12-06 file, every BEC/BSC chain has the form
  BECᵃBSCᵇ.
  - a ∈ {0, 4}: degraded.
  - a = 1 or a = 3: the middle pair is BSC/BSC or BEC/BEC, which is degraded; use case (a).
  - a = 2: the top pair is BEC/BEC, which is proportional; use codex Claim 2. ∎

The 2026-12-06 file's Claim 4, that its certificate cannot settle this shape, is still true. It just
does not matter, because interleavability settles the shape.

### Claim 2
This is the codex converse with a different history at each pair.

- **Messages and auxiliaries.** Put B_j = (M_j, …, M₄) and couple the virtual channels
  physically and memorylessly. Let U_{l,i} = (B_l, T_l^{<i}) for l = 2, 3, 4.
  Given U_l, T_{l+1}^{<i} is produced from T_l^{<i} by the degrading channel, independently of
  everything else. So U_{l+1} − U_l − (X_i, Y_{·,i}) is Markov, and the superposition
  conditioning is valid.
- **History gap.** Write Δ_j^T(B) = I(Y_j^{<i}; Y_{j,i} | B) − I(T^{<i}; Y_{j,i} | B).
- **Per-level expansion.** With Fano, the chain rule gives at time i:
  - for 2 ≤ l ≤ 3:
    I(M_l; Y_{l,i} | B_{l+1}, Y_l^{<i}) = I(U_l; Y_{l,i} | U_{l+1}) + Δ_l^{T_l}(B_l) − Δ_l^{T_{l+1}}(B_{l+1});
  - for l = 4: I(U₄; Y₄ᵢ) + Δ₄^{T₄}(B₄) − I(Y₄^{<i}; Y₄ᵢ);
  - for l = 1: at most I(X_i; Y₁ᵢ | U₂) − Δ₁^{T₂}(B₂).
- **Residual.** The weighted residual is
  Σ_{l=1}^{3} P_l − λ₄ I(Y₄^{<i}; Y₄ᵢ), where
  P_l = λ_{l+1} Δ_{l+1}^{T}(B) − λ_l Δ_l^{T}(B), with T = T_{l+1} and B = B_{l+1}.
  The two terms in P_l share the same history T and the same conditioning B.

Each P_l is at most zero, by the option that holds at that pair. The extended Nair–Wang Lemma 1 is
equation (1) of the codex file: if a ⪰ b, then I(Y_a^{<i}; L_i | B) ≥ I(Y_b^{<i}; L_i | B) for any
current output L_i. It applies verbatim to virtual memoryless outputs.

- **(i)** We get Δ_{l+1}^T ≤ 0 and Δ_l^T ≥ 0, so P_l ≤ 0.
- **(ii)** Since Y_l ⪰ Y_{l+1}, Lemma 1 lets us replace Y_l^{<i} by A := Y_{l+1}^{<i} inside Δ_l. This
  can only increase P_l. Identity (3) of the codex file, I(A; D_i | B) = E J_D(P_{X_i|B}) − E J_D(p_A),
  then gives P_l ≤ E g(p_A) − E g(p_T) with g = λ_l J_l − λ_{l+1} J_{l+1}.
  - If g = cJ_D + affine, the right side is c[I(T; D_i | B) − I(A; D_i | B)].
  - Affine terms cancel because E p_A = E p_T.
  - This is ≤ 0 by Lemma 1, since Y_{l+1} ⪰ T.
- **(iii)** Symmetrically, replace Y_{l+1}^{<i} by A := Y_l^{<i} inside Δ_{l+1}. This gives the same
  bound E g(p_A) − E g(p_T). Since T ⪰ A, it is ≤ 0 when −g ∈ K + affine.

Summing over i, time sharing, and letting n → ∞ gives h_C ≤ h_S. Achievability is standard. ∎

For BMS pairs, (ii) holds iff λ_l ν_l − λ_{l+1} ν_{l+1} ≥ 0 as measures, and (iii) iff the reverse
holds. This is Claim 3 of the 2026-12-06 file. For BMS chains these options therefore reduce to
measure domination. Domination at the middle pair already implies that the middle pair is degraded
(a sub-mixture), so it is case (a). I found no channel that Claim 2 solves but the union of
Wang–Nair and codex Claim 1 does not. Claim 2 is a unification, not a new solved class.

### Claim 3
The ν-measures are:
- ν₁ = (1−e)δ₁ + e c_r δ_{c_r}, with c_r = (1−2r)² < 1;
- ν₂ = (1−e)δ₁;
- ν₃ = c₃ δ_{c₃};
- ν₄ = c₄ δ_{c₄}, with c₃ ≠ c₄.

**Less-noisy chain.**
- BEC(e) is Y₁ with the flag-1 outputs erased, so Y₂ is degraded from Y₁.
- BEC(e) ⪰ BSC(p₃) iff e ≤ 4p₃(1−p₃).
- BSC(p₃) → BSC(p₄) is degraded.

**(c) Options (ii) and (iii) fail at every pair.**
- Pair (1,2), (ii): needs λ₁ν₁ − λ₂ν₂ ≥ 0. Its atom at u = 1 is (λ₁−λ₂)(1−e) < 0.
- Pair (1,2), (iii): needs λ₂ν₂ − λ₁ν₁ ≥ 0. Its atom at c_r is −λ₁ e c_r < 0.
- Pairs (2,3) and (3,4): the two measures are single atoms at distinct points with positive
  weights, so neither signed difference is ≥ 0.

So every T_{l+1} would need option (i), which is interleavability. Claim 3(a) says the chain is
not interleavable.

**(b) No proportional end pair.** The ν's of each end pair are not proportional.

**(a) Not interleavable.** Use Claims 1–2 of the 2026-12-01 BEC/BSC file.
- If the chain is interleavable, there are BMS V₁ and V₃ with:
  - μ_{V₁}({1}) ≥ 1−e, from V₁ ⪰ BEC(e);
  - V₃ ∈ [BSC(p₄), BSC(p₃)];
  - G_{V₃} ≤ G_{V₁}, from degradation.
- Hence E_{V₁}[d²] ≥ J* ≥ L(τ₀, λ, κ).
- Y₁ ⪰ V₁ evaluated at w = 0 gives E_{V₁}[d²] ≤ E_{Y₁}[d²] = (1−e) + e c_r. That derivation used only
  w = 0, so it applies to the EBSC unchanged.
- So L > (1−e) + e c_r rules out interleavability.

The certificates (δ = 0) are:

| chain | (τ₀, λ, κ) | L | E_{Y₁}[d²] | margin |
|---|---|---|---|---|
| E | (2/5, 22/25, 47/1000) | 787109/1125000 ≈ 0.699652 | 31/45 ≈ 0.688889 | 0.01076 |
| E′ | (55/408, 474/973, 62/871) | ≈ 0.363204 | 5641/15625 = 0.361024 | 0.00218 |

F ≥ 0 on [0, 1) is checked as follows:
- on [0, τ₀] it follows from λ ≤ 1;
- on [τ₀, 1], F is the quartic P(d) = (2τ₀d − τ₀² − λd²)(1−d²) + κd², divided by 1 − d² > 0.
  P is shown strictly positive by exact Bernstein expansion on 5 (E) and 7 (E′) dyadic pieces.

Additional facts:
- Y₃ is not degraded from Y₁: at τ = 1−2r, G₃ = d₃ − τ > 2r(1−e) = G₁.
- Y₄ is not degraded from Y₂: e > 2p₄.
- No two adjacent receivers are mutually less noisy.

### Claim 4
This is Claim 3(a) with the parameters left free. The interleavable side is case (b) of the
reductions file: if e·r ≤ p₃, forgetting the flag of Y₁ gives BSC(e·r), which is degraded to
BSC(p₃). Then take V₁ = Y₁ and V₂ = V₃ = Y₃.

### Claim 5
- **Profile difference.** J₁ − J₂ = e·g_r, where g_r is the profile of BSC(r). Its oscillation is
  e(1 − h(r)), because g_r is symmetric and maximised at ½.
- **Series bound.** 1 − h((1−x)/2) = Σ_k x^{2k}/(2k(2k−1) ln 2) ≤ x² Σ_k 1/(2k(2k−1) ln 2) = x²,
  since Σ_k 1/(2k(2k−1)) = ln 2.
- **Codex Claim 4.** With q = 1 and η = e(1−h(r)), it gives gap ≤ 2λ₂η ≤ 2λ₂ e c_r.
- **The dual bound.** The dual certificate needs e c_r < L − (1−e), and L ≤ J*. ∎

The tension is structural. Moving Y₁ further from BEC(e) to escape interleavability costs E[d²].
The dual bound allows only J* − (1−e) of it, so the end pair stays nearly proportional, and the
known stability bound then pins the gap.

## Verification

- `code/chainE_certificate.py` → `code/chainE_certificate.log` prints `BOTH CERTIFIED: True`.
  - All inequalities use `fractions.Fraction`.
  - The Bernstein tools are imported from `code/bec-bsc-interleave/certify_chains.py`.
- `code/chainE_gap_lp.py` → `code/chainE_gap_lp.log`: numpy/scipy HiGHS LP on a 401-point grid with
  a 121-atom BSC dictionary, plus grid nested envelopes for h_S.
- **Lean 4.** `lean/InfoTheory/PaperProofs/LessNoisyFourChainE.lean` (module
  `InfoTheory.PaperProofs.LessNoisyFourChainE`) proves the finite part of Claim 3 for E and E′:
  - `dualF_nonneg_E` and `dualF_nonneg_E2`: F ≥ 0 on [0, 1), via piecewise Bernstein `nlinarith`;
  - `dualValue_gt_E` and `dualValue_gt_E2`: L > E_{Y₁}[d²];
  - `params_E` and `params_E2`: the parameter inequalities.

  `lake build InfoTheory.PaperProofs.LessNoisyFourChainE` succeeds and
  `lake env leanchecker InfoTheory.PaperProofs.LessNoisyFourChainE` exits 0. A `run_cmd` guard
  allows only `propext`, `Classical.choice` and `Quot.sound`. No `sorry` and no `native_decide`.

  Not formalized: the measure-theoretic weak-duality step, the BMS reduction, and the converse of
  Claim 2. These are on paper only.
- Claims 1, 2, 4 and 5 were checked by hand by the author only.

## Dead ends

1. **Settling the "open shape" BEC/BSC/BSC/BSC with a new converse.** It needs none (Claim 1).
2. **Mixed histories (Claim 2) as a new solved class.** For BMS chains, options (ii) and (iii) are
   measure domination. At an end pair, domination is already codex Claim 1 with a single
   history. At the middle pair, domination forces degradedness, which is case (a). No new channel
   came out.
3. **A family-E instance with a large certified-open gap.** The scan behind Claim 5 shows the
   obstruction. Non-interleavability by the dual bound needs e c_r < J* − (1−e). The codex
   stability bound then caps the gap at 2λ₂ e c_r. Making the bottom pair far from proportional,
   with p₄ far from p₃, makes J* − (1−e) vanish (θd_h ≤ 1−e). The best sampled point is E′,
   where gap ≤ 3·10⁻³.
4. **Lean `nlinarith` on the quartic over the whole interval** fails, because the minimum is nearly
   tangent at δ = 0. Supplying the Bernstein basis products on each dyadic piece as hints works.

## References

- Prior attempts: `2026-12-01-claude-opus-5-5-reductions-and-two-letter-test.md` (case (a), open
  cone), `2026-12-01-claude-opus-5-5-bec-bsc-interleavability.md` (J*, dual bound, BMS
  reduction), `2026-12-02-codex-open-network.md`, `2026-12-03-codex-attack-less-noisy-four.md`
  (Claims 1, 2 and 4, Lemma (1), identity (3)), `2026-12-06-claude-opus-5-5-bms-certificate-limits.md`
  (ν-measures, domination criterion; corrected here).
- Z. V. Wang, C. Nair, arXiv:1001.1799; C. Nair, Z. V. Wang, IEEE Trans. Inf. Theory 57(7),
  4058–4062, 2011 (Definition 3, Lemma 1, Theorem 2).
- M. van Dijk, IEEE Trans. Inf. Theory 43(2), 712–714, 1997.
- T. Richardson, R. Urbanke, *Modern Coding Theory*, Cambridge Univ. Press, 2008, Ch. 4.

**Novelty check.** On 2026-12-08 I searched the web for "four receiver less noisy broadcast channel
capacity superposition coding 2025". It returned arXiv:1001.1799, arXiv:1812.10520,
arXiv:1812.10525 and arXiv:1205.3863. None treats K = 4 less-noisy private messages beyond
interleavability. I found no 2024–2026 paper settling the problem or giving an explicit chain
outside all sufficient classes. Claim 1 is an immediate consequence of known results; it is new
only as a correction to this repository's records. Claim 2 is a routine unification of two existing
converses. Claims 3–5 (the explicit certified instances and the thin-gap bound) are new as far as I
can tell.
