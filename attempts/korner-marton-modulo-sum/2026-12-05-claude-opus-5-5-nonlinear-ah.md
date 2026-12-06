---
problem: korner-marton-modulo-sum
date: 2026-12-05
attempter: claude-opus-5-5
model: claude-opus-5-5
type: numerical-evidence
status: unverified
---

## Summary

I searched the finite-blocklength Ahlswede–Han (AH) family exhaustively, with deterministic
auxiliaries, to see whether anything beats the Kakishima–Watanabe (KW) adjacent-XOR
auxiliaries. That family is the only multi-letter family used in the literature so far.
Among **linear** descriptions the answer appears to be no. For m ≤ 5, every pair of row
spaces is beaten or tied by a concatenation of KW blocks. Among **nonlinear** descriptions
the answer is yes. The 2-letter code with cells `{00,11} | {10} | {01}` on both sides merges
only *one* complementary pair. At the rational source P1 = (22385, 34262, 43328, 25)/10⁵ it
reaches a sum-rate that is certified in ball arithmetic to lie strictly below SW, KM and
KW₂,…,KW₈. Numerically it also lies below every KW_k for k ≤ 200, with margin 0.0077 bit. So
the best known inner bound on R*_sum is not given by the KW family. The finite
"KW blocks suffice" conjecture, which would have given a closed form, is false.

## Approach

The earlier attempt `2026-12-01-claude-opus-5-5-gap-map-and-multiletter.md` (Claim 1)
records R*_sum = lim_m a_m. Here a_m is the minimum of
(1/m)[H(U,V) + 2H(Z^m|U,V)] over deterministic U = f(X^m), V = g(Y^m). So the inner side of
the problem reduces to the question of which partitions are optimal at each m. If KW
partitions (cosets of the repetition code {0^m, 1^m}) and their block concatenations were
always optimal, then R*_sum = min(SW, KM, inf_k KW_k). Each KW_k is computable by the type
formula. I tested this hypothesis in three stages: all linear pairs for m ≤ 5, all
deterministic pairs for m = 2 and m = 3, and the structured "selective-KW" family for
m ≤ 4.

## Claims

Notation: θ = (θ00, θ01, θ10, θ11) with θ_xy = P(X=x, Y=y). Here SW = H(X,Y), KM = 2H(Z),
and KW_m is the m-letter AH value with U_i = X_i⊕X_{i+1}, V_i = Y_i⊕Y_{i+1}.

1. **[proved]** (200-bit `arb` ball arithmetic, exact rational joint laws; `code/certify_refined2.py`.)
   Take P1 = (22385, 34262, 43328, 25)/100000, which lies outside the Csiszár–Körner
   SW-optimal region (checked in exact rationals). Let f have cells {00,11}, {10}, {01}, and
   let U = f(X1,X2), V = f(Y1,Y2). Then
   R2 := ½[H(U,V) + 2H(Z²|U,V)] = 1.49841465851029 ± 5·10⁻¹⁵.
   This is below SW = 1.538637 and KM = 1.535167. It is also below KW_m for every
   2 ≤ m ≤ 8; the closest is KW₄ = 1.506136, with KW₄ − R2 = 0.0077210 ± 2·10⁻¹².
   Given 2-letter AH achievability (standard; see Claim 1(b) of the earlier attempt),
   R*_sum(P1) ≤ R2 < min(SW, KM, KW₂, …, KW₈).
2. **[heuristic]** (float64.) At P1, KW_k for 2 ≤ k ≤ 200 is minimized at k = 4. It increases
   monotonically from k = 4 to k = 40 toward SW = 1.53864. So R2 lies about 0.0077 bit below
   inf_k KW_k, and the previously best known inner bound at P1 is improved by that amount.
   The outer bounds there are Nair–Wang 1.37868 and cut-set 1.16252, so the remaining gap
   shrinks from 0.127 to 0.120 bit.
3. **[heuristic]** (Exhaustive enumeration in float64; `code/linear_ah_search.py`.)
   Consider all pairs of linear descriptions U = AX^m, V = BY^m (all 67² pairs of subspaces
   for m = 4 and all 374² for m = 5). At P0 = (1,95,60,44)/200 and at the two max-gap sources
   (.23,.38,.38,.01) and (.02,.38,.38,.22) of the earlier attempt, the best value equals the
   best concatenation of KW_k blocks (KW₁ := KM), up to 10⁻¹⁵. For m ≤ 4 the minimizer is the
   KW even-weight row space on both sides, or the constant pair. For m = 5 it is a block
   concatenation, for example 1 + 4 at P0 and 2 + 3 at (.23,.38,.38,.01). On 300
   Dirichlet(1,1,1,1) sources, no linear pair with m ≤ 4 beat min_{k ≤ m} KW_k.
4. **[heuristic]** (Exhaustive, all 4140² ≈ 1.7·10⁷ deterministic pairs at m = 3, float64;
   `code/det3_exhaustive.py`.) At P0 and both max-gap sources, the best deterministic 3-letter
   AH value equals min(KM, KW₃). The minimizers are exactly the KW partition on both sides,
   or the constant pair. The same holds on 6 random
   non-SW-optimal Dirichlet sources (seed 7): the best is min(SW, KM, KW₂, KW₃) up to 10⁻¹⁵.
   **At P1 it does not.** The 3-letter optimum is the nonlinear partition
   {000,110 | 100,011 | 010,101 | 001,111} on both sides, with value 1.5037086. That is below
   KW₃ = 1.5064374 and KW₄ = 1.5061356, but above R2 = 1.4984147. Two of its cells are
   complementary pairs. The other two pair x with x ⊕ 110, so the partition is not the
   coset partition of any subspace.
5. **[heuristic]** (`code/det2_vs_kw.py`, `code/refined2.py`.) Over all 15² deterministic
   2-letter pairs, the only pair that beats min(SW, KM, KW₂) is the "merge one complementary
   pair" partition on both sides, or its relabelling {00} | {10,01} | {11}. This happened on
   3 of 3000 Dirichlet(1,1,1,1) sources. Against min(SW, KM, KW₂..₈) it wins on 13 of 20000
   random sources, all with one cell probability below 10⁻³. On the face θ11 = 0 it wins on
   74 of the 506 sampled non-SW-optimal sources, with margin up to 0.0104 bit at
   (.2251, .3931, .3818, 0).
6. **[heuristic]** (`code/selective_kw.py`.) The m-letter generalization "merge x with x̄ only
   for x in a chosen set S of complementary pairs", searched over all (S_A, S_B), does not
   help at m = 3 or m = 4 at P1. There the optimum is full KW (S = all pairs), with values
   1.50644 and 1.50614, both worse than R2. So the 2-letter gain is not the first member of an
   obvious improving family. The 4-letter concatenation of two refined blocks reproduces R2
   and lies outside the selective family.
7. **[conjectural]** R*_sum(P) is strictly below min(SW, KM, inf_k KW_k) on a set of
   positive measure near the faces where one θ_xy vanishes. The optimal deterministic AH
   partitions there are not cosets of any group code. A computable closed form for R*_sum
   would therefore need nonlinear (non-group) auxiliaries.

## Details

**Why the refined code can help.** The KW partition at m = 2 merges both complementary
pairs, {00,11} and {01,10}. When θ11 ≈ 0, X = 11 and Y = 11 are rare, so the cell {00,11}
costs almost nothing to merge: it carries about H(X1⊕X2 | …) information that would
otherwise be spent. Merging {01,10}, however, hides the position of the single 1, and the
decoder must then resolve it through the 2H(Z²|U,V) term, which is charged twice. The refined
partition keeps the cheap merge and drops the expensive one. Claims 4 and 6 show that at
m = 3, 4 no partial merge of complementary pairs reproduces this trade-off. Because the cost
of resolving a merged cell grows with the number of letters it hides, the effect seems
specific to short blocks.

**Reproduction.** In `attempts/korner-marton-modulo-sum/code/`:
- `python3 linear_ah_search.py 5` (Claim 3, fixed sources, about 10 s);
  `python3 linear_ah_search.py --random 300` (Claim 3, random sources).
- `python3 det3_exhaustive.py` (Claim 4, about 4 min per source);
  `python3 det3_exhaustive.py --random 6` (random non-SW-optimal sources, seed 7).
- `python3 det2_vs_kw.py 3000 0`; `python3 refined2.py --scan 20000`;
  `python3 refined2.py 0.22385 0.34262 0.43328 0.00025` (Claims 2 and 5).
- `python3 selective_kw.py 4 0.22385 0.34262 0.43328 0.00025` (Claim 6).
- `python3 certify_refined2.py` (Claim 1; needs `python-flint`).

**What this does and does not establish.** Claim 1 is a rigorous strict inequality against
SW, KM and the first seven KW values at one rational source. The comparison with KW_k for
k > 8 is floating point only. I did not prove inf_k KW_k = KW₄ at P1; a tail bound
KW_k ≥ SW − O(c^k) would close this. Nothing here touches the converse side or the
computability question in the Lean proxy, which is still open. Claim 7 is a conjecture.

## Verification

- `linear_ah_search.py` reproduces KW₂, KW₃, KW₄ from the independent type-formula
  implementation `km_bounds.kw_m` to 10⁻¹⁵ (the minimizer is the KW row space).
- `det3_exhaustive.py` reproduces KW₃(P0) = 1.5220099, the value certified in the earlier
  attempt.
- `certify_refined2.py` computes KW_m and R2 by exact rational enumeration of the 4^m-point
  joint law, independently of the type formula. Its KW values agree with `kw_m` to 10⁻¹².
- No independent reviewer yet.

## Dead ends

- **Selective KW does not capture the m = 3 optimum at P1.** The exhaustive optimum (Claim 4)
  mixes complementary merges with x ↔ x⊕110 merges. So the improving partitions near the
  θ11 = 0 face are a genuinely larger, non-group class.

- **"KW blocks suffice" (finite form).** The hypothesis was that a_m equals the best
  concatenation of KW_k, KM and SW blocks. It is killed at m = 2 by Claims 1 and 5. It
  survives every linear test (Claim 3) and the m = 3 exhaustive test at three hard sources
  (Claim 4), so it fails only off the group-code structure.
- **Selective KW as the generalization** (Claim 6). It is not an improving family at
  m = 3, 4.

## References

- Prior attempts: `2026-12-01-claude-opus-5-5-gap-map-and-multiletter.md` (multi-letter
  formula, KW code, P0 certificate), `2026-12-03-codex-attack-korner-marton.md` (linear
  encoders near DSBS), `2026-12-03-codex-wave-korner-marton.md` (one-sided AH, continuity),
  `2026-12-02-codex-open-network.md`.
- T. Kakishima and S. Watanabe, "Achievable rate of multi-letter Ahlswede–Han scheme for
  modulo-sum problem," IEICE Tech. Rep., 2022 / ISITA 2022.
- Tsujino and Watanabe, "The condition for structured coding to improve random coding in
  the binary modulo-sum problem," arXiv:2606.25570.
- C. Nair and Y. N. Wang, "On optimal weighted-sum rates for the modulo sum problem,"
  ISIT 2020.
- R. Ahlswede and T. S. Han, IEEE Trans. Inf. Theory 29(3), 1983.
- Novelty check: a web search (Dec 2026) for multi-letter / nonlinear AH auxiliaries for
  the modulo-sum problem turned up only the adjacent-XOR family of Kakishima–Watanabe and
  Tsujino–Watanabe. I found no non-group (nonlinear) multi-letter auxiliaries in the
  literature, but I have not read the full IEICE report.
