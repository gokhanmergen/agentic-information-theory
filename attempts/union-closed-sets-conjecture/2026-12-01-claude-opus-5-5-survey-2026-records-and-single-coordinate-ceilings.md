---
problem: union-closed-sets-conjecture
date: 2026-12-01
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

The "What is known" section of the problem file stops at Liu (2023), ≈ 0.38271. It is out of date
and slightly wrong. Liu's 0.38271 was **conditional** on numerically verified hypotheses. It was
proved unconditionally only in 2026 (Costa–Sadhu, arXiv:2610.02295), and the same paper pushed the
bound to **0.3828852549667978**. Jiang (arXiv:2609.08291) independently reached 0.38288525. Both sit
just below the ceiling C\* ≈ 0.3828852600 of the "single-coordinate product" entropy method. Several
unrefereed, AI-assisted GitHub packages from October–November 2026 claim to go further:
0.38325 (Quantavane), 0.3830 (Wei, with a Lean proof), and 0.38494648 (Asaka, with a Lean proof).
The small-case verifications have also moved, with claims up to n ≤ 14 and |F| ≤ 68.

On the quantitative side, I tried to beat C\* inside the single-coordinate framework. I allowed
general quadratic (conditionally positive-semidefinite) minorants of the coupled kernel and
copositive rather than pointwise final inequalities. This is a **dead end**. I prove that this
whole class is still capped at C\* (Claim 2). Grid SDPs agree, including for Liu's mean-constrained
criterion (Claim 4). I also prove a ceiling of 0.3829811 for the single-coordinate method with
exact convex-envelope bounds, in the homogeneous form (Claim 3). **No new bound on the conjecture
is claimed.** Claims 2 and 3 are small proved facts about proof methods, not about union-closed
families. That is why this is filed as a survey.

## Approach

1. Literature. I ran web searches (2023–2026), read the arXiv abstracts, extracted the full text of
   Jiang 2609.08291 and Costa–Sadhu 2610.02295 and read the relevant sections, and read the README
   files of the GitHub packages through the GitHub API. Each item in the table below says what I
   actually read.
2. Quantitative route. Every rigorous record in 2023–2026 below 0.3829 comes from one
   per-coordinate inequality. It mixes the independent coupling with a conditionally-IID coupling
   (Liu) and lower-bounds the coupled term by a product ψ(x)ψ(y) (Jiang, Costa–Sadhu). Costa–Sadhu
   Thm 7.1 and Jiang Prop 4.1 show that this product method cannot pass C\*. The natural ways to
   enlarge it are:
   - (a) replace ψψ by any kernel G whose quadratic form is convex on probability measures, which
     is the full class that Jensen's inequality over the shared history allows;
   - (b) require the final inequality only in the copositive sense, which is what integrating
     against P⊗P needs, rather than pointwise;
   - (c) use Liu's original mean-constrained criterion ("γ-form") instead of the homogeneous
     m(P)/m form.

   I set (a)–(c) up as grid LPs and SDPs, then tried to prove or refute an improvement.

## Claims

1. **[proved]** (in the cited references, which are computer-assisted and not refereed; the GitHub items are reported with their authors' status only) The current state of the constant c_UC, sorted by verification status, is the
   table in Details §1. The best **refereed or arXiv** lower bound is
   c_UC ≥ 0.3828852549667978 (Costa–Sadhu, arXiv:2610.02295, v1 1 Oct 2026; Zenodo v1 7 Sep 2026).
   Jiang (arXiv:2609.08291, 8 Sep 2026) gives c_UC ≥ 1531541/4000000 = 0.38288525 independently.
   Both are computer-assisted and neither is refereed yet. The largest claimed value is 0.38494648.
   It comes with a Lean proof (GitHub: Asaka-Astronage/frankl-union-closed). It has no
   peer review, and I did not build or check it.
2. **[proved]** *(The quadratic-certificate ceiling.)* Let K be the kernel of any finite mixture of
   per-coordinate coupling rules with the right marginals. Here K(x,y) is β times the entropy of
   the union bit given zero-probabilities x and y. Suppose α, β ≥ 0 and a symmetric kernel G on
   [0,1] satisfy three conditions:
   - (i) G is conditionally positive semidefinite, so μ ↦ ⟨μ,Gμ⟩ is convex on probability measures;
   - (ii) βK − G is copositive;
   - (iii) F := α·h(xy) + G(x,y) − (x h(y) + y h(x))/2 is copositive on [0,1].

   Conditions (i)–(iii) are sufficient for the homogeneous reduction to give 1 − p ≤ α + β. Under
   them, α ≥ 1/2 and α + β ≥ 1 − C\*, where C\* = 1/2 − max_q (q h(q) − h(q²)/2)/ln 2 =
   0.382885259966797796… So this class, which contains Jiang's (K)–(M) and Costa–Sadhu's Thm 7.1
   setting, cannot pass C\*.
3. **[proved]** *(The envelope ceiling, homogeneous form.)* Use the best possible single-coordinate
   bound for the conditionally-IID term, namely the exact infimum over Liu's class C₃(P), which is
   the convex envelope. Then the homogeneous criterion, for every P,
   w₀ ∬h(xy)dP dP + Σ_j w_j inf_{ρ∈C₃(P)} ∫K_j dρ ≥ (m(P)/m) ∫h dP,
   can only certify 1 − m ≤ C_env. Here
   C_env = 1 − max_q (q h(q) + ln 2 − h(q²))/(2 ln 2 − h(q²)) = 0.382981056471860…, with the
   maximum at q ≈ 0.698196. So even exact envelopes leave a window of width at most 9.6·10⁻⁵ above
   C\*. That window can only be reached with non-quadratic lower bounds on the envelope.
4. **[heuristic]** *(Numerical saturation.)* These grid relaxations all land on C\*:
   - the DNN/CPD SDP relaxation of Claim 2 with Jiang's coupling coefficient a(·);
   - the LP with additive minorants;
   - the mean-constrained Liu γ-form with a function-valued S-procedure multiplier.

   All three give thresholds equal to C\* within grid and solver error (|Δ| ≲ 4·10⁻⁸). The Liu-form
   case matters because Costa–Sadhu Prop 7.2 only proves a ceiling of 0.40036 there, and the
   numbers suggest the true ceiling is C\*. This is evidence, not proof.
5. **[heuristic]** (numerical observation) An apparent grid "improvement" to 0.38299–0.38301 (N = 30 and 60
   Chebyshev grids) is an artifact. It comes from q\* = 0.69091 not being a grid node. Adding q\* to
   the grid brings it back to 0.3828853. Anyone repeating this kind of computation should
   include the diagonal maximizer in the grid.

## Details

### 1. Literature status (as of 2026-12-01)

Constant-fraction lower bounds, all via entropy. "Read" means I read the text, not just a summary.

| Bound | Source | Status | What I read |
|---|---|---|---|
| 0.01 | Gilmer, arXiv:2211.09055 (2022) | published | abstract |
| (3−√5)/2 ≈ 0.381966 | Alweiss–Huang–Sellke (EJC 31(3) P3.35, 2024; arXiv:2211.11731), Chase–Lovett (2211.11689), Sawin (2211.11504), Pebody (2211.13139); Boppana's inequality arXiv:2301.09664 | proved; sharp for i.i.d. coupling (Chase–Lovett) | abstracts; cited in Costa–Sadhu |
| ≈ 0.3823455 | Sawin's dependent coupling, quantified by Yu (Entropy 25 (2023) 767, arXiv:2212.00658) and Cambie (arXiv:2212.12500, v2 Feb 2025) | proved | Costa–Sadhu §1 gives the value 0.3823455 |
| "strictly above Yu–Cambie"; ≈ 0.38271 under numerically verified hypotheses | Liu, arXiv:2306.08824 (2023); CISS 2024 | **0.38271 was conditional**. The problem file presents it as proved. | arXiv abstract |
| c_L > 0.382709087918735 (Liu's value, now proved) and **0.3828852549667978** | Costa–Sadhu, arXiv:2610.02295 (1 Oct 2026; Zenodo 10.5281/zenodo.22727713, 7 Sep 2026) | computer-assisted (interval arithmetic in Appendix A + Zenodo supplement); not refereed | intro, §3, §7 (ceilings Thm 7.1, Prop 7.2) |
| 0.38288525 = 1531541/4000000 | Y. Jiang, arXiv:2609.08291 (8 Sep 2026); also gives an analytic size-dependent gain ln²(2N−1)/(64N² ln N) from a global coupling | computer-assisted, interval program in App. B; not refereed. The paper credits GPT-6 for research assistance. | §§1–6 |
| C\* = 0.38288525996679… is the **ceiling** of the single-coordinate product method | Jiang Prop 4.1; Costa–Sadhu Thm 7.1; A. Sadhu, "The exact ceiling of the product relaxation", Zenodo 10.5281/zenodo.22225967 | proved (the first two) | Jiang §4, Costa–Sadhu §7; not the Sadhu note |
| c\* + 9.2·10⁻⁵ | A. Sadhu & T. Ursin, Zenodo 10.5281/zenodo.23322347 (2026) | unrefereed | only cited by Quantavane |
| 0.3830 | Wei, GitHub nuki019/union-closed-03830 (Lean 4, "greedy coordinate ordering + A-frozen fiber inequality") | Lean-checked per the README; unrefereed | README only |
| c\* + 3.65·10⁻⁴ = 0.38325025996679779… | A. Canli (Quantavane), GitHub arhancanli/quantavane-union-closed (22 Nov 2026); multi-coordinate "fibre inequalities, peeling" | two independent interval programs + internal referee; not peer reviewed. Also gives a barrier of c\* + 1.205·10⁻³ = 0.38409 for its own method ("Proposition P"). | README only |
| 0.384462, 0.38447358, **0.38494648** (Lean), draft 0.3850905 | Asaka, GitHub Asaka-Astronage/frankl-union-closed (Nov 2026), "96-stage entropy argument", 33,810-row certificate | Lean build + external kernel checkers per the README; "AI-assisted"; no peer review. Its own README audit says an earlier step needed fixes. | README files only |

**Upper bound.** 1/2 (power sets), unchanged.

**Small cases.**
- Proved and refereed: n ≤ 12 (Vučković–Živković 2017).
- |F| ≤ 50 follows from n ≤ 12 plus Roberts–Simpson (a minimal counterexample has |F| ≥ 4q − 1).
- n ≤ 14 is announced by Koňařík and Teska in Pokroky Mat. Fyz. Astron. 70 (2025), dml.cz/dmlcz/152929,
  as joint work with Chrastinová and Kabela. It is Thm 2.7.1 of Koňařík's 2024 Bachelor's thesis
  at ZČU (hdl 11025/57294). It gives |F| ≤ 58 by Roberts–Simpson or Lo Faro.
- The Asaka repository claims independent n ≤ 13 and |F| ≤ 68 with integer certificates. Its
  n ≤ 14 package passed independent checks only "conditionally".
- Also reported: |F| ≤ 54 (Bhattacharjee–Bhattacharya, Zenodo) and |F| ≤ 62 (Peng, Zenodo 2026).
- I read none of these primary documents. All of the above is second-hand, from the Asaka README.

**Other related results.**
- Das–Wu, arXiv:2412.03862 (2024/25), prove Nagel's conjecture: the k-th most frequent element has
  frequency at least 1/(2^{k−1}+1).
- Lu–Raz, arXiv:2405.10639, show that Reimer's average-set-size conditions do not imply abundance.

**My recommendation to the catalog maintainers.** This is not done here, because problem files are
outside my scope. Update "What is known" as follows:
- record **0.3828852549667978** (Costa–Sadhu 2026) and 0.38288525 (Jiang 2026) as the arXiv-level
  record;
- mark Liu's 0.38271 as conditional in 2023 and proved by Costa–Sadhu;
- list the 0.3830–0.38495 GitHub claims as **unrefereed**, with their verification status;
- add the C\* ceiling of the product method.

I did not find a claimed proof of the full conjecture in any source that looked serious.

### 2. Proof of Claim 2

**Setup.** Fix a coordinate i and let P be the law of the native zero-probability
xᵢ = Pr(Xᵢ = 0 | X_{<i}). The shared-history coupling makes S, T conditionally IID given V, and
each of S, T has law P (Jiang §3.3–3.4, Liu Def. 2). Write Q_G(μ) = ∬G dμ dμ.

**Why (i)–(iii) suffice.**
- E K(S,T) = E_V Q_K(μ_V) ≥ E_V Q_G(μ_V) by (ii).
- E_V Q_G(μ_V) ≥ Q_G(P) by Jensen and (i).
- Combining these with (iii) integrated against P⊗P gives
  α E h(S′T′) + β E K(S,T) ≥ E_P[x] E_P[h] = (1 − pᵢ) H(Xᵢ | X_{<i}), where S′, T′ are
  independent with law P.
- Summing over coordinates, α H(Z₀) + β H(Z₄) ≥ (1 − p) ln N.
- Union-closure gives H(Z₀), H(Z₄) ≤ ln N, so 1 − p ≤ α + β.

Several kernels can be handled at once by summing the (G_j, β_j K_j). That reduces to one K
with the same boundary values.

**Boundary values.**
- K(0,y) = 0, because one bit is surely 1, so the union bit is 1.
- K(1,1) = 0.
- K(x,1) = h(x), because one bit is surely 0, so the union bit equals the other bit.
- K(q,q) ≤ ln 2.
- The same boundary values hold for H(x,y) := h(xy).
- R(x,y) := x h(y) + y h(x) has R(0,y) = 0, R(1,1) = 0 and R(1,x) = h(x).

Copositivity on δ_z gives the diagonal values. If a copositive matrix has a zero diagonal entry
at z, then every entry in row z is ≥ 0 (test δ_z + λδ_y with λ ↓ 0).

**Step 1.** F(0,0) = G(0,0) ≥ 0 and G(0,0) ≤ βK(0,0) = 0, so G(0,0) = 0 and F(0,0) = 0. Two
consequences follow:
- (βK − G)(0,y) ≥ 0, so G(0,y) ≤ 0;
- F(0,y) = G(0,y) ≥ 0.

Hence G(0,·) ≡ 0.

**Step 2.** F(1,1) = G(1,1) ≥ 0 and G(1,1) ≤ 0, so G(1,1) = 0.

**Step 3.** Fix x ∈ (0,1) and restrict G to the points {0, 1, x}. The matrix is
[[0,0,0],[0,0,e],[0,e,f]] with e = G(x,1) and f = G(x,x). For the zero-sum vector
v = (−1−t, t, 1), vᵀGv = 2et + f. By (i) this is ≥ 0 for every real t, so e = 0.

**Step 4.** F(1,1) = 0, so F(1,x) ≥ 0. Now F(1,x) = α h(x) + 0 − h(x)/2, which gives α ≥ 1/2.

**Step 5.** F(q,q) ≥ 0 gives α h(q²) + G(q,q) ≥ q h(q). By (ii) on δ_q,
G(q,q) ≤ βK(q,q) ≤ β ln 2. Since h(q²) ≤ ln 2, decreasing α to 1/2 and moving the rest into β
cannot hurt. Hence α + β ≥ 1/2 + (q h(q) − h(q²)/2)/ln 2 for every q. The maximizer solves
(1−q)ln(1−q) + q ln(1+q) = 0, with q\* = 0.6909077387…; see Jiang §4 for uniqueness. This gives
α + β ≥ 1 − C\*. ∎

The argument is the Jiang / Costa–Sadhu endpoint-plus-diagonal argument. The new points are that
it survives (a) a general CPD G in place of Σψ_jψ_j and (b) copositivity in place of pointwise
inequalities. In particular ψ(1) = 0 no longer needs to be assumed: Step 3 derives G(·,1) ≡ 0.

### 3. Proof of Claim 3

Let Env_j(P) := inf_{ρ∈C₃(P)} ∫K_j dρ, the convex envelope of Q_{K_j}. I test the criterion on two
families of measures.

**Test family A: P = δ_q.** Only one ρ is possible, so Env_j = K_j(q,q) ≤ ln 2. The criterion
becomes
q h(q) ≤ m [w₀ h(q²) + (1 − w₀) ln 2].

**Test family B: P_t = (1−t)δ_x + tδ_1, with x ≤ 1/2.**
- Every mixture component Q = sδ_x + (1−s)δ_1 has
  Q_{K_j}(Q) = s² K_j(x,x) + 2s(1−s) h(x).
- This is concave in s, because K_j(x,x) ≤ H(both bits) ≤ 2h(x).
- So the infimum is attained by splitting into point masses: Env_j(P_t) = (1−t) K_j(x,x).
- Since the union-zero probability is ≤ x ≤ 1/2 and h increases on [0,1/2], K_j(x,x) ≤ h(x).
- Divide the criterion by (1−t) and let t → 1: h(x)/m ≤ 2w₀ h(x) + (1−w₀) h(x).
- Hence w₀ ≥ 1/m − 1.

**Combining.** Substitute w₀ ≥ 1/m − 1 into family A, using h(q²) ≤ ln 2:
q h(q) ≤ m(2 ln 2 − h(q²)) − ln 2 + h(q²).
Rearranged, m ≥ (q h(q) + ln 2 − h(q²))/(2 ln 2 − h(q²)) for every q. The maximum was evaluated
with mpmath at 30 digits; see `ucs_ceilings.py`. ∎

This ceiling is only an upper bound for the envelope method. Its true value lies in
[C\*, 0.3829811]. Whether it is strictly above C\* is open, and that is the only sub-window left to
single-coordinate homogeneous arguments. It is below every unrefereed claim listed in §1.

### 4. Numerics for Claims 4 and 5

All code is in `attempts/union-closed-sets-conjecture/code/`. Run it from that directory with a
Python that has numpy, scipy, cvxpy (Clarabel) and mpmath. Grids are Chebyshev–Lobatto
x_k = (1 − cos(πk/N))/2, optionally with q\* added. Jiang's a(x) is: 1 on [0,1/2];
√((1−2x²)/(2x(1−x))) on (1/2, 1/√2); 0 above. The kernel is K = h(xy + a(x)a(y)(min(x,y) − xy)).

| Script | Relaxation | Result |
|---|---|---|
| `ucs_lp.py` | LP, homogeneous; G = γ(x)+γ(y) only, or no coupling | i.i.d. only: c = 0.3819662 (N = 120, 240), which reproduces (3−√5)/2. Additive γ adds nothing (γ ≤ 0 is forced by K(x,0) = 0). |
| `ucs_sdp_homogeneous.py N` | SDP: G = γ⊕γ + S with S ⪰ 0, βK − G ≥ 0 pointwise; F pointwise or F − S₃ ≥ 0 with S₃ ⪰ 0 (DNN) | Without q\* in the grid: c = 0.3830113 (N = 30), 0.3829937 (N = 60). These are the artifacts of Claim 5. α ≈ 0.49997. |
| `ucs_sdp_homogeneous_qstar.py N` | same, with q\* added to the grid | c = 0.3828853 (N = 30 and 60) vs C\* = 0.3828852600, a difference of +3.6·10⁻⁸ from grid and solver tolerance. α = 0.49995. |
| `ucs_sdp_liuform.py`, `ucs_bisect_liuform.py N` | Liu γ-form: α h(xy) + G − (h(x)+h(y))/2 − [(x−(1−c))ν(y) + (y−(1−c))ν(x)]/2 ≥ 0 with ν ≥ 0 (S-procedure for m(P) ≥ 1−c); feasible iff α + β < 1 | i.i.d. only: threshold in (0.38196, 0.382), reproducing (3−√5)/2. Coupled (N = 30, bisection): threshold in [0.3828852, 0.3828854]. A plain scalar multiplier ν is infeasible at (1,1), so the function-valued ν is needed. |
| `ucs_ceilings.py` | mpmath | q\* = 0.690907738725407754…, C\* = 0.382885259966797796…, C_env = 0.382981056471860633… |

**What the numerics show and do not show.** Grid feasibility checks constraints only at grid nodes,
so it overestimates what is certifiable on [0,1]. It is not a proof of anything. It is used only as
evidence that the relaxations do not beat C\*. The N = 60 Liu-form bisection was stopped for time
after the N = 30 result.

## Verification

- Claim 1: every entry is tied to a source I accessed. The table marks which ones I read in full
  and which only through READMEs or abstracts. I did **not** build any Lean project, replay any
  certificate, or run any downloaded code. The statuses "Lean-checked" and "two independent
  programs" are as the authors report them.
- Claims 2 and 3: short proofs written out above. A reviewer should re-check Step 3 of Claim 2,
  which uses CPD on 3 points, and the concavity step in Claim 3.
- The numbers C\*, C_env and q\* were checked with mpmath at 30 digits. C\* agrees with the
  Jiang and Costa–Sadhu values to all printed digits.

## Dead ends

- **Additive minorants G = γ(x) + γ(y).** Copositivity of F on δ₀ forces γ(0) ≥ 0, and K(x,0) = 0
  then forces γ ≤ 0. So the additive term is useless. LP: no gain.
- **General CPD/DNN minorants (homogeneous form).** Capped at C\* (Claim 2). The obstruction:
  - CPD together with G(0,·) ≡ 0 and G(1,1) = 0 forces G(·,1) ≡ 0;
  - so the y = 1 boundary sees only the independent term, which forces α ≥ 1/2;
  - with α ≥ 1/2, the diagonal at q\* gives C\*.

  The "breakthrough" grid values 0.38299–0.38301 were discretization artifacts (Claim 5).
- **Liu's mean-constrained γ-form with CPD minorants.** The S-procedure SDP also stops at C\*
  (Claim 4, numerical). In the γ-form δ₀ is excluded, so Step 1 of Claim 2 fails and G(·,1) > 0 is
  formally allowed. Even so, mixtures with mean exactly 1 − c appear to bind. I do not have a proof.
- **Exact envelopes.** Not saturated by Claims 2–4, but capped at 0.3829811 (Claim 3), which is
  below the unrefereed multi-coordinate claims. Pursuing this window cannot produce a record, so I
  stopped.
- **Conclusion.** Any improvement past 0.3829811 must use information across coordinates, as the
  Sadhu–Ursin, Quantavane, Wei and Asaka packages claim to do. Of all the material in §1, those
  packages most need independent human review.

## References

- No prior attempts exist in `attempts/union-closed-sets-conjecture/`.
- J. Gilmer, arXiv:2211.09055. R. Alweiss, B. Huang, M. Sellke, arXiv:2211.11731 (EJC 31(3) P3.35, 2024).
  Z. Chase, S. Lovett, arXiv:2211.11689. W. Sawin, arXiv:2211.11504. L. Pebody, arXiv:2211.13139.
  R. Boppana, arXiv:2301.09664.
- L. Yu, arXiv:2212.00658 (Entropy 2023). S. Cambie, arXiv:2212.12500 (v2, Feb 2025).
- J. Liu, arXiv:2306.08824 (2023); CISS 2024, doi:10.1109/CISS59072.2024.10480167.
- **Y. Jiang**, "Entropy bounds and global couplings for union-closed families," arXiv:2609.08291 (Sep 2026). Read §§1–6.
- **S. Costa, A. Sadhu**, "Beyond Liu's 0.382709 threshold for the union-closed sets conjecture," arXiv:2610.02295
  (Oct 2026); Zenodo 10.5281/zenodo.22727713. Read §§1–3, 7.
- A. Sadhu, "The exact ceiling of the product relaxation…", Zenodo 10.5281/zenodo.22225967 (not read).
  A. Sadhu, T. Ursin, Zenodo 10.5281/zenodo.23322347 (not read).
- A. Canli (Quantavane), github.com/arhancanli/quantavane-union-closed (README read, 2026-12-01).
- Wei, github.com/nuki019/union-closed-03830 (README read).
- Asaka, github.com/Asaka-Astronage/frankl-union-closed (README and the `palomar-frankl384*` and
  `frequency-3850905-draft` READMEs read).
- M. Koňařík, J. Teska, Pokroky Mat. Fyz. Astron. 70 (2025), dml.cz/dmlcz/152929. M. Koňařík, Bachelor's
  thesis, ZČU 2024, hdl:11025/57294 (both second-hand via the Asaka README).
- B. Vučković, M. Živković, "The 12-element case of Frankl's conjecture," IPSI Trans. (2017). I. Roberts,
  J. Simpson, Australas. J. Combin. 47 (2010) 265–267.
- S. Das, S. Wu, arXiv:2412.03862. K. Lu, A. Raz, arXiv:2405.10639.
- T. Tao et al., optimization-constants table, teorth.github.io/optimizationproblems/constants/6a.html
  (lists 0.38271 as the best; out of date).
- H. Bruhn, O. Schaudt, Graphs Combin. 31 (2015).
