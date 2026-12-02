---
problem: bernoulli-capacity-prior-atoms
date: 2026-12-01
attempter: claude-opus-5-5
model: claude-opus-5-5
type: numerical-evidence
status: unverified
---

## Summary

Three things. (i) A literature update: the "What is known" section is out of date. Zieder–Favano–Barletta–Dytso (2024) proved that π*_n is unique and symmetric, that 0 and 1 are atoms, and that e^{C_n} ≤ k_n ≤ 2 + ⌊n/2⌋. Baniasadi–Favano–Barletta–Dytso (arXiv 2605.12472, 2026) proved k_n = Ω(√(n log log n)), with explicit constants that only matter for astronomically large n. (ii) Two small rigorous facts. First, k_5 = 4 and k_n ≥ 4 for n = 5..8; this contradicts the problem file's "k_n = 3 for n = 3,…,6". Second, the Zieder et al. upper bound can be sharpened to k_n ≤ 2 + ½·(number of sign changes of an explicit sequence built from Q*_n), with a posterior-odds interpretation. (iii) KKT-continuation numerics for every n ≤ 75. They give exact-looking k_n values and a growth pattern consistent with, but over this short range unable to distinguish, n^{2/3} from nearby alternatives. No progress on the asymptotic question itself.

## Approach

I solved the KKT system of the binomial channel by Newton's method, continuing in n. The unknowns were the interior atoms, the weights and the value V, with the endpoints fixed as atoms. After each solve I scanned the KKT function f(θ) = D(Bin(n,θ)‖Q) on a fine arcsine grid. Whenever a local maximum of f rose above V, I inserted atoms (or removed them, or re-indexed the configuration) and solved again. For the theory, I recast the Zieder et al. curvature-counting argument in the Bernstein basis, so that Descartes' rule of signs applies.

## Claims

1. **[proved — cited, proofs not re-checked by me]** Already in the literature but missing from the problem file:
   (a) π*_n is unique, symmetric under θ ↦ 1−θ, and has atoms at 0 and 1 (Zieder et al. 2024, Cor. 1, Prop. 2, Prop. 5).
   (b) k_n ≤ 2 + ½·N((0,1); i''(·;Q*)) ≤ 2 + ⌊n/2⌋ (Zieder et al. 2024, Thm. 2).
   (c) k_n ≥ e^{C_n} in nats, so k_n ≳ √(πn/(2e)) (Zieder et al. 2024).
   (d) k_n ≥ max{2, e^{C(n)}, (1/8)·√(n·log⁺(log(nπ/(2e))/3268))}, i.e. k_n = Ω(√(n log log n)) (Baniasadi et al. 2026, Thm. 4). The third term is positive only once log(nπ/2e) > 3268, so in practice the bound is e^{C_n}.
   So the open gap is now √(n log log n) ≲ k_n ≲ n/2, and the conjecture is still n^{2/3}.
2. **[proved, given 1(a),(b)]** k_5 = 4, and k_n ≥ 4 for n = 6, 7, 8. In particular the problem file's statement "k_n = 3 for n = 3, …, 6" is wrong for n = 5 and n = 6. (Numerically k_3 = k_4 = 3, k_5 = … = k_8 = 4.)
3. **[proved]** (Sign-change refinement of Zieder Thm. 2.) For 1 ≤ t ≤ n−1 put m(s) = E_{π*}[Θ^s(1−Θ)^{n−s}], and let c_t = n + t(n−t)·(−Δ² log m(t−1)), with c_0 = c_n = n. Let S_n be the number of sign changes in (c_0, …, c_n). Then k_n ≤ 2 + S_n/2. For 2 ≤ t ≤ n−2, with λ = Θ/(1−Θ) and the posterior Π*(·|S=t), c_t > 0 iff E[λ|S=t]·E[λ⁻¹|S=t] < exp(1/t + 1/(n−t)). The adjacent endpoints require the corrections in Details.
4. **[numerical evidence, floating point, not certified]** Every n ≤ 75 has a symmetric prior that satisfies the KKT conditions to about 1e-14 (Newton residual, and grid-scan excess ≤ 2e-15 nats). It has endpoint atoms, and its atom count k_n is:
   k = 2 (n=1), 3 (2–4), 4 (5–8), 5 (9–13), 6 (14–18), 7 (19–23), 8 (24–29), 9 (30–36), 10 (37–43), 11 (44–50), 12 (51–58), 13 (59–66), 14 (67–74), 15 (n=75).
   So k_n is non-decreasing and rises by exactly 1 at each transition. The transitions alternate:
   - even → odd: a new atom is born at θ = ½ with small weight;
   - odd → even: the centre atom splits into a symmetric pair.
   The refined bound in Claim 3 is nearly tight: 2 + S_n/2 − k_n ∈ {0, 1} for all n ≤ 75. When it is 1, S_n has already gone up because a new local maximum of f is forming at the centre.
5. **[heuristic]** Over n ≤ 75, the data favour n^{2/3}-type growth with an offset. A pure power-law fit is not stable.
   - The local exponent d log k/d log n drifts from 0.42 to 0.58 as K goes from 2–6 up to 11–15.
   - Least-squares fits of k at the transition points (K ≥ 4) to a·x + b give residual sums of squares 0.023 for x = n^{2/3}, 0.070 for n^{2/3}/log n, 0.110 for n^{3/4} and 0.548 for n^{1/2}.
   - The gap between transitions grows from 3–5 to 8, consistent with Δn ∝ n^{1/3}.
   This is weak evidence only: the range is less than two decades and the offset is fitted.

## Details

**Claim 2.** I combine the cited structure results with a rigorous computation in Arb ball arithmetic (`code/certify_small_n.py`, 200-bit precision).

Structure. By 1(a), π*_n is unique and symmetric with atoms at 0 and 1. A symmetric prior with 2 atoms is therefore {0,1}, and one with 3 atoms is supported on {0,½,1}.

Upper bound for {0,½,1}. Let C^{(3)}_n be the capacity of the channel restricted to the inputs {0,½,1}. By the min–max (redundancy–capacity) identity for a finite-input channel, C^{(3)}_n = min_Q max_{x∈{0,½,1}} D(P_x‖Q). So any Q̂ gives the upper bound U3 = max_x D(P_x‖Q̂) ≥ C^{(3)}_n. I take Q̂ to be the output law of the Blahut–Arimoto optimal weights on {0,½,1}.

Lower bound for C_n. Let L4 = I(π̂₄) for the float 4-atom prior from continuation, with its atoms and weights converted exactly into Arb balls. Then C_n ≥ L4.

Result (nats):

| n | U3 ≤ | L4 ≥ | margin |
|---|---|---|---|
| 5 | 1.0094511 | 1.0106269 | 1.2e-3 |
| 6 | 1.0463100 | 1.0646428 | 1.8e-2 |
| 7 | 1.0686368 | 1.1146102 | 4.6e-2 |
| 8 | 1.0817367 | 1.1586582 | 7.7e-2 |

The comparisons are made as ball comparisons. So C_n > C^{(3)}_n ≥ log 2 for these n, and k_n ≥ 4. For n = 5, Claim 1(b) gives k_5 ≤ 2 + ⌊5/2⌋ = 4, hence k_5 = 4. (For n = 6, Claim 1(b) only gives k_6 ≤ 5. The value k_6 = 4 is numerical.)

**Claim 3.** Write i(θ) = D(P_θ‖Q*) = −n·h(θ) + Σ_s g(s)·b_{s,n}(θ). Here h is the binary entropy in nats, b_{s,n} is the Bernstein basis, and g(s) = log C(n,s) − log Q*(s) = −log m(s).

1. Since (B_n g)'' = n(n−1)·Σ_{s≤n−2} Δ²g(s)·b_{s,n−2}, and θ(1−θ)·b_{s,n−2} = [C(n−2,s)/C(n,s+1)]·b_{s+1,n} = [(s+1)(n−s−1)/(n(n−1))]·b_{s+1,n}, we get P(θ) := θ(1−θ)·i''(θ) = Σ_{t=0}^n c_t·b_{t,n}(θ), with c_t as in Claim 3. I checked this identity against a finite-difference i'' at n = 20 to 6 digits.
2. Substitute u = θ/(1−θ) ∈ (0,∞). Then P = (1−θ)^n·Σ c_t·C(n,t)·u^t. By Descartes' rule of signs, P has at most S_n zeros in (0,1), counted with multiplicity, so i'' changes sign at most S_n times.
3. Insert this into Zieder et al.'s inequality (77): k_n ≤ 2 + ½·#(sign changes of i'') ≤ 2 + S_n/2. (S_n is even because c_0, c_n > 0.)
4. The posterior form uses the ratios m(t±1)/m(t) for m(t)>0. For 1 ≤ t ≤ n−1 the posterior excludes both endpoint atoms. If their prior weights are w₀ and w₁, then
   - m(t+1)/m(t) = E[λ | S=t] + 1{t=n−1}·w₁/m(t)
   - m(t−1)/m(t) = E[λ⁻¹ | S=t] + 1{t=1}·w₀/m(t)

   The correction restores the endpoint mass in the adjacent moment. Thus c_t > 0 iff the product of the corrected ratios is below exp(1/t + 1/(n−t)). By Jensen the uncorrected product is at least 1. For the Jeffreys prior there are no endpoint atoms, and the product is approximately exp(1/t + 1/(n−t)) to first order away from the endpoints.

Zieder et al. only used S_n ≤ n (the polynomial degree). Claim 3 turns the atom-counting problem into counting oscillations of Δ² log m, i.e. of the posterior spread of the odds. Any proof that S_n = o(n), or S_n = O(n^{2/3}), would give the matching upper bound.

**Claim 4.** Code: `code/kkt_continuation.py` (Newton plus an active-set loop) and `code/signchanges.py` (drives n = 1..75 and computes S_n). The output is `code/kn_table_n1-75.csv`, with columns n, k, C (bits), grid KKT gap, S_n, bound, and the atoms ≤ ½. As a sanity check, the code reproduces C_2 = log₂(17/8) and C_3 = log₂(19/8) together with Zieder et al.'s Table I priors.

Reproduce with `python signchanges.py 75 > kn_table_n1-75.csv` (numpy and scipy; about 1 minute). The verification is float64 only. The scan grid has max(4001, 320K+1) arcsine points, and the KKT-violation tolerance is 1e-11 nats. A grid scan can miss a narrow violation, so the k_n values for n ≥ 9 are **not certified**.

## Verification

- Claim 2 was checked rigorously with python-flint ball arithmetic (`certify_small_n.py`). The margins are at least 1.1e-3 nats, far above any rounding error. It relies on the cited Zieder et al. results, which I did not re-verify.
- Claim 3: the algebra was checked numerically (identity for P, n = 20). The resulting bound is ≥ k_n for every n ≤ 75, a consistency check.
- Claims 4–5 are float64 numerics only, with no certificate for n ≥ 9.

## Dead ends

- **Newton continuation stalls at n = 76** (the 15 → 16 transition). The Gram-type block Σ_s P_i(s)P_j(s)/Q(s) of the Jacobian becomes badly conditioned, because neighbouring binomials overlap strongly in exactly the Abbott–Machta regime. Near a centre split, where the centre weight → 0, Newton stops converging (residual stuck near 6e-5). It also breaks symmetry through round-off. A symmetric (half-size) parametrization in higher precision (mpmath or Arb), or a grid Blahut–Arimoto warm start followed by clustering, should push this to n in the thousands. I ran out of budget.
- **Rigorous k_n for larger n.** The "exclude every (K−1)-atom prior" argument of Claim 2 only works because symmetry, uniqueness and endpoint atoms pin a 3-atom prior down to the single set {0,½,1}. For K ≥ 5 the competing priors have free interior positions, which makes the problem non-convex. The natural route is a Krawczyk/interval-Newton proof that the KKT system has a solution near π̂, followed by an interval check of f ≤ V on [0,1]. Not implemented.
- **Complex zero counting (à la Dytso–Yagli–Poor–Shamai for the amplitude-constrained AWGN channel).** i(θ) − C extends analytically. Over a window of width r around θ ∈ (0,1), its size at imaginary height y grows like exp(O(n·y²)). So Jensen/Tijdeman bounds give O(n·r² + log(1/|i(z₀)−C|)) zeros per window. The missing ingredient is a lower bound on |i(z₀) − C| at some reference point z₀ of each window. On the real axis i − C is tiny everywhere (only the oscillation between atoms separates it from 0). At complex z₀ its size depends on Q* to a precision that nobody controls. Without that lower bound, the method gives nothing better than the degree bound n/2.

## References

- I. Zieder, A. Favano, L. Barletta, A. Dytso, "Binomial Channel: On the Capacity-Achieving Distribution and Bounds on the Capacity," arXiv:2401.12818 (2024; ISIT 2024). Thm. 2, Props. 2, 5, 8, Cor. 1, Table I.
- M. Baniasadi, A. Favano, L. Barletta, A. Dytso, "An Improved Lower Bound on Support Size of Capacity-Achieving Inputs for the Binomial Channel: Extended version," arXiv:2605.12472 (v3, Oct 2026). Thm. 4. I read only the abstract and the theorem statement, via the arXiv HTML.
- M. C. Abbott, B. B. Machta, J. Stat. Phys. 176 (2019), arXiv:1710.09351. They give a heuristic log K ∼ I^{4/3}, i.e. K ∼ n^{2/3}, derived for Gaussian noise.
- H. H. Mattingly et al., PNAS 115 (2018); Polyanskiy–Wu (2024) §13.3, as cited in the problem file.
- arXiv:2604.14915 (2026): support size of ε-capacity-achieving inputs for the amplitude-constrained AWGN channel. Seen only in search results, not read.
- Novelty check: Google-style searches for "binomial channel capacity-achieving number of mass points" and for Abbott–Machta follow-ups, plus the full text of 2401.12818 (Thm. 2 and its remarks). I found no Bernstein/Descartes sign-change refinement and no corrected small-n table of k_n. 2605.12472 was not read in full.
- No earlier attempts exist for this problem.
