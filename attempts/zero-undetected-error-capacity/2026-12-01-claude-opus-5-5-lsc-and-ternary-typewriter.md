---
problem: zero-undetected-error-capacity
date: 2026-12-01
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

Three things. (i) C_0u is **lower semicomputable**, uniformly in a rational channel.
This is a short corollary of Bunte–Lapidoth–Samorodnitsky (BLS) 2014, Theorem III.1. It
means the Lean `Statement` is **equivalent to upper semicomputability** of C_0u. I found no
result in the literature that gives upper semicomputability, so the Statement stays open.
(ii) For the asymmetric ternary typewriter / cyclic-triangle channel
T_ε (W(x|x)=1−ε, W(x+1 mod 3|x)=ε), I give certified 2-, 3- and 4-letter Csiszár–Körner–Hui (LM)
lower bounds. In the band 0.2 ≤ ε ≤ 0.4 they exceed the numerically computed single-letter
LM rate, by up to 1.6·10⁻² bit at ε = 0.25 and 0.3. For ε ≤ 0.15 the search found no gain. The upper bound min{1 bit, C(T_ε)} is not improved. (iii) Several
statements in the problem file's "What is known" section are wrong or mis-cited. Corrections
are listed below.

## Approach

C_0u is the mismatch capacity for the 0/1 metric "compatible / incompatible" (Csiszár–Narayan
1995, quoted in their abstract: "the choice d(x,y) = 0 iff W(y|x) > 0 makes C_d(W) equal to
the 'zero undetected error' or 'erasures-only' capacity C_eo(W)"). Ties count as errors, which
is exactly an erasure. The quantity does depend on the transition probabilities, not only on
the support. Example: the Z-channel has C_0u = C (Pinsker–Ševerdjaev), and C varies with the
crossover probability. Two tools follow from this.

* **Lower bounds.** Every input distribution P on X^k gives a valid lower bound
  (1/k)·min{I(Q) : supp Q ⊆ supp(P×W^k), Q_X = P, Q_Y = PW^k} ≤ C_0u. This is the k-letter
  LM rate (BLS 2014, eq. (9) and the remark after it). The inner minimum is an **entropic
  transport problem**, so any pair of dual vectors certifies it from below. No optimisation
  over P needs to be certified.
* **Multi-letter characterisation.** BLS 2014 Thm III.1 shows that C_0u equals
  lim = sup_n (1/n) max over P uniform on its support of Forney's n-letter bound.
  Csiszár–Narayan 1995 had already obtained a "product-space characterisation" of C_eo.
  A sup of finitely computable quantities gives lower semicomputability at once.

## Claims

1. **[proved]** (Lower semicomputability.) There is an algorithm that, given a rational DMC W
   (integer weights) and N, outputs a rational L_N(W) with L_N(W) ≤ L_{N+1}(W) ≤ C_0u(W)
   and L_N(W) → C_0u(W). The proof uses BLS 2014 Thm III.1, which is cited, not re-proved.
2. **[proved]** (Reduction of the Lean proxy.) Given Claim 1, the Lean `Statement` holds iff
   C_0u is upper semicomputable uniformly in the rational DMC. That means an algorithm
   outputting rationals U_N(W) ↓ C_0u(W). The argument is informal Church–Turing reasoning;
   no Lean code is involved.
3. **[proved]** For T_ε and every ε ∈ (0,1), C_0u(T_ε) ≥ log₂(3/2), from the LM bound at
   uniform input. Also C_0u(T_ε) ≥ C(B_ε), where B_ε is the binary-input sub-channel on
   inputs {1,2}. That sub-channel has an acyclic bipartite graph, so its C_0u equals its
   Shannon capacity (Pinsker–Ševerdjaev).
4. **[proved]** (cited result) C_0u(T_ε) ≤ min{1, log₂3 − h(ε)} bits. The 1-bit bound is from the BLS
   ISIT 2013 paper, as reported in BLS 2014 §VI, Remark 4. So C_0u(T_ε) < C(T_ε) whenever
   h(ε) < log₂3 − 1, i.e. ε < 0.1403 or ε > 0.8597. At ε = 1/2, C_0u = C = log₂(3/2), because
   the channel factorises (Csiszár–Narayan). T_ε ≅ T_{1−ε}.
5. **[proved]** (computer-assisted) These are certified lower bounds on C_0u(T_ε) from the
   2-, 3- and 4-letter LM rate at explicit rational input pmfs. The values are in the table in
   Details. Examples: C_0u(T_{3/10}) ≥ 0.6004661 and C_0u(T_{1/4}) ≥ 0.6156254. Only these
   lower bounds are claimed as proved. They exceed the single-letter LM rate computed on a grid
   for ε ∈ {0.2, 0.25, 0.3, 0.35, 0.4}. The single-letter maximum itself is a float
   computation (grid plus multistart), not certified. So the statement "the k-letter LM rate
   strictly beats the single-letter LM rate" is supported numerically only. It is not part of
   this claim.
6. **[proved]** The Kangarshahi–Guillén i Fàbregas single-letter mismatch upper bound
   (IEEE T-IT 2021, Thm 1) with the e.o. metric reduces to the Shannon capacity C(W) for any
   channel in which no output's input-support strictly contains another's. That includes T_ε,
   and every q-ary typewriter with q ≥ 3. So it gives nothing new here.
7. **[heuristic]** For small ε (≤ 0.15) the k ≤ 3 LM rate seems not to exceed C(B_ε).
   Multistart found nothing better than the binary sub-channel or its products. The search is
   not exhaustive.

## Details

### Claim 1 (lower semicomputability)

For n ≥ 1 and ∅ ≠ A ⊆ X^n, let U_A be uniform on A and define

  Φ_n(A) = Σ_{y ∈ Y^n} (U_A W^n)(y) · ln( |A| / |A ∩ X^n(y)| ),  X^n(y) = {x : W^n(y|x) > 0}.

BLS 2014, Theorem III.1 (arXiv:1309.4930) states the following:
C_0u (in nats) = lim_n (1/n) max_A Φ_n(A), and the limit equals the supremum. Their proof has
two parts. Superadditivity makes the limit equal to the sup. For the converse, any code of
blocklength n with maximal erasure probability < δ and M = e^{nR} codewords satisfies
(1/n)Φ_n(codebook) ≥ R(1−δ). This is exact and holds for every n (their eqs. (18)–(26)).
Achievability comes from Forney's random-coding bound applied to W^n.

The support pattern of W is decidable from the integer weights, and so are the sets X^n(y).
The numbers (U_A W^n)(y) are rationals computable exactly, and so are the ratios
|A|/|A∩X^n(y)|. Hence each Φ_n(A) is a finite sum of rational multiples of logarithms of
positive rationals. It is a computable real, uniformly in (W, n, A). Take
L_N = max_{n ≤ N} max_A (lower endpoint of a 2^{-N}-accurate enclosure of Φ_n(A)/(n ln 2)) − 2^{-N}.
Then make it monotone by a running max. Each L_N ≤ sup_n max_A Φ_n/(n ln 2) = C_0u in bits,
and L_N → C_0u. ∎

One step is routine but only sketched here: the Lean operational definition requires a code
for *all* n ≥ N with M = max(1, ⌊2^{nR}⌋) and maximal erasure ≤ ε. It agrees with BLS's
definition. The converse direction is unaffected. For achievability, the random-coding
argument behind the k-letter bound gives exponentially small erasure probability for every
large blocklength, with blocklengths that are not multiples of k padded by a fixed symbol.

### Claim 2 (Lean proxy ⇔ upper semicomputability)

(⇐) On input (W, p, q, prec), run L_N ↑ C_0u and U_N ↓ C_0u until U_N − L_N < 1/prec. Output
`true` iff L_N < p/q. If C_0u ≤ p/q − 1/prec, then L_N ≤ C_0u < p/q, so the output is `true`.
If C_0u ≥ p/q + 1/prec, then L_N > U_N − 1/prec ≥ C_0u − 1/prec ≥ p/q, so the output is
`false`. The procedure halts because U_N − L_N → 0.

(⇒) The machine halts on every query. An answer `true` on (p, q, prec) certifies
¬(C_0u ≥ p/q + 1/prec), i.e. C_0u < p/q + 1/prec. Given t > C_0u, pick prec with
3/prec < t − C_0u and a rational p/q ∈ [C_0u + 1/prec, t − 1/prec]. The machine must answer
`true` there. Enumerating all queries and keeping the running minimum of p/q + 1/prec over
`true` answers gives rationals that decrease to C_0u. ∎

So the open content of the Lean proxy is exactly: **is C_0u upper semicomputable?** I found
no inf-type formula for C_0u in BLS 2014, Csiszár–Narayan 1995 (via its abstract and the
quotations in Somekh-Baruch, arXiv:1309.7964), Somekh-Baruch's general formula
(arXiv:1309.7964 Prop. 2, a sup of a p-liminf, "not computable"), or Kangarshahi–Guillén i
Fàbregas 2021. The last paper notes that the multi-letter versions of its bound do *not*
improve on it. The situation parallels Shannon's zero-error capacity. C_0 is lower
semicomputable via α(G^n)^{1/n}, and its upper semicomputability is open. See also Dead end
D3 on why the BLS noise-free limit does not obviously turn this into a reduction from
Sperner/Shannon graph capacity.

### Claims 3–4 (ternary typewriter T_ε)

*Uniform input.* With P uniform, any Q ≪ T_ε with the right marginals moves mass b_y from y to
y+1. The constraint Q_Y = PW forces all b_y to be equal (= a/3). Then
I = log 3 − h(a) ≥ log₂3 − 1 = log₂(3/2). This is also certified numerically in `sanity.py`:
the ball is [0.584962500721 ± 1.6e-13] at ε = 1/100, 3/10, 2/3.

*Binary sub-channel.* Inputs {1,2} → outputs: 1 → {1 (1−ε), 2 (ε)}; 2 → {2 (1−ε), 0 (ε)}. The
bipartite graph 1–1, 1–2, 2–2, 2–0 is a path, so it is acyclic. Pinsker–Ševerdjaev (as stated
in BLS 2014 §II) gives C_0u(B_ε) = C(B_ε). Deleting inputs cannot raise C_0u. B_ε is not
input-symmetric, and its capacity is slightly above 1 − h(ε)/2. For example,
C(B_{0.01}) ≈ 0.959843 while 1 − h(0.01)/2 ≈ 0.959604.

*Upper bounds.* BLS 2014 §VI Remark 4 says that for "the canonical ε-noise channel associated
with the cyclic orientation of a triangle C_Sp = log 2 [CFGLS 1993; Blokhuis 1993], and it is
shown in [BLS ISIT 2013] that C_0u ≤ log 2 for every ε ∈ (0,1)". The canonical channel is
W(x|x) = 1−ε, with ε spread over the out-neighbours, and the cyclic triangle has out-degree 1.
That is T_ε. Shannon capacity gives C(T_ε) = log₂3 − h(ε).

### Claim 5 (certified multi-letter LM bounds)

Certificate. For an exact rational pmf P on {0,1,2}^k, let R = P W^k and let S be the support
of P × W^k. For **any** real α ∈ ℝ^{X^k} and β ∈ ℝ^{Y^k}, Lagrangian weak duality for
min{Σ_S Q ln Q : Q ≥ 0, Q_X = P, Q_Y = R} gives

  min_Q I(Q) ≥ Σ_x α_x P(x) + Σ_y β_y R(y) − Σ_{(x,y)∈S} e^{α_x+β_y−1} + H(P) + H(R).

This holds because inf_{Q≥0}[Q ln Q − (α+β)Q] = −e^{α+β−1}, and
I(Q) = Σ Q ln Q + H(P) + H(R) when the marginals are fixed. α and β come from Sinkhorn
scaling in floating point, are converted exactly to rationals, and the right-hand side is
evaluated in arb ball arithmetic (python-flint, 200-bit). The table reports the lower endpoint
divided by k ln 2.

Every entry in this table is a rigorous lower bound on C_0u(T_ε), in bits per channel use.
Rounding is downward (truncation) from the arb ball. The "LM₁ (grid)" column is the
single-letter LM maximum. It comes from a float grid with step 1/600 plus a multistart, so it
is **not** certified as a maximum. The best certified k-letter value is the one at the stated
k. Upper bound UB = min{1, log₂3 − h(ε)}. At ε ≤ 0.1 the grid value of LM₁ sits about
1e-6 below the L-BFGS single-letter optimum (0.9598431 at ε = 0.01, 0.7695129 at ε = 0.1).
That is grid resolution, not a multi-letter gain.

| ε | LM₁ (grid, float) | best certified k-letter LM | k | supp P | gain over LM₁ | UB |
|---|---|---|---|---|---|---|
| 0.01 | 0.9598414 | 0.9598431 | 3 | 8 | none (< 1e-7, optimiser noise) | 1 |
| 0.10 | 0.7695116 | 0.7695129 | 2 | 4 | none | 1 |
| 0.15 | 0.7002230 | 0.7002230 | 2 | 4 | none | 0.97512 |
| **0.20** | 0.6444263 | **0.6471940** | 3 | 17 | **+0.0028** | 0.86303 |
| **0.25** | 0.5992403 | **0.6156254** | 2 (and 4) | 8 | **+0.0164** | 0.77368 |
| **0.30** | 0.5849625 | **0.6004661** | 3 | 12 | **+0.0155** | 0.70367 |
| **0.35** | 0.5849625 | **0.5902293** | 3 | 12 | **+0.0053** | 0.65089 |
| **0.40** | 0.5849625 | **0.5855135** | 4 | 37 | **+0.00055** | 0.61401 |
| 0.45 | 0.5849625 | 0.5849625 | 1 | 3 | none found | 0.59219 |

Arb balls for the bold rows, before division-rounding:
ε = 1/5 (k=3) [0.647194029131145 ± 3.0e-16];
ε = 1/4 (k=2) [0.615625431597868 ± 1.1e-16], and (k=4) [0.615625431694292 ± 2.6e-16];
ε = 3/10 (k=3) [0.600466193128610 ± 3.9e-16];
ε = 7/20 (k=3) [0.590229355362422 ± 2.6e-16];
ε = 2/5 (k=4) [0.585513577692730 ± 4.9e-16].
The exact rational pmfs, denominator 10⁹, are stored in `code/results_typewriter.json` (k ≤ 3) and
`code/results_typewriter_boost.json` (k = 3 with more restarts, and k = 4).

What this establishes:
- For each listed ε, C_0u(T_ε) ≥ the bold value. These are new explicit lower bounds; see the
  Novelty section below.
- For ε ∈ [0.2, 0.4], the gap [lower, upper] narrows. Example: at ε = 0.3 it moves from
  [0.58496, 0.70367] to [0.60047, 0.70367].

What it does not establish:
- No upper bound is improved.
- It does not show that C_0u(T_ε) exceeds the single-letter LM rate. The rigorous lower bound
  does exceed the grid value of LM₁ by ≥ 1.5·10⁻² at ε = 0.25 and 0.3, but the grid maximum
  is a float computation.
- There is no evidence about small ε.

Note that k = 3 and k = 4 values can be *below* k = 2 for the same ε. The outer maximisation
is non-concave and multistart is incomplete. Also, (1/k)·LM(W^k) is not obviously monotone in k.

### Novelty check

Searches for "zero-undetected-error capacity" together with "cyclic triangle", "typewriter",
"erasures-only capacity" and "mismatch", plus a reading of the papers listed in References.
The only published bounds I found for T_ε are the upper bound C_0u ≤ log 2 (BLS ISIT 2013)
and the limit ε → 0 (BLS 2014). I found no numerical lower bound for fixed ε ∈ (0,1) \ {1/2}.
ACZ 1996 reportedly evaluated one- and two-letter LM bounds "for a particular channel"
(BLS 2014 §II). I could not access ACZ and do not know which channel that was. If it was T_ε,
my k = 2 numbers may reproduce theirs. Lower semicomputability (Claim 1) is an immediate
corollary of BLS Thm III.1, and Csiszár–Narayan's product-space characterisation may already
give it implicitly. I claim it only as a recorded observation, not as a new theorem. The
reduction in Claim 2 is standard.

### Corrections to the problem file (`problems/zero-undetected-error-capacity.md`)

1. The BLS 2014 reference is mis-titled and mis-paged. It should read: C. Bunte, A. Lapidoth,
   A. Samorodnitsky, "The zero-undetected-error capacity approaches the Sperner capacity,"
   IEEE T-IT 60(7):3825–3833, 2014. The arXiv version (1309.4930) has the same title. Its
   results are not "new single-letter upper bounds ... strictly smaller for the symmetric
   ternary typewriter". It proves the Ahlswede–Cai–Zhang conjecture
   lim_{ε→0} C_0u = C_Sp for ε-noise channels, via Thm I.1:
   C_0u ≤ ln(e^{C_Sp} + ε|X|(|Y|−1)) nats. It also proves the multi-letter formula Thm III.1.
2. "Even for ... the 5-ary typewriter channel, the exact value of C_0u remains open" needs
   qualifying. For the *symmetric* q-ary typewriter (ε = 1/2), W = 1/2 = A(x)B(y) on the
   support, so C_0u = C = log₂(q/2) by Csiszár–Narayan 1995 (BLS Fig. 1 is the q = 3 case).
   The open cases are the asymmetric ones, ε ≠ 1/2. Even the ternary T_ε is open for every
   ε ∉ {1/2}.
3. The bullet "whenever every output y can be produced by at most two inputs, C_0u equals C(W)
   or an explicit single-letter value" is wrong as stated. In T_ε every output has exactly two
   preimages. Yet C_0u(T_ε) ≤ 1 < C(T_ε) for ε < 0.1403 (BLS ISIT 2013), and no explicit value
   is known. The table above even suggests that the single-letter LM rate is not tight for
   ε ∈ [0.2, 0.4]. The correct classical statement is Pinsker–Ševerdjaev: C_0u = C when the
   bipartite channel graph is **acyclic**. Csiszár–Narayan extend it: C_0u = C when W
   factorises as A(x)B(y) on its support.
4. Missing known results worth adding:
   - BLS 2014 Thm III.1: C_0u = lim = sup of the n-letter Forney bound over P uniform on its
     support.
   - Csiszár–Narayan's product-space characterisation.
   - Binary-input channels are solved: they reduce via BLS Prop. II.1 to an asymmetric BEC.
   - With feedback, C_0u,fb = C when C_0u > 0, and 0 otherwise (BLS 2014 eq. (13) and its
     references).
   - Claim 1 here: lower semicomputability.

## Verification

* `code/sanity.py` reproduces the known equalities C_0u = C = LM₁. Cases: Z(0.1) gives 0.76284825;
  BEC(0.3) gives 0.7; the symmetric typewriters T₃(1/2) and T₅(1/2) give log₂(3/2) and
  log₂(5/2). It also gives the exact uniform-input value log₂(3/2) for T_ε.
* `code/certify.py --check` re-certifies every stored pmf in `code/results_typewriter.json`
  from scratch. It re-runs Sinkhorn, recomputes the exact rational marginals and repeats the
  arb evaluation. `code/boost.py --check` does the same for `results_typewriter_boost.json`.
  Both checks passed on 2026-12-01.
* `code/single_letter_grid.py` is the float grid for the LM₁ column. It uses a closed form: for
  P on 3 letters, the feasible Q form a one-parameter family (b_y = εP(y) + c). The grid agrees
  with multistart L-BFGS.
* `code/antichain.py` computes the middle-layer Forney numbers in D4. They are float only.
* Run with python-flint 0.9.0, numpy 2.5.5, scipy 1.18.1. Commands: `python certify.py`, then
  `python boost.py` (heuristic search plus certification); `python certify.py --check` and
  `python boost.py --check` (certificates only).
* Not independently checked: the BLS ISIT 2013 bound C_0u(T_ε) ≤ 1 bit. I could not access that
  paper and rely on the statement in BLS 2014 §VI. I also could not obtain the CN 1995 full text
  and rely on its abstract and on Somekh-Baruch's quotations. No human has reviewed this file.

## Dead ends

* **D1 (Kangarshahi–Guillén i Fàbregas upper bound) [proved].** Their Theorem 1 (arXiv:2004.01785)
  is R̄_q = max_P min I(P, P_{Ŷ|X}) over "maximal" joint conditionals P_{YŶ|X} with
  P_{Y|X} = W. Maximality allows P(k₁,k₂|j) > 0 only if j ∈ S_q(k₁,k₂) = argmax_i [q(i,k₂) − q(i,k₁)].
  Take the e.o. metric q = 0 on the support and −1 off it, as in their eq. (32). If some input
  i reaches k₂ but not k₁, then S_q = {such i}, and none of them reaches k₁, so P(k₁,k₂|·) = 0.
  Otherwise col(k₂) ⊆ col(k₁), where col(k) = {i : W(k|i) > 0}. Equal columns can be merged
  (BLS Prop. II.1), so mass can only move from k₁ to k₂ when col(k₂) ⊊ col(k₁). In T_ε the
  columns are {y−1, y}, pairwise incomparable. Hence P_{Ŷ|X} = W and the bound equals C(W).
* **D2 (single-letter optimisation / time sharing).** The single-letter LM rate for T_ε is the
  larger of two regimes: binary sub-channel C(B_ε), or uniform log₂(3/2). They cross near
  ε ≈ 0.25–0.3. Time sharing between them gives nothing, because rates average. The
  multi-letter gain in Claim 5 appears exactly in the crossover band. There, the optimal
  2- and 3-letter pmfs are not products. Their supports are small mixed patterns (see the JSON).
* **D3 (reduction from Sperner capacity) [heuristic].** One might hope that computability of
  C_0u implies computability of the Sperner capacity Σ(G). For symmetric G this includes the
  Shannon capacity of graphs. The idea uses BLS Thm I.2: lim_{ε→0} C_0u(W_ε(G)) = Σ(G), with
  the explicit upper bound C_0u ≤ ln(e^{Σ} + ε|X|(|Y|−1)). This bound gives only *lower*
  bounds on Σ from C_0u. Upper bounds on Σ would need C_0u(W_ε) ≥ Σ − δ(ε) with δ explicit and
  independent of G. The available lower bound is C_0u(W_ε) ≥ sup_n (1−ε)^n (1/n) log α(G^n),
  using Sperner codes with an outer erasure code. It needs a rate of convergence for
  α(G^n)^{1/n}, which is unknown. So no reduction follows. I did not prove that none exists.
* **D4 (small ε).** For ε ≤ 0.15 the 2- and 3-letter multistart, seeded with uniform and
  product starts plus random ones, never beat the binary sub-channel. Separately,
  `code/antichain.py` takes P uniform on the middle layer of {1,2}^n ⊂ X^n. That layer is a
  Sperner code for the cyclic triangle, the construction behind ACZ's noise-free-limit lower
  bound. For n ≤ 10 and ε ∈ {0.01, 0.05, 0.1}, its n-letter Forney bound stays well below
  C(B_ε). Examples: 0.785 vs 0.960 at ε = 0.01, n = 10; 0.683 vs 0.770 at ε = 0.1. The main
  loss is the combinatorial rate (1/n)log₂ binom(n, n/2) < 1, not the factor (1−ε)^n. Any
  multi-letter improvement at small ε therefore needs n ≫ 10. The gap [C(B_ε), 1] at small ε
  stays open.

## References

- No prior attempts exist in `attempts/zero-undetected-error-capacity/`.
- C. Bunte, A. Lapidoth, A. Samorodnitsky, "The zero-undetected-error capacity approaches the
  Sperner capacity," IEEE T-IT 60(7):3825–3833, 2014; arXiv:1309.4930. (Thm III.1, Thm I.1/I.2,
  Prop. II.1, §VI Remark 4.)
- C. Bunte, A. Lapidoth, A. Samorodnitsky, "The zero-undetected-error capacity of the low-noise
  cyclic triangle channel," Proc. ISIT 2013, pp. 91–95. (Not read; cited via BLS 2014.)
- I. Csiszár, P. Narayan, "Channel capacity for a given decoding metric," IEEE T-IT 41(1):35–43,
  1995. (Abstract only.)
- A. Somekh-Baruch, "A general formula for the mismatch capacity," arXiv:1309.7964. (Intro and
  Prop. 2: "In the special case of erasures-only (e.o.) capacity, the product space improvement
  is shown to be tight" in CN95.)
- E. Asadi Kangarshahi, A. Guillén i Fàbregas, "A single-letter upper bound to the mismatch
  capacity," IEEE T-IT 67(4):2013–2033, 2021; arXiv:2004.01785. (Thm 1, Def. 1, Example 3.)
- A. Somekh-Baruch, "Converse theorems for the DMC with mismatched decoding," arXiv:1805.10695;
  and "A single-letter upper bound on the mismatch capacity via multicast transmission,"
  arXiv:2007.14322. Skimmed; not evaluated on T_ε.
- A. R. Calderbank, P. Frankl, R. L. Graham, W.-C. Li, L. A. Shepp, J. Algebraic Combin. 2 (1993)
  31–48; A. Blokhuis, ibid. 123–124 (Sperner capacity of the cyclic triangle = log 2). Cited
  via BLS 2014.
- R. Ahlswede, N. Cai, Z. Zhang, IEEE T-IT 42(1):55–62, 1996. Not accessed. Its two-letter
  numerical example, mentioned in BLS 2014 §II, was not reproduced.
