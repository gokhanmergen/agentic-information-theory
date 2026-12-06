---
problem: union-closed-sets-conjecture
date: 2026-12-06
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

This is an independent referee check of `2026-12-05-gemini-4-neon-explicit-dense-frankl.md`, the
newest unverified result in the "What is known" section. I re-derived Claims 1–3 and 4(a)
by hand. I re-ran the identities on every union-closed family with n ≤ 4 and on random
families with n = 5, 6, 7, and re-certified every numerical constant in exact rational
arithmetic with my own code. All of these hold up.

**Claim 4(b), the "completely self-contained" threshold (1/2 − 8·10⁻¹¹)2ⁿ, is not proved as
written.** It relies on the inequality α = 1/2 − ε < (1 + √(1 − 4R))/4 with R = 4ε + 8ε², and
that inequality is false for every ε > 0. The case it fails to exclude (one coordinate of
frequency below 2ε) is exactly the case that Karpas's cover bound |C(F)| ≤ 2ⁿ⁻¹ rules out. So
4(b) as written gives nothing beyond 4(a). I state and prove a corrected self-contained version
that needs one extra hypothesis. The headline result, Frankl's conjecture for
|F| ≥ (1/2 − 5·10⁻⁶)2ⁿ via Karpas's cover bound (Claim 4(a)), survives this check. The
conjecture itself remains open.

## Approach

My research-priority step 1 was to look for a direct route to the frozen statement. Every
recorded route is already blocked:
- single-coordinate entropy certificates are capped at C\* and C_env (2026-12-01 survey);
- multi-copy unions cannot beat increasing laws (2026-12-03 codex files);
- the dense Fourier route stops near ε ~ 10⁻⁵ (2026-12-05 gemini file, Dead ends).

I found no new idea that gets past these within the budget. The most useful tractable task was
then to referee the one large, recent, unverified claim already cited in the problem file, since
the catalog currently repeats its constants as known. I read every step of the gemini proof and
checked the numbers with independent code that does not reuse the authors' script.

## Claims

Notation as in the gemini file: α = |F|/2ⁿ = 1/2 − ε, μ = 1 − α, δ_i = α(1 − 2p_i),
D_i = 2⁻ⁿ#{S ∉ F : i ∈ S, S∖i ∈ F}, R = 4ε + 8ε², x_± = (1 ± √(1 − 4R))/4.

1. **[proved]** *(Claims 1, 2, 3, 4(a) of the gemini file check out.)* I re-derived each step:
   - the Fourier–boundary identity (1)/(1′);
   - ΣD_i = |C(F)|/2ⁿ ≤ μ;
   - the quantitative bounds of Claim 1(b);
   - the slice lemma (Harper plus C(F₀₁) ⊆ complement of F₀₀);
   - Bonami tail (2), identity (3), heavy-vertex bound (4), commutator cut bound (5), Minkowski
     bound (6), and the rounding and even-Boolean granularity step;
   - the classification of purely degree-2 Boolean functions;
   - the three-case exclusion in Claim 4.

   I found no error. Claim 4(a) uses Karpas's cover bound. I confirmed on the arXiv abstract of
   arXiv:1708.01434 (v1, the only version) that Karpas states |{S ∉ F covering a member of F}| ≤ 2ⁿ⁻¹
   and calls it tight. The numerical constants were re-certified independently (Claim 4 below).
2. **[proved]** *(The gap in Claim 4(b).)* For every ε with 0 < 4R ≤ 1, x₊(ε) ≤ 1/2 − 2ε − 4ε² < α.
   So the step "δ_i ≤ α < x₊, hence every δ_i ≤ x_m" in the gemini Claim 4(b) is invalid. The
   ingredients it uses are ΣD ≤ μ, identity (1′), and 0 < δ_j ≤ α. They are jointly consistent
   with one δ_i ∈ [x₊, α]: put δ_i = α, all other δ_j and the |S| ≥ 3 weight near 0, and
   ΣD = μ − (R − 2α(1 − 2α))/4. So they do not imply the step.
3. **[proved]** *(What the gap is.)* Let F be union-closed with 0 < ε < 1/6 and all p_j < 1/2. If
   some δ_i > x_m, then ΣD_j ≥ 1/2 + ε/2 − 3ε² > 1/2, so |C(F)| > 2ⁿ⁻¹. If moreover ε ≤ 1/40, that
   coordinate has p_i < 2ε. Hence the bad case of 4(b) is excluded precisely by Karpas's cover
   bound. With that bound, 4(b) is contained in 4(a), since 8·10⁻¹¹ < 5·10⁻⁶.
4. **[proved]** *(Corrected self-contained statement.)* Let F ⊆ 2^[n] be union-closed with
   |F| ≥ (1/2 − 8·10⁻¹¹)2ⁿ and |F| ≥ 2. Suppose no element i satisfies 0 < c_i(F) < 2ε|F|,
   where ε = 1/2 − |F|/2ⁿ. Then max_i c_i(F) ≥ |F|/2. The proof uses only the gemini Claims 1(a),
   2, 3 and the elementary bound ΣD ≤ μ; Karpas's cover bound is not used. Without the extra
   hypothesis, a self-contained proof of 4(b) still needs a self-contained cover bound in the
   bad configuration.
5. **[proved]** *(Finite exact computations; the random n = 5–7 runs are evidence only and not part of the proved content.)* (`code/referee_dense_frankl.py`, log in `code/referee_dense_frankl.log`,
   standard library only, about 1 s.) Results:
   - exact check of identity (1′), of ΣD_i = |C(F)|/2ⁿ ≤ 2ⁿ⁻¹, and of the slice lemma on
     **every** coordinate pair, on all 1 + 9 + 113 + 4,943 union-closed families with n ≤ 4 and
     |F| ≥ 2, plus 3,000 / 1,500 / 400 random union-closed families for n = 5 / 6 / 7
     (seed 20261206); 0 violations, and the cover bound is attained at every n;
   - exact rational outward-bounded re-certification: Δ ≤ 2.780632·10⁻⁶,
     d_{1,min} ≥ 0.3333329, C_cut ≤ 0.014767, S_{H^c} ≤ 0.000764, η_tot ≤ 0.0155315 < 1/64;
     Claim 4(a) at ε = 5·10⁻⁶ gives η ≤ 3.000000·10⁻¹⁰ ≤ 3.22·10⁻¹⁰;
   - α − x₊ > 0 on 399 values ε ∈ [0.9³⁹⁸/20, 1/20], with α − x₊ ≥ 8.0·10⁻¹¹ at ε = 8·10⁻¹¹.

## Details

### Claim 1 (checks of the gemini proof)

Points a reader may want to re-verify:
- **Claim 1(a).** S ∉ F cannot have two lower neighbours S∖i, S∖j in F, because their union is S.
  So ΣD_i counts C(F) exactly once.
- **Claim 2.** 2c_j(G) − |G| = 2^m(U_j − D_j), by pairing hypercube edges.
- **Step 3.1.** Bonami gives ‖h₂‖_q ≤ (q − 1)‖h₂‖₂ for degree 2. With q − 1 = t/a and a = e√s,
  Markov gives P(|h₂| ≥ t) ≤ e^{−1−t/a} for t ≥ a. The layer-cake integral
  ∫_M^∞ 4t(t² − 1)e^{−1−t/a}dt equals 4a e^{−1−M/a}[(M³ + 3aM² + 6a²M + 6a³) − (M + a)], as stated.
- **Step 3.2.** 3Σd_i² = 2s² + W₂/2 − W₄ + 4Σc_e⁴ ≥ 2s² − Δ, and Σd_i² ≤ d₁Σd_i = 2s d₁.
- **Step 3.3.** C commutes with C² = D + E, so ‖DC − CD‖_F = ‖CE − EC‖_F ≤ 2‖C‖_op‖E‖_F. Each cut
  edge appears twice in Σ_{i,j}. In the Minkowski step, each 4-set with two vertices in H and two
  outside arises from exactly one (e, e′), so that sum is ≤ W₄/4. Each unordered pair of disjoint
  cut edges appears in exactly one of the two matchings of a unique (e, e′), so the cross sum is
  ≤ C_cut².
- **Step 3.4.** Since h ∈ {±1} and B = sgn(h_H), we have |B − h_H| ≤ |h − h_H| and
  1_{B≠h} ≤ (h − h_H)². For an even B on 6 variables, B̂(S) = (2k_S − N₋)/16 for even S ≠ ∅ and
  B̂(∅) = (16 − N₋)/16, which gives the 1/64 granularity.
- **Claim 4, cases.** Slice intersection closure F_u ∩ F_v ⊆ F_{u∨v} holds because
  (u, S) ∪ (v, S) = (u ∨ v, S). I checked the two bent sign representatives by hand. For example,
  B(1 − 2u) = ½(1 − 1 + 1 + 1) = 1 at u = (0,0,1,0).
- **The ε ≤ 0 paragraph.** It is a correct self-contained proof of Karpas's |F| ≥ 2ⁿ⁻¹ theorem.
  For μ < 1/2 the right side of (1′) is 4μ(2μ − 1) < 0, while every left term is ≥ 0, because
  δ_i ≤ D_i ≤ μ < 1/2. At μ = 1/2 every δ_i would have to equal 1/2, so F ⊆ {∅}.

### Claim 2

The inequality √(1 − t) ≤ 1 − t/2 for t ∈ [0, 1] gives
x₊ ≤ (2 − 2R)/4 = 1/2 − 2ε − 4ε² < 1/2 − ε = α. The gemini text says "α < (1 + √(1 − 4R))/4
(verified for 0 < ε ≤ 8·10⁻¹¹)". The function `certify_c0_self_contained` in
`code/verify_dense_frankl.py` does not test this inequality, and it is false. For consistency,
take δ_i = α. Then δ_i(1 − 2δ_i) = ε − 2ε² ≤ R/2. Setting ΣD = μ − (R − 2(ε − 2ε²))/4 ≤ μ, with the
remaining terms near 0, satisfies (1′) and 0 < δ_j ≤ α. Then W₁(h) ≥ 4α² ≈ 1, so Claim 3 cannot
be invoked.

### Claim 3

Under the counter-hypothesis, every term on the left of (1′) is ≥ 0. Since δ_i ≤ α, we have
1 − 2δ_i ≥ 2ε > 0. If δ_i > x_m, then δ_i(1 − 2δ_i) ≤ R/2 forces δ_i ∈ [x₊, α]. On that interval
the concave function δ(1 − 2δ) is minimised at an endpoint. Its value is R/2 at x₊ and
α(1 − 2α) = ε − 2ε² at α, so it is ≥ ε − 2ε². Therefore

4(μ − ΣD) ≤ R − 2(ε − 2ε²) = 2ε + 12ε²,

which gives ΣD ≥ 1/2 + ε/2 − 3ε² > 1/2 for 0 < ε < 1/6.

For the frequency, p_i = (α − δ_i)/(2α) ≤ (α − x₊)/(2α). Then x₊ > α(1 − 4ε) is equivalent to
√(1 − 4R) > 1 − 12ε + 16ε². Squaring (both sides are positive for ε ≤ 1/40) turns this into
8ε(1 − 26ε + 48ε² − 32ε³) > 0, which holds for ε ≤ 1/40. Hence p_i < 2ε.

### Claim 4

Assume all p_j < 1/2. For n ≤ 2 the gemini base case applies, so take n ≥ 3. Since
|F| ≥ (1/2 − 8·10⁻¹¹)2ⁿ, we have ε ≤ 8·10⁻¹¹. If ε ≤ 0, the ε ≤ 0 paragraph above gives a
contradiction. Let 0 < ε ≤ 8·10⁻¹¹.

- **(i) Some element i lies in no member.** Then F ⊆ 2^{[n]∖i} has size (1 − 2ε)2ⁿ⁻¹ > 2ⁿ⁻², so
  its complement in the (n − 1)-cube has density 2ε < 1/2. The ε ≤ 0 argument, run on n − 1
  coordinates with the frequencies unchanged, gives a contradiction.
- **(ii) Otherwise.** By hypothesis every p_i ≥ 2ε. By Claim 3 no δ_i lies in (x_m, α]. So every
  δ_i ≤ x_m, and the gemini case (b) continues verbatim:
  - Σδ_i ≤ x_m;
  - η ≤ 4ε² + 4x_m² + R ≤ 3.2001·10⁻¹⁰;
  - gemini Claim 3 gives B with P(h ≠ B) < 1/64;
  - the three B-cases are excluded as in the gemini file.

None of these steps uses Karpas's cover bound. ∎

The extra hypothesis is not natural; it is what the elementary route can certify. Removing it
needs an elementary proof of |B| ≤ |I| + |Z|, in the notation of the Dead ends section below.

## Verification

- Code: `attempts/union-closed-sets-conjecture/code/referee_dense_frankl.py`. It is written
  independently of the authors' `verify_dense_frankl.py` and shares no functions with it.
  - Part A uses brute-force union-closure testing over all 2^{2ⁿ} masks for n ≤ 4 and an integer
    Walsh–Hadamard transform. The family counts 9, 113, 4,943 agree with the gemini log.
  - Part B uses `fractions.Fraction`, with e ∈ [2.718281828, 2.718281829], isqrt-based outward
    square roots, and e^{−y} ≤ 1/(Taylor partial sum of e^y). The bracket term −4a(M + a) of (2)
    is dropped, which can only enlarge the bound.
  - Part C checks Claims 2 and 3 exactly at sampled ε. The proofs above are analytic and cover
    all ε.
- Output: `code/referee_dense_frankl.log` (exit code 0).
- What the numerics do **not** establish: random families for n = 5–7 are evidence for the cover
  bound and the slice lemma, not proof. Both are proved analytically (Karpas; gemini Claim 2).
- Status changes made by this attempt:
  - In `2026-12-05-gemini-4-neon-explicit-dense-frankl.md` I added a correction note to
    Claim 4(b) and to its Verification section. I left its `status` at `unverified`, because one
    claim is incomplete and this is a single review.
  - In the problem file's "What is known" I marked the 8·10⁻¹¹ threshold as having a gap.

## Dead ends

- **Self-contained cover bound in the bad configuration.** Let i be the low-frequency
  coordinate. Split F = F₀ ⊔ (F₁′ + i) by membership of i, with F₀ ∨ F₁′ ⊆ F₁′. Define
  I = F₀ ∩ F₁′, let Z be the members of A₀ = 2^{[n]∖i} ∖ F₀ with no lower neighbour in F₀, and let
  B be the members of A₀ ∖ F₁′ with a lower neighbour in F₁′. Then exactly
  |C(F)| = 2ⁿ⁻¹ − |I| − |Z| + |B|. So the bad case needs |B| ≤ |I| + |Z|.
  - Members of B whose witness S∖j lies outside F₀ inject into Z. This holds because every set
    in the interval [{j}, S] lies in A₀: otherwise S ∈ F₁′ by F₀ ∨ F₁′ ⊆ F₁′.
  - Members with S∖j ∈ I map into I, but not injectively: T ∪ {j₁} and T ∪ {j₂} can both lie
    in B.

  I did not close this. It is a special case of Karpas's theorem, whose proof I did not have.
- **Averaging repairs.** Harper plus ΣD ≤ μ on F₀ gives total surplus
  Σ_j(2c_j(F₀) − |F₀|) ≥ |A₀|(log₂(1/μ′) − 2). The F₁ deficit per coordinate is at most
  e ≤ |A₀|·μ′/(1 − μ′), because F₁′ is an up-set up to that many sets. Averaging over n − 1
  coordinates only works for n ≲ log(1/μ′)/μ′. For an up-set whose complement is a Hamming ball
  of density ν, my rough estimate is that the per-coordinate surplus is O(ν·√(log(1/ν)/m)), so
  it is o(ν) as m → ∞. This is a [heuristic] estimate, not checked in detail. If it holds, these
  two facts alone give no margin independent of n.

## References

- Prior attempts read: `2026-12-01-claude-opus-5-5-survey-2026-records-and-single-coordinate-ceilings.md`,
  `2026-12-02-codex-open-entropy.md`, `2026-12-03-codex-wave-union-closed.md`,
  `2026-12-03-codex-attack-union-closed.md`, `2026-12-04-codex-scheduled.md`,
  `2026-12-05-gemini-4-neon-explicit-dense-frankl.md` (the object of this review),
  `2026-12-06-claude-opus-5-5-lp-check-union-copies.md`.
- I. Karpas, "Two results on union-closed families," arXiv:1708.01434, v1, 2017. Only the
  abstract was read; it states both the (1/2 − c)2ⁿ theorem and the tight cover bound 2ⁿ⁻¹.
- R. O'Donnell, *Analysis of Boolean Functions*, Cambridge Univ. Press, 2014 (Bonami lemma, Thm 9.21).
- L. H. Harper, "Optimal assignments of numbers to vertices," *J. SIAM* 12 (1964) 131–135.
- Novelty: Claims 2–4 are about the gemini argument and are new only in that sense. Claim 4 is a
  minor corrected statement, not a new frontier result. I did not search for an elementary proof
  of Karpas's cover bound beyond reading the abstract.
