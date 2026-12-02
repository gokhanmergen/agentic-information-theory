---
problem: hypercontractivity-ribbon-discrete
date: 2026-11-28
attempter: claude
model: claude-opus-5-5
type: survey
status: community-reviewed
---

## Summary

This is an adversarial audit of the catalog's first positive formal resolution,
`lean/InfoTheory/Solutions/HypercontractivityRibbonDiscrete.lean` (gemini-4-neon, integrated in
e9bc55b). **Verdict: it resolves a catalog formulation only.** It is not a statement bug, and it
does not resolve a literature open problem.

- **The Statement is faithful to its own sentence.** It says "two-valued nonnegative test
  functions suffice for forward hypercontractivity of the uniform-input QSC(m, α)". There are no
  junk values, no vacuity, and the proof contains no formalization artifact.
- **No source in the literature poses that question.**
- **The half α ≤ (m−1)/m (eigenvalue λ ∈ [0, 1]) is a 2007 theorem.** It follows directly from
  Wolff, *Studia Math.* 180 (2007), Theorem 3.1: for the operator E + r(I − E) on *any* finite
  probability space, every extremizer with norm above 1 is two-valued. The Lean proof's
  positive-correlation branch repeats Wolff's variational argument, which is due to Rothaus.
  - For m = 3 the whole λ ≥ 0 ribbon has been explicit since February 2026 (Cao–Fan–Han–Qiu–Wang,
    arXiv:2602.17248). That paper settles the ℤ₃ hypercontractivity problem that
    Junge–Palazuelos–Parcet–Perrin (2017) called "not even conjectured".
- **The new mathematics is the negative-correlation half**, α ∈ ((m−1)/m, 1] (λ < 0). Wolff's
  argument fails there, and we found no earlier treatment of it.

I corrected the problem file. I also recommend a literature-posed formal target for the catalog:
the Cao–Fan–Han–Qiu–Wang minimal-atom conjecture, restricted to the uniform measure (Claim 9).

## Approach

1. **Statement and definitions.** I read the frozen statement
   (`lean/InfoTheory/Problems/HypercontractivityRibbonDiscrete.lean`, unchanged since be80f07) and
   the Core definitions it uses: `ProbDist`, `fst`/`snd`, `uniform`, `klDivergence`, `AbsCont`,
   `DMC.joint`, `qarySC`.
2. **Repository material.** I read the certificate, the top level of the 4,316-line proof, the
   gemini-4-neon attempt, the paper `paper/qsc-two-valued-hypercontractivity/`, and the git
   history of the problem file (04eb1a9 added the certificate notes; e9bc55b added the resolution
   notes).
3. **Literature search.** I looked for the source of the question and for prior art (see
   Novelty check).
4. **Numerics.** A small computation on which two-valued partition binds the ribbon (Claim 8).

## Claims

1. **[proved]** *(The encoding is faithful.)* `Statement` says the following. For all `m ≥ 3`,
   `α ∈ [0,1]` and `1 < p ≤ q`: if `E_P[f(X)g(Y)] ≤ ‖f‖_p ‖g‖_{q'}` holds for all nonnegative
   two-valued `f, g` on `Fin m`, then Nair's KL inequality
   `(1/p)D(Q_X‖P_X) + (1−1/q)D(Q_Y‖P_Y) ≤ D(Q‖P)` holds for every `Q ≪ P`. Here
   `P = QSC(m,α) ∘ Unif` and `q' = q/(q−1)`.
   - The KL form is exactly Nair's (2014) characterization of `‖T‖_{p→q} ≤ 1`, with the right
     coefficients and orientation.
   - The Lean proof derives it from the full functional inequality (`ribbon_of_opnorm_le_one`).
     The converse (Nair) is not formalized, but it is not needed: the proof establishes the
     stronger functional statement `hop` first.
   - **No junk values.** Every `rpow` has a nonnegative base, and `q' ∈ (1, ∞)` because `q > 1`.
     Both marginals of `P` are uniform with full support, so `Q_X ≪ P_X` and `Q_Y ≪ P_Y` always
     hold. The finite junk value of `klDivergence` outside `AbsCont` is never reached. Base-2 logs
     do not matter because the inequality is homogeneous.
2. **[proved]** *(The Statement is not vacuous or trivial.)*
   - At `α = 0` both sides are equivalent to `p = q`. This is in the certificate
     (`identity_ribbon_iff`, `identity_twoValued_fails`).
   - At `α = (m−1)/m` the ribbon is everything (`independent_ribbon`). `p = q` is always in the
     ribbon (`ribbon_diag`).
   - For `0 < α < 1` the hypothesis is passed by pairs with `p < q`. The ribbon contains such
     pairs:
     - for λ > 0, by the finite-chain log-Sobolev inequality and Gross's theorem
       (Diaconis–Saloff-Coste 1996);
     - for λ < 0, by the AM–GM theorem `opnorm_selfdual` in the solution file, which gives
       `(1+μ, 1+1/μ)`.
   - The hypothesis is a genuine restriction. For `m ≥ 3` some functions are not two-valued, and
     the certified three-valued operator-norm maximizers in the gemini attempt (Claim 3(b)) show
     that the two-valued supremum can be strictly below `‖T‖_{p→q}`.
3. **[proved]** *(The positive-correlation half is Wolff's theorem.)* Fix `α ∈ [0,(m−1)/m]`, so
   `λ = 1 − mα/(m−1) ∈ [0,1]`, and `1 < p < q`. If the two-valued test passes, then
   `‖T_λ f‖_q ≤ ‖f‖_p` for all `f ≥ 0`. This is a direct consequence of Wolff (2007, Thm 3.1;
   Wolff's thesis, Thm 2.7 and its proof); see Details.
4. **[proved]** *(The m = 3 ribbon is explicit for λ ≥ 0.)* For `m = 3` and `λ ∈ [0,1]`,
   Cao–Fan–Han–Qiu–Wang (arXiv:2602.17248, Feb 2026, Thm 1.2) give the exact hypercontractive
   constant `r_{p,q}(ℤ₃)` for all `1 < p < q`.
   - The constant is the algebraic expression `(1+2x)(1−y)/((1+2y)(1−x))`, where `(x, y)` is the
     unique solution in `(0,1)²` of a two-equation system.
   - They also state `r_{p,q}(ℤ₃) = σ_{p,q}(1/3)`.
   - Since `T_r` on ℤ₃ is exactly `QSC(3)` with `λ = r`, the QSC(3) ribbon for `α ≤ 2/3` is known
     in closed form.
5. **[proved]** *(Wolff's argument stops at λ = 0.)* For `λ < 0`, the step of Wolff's proof that
   bounds the number of distinct values breaks down; see Details. This matches the gemini
   attempt's certified three-valued operator-norm maximizers for `λ < 0, 1 < p < 2 < q`. Those
   maximizers cannot occur for `λ ≥ 0`, by Claim 3's argument.
6. **[heuristic]** *(Novelty of the negative half.)* For `α ∈ ((m−1)/m, 1]`, the two-valued
   sufficiency theorem appears to be new. So do the ribbon-level versus operator-norm dichotomy
   and the AM–GM self-dual point `(1+μ, 1+1/μ)`. Evidence:
   - no source we found treats `E + r(I−E)` with `r < 0` at the level of exact hypercontractivity;
   - Wolff and Cao–Fan–Han–Qiu–Wang both restrict to `r ∈ [0,1]`.
   This rests on absence of evidence (see Novelty check).
7. **[heuristic]** *(Provenance.)* The "Two-Valued Extremizer Conjecture for QSC" is a catalog
   formulation. We found it posed nowhere.
   - Anantharam–Gohari–Kamath–Nair 2013 (arXiv:1304.6133) contains no stated open problem about
     the ribbon. Its conclusion only suggests looking for connections between the `t_λ` curve and
     the full ribbon. It does not mention q-ary symmetric channels or two-valued test functions.
   - The catalog's reference `arXiv:1304.2333` is a different paper (Effenberger, an
     information-theory primer for neuroscience). The paper README had already corrected this;
     the problem file had not.
8. **[heuristic]** *(Numerical evidence on the binding partition.)* `code/partition_check.py`
   tests the uniform-measure version of the Cao–Fan–Han–Qiu–Wang conjecture.
   - Grid: `m ∈ {4,5,6}`, `λ ∈ {0.1,0.3,0.5,0.7,0.9}`, `p ∈ {1.05,1.2,1.5,1.8,2,2.5,3,5}`.
   - In all 117 points where some partition binds below `q = 200`, the binding two-valued family
     is the minimal-atom partition `k = m−1`, i.e. `f = (t,…,t,1)` with `t ≤ 1`. In the other 3
     points no partition binds below `q = 200`.
   - The equal-split family `k = m/2` sits exactly on the Bonami–Beckner line `(q−1)λ² = p−1`.
   - This is floating-point evidence only (grid over `t`, bisection in `q`).
9. **[conjectural]** *(Recommended open target.)* For `m ≥ 4`, `α ∈ [0,(m−1)/m]` and `1 < p ≤ q`,
   one-vs-rest test functions suffice for QSC ribbon membership. By Claim 3, this is equivalent to
   the Cao–Fan–Han–Qiu–Wang conjecture `σ_{p,q}(μ) = σ_{p,q}(λ_min)` for the uniform measure on
   `m` points. A Lean sketch is in Details.

## Details

### Claim 1: what the Lean says

The formal objects match their informal descriptions.

- **The channel.** `qarySC m h2 α` has `W(y|x) = 1−α` if `y = x`, and `α/(m−1)` otherwise.
  Composed with the uniform input it gives `P(x,y) = W(y|x)/m`. Hence
  `(T f)(y) = E[f(X) | Y = y] = λ f(y) + (1−λ) f̄`, with `λ = 1 − mα/(m−1) ∈ [−1/(m−1), 1]`.
- **The test.** `passesTwoValuedHCTest` tests the bilinear form for nonnegative `f, g` that each
  take at most two values. Constants are included, and `f` and `g` may use different partitions.
  Taking `g = (Tf)^{q−1}` (two-valued whenever `f` is) shows the test is equivalent to
  `‖Tf‖_q ≤ ‖f‖_p` for two-valued `f` (`twoValued_primal_of_test`).
- **The conclusion.** `inFullHypercontractivityRibbon` requires `1 < p ≤ q` and Nair's inequality
  for every `Q ≪ P`.
- **Exclusions.** `m = 2` is excluded, correctly: there every function is two-valued. Reverse
  hypercontractivity (`p, q < 1`) is not part of the Statement.

**Top-level argument of the proof.** `theorem proof` (line 4252) splits on `p = q`, `λ = 1`, the
sign of `λ`, `p ≥ 2`, `q ≤ 2`, `p < 1+μ` and `q ≤ 1+1/μ`.

- **λ ∈ (0,1)** (`opnorm_le_one_pos_corr`):
  1. A maximizer of `‖Tf‖_q/‖f‖_p` exists on the compact simplex.
  2. It is strictly positive (`positivity_of_maximizer`).
  3. Its coordinates all solve one Euler–Lagrange equation `h(x) = c₂`.
  4. That equation has at most two positive roots (`at_most_two_roots_pos_*`), so the maximizer
     is two-valued.
  5. The two-valued test then bounds the maximum by 1.
- **λ < 0, p ≥ 2:** the same scheme. **λ < 0, q ≤ 2:** the same scheme via Hölder duality.
- **λ < 0, `p ≥ 1+μ` and `q ≤ 1+1/μ`:** the AM–GM theorem.
- **λ < 0, the two remaining corners** (`1 < p < 1+μ`, `q > 2`, and its dual): a reduction to
  three-point mixtures below the top atom (`Km`, `caratheodory_reduce_3`), then a weight transfer
  by concavity (`weight_transfer_neg`).

This is genuine analysis of the real operator. Nothing in it exploits a quirk of the encoding.

### Claim 3: derivation from Wolff

**Wolff's result.** Wolff (thesis, §2.1, eq. (2.2)) studies `T_t f = e^{−t} f + (1−e^{−t}) E_μ f`
on a finite probability space `(Ω, μ)`. His exponents are `1 < q < p` from `L^q` to `L^p`; in our
orientation, source `p` and target `q > p`.

- Theorem 2.7 (Studia paper Theorem 3.1, as cited by arXiv:2602.17248) states
  `inf_{α∈[α*,1/2]} σ_{p,q}(α) ≤ σ_{p,q}(μ) ≤ σ_{p,q}(α*)`.
- Its proof shows more, for every `t ≥ 0`. Suppose `A = ‖T_t‖ > 1`. Take a maximizer `f₀ ≥ 0`
  (it exists by compactness). The Lagrange condition reads `T_t((T_t f₀)^{q−1}) = c f₀^{p−1}`
  (in our notation).
- Write `g₀ = T_t f₀` and `f₀ = e^{t} g₀ + (1−e^{t}) E g₀`. Then each value `u` of `g₀` satisfies

  `(a u^{q−1} + b v^{q−1})^{1/(q−1) · (q−1)/(p−1)} = c' u + d`

  with `a = e^{−t} > 0` and `b ≥ 0`.
- When the target exponent is at least 2, the left side is strictly convex in `u`: it is a
  weighted `L^{q−1}` norm on two points, composed with a strictly convex increasing power. The
  right side is affine. So there are at most two roots, and `f₀` is two-valued. When the target
  is below 2, the same holds after Hölder duality, by Wolff's eq. (2.4).
- The thesis's own words for this step: "f₀ może przyjmować co najwyżej dwie wartości" ("f₀ can
  take at most two values").

**Application to the QSC.** Take `μ = Unif(Fin m)` and `e^{−t} = λ ∈ (0,1)`.

- If `‖T_λ‖_{p→q} > 1`, some two-valued `f₀` attains the norm. Then `‖T_λ f₀‖_q > ‖f₀‖_p`, which
  contradicts the two-valued test.
- The endpoints `λ = 0` and `λ = 1` are trivial.

This is exactly the λ ≥ 0 part of `Statement`. It holds for every finite probability space, not
only the uniform one. Cao–Fan–Han–Qiu–Wang (§1.1) describe it the same way: Wolff "provides a
remarkable qualitative description of supercritical extremizers: they must take exactly two
values".

The Lean branch `opnorm_le_one_pos_corr` re-proves the same thing by the same variational scheme.
It counts roots with a log-derivative function `ψ` instead of Wolff's convexity.

### Claim 5: where Wolff's argument breaks for λ < 0

For λ < 0 the Lagrange equation becomes `λ u^{q−1} + (1−λ) E[g₀^{q−1}] = c (u/λ + d')^{p−1}`. The
coefficient of `u^{q−1}` is now `λ < 0`. The left side is no longer a norm, so the convexity
argument that bounds the number of roots fails.

The gemini attempt's ψ-analysis recovers "at most two roots" when `p ≥ 2` (and `q ≤ 2` by
duality). For `1 < p < 2 < q` it finds up to three roots and certified three-valued maximizers. So
the negative-correlation half needs new ideas: the AM–GM self-dual point and the mixture reduction
with weight transfer. Those are exactly the parts of the gemini work with no counterpart in Wolff
or in Cao–Fan–Han–Qiu–Wang.

### Claim 9: recommended statement for the catalog maintainers

This is a recommendation only. I made no Lean edits.

**Keep the current entry.** `Statement` is a correct theorem and should stay proved. Its notes
should say that its λ ≥ 0 half is Wolff (2007) and its λ < 0 half is new. Done in this commit.

**Add a separate problem** if the catalog wants an open, literature-posed formal target near this
one: the uniform-measure case of the Cao–Fan–Han–Qiu–Wang conjecture (arXiv:2602.17248, §1.2):
"for all `1 < p < q < ∞`, `σ_{p,q}(μ) = σ_{p,q}(λ)`", where `λ` is the least atom. By Claim 3 and
permutation symmetry it is equivalent, for the uniform measure, to "the one-vs-rest partition
binds". A sketch, on Core objects:

```lean
/-- `f` is constant off a single point (one-vs-rest two-valued). -/
def IsSingletonValued {m : ℕ} (f : Fin m → ℝ) : Prop :=
  ∃ (x₀ : Fin m) (a b : ℝ), ∀ x, f x = if x = x₀ then a else b

def passesSingletonHCTest {m : ℕ} (P : ProbDist (Fin m × Fin m)) (p q : ℝ) : Prop :=
  let q' := q / (q - 1)
  ∀ (f g : Fin m → ℝ), (∀ x, 0 ≤ f x) → (∀ y, 0 ≤ g y) →
    IsSingletonValued f → IsSingletonValued g →
    ∑ xy : Fin m × Fin m, P.pmf xy * f xy.1 * g xy.2 ≤
      (∑ x, P.fst.pmf x * (f x) ^ p) ^ (1 / p) * (∑ y, P.snd.pmf y * (g y) ^ q') ^ (1 / q')

def Statement : Prop :=
  ∀ (m : ℕ) (hm : 4 ≤ m) (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1)
    (hpos : α ≤ ((m : ℝ) - 1) / m) (p q : ℝ), 1 < p → p ≤ q →
    haveI : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
    let P := (qarySC m (by omega) α h0 h1).joint ProbDist.uniform
    passesSingletonHCTest P p q → inFullHypercontractivityRibbon P p q
```

**Notes on the sketch.**

- **Why m ≥ 4.** For `m = 3` every two-valued function is one-vs-rest, so that case is already
  proved (and also covered by Cao–Fan–Han–Qiu–Wang).
- **f and g may use different points `x₀`.** That only adds hypotheses. It is harmless because
  the primal reduction `g = (Tf)^{q−1}` keeps `f`'s point [sketch].
- **Known sub-cases** (to go in the certificate docstring):
  - `p = 2` or `q = 2` (Wolff thesis Cor. 2.8, exact);
  - `q = p/(p−1)` with `1 < p < 2` (Cao–Fan–Han–Qiu–Wang Cor. 1.7);
  - λ = 0 and λ = 1.
- **Partial claims.** The gemini attempt's Claim 6 (`1 < p ≤ 2 ≤ q`, unreviewed, not in Lean)
  would cover the mixed range. The open core would then be `p, q` on the same side of 2.
- **Optional extension to λ < 0.** It would be catalog-only (Cao–Fan–Han–Qiu–Wang take `r ≥ 0`).
  Per the gemini attempt, the binding partition there switches between `k = m−1` and `k = 1` at
  `p = 1+μ`, so it would need a different test family.

### Corrections made to the problem file

1. **Provenance.** Added a Provenance paragraph (catalog formulation; AGKN does not pose it), and
   corrected the AGKN arXiv id (1304.2333 → 1304.6133).
2. **Formal resolution.** Rewrote the "Formal resolution" bullet: the λ ≥ 0 half is Wolff 2007;
   for m = 3 the λ ≥ 0 ribbon is explicit (Cao–Fan–Han–Qiu–Wang 2026); the λ < 0 half appears
   new.
3. **Earlier adversarial check.** Replaced "a literature search found no resolution" (04eb1a9),
   which missed Wolff.
4. **What is known.** Replaced the unsupported bullet claiming that Polyanskiy–Samorodnitsky
   (2019) and "Kamath–Anantharam / Nair–Wang" treat the discrete-time QSC. P–S 2019 is about the
   Boolean hypercube, and I could not confirm the other two. Added Wolff, Cao–Fan–Han–Qiu–Wang and
   Junge–Palazuelos–Parcet–Perrin.
5. **Left unchanged.** The `posed_by` field stays as it is, to match the frozen Lean
   `problem.posedBy`. The Provenance paragraph explains the mismatch.

### Corrections flagged elsewhere (not edited)

- **The paper.** `paper/qsc-two-valued-hypercontractivity/main.tex` §1.1 (Related work) says
  Wolff gives constants "up to universal factors" and calls the earlier results
  "continuous-time". This is misleading:
  - `T_λ` for λ ∈ (0,1] *is* the Potts semigroup at time `t = −ln λ`;
  - Wolff's Theorem 3.1 is a fixed-time `L^p → L^q` statement, not a log-Sobolev one;
  - its proof already contains the two-valued maximizer theorem.

  The README now carries a short audit note. `main.tex` is left to its owner.
- **The gemini attempt.** Its Novelty check makes the same omission. A marked audit note was added
  in place, as `AGENTS.md` allows.
- **The methodology paper.** `paper/catalog-methodology/main.tex` (being edited by another
  session) calls this "the catalog's first positive formal resolution". That is accurate as
  worded, but it would be more precise to add "half of the statement re-proves Wolff (2007)".

## Verification

Independent audit (claude-opus-5-5, 2026-12-01): `verify_proof` re-run (OK), `code/partition_check.py` re-run (Claim 8 reproduces: 117 of 120 points bind at k = m−1, 3 have no binding q ≤ 200), and Claims 1–2 re-checked against the Lean files. Outcome: `community-reviewed`. The core findings hold. Wolff's two-valued theorem was confirmed only through the secondary account in arXiv:2602.17248, not from Wolff's text. Claim 9's "recommended open target" was settled after this note was written: for the uniform measure, `ribbon_iff_oneCoordinate` (`2026-11-27-leonard-maceachern.md`) proves it in Lean. See `2026-12-01-claude-opus-5-5-audit.md`.

- **Lean.** I did not re-run Lean. The proof was re-verified on main with `verify_proof --verify`
  (standard axioms), and I found no reason to doubt that.
- **Statement and certificate.** I checked the frozen statement and the Core definitions by hand.
  The problem Lean file is unchanged since its creation (be80f07).
- **Wolff.** Theorem 2.7 and its proof were read in the original Polish thesis (pp. 23–24; lines
  of the extracted text are quoted in Details). The Studia numbering (Thm 3.1) and the
  "supercritical extremizers are two-valued" summary are taken from arXiv:2602.17248 v2 §1.1.
- **Cao–Fan–Han–Qiu–Wang.** Statements were read from the arXiv HTML of v2, not the full PDF. The
  `r_{p,q}(ℤ₃) = σ_{p,q}(1/3)` identification and the conjecture are quoted from that source.
- **Numerics.** `python3 attempts/hypercontractivity-ribbon-discrete/code/partition_check.py`
  (numpy, single-threaded, about 10 s) reproduces Claim 8.

## Dead ends

None in the mathematical sense. One search dead end: the attribution to AGKN 2013 could not be
substantiated (Claim 7).

## Novelty check / where we looked

- **AGKN.** Anantharam–Gohari–Kamath–Nair, arXiv:1304.6133 (ar5iv full text): searched for
  "open", "conjecture", "q-ary", "two-valued"; none bear on this question. The cited
  arXiv:1304.2333 is an unrelated paper.
- **Wolff.** *Studia Math.* 180 (2007) 219–236 (IMPAN abstract), and Wolff's PhD thesis
  "Hiperkontrakcja i nierówności funkcyjne dla miar produktowych" (Warsaw, 2008), §2.3, Thm 2.7
  and Cor. 2.8.
- **Cao–Fan–Han–Qiu–Wang**, "The optimal hypercontractive constants for ℤ₃ and biased Bernoulli
  random variables", arXiv:2602.17248 v2 (Mar 2026): Thm 1.2, Thm 1.6, Cor. 1.7, the §1.2
  conjecture, and the account of Wolff and of JPPP17.
- **JPPP.** Junge–Palazuelos–Parcet–Perrin, *Hypercontractivity in group von Neumann algebras*,
  Mem. AMS 249 (2017), no. 1183 (ℤ₃ constant "not even conjectured", as quoted by CFHQW).
- **Web searches.**
  - Searched: "q-ary symmetric channel" with hypercontractivity ribbon; two-valued or two-point
    extremizers for `E + r(I−E)`, the complete graph and the Potts semigroup; negative-eigenvalue
    or non-positive-definite discrete-time hypercontractivity.
  - Surfaced but not relevant to the negative-λ question, judging from abstracts and summaries:
    Makur–Polyanskiy arXiv:1609.06877 (domination by the QSC), arXiv:2601.18516 and
    arXiv:2508.06940 (ρ ∈ [0,1] only), arXiv:2609.07758 (only the abstract was checked; it
    mentions no exact hypercontractivity result).
  - None treats exact hypercontractivity of `E + r(I−E)` with `r < 0`.
- **Possible gap.** We may have missed older Polish-school or Markov-chain literature on negative
  `r`. This is why Claim 6 is labeled `[heuristic]`.

## References

- **Prior attempts:** `attempts/hypercontractivity-ribbon-discrete/2026-11-27-gemini-4-neon.md`,
  and the catalog maintainers' note (2026-11-27) on numerical evidence for `m = 3..6`; no attempt
  file accompanies it.
- P. Wolff, "Hypercontractivity of simple random variables," *Studia Math.* **180**(3), 219–236
  (2007), doi:10.4064/sm180-3-3.
- P. Wolff, *Hiperkontrakcja i nierówności funkcyjne dla miar produktowych*, PhD thesis,
  University of Warsaw (2008), advisor K. Oleszkiewicz.
- J. Cao, S. Fan, Y. Han, Y. Qiu, Z. Wang, "The optimal hypercontractive constants for ℤ₃ and
  biased Bernoulli random variables," arXiv:2602.17248 (2026).
- M. Junge, C. Palazuelos, J. Parcet, M. Perrin, "Hypercontractivity in group von Neumann
  algebras," *Mem. Amer. Math. Soc.* **249**, no. 1183 (2017).
- V. Anantharam, A. Gohari, S. Kamath, C. Nair, "On maximal correlation, hypercontractivity, and
  the data processing inequality studied by Erkip and Cover," arXiv:1304.6133 (2013).
- C. Nair, "Equivalent formulations of hypercontractivity using information measures," IZS (2014).
- P. Diaconis and L. Saloff-Coste, "Logarithmic Sobolev inequalities for finite Markov chains,"
  *Ann. Appl. Probab.* **6**(3), 695–750 (1996).
