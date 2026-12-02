---
problem: hypercontractivity-ribbon-discrete
date: 2026-12-01
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Verdict

**Audit verdict on `2026-11-27-gemini-4-neon.md`: community-reviewed.**

*(This note's own `unverified` badge refers to the audit itself, which no one else has checked yet. The verdict above applies to the audited attempt, whose status has been updated to match.)*

The frozen `Statement` is proved in Lean, the proof passes `verify_proof`, and the encoding is
faithful to the sentence it formalizes. So the page's `partially-solved` status and
`formal_status: proved` are correct. The informal attempt is mathematically right. It is held at
`community-reviewed` for two reasons. First, its novelty section presents the λ ≥ 0 half as new,
but that half is Wolff (2007, Thm 3.1). Second, it treats a catalog formulation as an open
problem.

The other attempts on this problem were also audited:

- **`2026-11-27-leonard-maceachern.md`: verified.**
  - The one-coordinate theorems `ribbon_iff_oneCoordinate` and `ribbon_iff_scalar` build,
    kernel-replay and use standard axioms only.
  - They are stated over the frozen Core objects.
  - Independent numerics agree.
- **`2026-11-28-claude-opus-5-5-faithfulness-audit.md`: community-reviewed.**
  - Its findings stand and its numerics reproduce.
  - Wolff was confirmed only through a secondary source.
  - Its recommended open target (Claim 9) has since been settled, for the uniform measure, by the
    MacEachern Lean theorem.

The headline claim holds with the existing caveats. The problem page needed only small
corrections (see Recommended changes). The page had called the uniform-measure Cao–Fan–Han–Qiu–Wang
conjecture "open for m ≥ 4" while also reporting a Lean proof of it.

## Lean check

The command was `<leanlock.sh> python3 scripts/verify_proof.py --verify hypercontractivity-ribbon-discrete`:

```
VERIFIED hypercontractivity-ribbon-discrete: OK proof of InfoTheory.Problems.HypercontractivityRibbonDiscrete.Statement; axioms: #[propext, Quot.sound, Classical.choice] (leanchecker + CheckSolution passed)
```

The one-coordinate module is not covered by `verify_proof`, so it was checked separately with
`lake build`, `lake env leanchecker` and `#print axioms` (under the lock):

```
$ lake build InfoTheory.Solutions.HypercontractivityRibbonDiscreteOneCoordinate
✔ [6064/6065] Built InfoTheory.Solutions.HypercontractivityRibbonDiscreteOneCoordinate (3.5s)
Build completed successfully (6065 jobs).                      # exit 0 (closing run_cmd axiom check passed)
$ lake env leanchecker InfoTheory.Solutions.HypercontractivityRibbonDiscreteOneCoordinate
                                                               # no output, exit 0
$ lake env lean OneCoordAx.lean   (#print axioms / #check)
'...ribbon_iff_oneCoordinate' depends on axioms: [propext, Classical.choice, Quot.sound]
'...ribbon_iff_scalar' depends on axioms: [propext, Classical.choice, Quot.sound]
@ribbon_iff_oneCoordinate : ∀ {m} [Nonempty (Fin m)] (hm : 3 ≤ m) {α} (h0 : 0 ≤ α) (h1 : α ≤ 1) (i : Fin m) {p q},
  1 < p → p ≤ q →
  (inFullHypercontractivityRibbon (qscJoint ⋯ h0 h1) p q ↔ OneCoordinateTest ⋯ h0 h1 i p q)
```

**Forbidden-construct grep** (sorry/axiom/native_decide/implemented_by/extern/opaque/unsafe/set_option/macro/elab/run_cmd/#eval):

- `Solutions/HypercontractivityRibbonDiscrete.lean`: the only hit is `set_option maxHeartbeats 1600000 in` (line 3226). This is a resource limit, not a trust escape.
- `Solutions/HypercontractivityRibbonDiscreteOneCoordinate.lean`: the only hit is a closing `run_cmd`. It calls `Lean.collectAxioms` and fails on any non-standard axiom. It checks the proof and adds no declarations.
- `Solutions/HypercontractivityRibbonDiscreteSupport/*.lean`: no hits.

## Faithfulness

- **What `Statement` says.** For all `m ≥ 3`, `α ∈ [0,1]` and `1 < p ≤ q`, let
  `P = (qarySC m α).joint uniform`. If `E_P[f(X)g(Y)] ≤ ‖f‖_p‖g‖_{q'}` holds for every
  nonnegative two-valued `f, g`, then Nair's KL inequality
  `(1/p)D(Q_X‖P_X) + (1−1/q)D(Q_Y‖P_Y) ≤ D(Q‖P)` holds for every `Q ≪ P`.
- **Junk values and units.** `q' = q/(q−1)` is finite since `q > 1`, and every `rpow` has a
  nonnegative base. Both marginals are uniform with full support, so the `klDivergence` junk
  value off `AbsCont` is never reached. The KL inequality is homogeneous, so bits vs nats is
  immaterial. Nothing here is vacuous or trivial:
  - the certificate proves the `α = 0` and `α = (m−1)/m` regressions;
  - for `m ≥ 3`, not every function is two-valued;
  - three-valued operator-norm maximizers exist for λ < 0 (re-certified below).
- **Provenance.** It is a **catalog formulation**. Anantharam–Gohari–Kamath–Nair (arXiv:1304.6133)
  poses neither the QSC two-valued question nor a "computable characterization" problem. The page
  already says this. The nearest literature conjecture is the Cao–Fan–Han–Qiu–Wang minimal-atom
  conjecture (arXiv:2602.17248, §1.2). Its uniform-measure case is exactly the one-vs-rest
  statement that MacEachern's `ribbon_iff_oneCoordinate` proves.
  - Why: for λ = e^{−t} ∈ [0,1], `T_λ = λI + (1−λ)E` is a semigroup in λ, so ribbon membership at
    λ is `λ ≤ σ_{p,q}(Unif_m)`.
  - One-vs-rest inputs are exactly the functions on the two-point space with atoms `(1/m, (m−1)/m)`,
    and `T_λ` restricts to them.
- **The one-coordinate theorems.**
  - `qscJoint` is definitionally the frozen `(qarySC m hm α h0 h1).joint ProbDist.uniform`.
  - `OneCoordinateAt i f` is the predicate `∀ j k ≠ i, f j = f k`.
  - `OneCoordinateTest` is `uniformNorm q (qscApply f) ≤ uniformNorm p f` over nonnegative such `f`.
  - `uniformNorm p f = (∑ x, (1/m)·f x^p)^{1/p}`.
  - `eigenvalue m α = 1 − α − α/(m−1) = 1 − mα/(m−1)`.
  - Both theorems are biconditionals with the frozen `inFullHypercontractivityRibbon`. No definition
    hides a restriction.

## Proof check

1. **Reduction (gemini Claim 1).** The bilinear two-valued test is equivalent to the primal norm
   test on two-valued inputs: take `g = (Tf)^{q−1}`, and note that `T` preserves two-valuedness.
   The full norm test implies Nair's KL form by Jensen with `f = (Q_X/P_X)^{1/p}` and
   `g = (Q_Y/P_Y)^{1/q'}`. Both steps are correct, and both are in Lean (`Gibbs.lean`, `Reduction.lean`).
2. **λ ∈ [0,1] (gemini Claim 2).** The argument is: positivity of the maximizer, then the
   Euler–Lagrange equation `h(x) = c₂`, then sign analysis of `ψ` to show at most two roots. It is
   correct. It is Wolff's theorem; the snippet of arXiv:2602.17248 §1.1 retrieved on 2026-12-01
   says that supercritical extremizers "must take exactly two values" on any finite probability
   space.
3. **Claim 4, the AM–GM point.** I re-derived it:
   - `x^{μ/(1+μ)}(1+μ−μx)^{1/(1+μ)} ≤ 1`;
   - raising to the power `(1−μ²)/μ` gives `h' > 0`;
   - so a maximizer with norm > 1 would be constant, a contradiction.

   Correct.
4. **Claim 6** (λ > 0, `1 < p ≤ 2 ≤ q`, the single partition `k = m−1`). I re-derived it:
   - `Ψ_c'' ≤ q[(q−1)λ² − (p−1)] ≤ 0` on `(0,1]`, because `(λx+1−λ)^{q−2} ≤ 1`,
     `x^{p−2} ≥ 1` and `c ≥ 1`;
   - the Jensen weight transfer from `w*` to `w₀ = (m−1)/m` and the final convexity step
     `s ↦ s^{q/p}` are valid.

   Correct, and subsumed by `ribbon_iff_oneCoordinate`.
5. **Claim 5, the λ < 0 corners.** I read the argument: the `D_m` relaxation, the concave-envelope
   two-point reduction, top-atom perturbation, and the `Ψ_c` weight transfer. It is plausible as
   written. I did not re-check every inequality, so its correctness rests on the Lean proof.
6. **Numerics, re-run.**
   - `code/certify_results.py` (mpmath 1.4.1, 50-digit interval arithmetic) reproduces both Claim
     3(b) certificates:
     - Case A: gap ≥ 1.5546e-5 over 32,132 boxes;
     - Case B: gap ≥ 3.1591e-5 over 8,230 boxes;
     - its Part-2 float checks all pass.
   - An independent float re-check of Case A gives the 3-valued value 1.0072555 against a
     two-valued supremum of 1.0072384 (grid of 2×10⁵ points).
   - `code/partition_check.py` reproduces the faithfulness audit's Claim 8 exactly: 117 of 120
     points bind at `k = m−1`, and 3 (λ = 0.1, p = 5) have no binding `q ≤ 200`.
   - Independent check of `ribbon_iff_oneCoordinate`. For m ∈ {4,5}, λ ∈ {0.5, 0.2, −0.2, −1/(m−1)}
     and p ∈ {1.2, 1.6, 2.5}, I computed the one-coordinate threshold `q*` by bisection. Just below
     `q*`, the maximum over general nonnegative inputs (60 Nelder–Mead restarts, inputs normalized
     to mean 1) has log-ratio ≤ 2e−15 in all 24 cases. The script is
     `hc_check.py`, run in the audit session's scratch directory; it is reproducible from the
     description above.

## Novelty and literature

Searches run on 2026-12-01:
- "q-ary symmetric channel" hypercontractivity with two-valued extremizers and negative eigenvalue;
- Cao–Fan–Han–Qiu–Wang and the minimal-atom conjecture.

What they found:
- **Kripner–Rozhoň–Šámal–Šindelář–Zámečník**, "Least-Atom Extremizers for Resampling Noise"
  (hexagonmath.org 2611.00051, v1 4 Nov 2026). The abstract claims to resolve the
  Cao–Fan–Han–Qiu–Wang conjecture for `L^p → L^q` resampling norms. This would subsume the λ ≥ 0
  part of MacEachern's result, which already cites it. The page describes the paper as "primarily
  AI-generated" with "limited human checking". I could not read its theorems, so I treat it as an
  unverified claim.
- **Cao–Fan–Han–Qiu–Wang**, "Phase transition in optimal hypercontractivity" (arXiv:2609.15553,
  Sep 2026). It concerns three-state continuous-time chains and is not relevant to λ < 0.
- **No source found treats `E + r(I−E)` with `r < 0`.** The negative-correlation half still
  appears new. This rests on absence of evidence, consistent with the 2026-11-28 audit.

## Recommended changes

Made in this audit:
- **`problems/hypercontractivity-ribbon-discrete.md`:**
  - the summary now says the QSC sub-question is a catalog formulation whose λ ≥ 0 half is Wolff's;
  - the "open for m ≥ 4" sentence is replaced: the uniform-measure Cao–Fan–Han–Qiu–Wang case is
    Lean-proved, and the general conjecture is claimed by Kripner et al. (unchecked);
  - a "PR #14 … merged" coordination note is removed;
  - `formal_status_note` now distinguishes what `verify_proof` checks from the separately built
    one-coordinate module;
  - the Kripner et al. reference is added.
- **Audited attempts:** statuses set and Verification paragraphs added. The gemini attempt's stale
  "not yet formalized" bullet and its wrong AGKN arXiv id are flagged in its Verification paragraph.

Not made:
- **The paper** `paper/qsc-two-valued-hypercontractivity/` still needs the Wolff correction
  flagged on 2026-11-28. It is out of scope for this audit.
- **CI: no change needed.** CI already builds and kernel-replays the one-coordinate module, in the
  "supplementary Solutions modules" step of `.github/workflows/lean.yml`.
