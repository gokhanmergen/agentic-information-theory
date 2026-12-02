---
problem: sdpi-kl-vs-chisq-equality
date: 2026-12-01
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Verdict

**Audit verdict on `2026-11-27-claude-known-lean-disproof-feasibility.md`: verified.**

*(This note's own `unverified` badge refers to the audit itself, which no one else has checked yet. The verdict above applies to the audited attempt, whose status has been updated to match.)*

The frozen `Statement` is false, and the disproof that `verify_proof` certifies is genuine. The
statement is faithful to the question written on the problem page. That question is a
**catalog formulation**, not a literature conjecture; the page already says so. The page's
`partially-solved` status is right, because the broader characterization of
`s_KL = s_χ²` is still open. Two parts of the page were stale and contradicted the resolution:
- the "Status warning" said the statement was "very likely false, pending a kernel-checked disproof";
- the "What is known" bullet said it is not known whether two-sided equality forces the
  Bonami–Beckner ribbon.

Both are corrected.

The other attempts on this problem were also audited:

- **`2026-11-27-antigravity-counterexample.md`: community-reviewed.**
  - Its counterexample is correct; it is the one used in Lean.
  - Its global KL bound is only `[sketch]` in that file, yet the file is typed `full-solution-claim`.
  - It called the false conjecture a "catalog modeling error"; that wording is now corrected in place.
- **`2026-11-27-gemini-4-neon.md`: community-reviewed.**
  - Its circulant disproof (Claim 1) compiles in Lean with standard axioms only (output below).
  - Claim 2 is correct.
  - Its novelty section calls it a first resolution of an open problem. It is a second disproof of
    a catalog formulation, and Claim 2 has a classical ancestor in Rothaus's third-moment remark.
- **`2026-11-28-claude-opus-5-5-review-gemini-circulant-paper.md`: community-reviewed.**
  - Its corrections stand.
  - Its unrechecked items (Claims 3–4 and 6) remain unrechecked.

## Lean check

The command was `<leanlock.sh> python3 scripts/verify_proof.py --verify sdpi-kl-vs-chisq-equality`:

```
VERIFIED sdpi-kl-vs-chisq-equality: OK disproof of InfoTheory.Problems.SdpiKlVsChisqEquality.Statement; axioms: #[propext, Quot.sound, Classical.choice] (leanchecker + CheckSolution passed)
```

The second, circulant disproof is not built by CI. I compiled
`code/lean/SdpiKlVsChisqEquality_circulant.lean` from a scratch copy with
`#print axioms InfoTheory.Solutions.SdpiKlVsChisqEquality.disproof` appended, using
`lake env lean` under the lock:

```
$ lake env lean Circ.lean        # exit 0, 16 s wall
'InfoTheory.Solutions.SdpiKlVsChisqEquality.disproof' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**Forbidden-construct grep** (sorry/axiom/native_decide/implemented_by/extern/opaque/unsafe/set_option/macro/elab/run_cmd/#eval/admit):
- `Solutions/SdpiKlVsChisqEquality.lean`: no hits. It is a one-line delegation to `statement_false`.
- `Known/Certificates/SdpiKlVsChisqEquality.lean`: no hits.
- `code/lean/SdpiKlVsChisqEquality_circulant.lean`: no hits. Its `disproof` is stated against the frozen `InfoTheory.Problems.SdpiKlVsChisqEquality.Statement`, which it imports, so it has the same type as the slot proof. It ran through `lean` only, not `leanchecker`.

## Faithfulness

- **What the Statement says.** Take a full-support finite reversible source
  `QX·W(x,y) = QY·Wrev(y,x)` with two-sided equality `sdpiKLAt = sdpiChiSqAt` in both
  directions. Then for every `1 < p ≤ q` with `s_χ² ≤ (p−1)/(q−1)`, Nair's KL ribbon inequality
  holds. Because the ribbon is always contained in the Bonami–Beckner hyperbola, this implication
  is exactly "the ribbon coincides with the hyperbola".
- **Junk values.**
  - Both constants are `sSup` of ratio sets. With full support and `kX ≥ 2`, the sets are nonempty
    and bounded in `[0,1]`; the certificate proves `sdpiKLAt_le_one` and `sdpiChiSqAt_le_one`.
  - With `kX = 1` both sets are empty and `sSup ∅ = 0` on both sides. That instance is harmless:
    X is constant and the ribbon is everything.
  - `q > p > 1` or `p = q` keeps `(p−1)/(q−1)` well-defined.
  - Reversibility forces `(W.joint QX).snd = QY`.
  - The base-2 logarithm is irrelevant, because every inequality involved is homogeneous in the
    logarithm base.
- **Not trivially true or false.**
  - The certificate proves that the noiseless source satisfies both the hypotheses and the conclusion.
  - The question also has real content. Two-sided equality pins the ribbon's boundary slope at both
    ends (`s*(X;Y)` at `p → 1`, and via Hölder duality `s*(Y;X)` at the other end). Whether the
    middle can bulge is not obvious.
- **Provenance.** It is a **catalog formulation**. The page's Provenance section reports searches of
  AGKN (arXiv:1304.6133), Raginsky (arXiv:1411.3575), Polyanskiy–Wu (arXiv:1508.06025) and
  Makur–Zheng (arXiv:1510.01844), none of which pose it. My own 2026-12-01 search (below) found
  nothing new.

## Proof check

The 3-letter counterexample, recomputed independently with numpy:
- **Reversibility and spectrum.** `exQ = (1/4,1/4,1/2)` and `exW` give a symmetric joint law. The
  singular values of `diag(√Q)W diag(1/√Q)` are `{1, 0.3, 0.2}`, so `s_χ² = 0.09`.
- **Global KL bound.** A grid of step 1/1200 over Δ₃ gives a maximum of `D(PW‖Q)/D(P‖Q)` equal
  to 0.0899998, approached as P → Q along the `(1,−1,0)` direction. This matches the Lean
  `sdpiKLAt_ex = 9/100`.
- **Ribbon violation at `(127/100, 4)`.**
  - The antigravity witness `R = [[1,2,2],[3,54,14],[2,12,10]]/100` gives a Nair gap of +0.0025037 bits.
  - The Lean witness `[[2,4,3],[6,111,27],[4,24,19]]/200` gives +0.0029614 bits.
  - The functional witness `f = (1/2, 4, 1)` gives `‖Wf‖_4 − ‖f‖_{1.27} = +0.003904`.
- **The analytic proof of `kl_ex_global`.** It goes grouping identity, then series bounds, then a
  degree-7 polynomial, then an LP-found Bernstein-type certificate checked by
  `linear_combination`. I read the outline. Its correctness rests on the kernel check, not on the
  LP.

The 4-letter circulant (gemini Claim 1):
- I recomputed the exact integer inequality of Step 1(c): `56g = (72527, 51884, 42497, 51884)` and
  `64Σ(56g)^5 − 56^5·24081^4 = 231443234977407115830272 > 0`.
- The Gibbs step that turns this into a violation of `inNairRibbon` is correct. With
  `Q_XY ∝ P f(x) g(y)^4`, the identity
  `D(Q_XY‖P) − (4/5)D(Q_Y‖P_Y) = E_{Q_X} ln f − ln‖g‖_5` holds, and Gibbs bounds `E ln f`.

gemini Claim 2 (third order), re-derived:
- `D(Q(1+εu)‖Q) = ε²E u²/2 − ε³E u³/6 + O(ε⁴)`.
- For the QSC with `u = (q−1, −1, …)`, `E u³ = (q−1)(q−2)`, and the defect
  `ρ_eig²(ρ_eig − 1)(q−1)(q−2)` is nonzero for `q ≥ 3`.

Correct.

## Novelty and literature

Search on 2026-12-01: "strong data processing" with KL/χ² equality, input-dependent constants,
the hypercontractivity ribbon and maximal-correlation characterization. The results were
Makur–Zheng (arXiv:1510.01844) and Polyanskiy–Wu (arXiv:1508.06025), plus arXiv:2411.17241 on
f-divergence contraction rates of Markov chains. None poses or settles the two-sided-equality ⇒
Bonami–Beckner implication. I found no prior counterexample. The disproof is new, but only as an
answer to a question the catalog itself posed. Claim 2's mechanism is classical in continuous
time (Rothaus; Chen–Liu–Saloff-Coste 2008, Thm 1.1), as the 2026-11-28 review noted.

**Unchecked page claim.** The page's "Binary-input channels" bullet says
`s_KL = s_χ²` iff `Q` maximizes `s_χ²(·, W)`, for every strictly positive binary-input channel,
and credits this to Ahlswede–Gács (1976). I could not confirm this general iff in that source.
Ahlswede–Gács treat the BSC. The bullet should be re-sourced or hedged by whoever owns the page's
literature section. I did not edit it.

## Recommended changes

Made in this audit:
- **`problems/sdpi-kl-vs-chisq-equality.md`:**
  - the summary now says the implication is a catalog formulation and the general
    characterization is open;
  - the stale "Status warning" is replaced by a short status pointing to the Resolution;
  - the "What is known" bullet that called the implication unknown is corrected;
  - the gemini third- and fourth-order necessary conditions are added (with the Rothaus ancestry);
  - a "Second disproof" paragraph and an audit pointer are added to Resolution;
  - Chen–Liu–Saloff-Coste is added to the references;
  - `formal_status_note` now says "catalog formulation" and mentions the circulant file.
- **Audited attempts:** statuses set and Verification paragraphs added. A correction note was added
  to the antigravity "Catalog Note".

Not made (outside this audit's remit):
- `lean/`: the disproof lives in `Known/Certificates/…` as `statement_false`. AGENTS.md reserves
  that name for statements a *known* fact settles, so the catalog audit will list this problem as
  a "settled catalog error" rather than a resolved catalog conjecture. Whoever owns the
  `Known/Certificates/` area should consider moving the proof into `Solutions/`.
- The gemini attempt's "Integration note" still names an internal agent handle. It is an
  attempt-file provenance record, and I left it as is.
