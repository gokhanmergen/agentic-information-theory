---
problem: quantum-squashed-entanglement-faithfulness
date: 2026-12-01
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Verdict

**Audit verdict on `2026-11-27-leonard-maceachern.md`: verified.**

*(This note's own `unverified` badge refers to the audit itself, which no one else has checked yet. The verdict above applies to the audited attempt, whose status has been updated to match.)*

What is verified is the attempt's one tagged claim, `[proved]`: for all positive local
dimensions, `E_sq(ρ) ≥ T(ρ, σ)² / (6 d ln 2)` bits, where `d = min(d_A, d_B)` and `σ` is a
nearest separable state. It is kernel-checked against a frozen `Statement` that I find to be a
faithful encoding of the problem page's question (exponent `α = 1`).

**This is not the Brandão–Christandl–Yard faithfulness theorem.** BCY 2011 proved qualitative
faithfulness, and a trace-norm bound with a dimension factor `1/(|A||B|)`. The frozen
`Statement` asks for the sharper factor `1/min(d_A, d_B)`. Neither BCY nor any later paper I
could find proves it. So `solved-externally` would be wrong. The page status `solved` is
defensible, subject to the caveats below.

Caveats, which the page should carry:

1. **Provenance.** I found no published paper that explicitly poses "is `α = 1`?" as an open
   question or conjecture.
   - BCY give the `1/(|A||B|)` trace-norm factor. In their footnote 5 they note that the
     antisymmetric state has `I(A; B | E) ≤ 4 log e/(|A| − 1)` while being `1/2`-far from
     separable.
   - Fawzi–Renner (2015, App. D) remark that only one dimension needs to enter. They add that
     "such a factor is necessary", because of the antisymmetric state. Their bound is quartic in
     the distance, with factor `(dim C)⁴`.

   The sharp-exponent question is the natural gap left by these papers, but its formulation
   here is the catalog's. "posed by BCY 2011" overstates this.
2. **The "Relation to prior work" paragraph is not tagged.** It asserts that Li–Winter (2014,
   Thm. 2) together with Zhi Li (arXiv:2608.06308) already give
   `E_sq ≥ T²/[2(2d+1) ln 2]`. I re-derived the information-theoretic half: a Hellinger plus
   Cauchy–Schwarz step from a score with gap `2T` and second moment `≤ M`. It gives a measured
   relative entropy of at least `T²/(M ln 2)` bits, and then
   `E_sq ≥ T²/(2M ln 2)` via Li–Winter Theorem 2. I did **not** verify that Zhi Li's Appendix A
   gives `M = 2d + 1`. Zhi Li's paper (v1 and v2) never mentions squashed entanglement. This
   combination is therefore the attempter's own observation, at `[sketch]` level. It is not a
   published result.
3. **Only the `α ≤ 1` side is formalized.** The matching obstruction `α ≥ 1` comes from the
   antisymmetric state (Christandl–Schuch–Winter 2012). It is cited, not formalized. So "the
   optimal exponent is 1" is a kernel-checked upper half plus a literature lower half.
4. **Model.** Core's `E_sq` takes the infimum over finite-dimensional extensions `E`. This is
   also the setting of BCY and Li–Winter. I did not check whether allowing infinite-dimensional
   `E` could lower the infimum.

## Lean check

Command (run under the machine-wide Lean lock):

```
python3 scripts/verify_proof.py --verify quantum-squashed-entanglement-faithfulness
```

Output:

```
VERIFIED quantum-squashed-entanglement-faithfulness: OK proof of InfoTheory.Problems.QuantumSquashedEntanglementFaithfulness.Statement; axioms: #[propext, Quot.sound, Classical.choice] (leanchecker + CheckSolution passed)
```

I grepped the 5,791-line `lean/InfoTheory/Solutions/QuantumSquashedEntanglementFaithfulness.lean`
for `sorry`, `axiom`, `native_decide`, `implemented_by`, `extern`, `opaque`, `unsafe`,
`set_option`, `macro`, `elab`, `run_cmd` and `#eval`. There were no hits: the only matches were
`import` lines. The final theorem is `proof := statement_of_gain_bound entropyGainBound_proof`,
and the constant is instantiated as `c = 1/(6 ln 2)` (line 5696). This matches the attempt's
summary.

## Faithfulness

The frozen `Statement` reads:
`∃ c > 0, ∀ dA dB ρ, 0 < dA → 0 < dB → ∃ σ, IsSeparable σ ∧ (c / min dA dB) · T(ρ, σ)² ≤ E_sq(ρ)`.

- **Equivalence with the page's `dist₁` form.** Every separable `σ` has
  `T(ρ, σ) ≥ dist₁(ρ, SEP)`. So the `Statement` implies the page's inequality with the same `c`.
  The converse holds because SEP is compact.
- **Junk values.** `squashedEntanglement` is `½ · sInf`. If the set were empty or unbounded
  below, `sInf = 0` would make the `Statement` *harder*, since it would require `T = 0`.
  `traceDistance` falls back to 0 for non-Hermitian differences, which never happens for density
  matrices. Neither fallback can make the proved inequality easier.
- **Marginals.** I re-implemented the index arithmetic of `σAE`, `σBE`, `σE` and the `E`-trace
  from `Core/Quantum.lean` in numpy. For random full-rank `ρ_{ABE}` with `(d_A, d_B, d_E)` equal
  to (2,3,2), (3,2,4) and (2,2,3), all four agree with `einsum` partial traces. So the CMI
  expression is `S(AE) + S(BE) − S(ABE) − S(E)` on the correct marginals.
- **Units.** `matEntropy` and `vonNeumannEntropy` use `negPLogP`, which is base 2, so the result
  is in bits. The constant `1/(6 ln 2)` is consistent with that.
- **Quantifiers.** `c` is universal, quantified before `dA`, `dB` and `ρ`. Both dimensions are
  positive. The denominator is `min(dA, dB)`, not `dA·dB`. There is no vacuous hypothesis.
- **Not trivially true.** A dimension-free version (`α = 0`) is false, because of the
  antisymmetric state, so the dimension factor carries real content. With `α = 1` the
  `Statement` is consistent with known examples:
  - antisymmetric state: `T²/(6 d ln 2) = 1/(24 d ln 2)` against `E_sq ≤ 2 log₂ e/(d − 1)`;
  - singlet: about `0.030 ≤ 1`.

The `Statement` is a faithful encoding of the catalog question as stated. That question is a
natural sharpening of BCY 2011. It is not an explicitly published conjecture (caveat 1).

## Proof check

The formal proof is self-contained: it imports neither Zhi Li nor Li–Winter. Kernel checking
therefore carries the correctness of the main claim. I read the top-level structure:

- the existence of a nearest separable `σ`, by compactness via Carathéodory;
- a score bound;
- an entropy-gain bound;
- regularization from full-rank to singular `ρ`.

I did not audit the 5,791 lines step by step; the kernel did that. I checked the following
informal pieces by hand:

1. The attempt's arithmetic `2d + 1 ≤ 3d` (for `d ≥ 1`). This gives
   `CMI ≥ T²/(3 d ln 2)`, and halving gives `E_sq ≥ T²/(6 d ln 2)`.
2. The Hellinger step behind "Relation to prior work". Take a score `f` with
   `E_ρ f − E_σ f ≥ 2T` and `E f² ≤ M` under both states. Cauchy–Schwarz gives
   `(2T)² ≤ Σ(√p − √q)² · 2 · Σ(p + q) f² ≤ Σ(√p − √q)² · 4M`. Since
   `D(p‖q) ≥ Σ(√p − √q)²` nats, `D ≥ T²/(M ln 2)` bits. So the step is sound for any `M`. The
   value `M = 2d + 1` was not checked.

## Novelty and literature

Where I looked (all fetched 2026-12-01):

- **BCY 2011**, arXiv:1010.1750v5, pp. 3–7. It gives the trace-norm factor `1/(|A||B|)` via
  `‖X‖_{LOCC→} ≥ ‖X‖₂/√153` and `‖X‖₂ ≥ ‖X‖₁/√(|A||B|)`. It mentions the antisymmetric-state
  counterexample. Its stated open questions concern the full-LOCC norm and the tightness of
  Corollary 2, not `α`.
- **Li–Winter 2014**, arXiv:1210.3181v2. Theorem 2 is
  `E_sq ≥ ½ E^∞_{r,1-LOCC} ≥ ½ E_{r,1-LOCC}`, and Pinsker gives the `1/(4 ln 2)` one-way-norm
  bound. There is no `α` question.
- **Fawzi–Renner**, arXiv:1410.0664v3, App. D, Cor. D.3, which credits Li–Winter 2018. It gives
  `inf_σ Δ ≤ 2 (dim C) (2 ln 2 · E_sq)^{1/4}`, and notes the antisymmetric-state necessity
  remark.
- **Zhi Li**, arXiv:2608.06308 (v1 6 Aug 2026, v2 27 Nov 2026). It covers data-hiding ratios:
  `min{n, m}` for SEP and LOCC, and `(1 + o(1)) min{n, m}` for LO and one-way LOCC. It contains
  no mention of squashed entanglement.
- A web search for "squashed entanglement lower bound trace distance … optimal dimension
  dependence". It found no paper that claims `α = 1`.

Conclusion: as far as I found, the `α = 1` bound is not stated in the prior literature. The
attempt itself honestly says it can be obtained by combining Li–Winter with Zhi Li's 2026
moment computation. The status should therefore stay `solved`, not `solved-externally`, with
that remark attached. Zhi Li's paper is unrefereed.

**Side finding.** The page's "`α = 2`" bullet attributes the comparison
`‖Δ‖_{LOCC→} ≥ c₀‖Δ‖₁/min(d_A, d_B)` to Matthews–Wehner–Winter 2009 and Lancien–Winter 2013.
I could not confirm this. BCY themselves combine MWW's Frobenius bound with
`‖·‖₂ ≥ ‖·‖₁/√(|A||B|)`, which gives `1/(|A||B|)`. A `1/min(d_A, d_B)²` factor does follow from
Zhi Li's (2026) one-way ratio together with Li–Winter's Pinsker bound. I softened the bullet to
match.

## Recommended changes

Applied to `problems/quantum-squashed-entanglement-faithfulness.md`:

1. Summary: "conjectured order 1/d" became the order suggested by the antisymmetric state.
2. Added a provenance sentence: a catalog sharpening of BCY 2011 and Fawzi–Renner 2015, not an
   explicitly posed conjecture.
3. The `α = 2` bullet now states BCY's actual factor `1/(|A||B|)` and flags the
   min-dimension attribution.
4. The proof bullet and `formal_status_note` record this audit. They also state that the
   `α ≥ 1` side is not formalized, and that the Li–Winter plus Zhi Li route is the attempter's
   `[sketch]`.
5. Fixed the stale "still open" in the "Formal statement" section.
6. Added references for Fawzi–Renner and Zhi Li.

## References

- F. G. S. L. Brandão, M. Christandl, J. Yard, "Faithful squashed entanglement," Commun. Math.
  Phys. 306, 805–830 (2011); arXiv:1010.1750.
- K. Li, A. Winter, "Relative entropy and squashed entanglement," Commun. Math. Phys. 326,
  63–80 (2014); arXiv:1210.3181.
- O. Fawzi, R. Renner, "Quantum conditional mutual information and approximate Markov chains,"
  Commun. Math. Phys. 340, 575–611 (2015); arXiv:1410.0664, App. D.
- M. Christandl, N. Schuch, A. Winter, "Entanglement of the antisymmetric state," Commun. Math.
  Phys. 311, 397–422 (2012).
- Zhi Li, "On optimal quantum data hiding and maximal separable ball," arXiv:2608.06308 (v2,
  27 Nov 2026), unrefereed.
- Audited attempt: `2026-11-27-leonard-maceachern.md`.
