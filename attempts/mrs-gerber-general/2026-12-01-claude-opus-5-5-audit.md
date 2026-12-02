---
problem: mrs-gerber-general
date: 2026-12-01
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Verdict

**Audit verdict on `2026-11-27-gemini-4-neon.md`: community-reviewed.**

*(This note's own `unverified` badge refers to the audit itself, which no one else has checked yet. The verdict above applies to the audited attempt, whose status has been updated to match.)*

The headline holds. The Lean theorem `InfoTheory.Solutions.MrsGerberGeneral.disproof : ¬ Statement` typechecks
against the frozen statement and uses only the standard axioms. The frozen statement is a faithful special case
(cyclic groups, `H ≥` constraints) of a conjecture that was really posed in the literature: Jog–Anantharam's
Conjecture 1, which covers every finite abelian group. I re-read the source. The `Z/6Z` counterexample also refutes
their equality-constrained form, by a short hand argument (Proof check, item 3) that is not kernel-checked.
`status: solved` with `formal_status: disproved` is therefore justified.

The attempt is marked community-reviewed and not verified for two reasons:

- Its Claim 2 is tagged `[proved]` and titled "asymptotic non-convexity threshold for composite cyclic groups". In
  fact it bounds only the `H_{d_2}`-supported branch, and the attempt's own remark says it does not establish
  non-convexity for any `q ≠ 6`. As written, it is a `[sketch]` of a one-branch asymptotic bound.
- Its novelty section admits it did not read the source conjecture. Its Claim 3 says `Z/3Z` and `Z/5Z` "remain open",
  but `Z/3Z` has since been settled negatively.

Other attempts in this directory:

- **`2026-11-28-claude-opus-5-5-provenance-audit.md`: community-reviewed.** Its quotation of Conjecture 1 is
  verbatim; I re-checked it against the arXiv PDF. Its clause-by-clause comparison and its `f^=` transfer argument
  are correct. However, its prior-art search (Claim 5, honestly tagged `[heuristic]`) missed Goldin–Burshtein (ISIT
  2015). That paper had already reported numerical non-convexity of `f_{Z_3}` near the uniform law, which contradicts
  Jog–Anantharam's remark that the conjecture "appears to hold" for `Z_3`. It also contained an internal agent handle,
  which I replaced in place.
- **`2026-11-27-leonard-maceachern.md`: verified** (AI audit; not human-reviewed). `MrsGerberTernaryPrime` builds.
  Its axiom gate admits only the standard axioms, and `leanchecker` passes. `ternary_disproof` is literally
  `¬ Statement`, and `exact_entropy_reverse_jensen` handles the equality form. The informal numbers re-check (witness
  entropy `log₂3 − 1/3`, convolution square `(1/2,1/4,1/4)`, collision bound `1/2`, `9⁵³ > 2⁹·8⁵³`). This independently
  refutes Conjecture 1 at the prime `q = 3`.

## Lean check

Command, run under the machine-wide Lean lock:

```
python3 scripts/verify_proof.py --verify mrs-gerber-general
```

Output:

```
VERIFIED mrs-gerber-general: OK disproof of InfoTheory.Problems.MrsGerberGeneral.Statement; axioms: #[propext, Quot.sound, Classical.choice] (leanchecker + CheckSolution passed)
(exit code 0)
```

Grep of `lean/InfoTheory/Solutions/MrsGerberGeneral.lean` (2,008 lines) for `sorry|admit|axiom|native_decide|implemented_by|extern|opaque|unsafe|set_option|macro|elab|run_cmd|#eval`:
no hits. The only `decide` uses are kernel `decide` on `Fin 6`/`Fin 2 × Fin 3` CRT bijection facts (lines 1183–1312).
The file imports only `InfoTheory.Problems.MrsGerberGeneral`, `InfoTheory.Bridge.CoverThomas`, `InfoTheory.Known.Entropy`
and Mathlib.

Separately, the `q = 3` module that backs the prime-order bullet on the problem page:

```
$ lake build InfoTheory.Solutions.MrsGerberTernaryPrime
✔ [6418/6421] Built InfoTheory.Solutions.MrsGerberTernary.NearUniform (3.9s)
✔ [6420/6421] Built InfoTheory.Solutions.MrsGerberTernaryPrime (3.7s)
Build completed successfully (6421 jobs).        # includes the module's run_cmd axiom gate
$ lake env leanchecker InfoTheory.Solutions.MrsGerberTernaryPrime
(exit 0, no output)
```

Structure of the `Z/6Z` proof, which I read: `disproof` instantiates `Statement` at `q = 6`, `v = log₂3 − 1/100`,
`u₁ = 1`, `u₂ = log₂3`, `λ = (1/100)/(log₂3 − 1)`. It shows that the feasible set at `(v, v)` is nonempty (uniform
pair), so `sInf` is not a junk value. It then takes `le_csInf` with `global_lower_bound`, which holds for *every*
pair `P, Q` with `H(P), H(Q) ≥ v`, and closes with `upper_bound_u1`, `upper_bound_u2` and `key_coeff_ineq`.
`add6` is literally `(x + y) % 6`, the same map as in the frozen `minCyclicSumEntropy`.

## Faithfulness

**Source wording.** I downloaded arXiv:1207.6355v1, the only arXiv version, and converted it with `pdftotext`.
Equation (3) defines `f_G : [0, log|G|] × [0, log|G|] → [0, log|G|]` by `f_G(x,y) = min_{H(X)=x, H(Y)=y} H(X+Y)`.
Page 3 then says, verbatim:

> "It seems natural to make the following conjecture: Conjecture 1 (Generalized MGL). If G is a finite abelian
> group, then f_G(x, y) is convex in x for a fixed y, and by symmetry convex in y for a fixed x."

> "We have carried out simulations to test Conjecture 1 for Z3 and Z5 and it appears to hold for these groups. In
> this paper we prove Conjecture 1 for all abelian groups G of order 2^n."

So the conjecture was posed by **Jog and Anantharam (arXiv 2012)**, for **every finite abelian group**, with
**equality** constraints. Wyner–Ziv (1973) proved the `Z_2` case (MGL); they did not pose the general conjecture.
I could not read the 2014 *IEEE Trans. Inf. Theory* version (paywall). Whether the journal text keeps Conjecture 1
word for word is unconfirmed; it is cited in later work only as the order-`2^n` theorem.

**Frozen statement versus source.**

| aspect | frozen `Statement` | Jog–Anantharam Conj. 1 | effect on the disproof |
|---|---|---|---|
| groups | `Z/qZ`, every `q ≥ 2` | every finite abelian `G` | Special case. A cyclic counterexample refutes the conjecture. |
| constraints | `H(X) ≥ u`, `H(Y) ≥ v` (`sInf`) | `H(X) = x`, `H(Y) = y` (`min`) | Different functions in general. The transfer needs a separate argument (Proof check, item 3). |
| quantifiers | `∀ q v u₁ u₂ λ` in range, chord inequality | "convex in x for fixed y" | Same. |
| domain | `u, v ∈ [0, log₂ q]` | `[0, log|G|]` | Same. The feasible set is nonempty there (uniform pair), so no `sInf ∅ = 0` junk. It is bounded below by 0. |
| units | bits (`log2 = Real.log / Real.log 2`) | unspecified log | Convexity does not depend on the base. |
| triviality | not trivially true or false: true at `q = 2` (MGL) and for order `2^n` (J–A theorem) | — | Non-vacuous. |

Verdict on faithfulness: the frozen statement is a **faithful weakening in the group dimension** and a **variant in the
constraint form** of a conjecture actually posed in the literature. It is not catalog-invented. Because the Lean
witnesses happen to have exact entropies, the disproof transfers to the source's form.

**Metadata.** `posed_year: 1973` (problem file) and `posedYear := 1973` (Lean record) give the year of Wyner–Ziv's
lemma, not of the conjecture (2012). This is cosmetic. I left it because the Lean record is outside this audit's
scope, and changing only the Markdown would make the two disagree.

## Proof check

I re-derived the `Z/6Z` argument of `2026-11-27-gemini-4-neon.md`, Claim 1, step by step.

1. **Endpoints.** `P = U{0,3}`, and `Q` is `{0,3}`-periodic with `H(Q) = 1 + h₂(θ) = v`, so `P*Q = Q`. Also
   `P = U{0,2,4}` and `Q` is supported on `{0,2,4}` with `H(Q) = v`, so `P*Q = P`. Both are correct, and both
   witnesses have *exact* entropies `(1, v)` and `(log₂3, v)`. The chord value at `u = v` is
   `log₂3 − ε²/(log₂3 − 1)`.
2. **Lower bound.** Correct, with these checks:
   - **CRT and chain rule.** `H(X+Y) ≥ H(X₂+Y₂) + H(X₃+Y₃ | X₂, Y₂)`, and `H(X₂+Y₂) ≥ max(H(X₂), H(Y₂)) = m`.
   - **Fourier multiplicativity on `Z₃`.** `t(p*q) = t(p) t(q)`, where `t = |p̂(1)|²`.
   - **Jensen step.** It is legitimate: both lower envelopes in Lemma 3 are convex and nonincreasing, and
     `E[t(p_{X₂}) t(q_{Y₂})] = t̄_X t̄_Y` by independence.
   - **Averaging step.** `E[log₂3 − H(p_{X₂})] = log₂3 − H(X) + H(X₂) ≤ ε + m`.
   - **Case 1.** It needs `(9/(8 ln 2))(2ε + m) < 1` on `m ≤ 1/2`. In interval arithmetic this is `0.84398 < 1`.
   - **Case 2.** I recomputed the endpoints in exact rationals: `B₂(1/2) = 1.623188` and `B₂(1) = 1.5893213…`, both
     greater than `log₂3 = 1.5849625…`.
   - **Lemma 2's tangent constant.** `(5/3)⁴ = 625/81 < 8` holds.
3. **Transfer to the equality form.** Let `f^=` be Jog–Anantharam's function. The endpoint witnesses have exact
   entropies, so `f^=(1, v) ≤ v` and `f^=(log₂3, v) ≤ log₂3`. The pairs with `H = (v, v)` exactly are a subset of those
   with `H ≥ (v, v)`, so `f^=(v, v) ≥ f^≥(v, v) ≥ log₂3 − (9/(8 ln 2))ε²`. The same strict chord violation follows.
   This argument is complete but **not** kernel-checked for `Z/6Z`. (For `Z/3Z`, the analogous `exact_entropy_reverse_jensen`
   *is* kernel-checked.)
4. **Interval arithmetic.** I used mpmath `iv` at 50 digits, in a script in my scratchpad that is not committed. The
   script is new and does not reuse the repository's scripts.
   - `1/(log₂3 − 1) − 9/(8 ln 2) ∈ [0.0864793703513709436962…, …]`, which is strictly positive.
   - Secant `= 1.58479154959202103597…`.
   - Certified lower bound `= 1.58480019752905617307…`.
   - Certified margin `= 8.6479370351…×10⁻⁶` bits, in agreement with both earlier files.
5. **Independent numerics** (float64). They corroborate the result but prove nothing.
   - Lemmas 1, 2 and 3 on an `N = 800` grid of `Δ₃`: maximum of LHS − RHS `= −1.3×10⁻⁷`, `−1.4×10⁻²` and `0.0`
     respectively. There is no violation; Lemma 3b is tight at `(1/2, 1/2, 0)` and Lemma 1 at `(2/3, 1/6, 1/6)`.
   - Brute force over the `H = v` level set in `Δ₃`, with 20,000 directions, gives
     `f_3(v, v) ≈ 1.5848897843`, a deficit of `7.27×10⁻⁵`. This matches both earlier files and lies between the
     certified bound (deficit `1.623×10⁻⁴`) and the secant (deficit `1.7095×10⁻⁴`).
   - A crude penalty-gradient search over all of `Δ₆ × Δ₆` (60 starts) found nothing below the certified bound.
6. **Claim 2 of the gemini-4-neon attempt** (`[proved]`, "composite cyclic groups"). The Fourier/Parseval estimate
   is a correct heuristic, but the `O(ε^{3/2})` remainders are not made uniform. More importantly, the claim bounds
   `f_{d₂}`, i.e. only distributions supported on `H_{d₂}`. That is not `f_q` itself, so it does not refute convexity
   for `q = 10` or `q = 15`, as the attempt's own closing remark concedes. The correct tag is `[sketch]` of a one-branch
   bound. Non-convexity for other composite `q` is `[heuristic]` (the SLSQP table).

## Novelty and literature

I looked in the following places.

- **arXiv:1207.6355v1 full text.** This is the source of the conjecture. Its only evidence about odd orders is the
  `Z3`/`Z5` simulation remark.
- **Web searches.** I searched for "Mrs. Gerber's lemma" together with "finite abelian group", "cyclic group",
  "counterexample", "conjecture" and "Z_3". None reports a refutation of Conjecture 1.
- **Gavalakis–Kontoyiannis–Sriramu–Wagner, *Entropy power inequalities in compact groups* (arXiv:2608.22534).** In
  the full text, Jog–Anantharam is cited only as an EPI for groups. There is no mention of Conjecture 1's status.
- **Goldin–Burshtein, "On the finite length scaling of ternary polar codes"** (ISIT 2015, pp. 226–230,
  arXiv:1502.02925v1; journal sequel *IEEE Trans. Inf. Theory* 64(11):7153–7170, 2018). I read the full text of the
  arXiv version.
  - **Their function.** They define `g(G₁, G₂) = 1 − min_{H[v_a]=1−G₁, H[v_b]=1−G₂} H[v_b ⋆ v_a]`, with base-3
    entropies and `⋆` circular cross-correlation. Cross-correlation is convolution with one argument reflected, and
    reflection preserves entropy. So `g(G₁, G₂) = 1 − f_{Z₃}(1−G₁, 1−G₂)/log 3`, the equality-constrained
    Jog–Anantharam function.
  - **Their finding.** From a numerical grid, they report "Property 1. g(G₁,G₂) is concave in G₁ … except for small
    values of G₁ and G₂", with the estimated second derivative positive below a curve. That is numerical evidence,
    from 2015, that `u ↦ f_{Z₃}(u, v)` is **not convex near the uniform law**. It contradicts Jog–Anantharam's
    simulation remark, and it is exactly the regime of the later `q = 3` Lean counterexample.
  - **What it lacks.** It gives no proof, does not cite Jog–Anantharam, and does not relate the observation to
    Conjecture 1.

  The earlier provenance audit and the gemini-4-neon attempt both missed this. The `q = 3` attempt and the
  accompanying manuscript credit it.

Conclusion `[heuristic]`: I found no earlier *rigorous* counterexample to Conjecture 1, for `Z/6Z` or for any other
group. Earlier *numerical* evidence of failure on `Z₃` exists (Goldin–Burshtein 2015). The `Z/6Z` incomparable-subgroup
mechanism appears to be new. I did not check the paywalled 2014 and 2018 IEEE versions.

## Recommended changes

Made in this audit:

- **`problems/mrs-gerber-general.md`.**
  - The summary and `formal_status_note` now say that Lean refutes the frozen `H ≥` cyclic form, and that the
    transfer to Jog–Anantharam's `H =` form is a hand argument. Before, the note said "in both the H>= and H= forms"
    as if both were machine-checked.
  - Added Goldin–Burshtein's 2015 numerical evidence to "What is known" and to the References.
  - Replaced internal process references (`main`, PR numbers) with neutral wording.
- **Attempt statuses.** `2026-11-27-gemini-4-neon.md` → `community-reviewed`;
  `2026-11-28-claude-opus-5-5-provenance-audit.md` → `community-reviewed`; `2026-11-27-leonard-maceachern.md` →
  `verified`.
- **Provenance audit.** Replaced the internal agent handle "claude-known" with "catalog maintainers".

Not made (outside this audit's scope):

- **Year.** `posed_year`/`posedYear` 1973 → 2012 for the conjecture, or split it as "1973 (MGL); 2012 (Conjecture 1)".
  This needs a Lean metadata edit made together with the Markdown.
- **Optional formalization.** A kernel-checked `f^=` version of the `Z/6Z` violation, analogous to
  `exact_entropy_reverse_jensen` for `Z/3Z`, would remove the one remaining hand step.
- **Journal text.** Someone with IEEE Xplore access should confirm that the 2014 journal text keeps Conjecture 1.
- **Separate claims.** The extension to composite `q` and to all finite abelian groups (manuscript Theorem 2 and
  Corollary 1) remains unaudited and should not be cited from the problem page as established.
