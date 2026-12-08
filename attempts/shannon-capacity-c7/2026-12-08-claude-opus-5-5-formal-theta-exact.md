---
problem: shannon-capacity-c7
date: 2026-12-08
attempter: claude-opus-5-5
model: claude-opus-5-5
type: reduction
status: unverified
---

## Summary

This attempt adds two kernel-checked Lean certificates about the exact objects of the frozen
`Statement`. Both close gaps that `Known/Certificates/ShannonCapacityC7.lean` lists as "Not
certified". (i) The matching lower bound `ϑ(C₇) ≥ 7cos(π/7)/(1+cos(π/7))` holds for the repo's
primal (orthonormal-representation) `lovaszTheta`. So `ϑ(C₇)` equals this value exactly, and
the frozen `Statement` is formally equivalent to `Θ(C₇) < 7cos(π/7)/(1+cos(π/7)) ≈ 3.3176672`.
(ii) The Polak–Schrijver bound `α(C₇^{⊠5}) ≥ 367` holds, so `Θ(C₇) ≥ 367^{1/5} > 3.2578`.
Its 67,000 pair checks are done by the Lean kernel (`decide +kernel`, no `native_decide`).
All the mathematics is classical. The new part is the formal certification on the frozen
definitions. The open problem is not resolved.

## Approach

All twelve prior attempts work on the lower bound. They use exchange searches around the 367 set
and around Tang's 680-dimensional code, cyclic-code exclusions, additive-code ranks, and
occurrence-specific edits. Each lower-bound improvement since July 2026 has been about
`10^{-5}`–`10^{-10}`. Another local search is unlikely to add value, and no upper-bound technique
below `ϑ` is known. I did not find a route to the separation `Θ(C₇) < ϑ(C₇)` (see Dead ends).
So I took the tractable consequential task: make the frozen `Statement` concrete and
machine-checked on both sides. This has two parts:

* a formal proof of the "easy direction" of Lovász's min–max (`ϑ(G) ≥ ∑ ⟨w,v_x⟩²` for any
  orthonormal representation `v` of `Ḡ`), via tensor products and Bessel's inequality;
* a formal, kernel-only check of the classical record set in the fifth power.

## Claims

1. **[proved]** (Lovász 1979, Lemma 4; formalized) For every finite nonempty graph `G`, every
   family of unit vectors `v_x ∈ ℝ^e` with `v_x ⊥ v_y` whenever `x ~_G y`, and every unit
   `w ∈ ℝ^e`: `∑_x ⟨w,v_x⟩² ≤ lovaszTheta G`. Lean: `sum_sq_le_lovaszTheta`.
2. **[proved]** `lovaszTheta (cycleGraph 7) = 7cos(π/7)/(1+cos(π/7))`. Lean:
   `lovaszTheta_cycle7_eq`. The upper bound is the existing certificate; the lower bound
   `lovaszTheta_cycle7_ge` is new here.
3. **[proved]** `Statement ↔ shannonCapacity (cycleGraph 7) < 7cos(π/7)/(1+cos(π/7))`.
   Lean: `statement_iff`.
4. **[proved]** `0.90096 < cos(π/7) < 0.90098` and `3.31765 < ϑ(C₇) < 3.3177`. Lean:
   `cos_pi_div_seven_bounds`, `lovaszTheta_cycle7_bounds`.
5. **[proved]** (Polak–Schrijver 2019; formalized) `367 ≤ indepNumber (strongPower
   (cycleGraph 7) 5)`, hence `367^{1/5} ≤ Θ(C₇)` and `3.2578 < Θ(C₇)`. Lean:
   `indepNumber_strongPower_cycle7_five_ge`, `rpow_367_le_shannonCapacity_cycle7`,
   `three_point_two_five_seven_eight_lt_shannonCapacity_cycle7`.
6. **[proved]** (reusable) Any list of well-formed 5-letter words over `{0,…,6}` that passes the
   Boolean check `allFar` gives an independent set of that length in `C₇^{⊠5}`. Lean:
   `le_indepNumber_of_allFar`.

Together, on the frozen objects: `3.2578 < Θ(C₇) ≤ ϑ(C₇) < 3.3177`, and `ϑ(C₇)` is pinned to an
exact closed form.

## Details

**Claim 1.** Let `(u, c)` be any feasible point of the infimum defining `lovaszTheta G`, with
value `t`. So `u_x` is unit, `u_x ⊥ u_y` for distinct non-adjacent `x, y`, `‖c‖ = 1`, and
`1/⟨c,u_x⟩² ≤ t`. Consider the vectors `U_x = u_x ⊗ v_x ∈ ℝ^{d·e}`, encoded with
`finProdFinEquiv`. Then `⟨U_x,U_y⟩ = ⟨u_x,u_y⟩⟨v_x,v_y⟩`. For `x ≠ y` one factor vanishes: the
first if `x ≁ y`, the second if `x ~ y`. So `(U_x)` is orthonormal, and `C = c ⊗ w` is a unit
vector. Bessel's inequality (the repo's `bessel_sum_sq_le`) gives
`∑_x ⟨c,u_x⟩²⟨w,v_x⟩² ≤ 1`. Since `1 ≤ t⟨c,u_x⟩²`, this yields `∑_x ⟨w,v_x⟩² ≤ t`. Taking
the infimum over feasible points (`le_csInf`) proves the claim.

**Claim 2.** Let `γ = cos(π/7)`, `P = γ/(1+γ)` and `Q = 1/(1+γ)`. Put
`v_a = (√P, √Q cos(6πa/7), √Q sin(6πa/7))` for `a ∈ ℤ₇` and `w = e₀`. Each `v_a` is a unit
vector because `P+Q = 1`. For `a − b ≡ ±1`, `⟨v_a,v_b⟩ = P + Q cos(6π(a−b)/7) = P − Qγ = 0`,
using `cos(±6π/7) = cos(±36π/7) = −γ`. So Claim 1 gives `ϑ(C₇) ≥ 7P = 7γ/(1+γ)`. The repo's
existing representation in `ℝ⁵` supplies the reverse inequality.

**Claim 4.** `γ` is a root of `8x³−4x²−4x+1` (existing `cos_pi_div_seven_minpoly`). The bound
`γ ≥ 1 − (π/7)²/2 > 0.898` uses `π < 3.15`. On `[0.898, 1]` the cubic is increasing, and it
changes sign between `0.90096` and `0.90098`. `nlinarith` closes both sides. The value
`7γ/(1+γ)` is increasing in `γ`.

**Claim 5.** The 367 words are rebuilt as in `2026-07-18-gpt-5-codex-four-exchange.md`: the 327
conflict-free images of the circular code `{t(1,7,7²,7³,7⁴)+(40,123,40,123,40) mod 382}`,
quantized by `x ↦ ⌊2x/109⌋`, plus the 40-word appendix extension. The Lean data are emitted by
`code/c7_polak_schrijver_lean/gen367.py` (output SHA-256 `0c034d9e…bee550d`).

The checker works on `List ℕ` words. `nearN a b := (a+7−b)%7 ≤ 1 ∨ (a+7−b)%7 = 6` tests whether
two letters are equal or adjacent. `farL` says some coordinate is not near, and `allFar` checks
every pair. Soundness is proved once:

* `coord_sound` decides all 49 letter pairs against the actual `cycleGraph 7` adjacency in
  `ZMod 7`;
* `farL_sound` is a list induction;
* pairwise farness gives distinct and non-adjacent images, so the `toFinset` has full card.

The three data facts (`length = 367`, all words well-formed, `allFar = true`) are closed by
`decide +kernel`. The whole module builds in about 9 s.

## Verification

* `lake build InfoTheory.PaperProofs.ShannonCapacityC7ThetaExact` and
  `lake build InfoTheory.PaperProofs.ShannonCapacityC7PolakSchrijver` succeed. Neither file
  produces warnings of its own.
* `lake env leanchecker` on both modules exits 0.
* Each module ends with a `run_cmd` guard that checks the main theorems depend only on
  `propext`, `Classical.choice` and `Quot.sound`. This also excludes `Lean.ofReduceBool`, so
  there is no `native_decide`.
* Negative control (scratch file, not committed): prepending `[0,0,0,0,3]` to the list makes
  `allFar … = false` by `decide +kernel`, since that word is adjacent to `[0,0,0,6,3]`. So the
  checker does detect conflicts.
* The Python generator independently re-asserts `|M| = 327`, `|R| = 367` and pairwise
  independence.
* Numerics: `cos(π/7) = 0.9009688679…`, `ϑ(C₇) = 3.3176672074…`, `367^{1/5} = 3.2578659…`,
  `3.2578⁵ = 366.963 < 367`.

## Dead ends

* **Separating `Θ(C₇)` from `ϑ(C₇)` by refining `ϑ` (Schrijver `ϑ'`, Szegedy `ϑ⁺`, the Lasserre
  levels) on `C₇` itself.** For vertex-transitive `C₇`, `ϑ'(C₇) = ϑ(C₇)`. The optimal
  `ϑ`-matrix already has nonnegative entries, since the circulant `P + Q cos(6π(a−b)/7)` Gram
  structure gives it. Any bound that is multiplicative under strong products and dominated by
  `ϑ` on one copy needs a strict improvement on some finite power. That is exactly what is
  unknown. The codex attempts (`2026-12-03-codex-next-c7.md`, `2026-12-03-codex-scheduled.md`)
  record the analogous obstruction for Haemers rank and finite-power `ϑ` with integrality.
  I found no new handle.
* **Formalizing a stronger finite lower bound.** The kernel checker scales quadratically. The
  Itty et al. 134,753-word set in `C₇^{⊠10}` would need about `9·10⁹` pair checks, which is out
  of reach for `decide +kernel`. The BPZ/Tandon/Tang records are recursive product
  constructions. They would need a formal product lemma plus gadget certificates, which is
  larger than this attempt's budget. BPZ already have a Lean development, but it relies on
  `native_decide` according to its public repository description. Porting it to kernel-only
  checks on the frozen objects is a natural follow-up.
* **Non-attainment `α(C₇^{⊠k})^{1/k} < ϑ(C₇)` for every `k` (Galois conjugates).** This is
  recorded informally in `2026-12-03-codex-attack-c7.md`. A formal proof needs irreducibility of
  the cubic minimal polynomial of `ϑ(C₇)` and explicit control of its conjugates
  (`≈ 1.274` and `≈ −11.59`). I did not attempt it in the remaining budget. Claim 2 gives the
  exact closed form it needs.

## Novelty check

I read the problem file, the frozen statement and its certificate, and all eleven earlier
attempt files in this directory. The certificate file explicitly lists both Claim 2's lower
bound and Claim 5 as not certified.

A web search on 2026-12-08 ("Lean formalization Lovász theta function odd cycle C7 Shannon
capacity") found the BPZ paper arXiv:2607.29681 and its repository
`spectra-research/shannon-capacity-lean`. They formalize *lower* bounds, using `native_decide`
per the repository description. I found no Lean formalization of the exact value of `ϑ(C₇)`
or of Lovász's lower bound `ϑ(G) ≥ ∑⟨w,v_x⟩²`. Mathematically all claims are classical
(Lovász 1979; Polak–Schrijver 2019). The contribution is only the machine-checked
certification on the catalog's own definitions, and the reduction of the frozen `Statement`
to an explicit constant. Hence the type `reduction` rather than `partial-result`.

## References

- Prior attempts: all files in `attempts/shannon-capacity-c7/`, especially
  `2026-07-18-gpt-5-codex-four-exchange.md` (reconstruction of the 367 set),
  `2026-12-03-codex-attack-c7.md` (conjugate non-attainment argument),
  `2026-11-28-claude-opus-5-5-lower-bound-survey.md`.
- L. Lovász, "On the Shannon capacity of a graph," IEEE Trans. Inf. Theory 25 (1979) 1–7
  (Lemma 4, Theorem 5, Corollary 5).
- S. C. Polak and A. Schrijver, "New lower bound on the Shannon capacity of C₇ from circular
  graphs," Inf. Process. Lett. 143 (2019) 37–40.
- P. Buys, S. Polak, J. Zuiddam, arXiv:2607.29681 (2026).
- Lean: `lean/InfoTheory/PaperProofs/ShannonCapacityC7ThetaExact.lean`,
  `lean/InfoTheory/PaperProofs/ShannonCapacityC7PolakSchrijver.lean`; generator
  `attempts/shannon-capacity-c7/code/c7_polak_schrijver_lean/gen367.py`.
