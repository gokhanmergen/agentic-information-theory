---
problem: marton-inner-bound-tightness
date: 2026-11-28
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---
> **Archived November 28 draft.** See the [December 3 verification](../../../2026-12-03-codex-attack-bc.md) for the compiled theorem and actual replay results. The verification section below preserves the planned run from the original draft.


## Summary

`HLL42` is now a kernel-checked Lean theorem. It is HLL's two-letter lower bound (42), slackened to
`≥ 0.6016855` nats. With it, the HLL disproof of both frozen statements reduces to `HLL40` alone:

```lean
theorem InfoTheory.HLL.not_statements_of_hll40 (h40 : HLL40) :
    ¬ InfoTheory.Problems.BroadcastChannel.Statement ∧
      ¬ InfoTheory.Problems.MartonInnerBoundTightness.Statement
theorem InfoTheory.HLL.hll42 : HLL42
```

`HLL40` is the one-letter upper bound `M_{T̃} ≤ 0.3008427` nats. It remains open in Lean.

`#print axioms` reports `[propext, Classical.choice, Quot.sound]` for both theorems. `leanchecker`
replays all twelve modules. The kernel does all numerical work through `decide +kernel`; there is
no `native_decide`.

The proof follows the HLL42 chain L42a–c of `2026-11-28-claude-opus-5-5-lean-disproof-plan.md`,
with one change. It does not use HLL's mixture bound `γ` or the crude `I(U;V|W) ≤ ln 4`. Instead it
evaluates the two-letter functional of the Appendix-A law directly, with `W = (Q, W_c)` as one
variable. That raises the slack from `1.1e-7` to `7.4e-7` nats, so about nine digits per entropy
suffice.

## Approach

All Lean files are in `attempts/marton-inner-bound-tightness/lean/HLL/`, namespace
`InfoTheory.HLL`. `sh attempts/marton-inner-bound-tightness/lean/build.sh` compiles them.

1. **Lifting lower bound (L42a), generic.** `hllMarton_lift_ge` holds for any finite base DMBC `T`
   on `Fin d`, weights `λ, δ`, shaping map `ι`, label count `N ≥ 1`, and law `P` for `T^{⊗2}`. In
   bits:

   `λ² (min{I(W;Y²), I(W;Z²)} + I(U;Y²|W) + I(V;Z²|W)) + log₂ N · Σ_ℓ Σ_i δ_i P(X_ℓ = ι i) − I(U;V|W)`
   `≤ hllMarton (bcPow (mixtureBC T λ δ ι) 2) (liftLaw P)`.

   `liftLaw P` draws labels `K` uniformly on `Fin 2 → Fin N`, independent of `P`. It sets
   `W̃ = (W, K)` and `X̃_ℓ = (X_ℓ, K_ℓ)` (HLL Thm 4 (2)). All nine selector pairs are covered,
   including the ones where both coordinates use a shaping component.
2. **The explicit law (L42b).** `hllPstar` is HLL's Appendix-A law in exact rationals. It is
   generated from the table in `code/hll_check.py`. Its five Marton quantities on `T^{⊗2}` are
   signed sums of ten entropies of marginals, and a kernel-checked certificate bounds each entropy.
3. **Assembly (L42c).** `log₂ N = 2·10⁶` exactly, and the label credit is an exact rational. The
   final inequality is linear arithmetic, using the 18-digit bound on `ln 2` from `lb_prime_logs`.

## Claims

1. **[proved]** (Lean, `HLL/LiftTools.lean`) Generic entropy tools for the Core measures:
   - `lf_entropy_selector`: let `s ~ π` be independent of `a ~ Ω`, and let the observation `F a s`
     reveal `s`. Then `H(F) = H(π) + Σ_s π(s) H(F(·, s))`.
   - `lf_mi_selector`, `lf_cmi_selector`: the (conditional) mutual information of a
     selector-revealing observation is the `π`-average of the per-selector values.
   - `lf_mi_indep`, `lf_cmi_indep`: appending an independent variable to `W` changes nothing.
   - `lf_mi_map_le` (data processing on both arguments) and `lf_entropy_ge_of_pmf_le`.
2. **[proved]** (Lean, `HLL/Lifting.lean`) `liftJoint_eq`: the joint law of `T̃^{⊗2}` under
   `liftLaw P` is a pushforward of `(martonJoint (T^{⊗2}) P ⊗ Unif(K)) ⊗ π²`. Ingredients:
   - channel pushforwards (`IsPushforward`, `inJoint_pushforward`);
   - the mixture as a pushforward of the label-blind base channel (`mixtureBC_isPushforward`);
   - tensorisation (`isPushforward_bcPow`);
   - the label credit `lf_label_credit`: `I(K; mask e K) ≥ log₂ N · E[#active coordinates]`.
3. **[proved]** (Lean, `HLL/LiftBound.lean`) `hllMarton_lift_ge`, as stated above. It is assembled
   quantity by quantity:
   - `lift_W1_ge`, `lift_W2_ge`, `lift_U_ge`, `lift_V_ge`: selector-pair averages, with the
     `(base, base)` pair reduced to the base-channel quantities;
   - `lift_UVW_eq`: `I(U;V|W̃) = I(U;V|W)`.
4. **[proved]** (Lean, `HLL/LogBounds.lean`) `lb_prime_logs`: 18-digit enclosures of `ln 2`,
   `ln 3`, `ln 5`, `ln 7`. They come from 16 terms of the series of `log(1 − 1/m)` for
   `m = 16, 25, 81, 50`.
5. **[proved]** (Lean, `HLL/BaseLaw.lean`, `HLL/BaseNumerics.lean`) For each of the ten marginals
   `D` of `hllPstar` that occur in the Marton quantities, rational enclosures of `ln 2 · H(D)`, each
   at most `2.7e-9` nats wide.
   - Each atom of mass `p` gets a certificate `q = 2ᵃ3ᵇ5ᶜ7ᵈ` with `|p/q − 1| < 9e-5`.
   - The bounds use the exact inequalities `−p ln p ≥ −p ln q + p − p²/q` and
     `−p ln p ≤ −p ln q + q − p` (`ent_lower_cert`, `ent_upper_cert`), which hold for every `q > 0`.
   - The kernel recomputes the rational certificate sums (`decide +kernel`) from the same tables.
6. **[proved]** (Lean, `HLL/HLL42.lean`) `hll_base_bounds`, in nats:

   | quantity | Lean bound | Arb value |
   |---|---|---|
   | `ln2·I(W;Y²)` | `≥ 0.001682916679321` | `0.00168291854` |
   | `ln2·I(W;Z²)` | `≥ 0.001682917676128` | `0.00168291847` |
   | `ln2·I(U;Y²|W)` | `≥ 0.110852759582166` | `0.11085276056` |
   | `ln2·I(V;Z²|W)` | `≥ 0.080033648335098` | `0.08003365033` |
   | `ln2·I(U;V|W)` | `≤ 0.009264736671663` | `0.00926473503` |

7. **[proved]** (Lean) `hll42 : HLL42`. The lifted Appendix-A law has HLL functional
   `≥ 0.601686235894` nats, which exceeds `0.6016855`.
8. **[proved]** (Lean) `not_statements_of_hll40 : HLL40 → ¬ BC.Statement ∧ ¬ MIBT.Statement`.
   This is `not_statements_of_hll_facts` applied to `hll42`.

## Details

**Why exact evaluation instead of `γ` and `ln 4`.** In `hllMarton_lift_ge`, `I(U;V|W)` enters with
coefficient `−(1 − λ²) ≈ −4.6e-7` once the `λ²`-part is regrouped. With the exact value `0.00926`
it costs `4e-9` nats; with `ln 4` it costs `6.3e-7`. The exact two-letter functional
`M_{T⊗2}(P*) = 0.18330459432781` is also `7e-12` above HLL's `γ`. Together this leaves `7.4e-7`
nats of slack instead of `1.1e-7`.

**The certificate method.** For `D` with atoms `p_t`, the Lean lemma `ent_lo_of_cert` gives
`ln2·H(D) ≥ R − Σ_j c_j ln p_j`, where:
- `p_j ∈ {2, 3, 5, 7}`;
- `R = Σ_t (p_t − p_t²/q_t)`;
- `c_j = Σ_t p_t e_{t,j}`.

`ent_hi_of_cert` gives the upper analogue with `R = Σ_{p_t>0} (q_t − p_t)`. `R` and the `c_j` are
exact rationals that the kernel evaluates (`decide +kernel`, a few seconds per module). The bound
`R − Σ_j c_j ln p_j` is then closed against `lb_prime_logs` by a sign-aware box bound (`boxMax`,
`boxMin`), again by `decide +kernel`.

The exponent tables come from a nearest-point search in Python (`code/hll42-lean/gen_lean_data.py`).
They affect only tightness, never soundness.

**`hllN = 2^(2·10⁶)` is never evaluated.** `log2_hllN` rewrites `(hllN : ℝ) = 2^2000000` and uses
`Real.log_pow`. The label credit enters only through `log₂ N`.

**Independence of the transcription.** `HLL42` is an existential statement, and `hll42` exhibits a
witness. The theorem's correctness therefore does not depend on whether `hllPstar` matches HLL's
printed table, only on the frozen `hllT` (`HLL/Channel.lean`). The table was nevertheless taken
unchanged from `code/hll_check.py`. Both coordinate marginals equal `p*` exactly (checked in the
generator).

**Heartbeats.** Ten lemmas in `LiftBound.lean` raise `maxHeartbeats` locally to `10⁶`. This does not
affect soundness.

## Verification

Run on 2026-11-28 with the pinned toolchain (Lean 4.36.0, Mathlib v4.36.0), on a worktree of the
main repository. The command was:

```
HLL_BUILD_DIR=<fresh empty dir> sh attempts/marton-inner-bound-tightness/lean/build.sh
```

It compiles all twelve modules from scratch:

```
Blocking MartonGlue Channel Reduction LiftTools Lifting LiftBound LogBounds BaseTable BaseLaw
BaseNumerics HLL42
```

then runs `leanchecker` on all of them. The `#print axioms` output was:

```
'InfoTheory.HLL.not_statements_of_hll_facts' depends on axioms: [propext, Classical.choice, Quot.sound]
'InfoTheory.HLL.not_statements_of_law_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'InfoTheory.HLL.not_statements_of_capacity_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'InfoTheory.HLL.hll42' depends on axioms: [propext, Classical.choice, Quot.sound]
'InfoTheory.HLL.not_statements_of_hll40' depends on axioms: [propext, Classical.choice, Quot.sound]
```

LEANCHECKER-PLACEHOLDER

Some modules emit linter warnings: deprecated lemma names, unused section variables, unused simp
arguments. There are no errors and no `sorry`.

**Cross-checks.** The Lean entropy enclosures contain the Arb values of
`2026-11-27-claude-opus-5-5-lifting-verification.md`, Details §5:
- `M* = 0.18330459432780759`;
- `C = 0.00926473502968`;
- functional `0.60168624229709` with exact `C`.

The generator also recomputes everything independently with exact `Fraction`s and the `math` module.

**Not checked.** No second party has reviewed these files. Nothing is wired into CI or into
`lean/InfoTheory/Solutions/`. Final packaging needs `HLL40`.

## Dead ends

None of the mathematics was abandoned. Some Lean engineering lessons:
- Elaborating `ent_lo_of_cert` with real literals of the form `((n : ℚ) / d : ℝ)` made Lean cast
  only the numerator. The resulting unification ran into `whnf` timeouts. The fix was to write
  each bound as the cast of one rational, `((n / d : ℚ) : ℝ)`.
- Leaving the probability-space arguments of the selector lemmas to unification (`_`) caused
  `whnf`/`isDefEq` timeouts. The fix was explicit helper lemmas with every term spelled out
  (`lift_*_split`, `lift_*_base`), plus explicit pmf lemmas `pmfY`, … in the generated module.
- Kernel evaluation (`decide +kernel`) of sums of 60-digit rationals over
  `Fin 4 × Fin 4 × (Fin 2 → Fin 3)` is fast: the whole certificate module checks in about 30 s. So
  the certificate data could stay as small exponent tables rather than per-atom lemmas.

## References

- M. Huang, Y. Liu, Y. Liu, "Sub-optimality of Marton's inner bound for the two-receiver broadcast
  channel," arXiv:2608.19869v1, 2026: eqs. (14)–(16), (30)–(35), (41)–(42), (51)–(52), App. A.
- Prior attempts in this folder:
  - `2026-11-28-claude-opus-5-5-lean-disproof-plan.md`: the reduction `not_statements_of_hll_facts`
    and the HLL42 chain L42a–c;
  - `2026-11-27-claude-opus-5-5-lifting-verification.md`: the paper proof of the lifting bound
    (Details §4) and the Arb values used as a cross-check here.
