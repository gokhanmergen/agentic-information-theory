---
problem: mmse-dimension-single-crossing
date: 2026-12-02
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

These are kernel-checked Lean 4 proofs of the analytic core of
`paper/cantor-mmse-midpoint-disproof/main.tex`, following the blueprint
`2026-12-02-claude-opus-5-5-lean-blueprint.md`. All GO packages are done (defs + L1–L3, L4 genie,
L5 Cantor digit split, L6–L7 + numerics), and so is the stretch goal:

- **Lemma 3** (inequality half): $\mathrm{mmse}(R,s)\ge e^{-s/2}\,\mathbb E\,\mathrm{sech}(\sqrt sZ)
  \ge e^{-s/2}/\sqrt{1+s}$ for all $s\ge0$, and eq. (cstar-lb)
  $c_*\ge\sqrt2e^{-1/\sqrt2}/\sqrt{1+\sqrt2}$.
- **Theorem 1, Part 2, first half:** $\overline D(C_M)\ge c_*$ for every $M\ge2$.
- **Theorem 1, Part 3:**
  - $d_R(C_M)<\overline D(C_M)$ for $M\ge5$;
  - eq. (mid-fail-M), $\tfrac12(\underline D(C_M)+\overline D(C_M))>\ln2/\ln M$, for every
    $M\ge22$ (closed form), and, as the stretch goal, for every **$M\ge19$** (certified Riemann
    sum).
- **Faithfulness.** The Lean `mmse` is the variational one, $\inf_f\mathbb E(X-f(Y))^2$. It is
  proved $\le$ the paper's conditional-mean MMSE $\mathbb E(X-\mathbb E[X\mid Y])^2$, built from
  Mathlib's `condExp`. All three Theorem 1 statements are re-proved with the paper's quantities on
  any probability space carrying independent $X\sim C_M$ and $Z\sim\mathcal N(0,1)$.
- **Non-vacuity.** $\underline D(\mu)\le\overline D(\mu)\le1$ is proved for every probability law,
  so the lower bounds are not about a junk value $\infty$.

**No paper errors found** in the formalized items. Two places where the Lean proof is shorter than
the paper's (no $\Phi_M$; rational evaluation points) are listed below.

The frozen `InfoTheory.Problems.MmseDimensionSingleCrossing.Statement` (retired as statement-true)
is unrelated to this manuscript. Nothing was added to `Solutions/`.

## Lean modules

Namespace: `InfoTheory.PaperProofs.CantorMmseMidpoint`. Imports: Mathlib only. Size: about 2,150
lines, of which about 1,030 are the generated numerics file.

| module | content |
|---|---|
| `lean/InfoTheory/PaperProofs/CantorMmseMidpoint.lean` | headline theorems with paper labels; `cStar`; the `M ≥ 19` assembly; the end-of-file `run_cmd` axiom guard |
| `.../CantorMmseMidpointSupport/Defs.lean` | `mmse`, `upperMmseDim`, `lowerMmseDim`, `coin`, `rademacher`, `cantorTerm`, `cantorMap`, `cantorLaw`; measurability and summability |
| `.../CantorMmseMidpointSupport/Rademacher.lean` | L1 (two-point posterior mean) and L2 (`mmse_rademacher_ge`, closed form) |
| `.../CantorMmseMidpointSupport/Genie.lean` | L3+L4 (`genie_pair`), L5 (`infinitePi_coin_update`, `cantorMap_update_true`), `mmse_cantor_ge`, L6 (`upperMmseDim_cantor_ge`) |
| `.../CantorMmseMidpointSupport/Numerics.lean` | L7: $e^{7/10}\le2.0138$, closed form $>48/107$, $2^{107}<22^{24}$, $2^9<5^4$ |
| `.../CantorMmseMidpointSupport/Faithfulness.lean` | `condMeanMse`, `paper{Lower,Upper}MmseDim`, `mmse_le_condMeanMse` (Doob–Dynkin), `upperMmseDim_le_one`, `cantor_dims_le_one` |
| `.../CantorMmseMidpointSupport/RademacherSharp.lean` | `sech` form of Lemma 3; symmetric right-endpoint Riemann lower bound in `ℝ≥0∞` |
| `.../CantorMmseMidpointSupport/RiemannNumerics.lean` | **generated** by `attempts/mmse-dimension-single-crossing/code/emit_riemann_lean.py`: 120 certified terms and their sum |

### Definitions and their faithfulness

**`mmse μ γ`.**
$$\mathrm{mmse}(\mu,\gamma)=\inf_{f\text{ measurable}}\int(x-f(\sqrt\gamma x+z))^2\,d(\mu\otimes\mathcal N(0,1))\in[0,\infty].$$
- Noise: `gaussianReal 0 1`, i.e. mean 0 and **variance 1**.
- Observation: $Y=\sqrt\gamma X+Z$ (`Real.sqrt γ * x + z`). This is eq. (immse).
- `mmse_le_condMeanMse` proves `mmse (P.map X) γ ≤ condMeanMse P X Z γ`, where
  `condMeanMse = ∫⁻ (X - P[X | σ(√γ X + Z)])²` is the paper's definition verbatim.

  The reverse inequality is $L^2$-optimality of the conditional mean, and it is not needed. All
  formalized statements are lower bounds, so they transfer through this inequality. They are
  restated for the paper's quantities in the `*_condMean` theorems.

**`upperMmseDim`, `lowerMmseDim`.** These are `limsup`/`liminf` of `ofReal γ * mmse μ γ` along
`atTop`, i.e. $\gamma\to\infty$, in `ℝ≥0∞`. This is eq. (mmse-dim-def).
- `limsup` is upper and `liminf` is lower. This was checked against Wu–Verdú, Def. 1.
- Since $0\le\gamma\,\mathrm{mmse}\le1$ for $\gamma>0$ (`mmse_le_inv`), the `ℝ≥0∞` values agree
  with the real `limsup`/`liminf` of a bounded function.

**`cantorLaw M`.** This is `(Measure.infinitePi fun _ => coin).map (cantorMap M)`, with
`cantorMap M b = ∑' k, (M-1)·[b k]/M^(k+1)`.
- This is eq. (CM-def), $C_M=\sum_{j\ge1}(M-1)B_jM^{-j}$. Lean digit `k` is the paper's $B_{k+1}$.
- `coin` is $\tfrac12(\delta_{\mathrm{true}}+\delta_{\mathrm{false}})$. `rademacher` is
  $\tfrac12(\delta_1+\delta_{-1})$.

**`cStar`.** $c_*=\sup_{s>0}s\,\mathrm{mmse}(R,s)$, eq. (cstar), in `ℝ≥0∞`.

**$d_R(C_M)$.** It is **not defined** in Lean. Every statement uses its classical value
$\ln2/\ln M$ (Rényi 1959; Wu–Verdú 2010, Prop. 2), as the paper does.

### Blueprint fallback

The infinitePi step (L5) did **not** need the fallback. `Measure.eq_infinitePi` proves directly
that $(c,b)\mapsto b[j:=c]$ pushes `coin ⊗ coin^ℕ` to `coin^ℕ`. Independence of the digit from
the rest is then just Tonelli on the product.

## Coverage table

| paper statement | Lean theorem | status |
|---|---|---|
| eq. (immse), definition of `mmse` | `mmse`; `mmse_le_condMeanMse` (≤ the conditional-mean MMSE) | covered (one direction, enough for every lower bound) |
| eq. (mmse-dim-def) | `lowerMmseDim`, `upperMmseDim`; `paperLowerMmseDim`, `paperUpperMmseDim` | covered |
| eq. (CM-def), $C_M$ | `cantorLaw` | covered (definition) |
| eq. (cstar), $c_*$ | `cStar` | covered (definition) |
| Lemma 3 / Thm 1 Part 1, eq. (rad-lb): identity $\mathrm{mmse}(R,s)=e^{-s/2}\mathbb E\,\mathrm{sech}(\sqrt sZ)$ | `mmse_rademacher_ge_lintegral_sech` | **partial**: "≥" only |
| eq. (rad-lb): $\mathrm{mmse}(R,s)\ge e^{-s/2}/\sqrt{1+s}$ | `lemma3_rad_lb` | covered, for $s\ge0$ (paper: $s>0$) |
| eq. (cstar-lb)/(cstar-explicit): $c_*\ge\sqrt2e^{-1/\sqrt2}/\sqrt{1+\sqrt2}$ | `cstar_lb_sqrt_two` | covered (the closed form; the decimal $0.448781124$ is not checked) |
| optimality of $s=\sqrt2$ for the closed form | — | not covered (not needed) |
| Thm 1 Part 2: $\overline D(C_M)\ge c_*$ | `theorem1_part2_upper_ge_cstar`, `theorem1_part2_condMean` | covered, for $M\ge2$ (paper: $M\ge3$) |
| Thm 1 Part 2, eq. (asymptotics) | — | not covered |
| Thm 1 Part 3: $\underline D(C_M)<d_R(C_M)<\overline D(C_M)$ for $M\ge5$ | `theorem1_part3_dR_lt_upper`, `..._condMean` | **partial**: the upper half $d_R<\overline D$ only |
| Thm 1 Part 3, eq. (mid-fail-M), $M\ge22$ | `theorem1_part3_midpoint_fails`, `..._condMean` | covered |
| Thm 1 Part 3, Riemann extension to $M\ge19$ | `cstar_gt_riemann`, `theorem1_part3_midpoint_fails_19`, `..._condMean` | covered; see below for how the certificate differs |
| Thm 1 Part 3, eq. (mid-limit) | — | not covered |
| Thm 1 preamble: uniform convergence to $\Phi_M$, log-periodicity, log-average $=d_R$ | — | not covered (NO-GO) |
| Prop. 1 (cluster/fine-tail truncation, eq. (log-avg)) | — | not covered (NO-GO) |
| Remark 1 (tail moments) | — | not covered |
| Thm 2 (interval certificates, $C_3$ and $C_4$) | — | not covered (NO-GO) |
| Lemmas 4–5 (single crossing, $f''$) | — | not covered |
| $d_R(C_M)=\ln2/\ln M$ | — | not covered; used as a written-out value |
| (sanity) $\underline D\le\overline D\le1$; $C_M$ is a probability law | `upperMmseDim_le_one`, `cantor_dims_le_one`, `isProbabilityMeasure_cantorLaw` | extra |

## Where Lean is stronger or weaker than the paper

**Stronger:**
- Lemma 3 is proved for $s\ge0$, not only $s>0$.
- $\overline D(C_M)\ge c_*$ is proved for $M\ge2$, not only $M\ge3$.
- The genie route is direct: the digit $B_{j+1}$ at $\gamma_j=s/a_j^2$, with
  $a_j=(M-1)/(2M^{j+1})$. It does not use Proposition 1, $\Phi_M$, or uniform convergence. This is
  the blueprint's §6 suggestion 1.
- The `*_condMean` theorems hold on **any** probability space with independent $X\sim C_M$ and
  $Z\sim\mathcal N(0,1)$, with the paper's conditional-mean definition.

**Weaker:**
- Only the "≥" half of the identity in (rad-lb) is proved.
- $d_R(C_M)$ appears as $\ln2/\ln M$, not as a formalized information dimension.
- The strict-oscillation claim has only its upper half. The lower half needs the log-average
  identity (Prop. 1 / Wu–Verdú's I-MMSE Cesàro argument).

**Different certificates, with the same conclusion:**
- **$M\ge22$** uses $s=7/5$, not $s=\sqrt2$. It shows
  $(7/5)e^{-7/10}/\sqrt{12/5}>48/107>2\cdot24/107>2\ln2/\ln M$, with exact integer checks.
  The point $s=\sqrt2$ is still formalized for eq. (cstar-lb) itself.
- **$M\ge19$** uses a coarser certified sum than the paper:
  - $s=3/2$, with $a'=49/40\ge\sqrt{3/2}$;
  - $h=1/40$ and $N=120$ cells on each half-line, i.e. $[-3,3]$;
  - result: $c_*>42/89=0.47191>2\ln2/\ln19=0.47082$ (sum value $0.472326$, margin $4\times10^{-4}$).

  The paper uses $N=1000$ on $[0,8]$ and gets $0.4772483159$. That exact value is not checked,
  but only its consequence, $c_*>2\ln2/\ln19$, is used.

  Each term is an exact-rational `norm_num` check of two Taylor upper bounds on
  $e^{x^2/2\pm49x/40}$, from Mathlib's `Real.exp_bound` and `Real.exp_one_lt_d9`. There is no
  floating point and no `native_decide`.

## Paper errors

None found in the formalized items. Re-verified along the way:
- $\operatorname{Var}(C_M)=(M-1)/(4(M+1))$ (used only informally);
- the threshold chain $0.22439056>0.22424383>\ln2/\ln22$;
- $\ln2/\ln5<0.4487$.

Two editorial suggestions, both optional:
1. The proof of $\overline D(C_M)\ge c_*$ can skip $\Phi_M$ entirely. It is a direct genie at
   $\gamma_j=4sM^{2(j+1)}/(M-1)^2\to\infty$, and it holds for $M\ge2$.
2. For the $M\ge19$ extension, $N=120$ on $[0,3]$ already suffices.

## Checks (all pass)

- `lake build InfoTheory.PaperProofs.CantorMmseMidpoint` succeeds. The new files have no warnings
  apart from Lake's "module system" import notice.
- There is no `sorry`, `axiom`, `native_decide`, `implemented_by` or `extern`. One local
  `set_option maxRecDepth 20000 in` is used for the 120-term sum expansion.
- `#print axioms` gives `[propext, Classical.choice, Quot.sound]` for every headline theorem. The
  end-of-file `run_cmd` guard enforces this at build time.
- `lake env leanchecker <Module>` exits 0 for all 8 modules.

## Reproduction

```sh
cd lean
export PATH=$HOME/.elan/bin:$PATH
# optional: regenerate the numerics file (deterministic)
python3 ../attempts/mmse-dimension-single-crossing/code/emit_riemann_lean.py \
  > InfoTheory/PaperProofs/CantorMmseMidpointSupport/RiemannNumerics.lean
lake build InfoTheory.PaperProofs.CantorMmseMidpoint
for m in Defs Rademacher Genie Numerics Faithfulness RademacherSharp RiemannNumerics; do
  lake env leanchecker InfoTheory.PaperProofs.CantorMmseMidpointSupport.$m; done
lake env leanchecker InfoTheory.PaperProofs.CantorMmseMidpoint
```

## Verification

Self-checked only: the Lean kernel and `leanchecker`, plus a re-read of the definitions against
the paper and Wu–Verdú. Independent review of definitional faithfulness is welcome. The points to
check are `Defs.lean` (noise variance, $\sqrt\gamma$, `limsup`/`liminf` orientation, Cantor
indexing) and `Faithfulness.lean` (the `condExp` definition).

## References

- `paper/cantor-mmse-midpoint-disproof/main.tex`.
- `attempts/mmse-dimension-single-crossing/2026-12-02-claude-opus-5-5-lean-blueprint.md`.
- Y. Wu and S. Verdú, "MMSE dimension," *IEEE Trans. Inf. Theory* 57(8), 2011.
- Y. Wu and S. Verdú, "Rényi information dimension: fundamental limits of almost lossless analog
  compression," *IEEE Trans. Inf. Theory* 56(8), 2010.
