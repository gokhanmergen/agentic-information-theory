---
problem: mmse-dimension-single-crossing
date: 2026-12-02
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

This is a formalization blueprint for `paper/cantor-mmse-midpoint-disproof/main.tex`. No Lean was
run.

**Relation to the frozen statement: none.**
- `InfoTheory.Problems.MmseDimensionSingleCrossing.Statement` (Problems/MmseDimensionSingleCrossing.lean:53)
  is the matrix-SNR single-crossing implication for finite-support vector inputs.
- Commit `dca027b` retired it as **statement-true**. It is Reeves–Pfister–Dytso (ISIT 2018),
  Lemma 5 / Thm 2.
- The paper deleted its old matrix-SNR section in REVIEW round 2. Its theorems now concern only the
  Wu–Verdú Cantor midpoint conjecture.

So no paper theorem gives `proof` or `disproof` of the frozen `Statement`. A formalization must be
**standalone**, with new definitions: scalar MMSE of a general law, MMSE dimensions, and the
M-ary Cantor law. It belongs in `attempts/mmse-dimension-single-crossing/lean/` with a `build.sh`.
It does not belong in `Solutions/`. It does not belong in `Known/` either, which holds textbook
facts about Core definitions, and Core has no scalar MMSE.

**Verdict.**
- **GO** (one focused session, about 1,000–1,500 lines): Theorem 1, the midpoint-failure part
  for **M ≥ 22**.
  - The core fact: $\overline D(C_M)\ge s\,\mathrm{mmse}(R,s)$ at $s=7/5$.
  - It needs only a genie lower bound and the closed-form Rademacher bound. It does **not** need
    the log-periodic limit $\Phi_M$, uniform convergence, or $d_R$.
- **Stretch:** M ≥ 19, via a 200-term Riemann sum (rational brackets, generated file, about
  +500 lines).
- **NO-GO:**
  - Theorem 2 (M = 3 and M = 4 interval certificates: 736 cells, 512-atom mixtures, $C^2$
    quadrature);
  - Proposition 1's log-average identity (needs Wu–Verdú's high-SNR I-MMSE theorem);
  - the $d_R(C_M)$ identification, which is optional (§2 T4).
- **Hardest step:** the measure-theoretic genie, i.e. splitting `Measure.infinitePi` into one
  Bernoulli coordinate and an independent rest. It is about 300–500 lines.
- **Paper errors: none found.** Re-derived:
  - Lemma 3;
  - Proposition 1 parts 1–2;
  - the $\overline D\ge c_*$ genie;
  - the M ≥ 22 and M ≥ 19 thresholds.

  One suggestion: the rational point $s=7/5$ suffices for M ≥ 22, and avoids $\sqrt2$.

## 1. Paper theorems, and which to formalize

| item | content | formalize? |
|---|---|---|
| Thm 1, Part 1 / Lemma 3 | $\mathrm{mmse}(R,s)=e^{-s/2}\mathbb E\,\mathrm{sech}(\sqrt sZ)\ge e^{-s/2}/\sqrt{1+s}$ | **YES** (lower bound only) |
| Thm 1, Part 2 | $\overline D(C_M)\ge c_*$ for all $M$; asymptotics $O(\ln M/M^2)$, $O((\ln M)^3/M^2)$ | first half **YES**; asymptotics NO |
| Thm 1, Part 3 | non-existence for M ≥ 5; **midpoint fails for M ≥ 22** (closed form) and M ≥ 19 (Riemann) | M ≥ 22 **YES**; M ≥ 19 stretch; non-existence NO (needs the log-average identity) |
| Prop. 1 | cluster/fine-tail truncation; $\Phi_M$ log-periodic; average $= d_R$ | NO (needs I-MMSE, Cesàro) |
| Thm 2 | certified $C_3$ bounds; $\overline D(C_4)\ge0.5363>1/2$ | NO (huge certified numerics) |
| Lemmas 4–5 | scalar single-crossing interval bound; $f''$ formula | NO |

## 2. Faithful Lean statements (new local definitions)

The repo has `postMean` and `mmseMatrix` (Problems/MmseDimensionSingleCrossing.lean:33, :40). They
cover finite-support vector inputs only: `P : ProbDist (Fin k)`, atoms `xs`. The Cantor law has
continuum support, so new definitions are needed.

**Recommended definition: the variational one.** It is standard and equivalent to
$\mathbb E(X-\mathbb E[X|Y])^2$, and makes every lower bound pointwise and integrability-free.

```lean
open MeasureTheory ProbabilityTheory ENNReal

/-- `mmse(μ, γ) = inf_f E[(X - f(√γ X + Z))²]`, `X ~ μ`, `Z ~ N(0,1)` independent, in `ℝ≥0∞`. -/
noncomputable def mmse (μ : Measure ℝ) (γ : ℝ) : ℝ≥0∞ :=
  ⨅ (f : ℝ → ℝ) (_ : Measurable f),
    ∫⁻ p : ℝ × ℝ, ENNReal.ofReal ((p.1 - f (Real.sqrt γ * p.1 + p.2)) ^ 2)
      ∂(μ.prod (gaussianReal 0 1))

noncomputable def upperMmseDim (μ : Measure ℝ) : ℝ≥0∞ :=
  Filter.limsup (fun γ : ℝ => ENNReal.ofReal γ * mmse μ γ) Filter.atTop
noncomputable def lowerMmseDim (μ : Measure ℝ) : ℝ≥0∞ :=
  Filter.liminf (fun γ : ℝ => ENNReal.ofReal γ * mmse μ γ) Filter.atTop

/-- Fair-coin law on `Bool`. -/
noncomputable def coin : Measure Bool := (1/2 : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)

/-- `C_M = ∑_{j≥0} (M-1) B_j M^{-(j+1)}`, the symmetric M-ary Cantor law. -/
noncomputable def cantorMap (M : ℕ) (b : ℕ → Bool) : ℝ :=
  (∑' j : ℕ, ENNReal.ofReal ((M - 1 : ℝ) * (if b j then 1 else 0) / (M : ℝ) ^ (j + 1))).toReal
noncomputable def cantorLaw (M : ℕ) : Measure ℝ :=
  (Measure.infinitePi (fun _ : ℕ => coin)).map (cantorMap M)

/-- Rademacher law. -/
noncomputable def rademacher : Measure ℝ := (1/2 : ℝ≥0∞) • (Measure.dirac 1 + Measure.dirac (-1))
```

Why `ℝ≥0∞` and `limsup` in `ℝ≥0∞`:
- `ℝ≥0∞` is a complete lattice, so `limsup`/`liminf` need no boundedness hypotheses and have no
  junk values;
- the MMSE integrand needs no integrability proof.

Faithfulness to Wu–Verdú:
- `mmse` equals $\mathbb E[(X-\mathbb E[X|Y])^2]$. The posterior mean is optimal, and it is an
  admissible measurable `f`.
- Using `ofReal γ` for $\gamma\to\infty$ matches (2).
- Optional regression: for finite-support `μ`, `mmse` agrees with the repo's
  `mmseMatrix P xs !![√γ] 0 0` (d = 1). This is a good sanity lemma; it needs the
  posterior-mean-optimality direction.

**T1 (Lemma 3, lower bound):**
```lean
theorem mmse_rademacher_ge (s : ℝ) (hs : 0 < s) :
    ENNReal.ofReal (Real.exp (-s/2) / Real.sqrt (1 + s)) ≤ mmse rademacher s
```

**T2 (genie, Thm 1 Part 2 first half):**
```lean
theorem upperMmseDim_cantor_ge (M : ℕ) (hM : 2 ≤ M) (s : ℝ) (hs : 0 < s) :
    ENNReal.ofReal s * mmse rademacher s ≤ upperMmseDim (cantorLaw M)
```

**T3 (midpoint failure, Thm 1 Part 3):**
```lean
theorem wu_verdu_midpoint_fails (M : ℕ) (hM : 22 ≤ M) :
    ENNReal.ofReal (2 * (Real.log 2 / Real.log M)) <
      lowerMmseDim (cantorLaw M) + upperMmseDim (cantorLaw M)
```

This says $(\underline D+\overline D)/2>\ln2/\ln M$. Identifying $\ln2/\ln M=d_R(C_M)$ is classical:
Rényi, and Wu–Verdú 2010 Prop. 2. Cite it in the statement's docstring.

**T4 (optional, makes T3 literally about $d_R$):** $d_R(C_M)=\lim_n H(\lfloor nC_M\rfloor)/\ln n
=\ln2/\ln M$. Here $\lfloor nC_M\rfloor\in\{0,\dots,n\}$, so its law is a Core
`ProbDist (Fin (n+1))` and `shannonEntropy` applies. The proof is the paper's sandwich:
- $H(\lfloor M^kC\rfloor)=k\ln2$, because the first `k` digits are an injective a.s. function;
- $H(\lfloor mC\rfloor)\le H(\lfloor nC\rfloor)+\ln 2$ for $m\le n$.

About 600 lines. Not needed for the disproof content.

**Stretch T3' (M ≥ 19):** the same statement with `19 ≤ M`.

## 3. Lemma DAG

**L1 (finite posterior-mean optimality, pure algebra).** For weights $w_1,w_2\ge0$, points
$a_1,a_2$ and any $g$: $\sum w_i(a_i-g)^2\ge\sum w_i(a_i-m)^2$ with
$m=\sum w_ia_i/\sum w_i$. Proof: `nlinarith`/`ring_nf`, from the identity
$\sum w_i(a_i-g)^2=\sum w_i(a_i-m)^2+(\sum w_i)(m-g)^2$. About 20 lines.

**L2 (Rademacher MMSE lower bound, T1).** For any measurable `f`:
1. Expand `rademacher.prod gaussianReal` as ½(δ₁ + δ₋₁) ⊗ N(0,1). Use `lintegral_prod`,
   `lintegral_add_measure`, `lintegral_dirac`, `lintegral_smul_measure`. Write the Gaussian as
   density `gaussianPDFReal 0 1` (Mathlib Probability/Distributions/Gaussian/Real.lean:46),
   via `gaussianReal_of_var_ne_zero` / `withDensity`.
2. Translate `z ↦ y - √s r` (`lintegral_add_right_eq_self`). The quantity becomes
   $\int\frac12\sum_{r=\pm1}\varphi(y-\sqrt sr)(r-f(y))^2dy$.
3. Apply L1 pointwise with $m=\tanh(\sqrt sy)$.
4. Use $\sum_r\frac12\varphi(y-\sqrt sr)(r-\tanh)^2=\varphi(y)e^{-s/2}\cosh(\sqrt sy)\,\mathrm{sech}^2(\sqrt sy)
   =\varphi(y)e^{-s/2}\mathrm{sech}(\sqrt sy)$. This is a `field_simp` identity, using
   $\varphi(y\mp\sqrt s)=\varphi(y)e^{-s/2}e^{\pm\sqrt sy}$.
5. $\mathrm{sech}\,x\ge e^{-x^2/2}$ from `Real.cosh_le_exp_half_sq` (Mathlib
   Analysis/SpecialFunctions/Trigonometric/Series.lean:154). The namespace is presumably `Real`;
   check before use.
6. $\int\varphi(y)e^{-sy^2/2}dy=(1+s)^{-1/2}$ from `integral_gaussian` (Mathlib
   Analysis/SpecialFunctions/Gaussian/GaussianIntegral.lean:210, `∫ exp(-b x²) = √(π/b)`).
   Convert lintegral ↔ integral with `ofReal_integral_eq_lintegral_ofReal`.
7. Take `iInf` over `f`: `le_iInf₂`.

About 250–350 lines.

**L3 (scaling and translation).** $\mathrm{mmse}(\mathrm{law}(aR+v),\gamma)$ does not depend on the
shift $v$, and equals $a^2\,\mathrm{mmse}(R,a^2\gamma)$. Proof: an estimator bijection
$f\leftrightarrow (y\mapsto (f(y)-v)/a)$ or similar. Only "≥" is needed below, so prove only one
direction: for any `f`, build an estimator for `R`. About 100 lines.

**L4 (genie, the hardest).** Let $X=aR+V$ with $R$ Rademacher independent of $V$, and
$X\sim\mu$. Then $\mathrm{mmse}(\mu,\gamma)\ge\mathrm{mmse}(\mathrm{law}(aR),\gamma)$.

Proof for each measurable `f`:
1. Write $\mathbb E(X-f(\sqrt\gamma X+Z))^2=\int_v\mathbb E_{R,Z}(aR-g_v(\sqrt\gamma aR+Z))^2\,d\mu_V(v)$
   with $g_v(y)=f(y+\sqrt\gamma v)-v$. This is Tonelli (`lintegral_prod`, `lintegral_lintegral_swap`)
   plus the product structure of $(R,V,Z)$.
2. Each $g_v$ is measurable, so the inner term is $\ge\mathrm{mmse}(aR,\gamma)$.
3. $\mu_V$ is a probability measure, so the outer integral of a constant lower bound is that
   constant (`lintegral_const`, `measure_univ`).

The only real work is item 1's change of measure. If `μ = map φ (ρ.prod ν)` with
`φ (r,v) = a r + v`, it is `lintegral_map` plus Tonelli. About 150 lines given that form.

**L5 (Cantor digit split).** For each `j`,
`cantorLaw M = map (fun (r,v) => a_j r + v) (rademacher.prod ν_j)` for some probability
measure `ν_j`, where $a_j=\frac{M-1}{2}M^{-(j+1)}$.

Route:
1. Get independence of `b ↦ b j` and `b ↦ Function.update b j false` under
   `Measure.infinitePi`:
   - `iIndepFun_infinitePi` (Mathlib Probability/Independence/InfinitePi.lean:124), with
     `infinitePi_map_eval`;
   - `iIndepFun` ⇒ `IndepFun` of the coordinate and the "rest" map, the latter measurable w.r.t.
     the other coordinates;
   - `IndepFun` ⇒ the joint law is the product (`indepFun_iff_map_prod_eq_prod_map_map`, Mathlib
     Probability/Independence/Basic.lean:701).
2. The algebraic identity
   `cantorMap M b = (M-1)(if b j then 1 else 0)/M^{j+1} + cantorMap M (update b j false)`.
   Split the `tsum` at `j` (`ENNReal.tsum_eq_add_tsum_ite`, Mathlib Topology/Algebra/InfiniteSum/ENNReal.lean:311), then `ENNReal.toReal_add`. Finiteness:
   geometric bound, `ENNReal.tsum_coe_ne_top_iff_summable` or `tsum_geometric_of_lt_one`
   (Mathlib Analysis/SpecificLimits/Basic.lean:330).
3. Then $(M-1)\mathbf 1[b_j]/M^{j+1}=a_jR+a_j$, an affine image of the coin.

Measurability of `cantorMap`: `Measurable.ennreal_tsum` plus `measurable_pi_apply`, then
`.ennreal_toReal`.

The `Measure.infinitePi` API is in Mathlib Probability/ProductMeasure.lean: def at :354,
`infinitePi_map_restrict` at :373, `IsProbabilityMeasure` instance at :377.

About 300–500 lines. **This is the riskiest step:** the infinitePi API is young. Fallback: avoid
infinitePi. Define `cantorLaw` as the unique law with `μ = ½ (S₀)_*μ + ½ (S₁)_*μ`, or as a weak
limit. This is worse. Keep infinitePi.

**L6 (T2).**
- Set $\gamma_j=s/a_j^2\to\infty$.
- By L5, L4 and L3: $\gamma_j\,\mathrm{mmse}(C_M,\gamma_j)\ge\gamma_j a_j^2\,\mathrm{mmse}(R,\gamma_ja_j^2)=s\,\mathrm{mmse}(R,s)$.
- Since $\gamma_j\to\infty$, this holds frequently along `atTop`. Then use
  `Filter.le_limsup_of_frequently_le` (in `ℝ≥0∞` no boundedness is needed; check the primed
  variant) together with `Filter.frequently_atTop`.

About 100 lines.

**L7 (T3 assembly).**
- `lowerMmseDim ≥ 0` is trivial in `ℝ≥0∞`.
- By L6 at $s=7/5$ and L2:
  $\mathrm{upper}\ge\frac75e^{-7/10}/\sqrt{12/5}=0.448762\ldots$
- Show $0.448762>2\ln2/\ln M$ for $M\ge22$:
  - $\ln M\ge\ln22$ (`Real.log_le_log`);
  - numerics as in §4.

About 80 lines.

## 4. Numerics and certificates

Checked in Python, float.

**M ≥ 22 (closed form, s = 7/5):**
- $\frac75e^{-7/10}/\sqrt{2.4}=0.44876221$, against $2\ln2/\ln22=0.44848765$.
  The margin is $2.7\times10^{-4}$, relative $6\times10^{-4}$.
- The paper's $s=\sqrt2$ gives 0.44878112. The rational point loses only $2\times10^{-5}$ and
  avoids $\sqrt2$ inside `exp`.

Lean strategy for this margin:
- $e^{7/10}\le 2.01376$ (true value 2.0137527). Use `Real.exp_bound`
  (Mathlib Analysis/Complex/Exponential.lean:512, $|x|\le1$, Taylor remainder) with about 7
  terms. Then $e^{-7/10}\ge 1/2.01376$.
- $\sqrt{12/5}\le 1.549194$: `Real.sqrt_le_sqrt` and `Real.sqrt_le'`, i.e. square both sides
  and `norm_num`.
- $\ln2<0.6931471808$: `Real.log_two_lt_d9` (ExponentialBounds.lean:89).
- $\ln22\ge3.0892$ ⇔ $e^{3.0892}\le22$. Use `Real.exp_one_lt_d9` (Mathlib Analysis/Complex/ExponentialBounds.lean:41;
  $e<2.7182818286$, so $e^3<20.08554$) and `Real.exp_bound` for $e^{0.0892}\le1.09330$. The
  product is $21.9596<22$.
- Finally `norm_num` on rationals.

The required inequality $\ln22>1.3862944/0.4487622=3.089148$ leaves slack of about $5\times10^{-5}$
in $\ln 22$, so use 7–8 Taylor terms. The pattern follows
`Solutions/PrimitiveRelayChannelBscSupport/Numerics.lean` (`log2_3_bounds` etc. at :158ff), with
exp brackets in place of Mercator series.

**M ≥ 19 (stretch).** Need $c_*>2\ln2/\ln19=0.47081783$.
- Use $s=3/2$ and the right-endpoint Riemann lower bound for the decreasing integrand
  $x\mapsto\mathrm{sech}(ax)e^{-x^2/2}$ on $[0,T]$, replacing $a=\sqrt{3/2}$ by the rational upper
  bound $a'=1.2248\ge\sqrt{1.5}$. This is valid because sech is decreasing on $[0,\infty)$.
- Python: $N=200$, $T=5$ ($h=1/40$) gives $0.472432$, margin $1.6\times10^{-3}$. $N=100$,
  $T=4$ fails (0.46819). The paper's $N=1000$, $T=8$ is overkill.
- Each of the 200 terms needs a rational lower bound on $e^{-x_k^2/2}/\cosh(a'x_k)$, from
  Taylor brackets of `exp` at rational points.
- Generate the file by a Python emitter, like `attempts/primitive-relay-channel-bsc/code/lean-witness/emit.py`.
- The Riemann-sum ≤ integral step: `AntitoneOn.sum_le_integral` (Mathlib
  Analysis/SumIntegralComparisons.lean:132), plus monotonicity of the
  integral from $[0,T]$ to $[0,\infty)$.
- Also $\mathbb E\,\mathrm{sech}(\sqrt sZ)=2\int_0^\infty\varphi\,\mathrm{sech}$ by evenness.
- About +500 lines, mostly generated.

**Not attempted:** the $C_3$ and $C_4$ interval certificates. They are 736 cells of
128–512-atom posterior cumulants with exp enclosures. Formalizing them would need a verified
interval-arithmetic library; native evaluation is forbidden by `verify_proof.py`.

## 5. Size, hardest step, GO/NO-GO

| package | lines | verdict |
|---|---|---|
| defs + L1–L3 (Rademacher bound, scaling) | 400–500 | GO |
| L4 genie | 150–250 | GO |
| **L5 Cantor digit split (infinitePi)** | 300–500 | GO, highest risk |
| L6–L7 + M ≥ 22 numerics | 200 | GO |
| M ≥ 19 Riemann (generated) | +500 | stretch |
| $d_R(C_M)=\ln2/\ln M$ (T4) | +600 | optional |
| Thm 2 (M = 3, 4), Prop. 1 limit/average | ≥ 10,000 or infeasible | NO-GO |

**Recommended order:** L1 → L2 (T1) → L3 → L4 → L5 → L6 (T2) → L7 (T3, M ≥ 22) → optionally the
M ≥ 19 emitter → optionally T4. One focused session should land T1–T3, about 1,000–1,500 lines.

## 6. Errors and gaps in the paper

**No mathematical errors found.** Re-derived:
- Lemma 3: the sech identity via $p_Y=\varphi e^{-s/2}\cosh$, and $\cosh x\le e^{x^2/2}$.
- Proposition 1 Part 1: the cluster decomposition, gap $(M-2)M^m$, the estimator bound, and the
  $d_R$ sandwich $(k-1)\ln2\le H(\lfloor nC\rfloor)\le(k+2)\ln2$.
- Proposition 1 Part 2: the cross term vanishes by independence of δ, and the MVT with
  $g'=\sqrt{\gamma_0}\mathrm{Var}$.
- Theorem 1:
  - the genie $\Phi_M\ge s\,\mathrm{mmse}(R,s)$;
  - the thresholds $2\ln2/\ln22=0.448488<0.448781$, while for $M=21$, $0.4553>0.4488$, so 22 is
    the right closed-form cutoff;
  - $2\ln2/\ln19=0.470818$ against the Riemann value 0.4772483, which Python reproduces.
- Lemma 4 (single-crossing interval bound) and the $M=4$ atom set $(96a_0+24b_1+6b_2+1)/32$.

Suggestions:
1. **A simpler route to $\overline D(C_M)\ge c_*$.** The genie at digit $j$ with
   $\gamma_j=4sM^{2(j+1)}/(M-1)^2$ gives $\limsup\ge s\,\mathrm{mmse}(R,s)$ directly. It needs
   neither $\Phi_M$, uniform convergence nor periodicity. The paper routes this through
   Proposition 1; the direct version is shorter and is what §3 formalizes.
2. **A rational evaluation point.** For the closed-form M ≥ 22 claim, $s=7/5$ suffices: 0.4487622
   against 0.4484877. This is friendlier for exact verification than $s=\sqrt2$.
3. The paper cites $\overline D\ge c_*$ "for every $M\ge3$". The genie argument also works for
   $M=2$, but there $\ln2/\ln2=1$ and the bound is vacuous. No issue.

**Catalog note, outside the paper.** The frozen `Statement` is a known theorem. A
catalog-relevant Lean target for this problem id would be a `proof` of it: the matrix
single-crossing via Payaró–Palomar and Reeves–Pfister–Dytso. That is unrelated to this manuscript
and far larger: matrix MMSE derivatives over `mmseMatrix` integrals.

## Verification

- Python float checks:
  - $s e^{-s/2}/\sqrt{1+s}$ at $s=1.4$ and $\sqrt2$;
  - $2\ln2/\ln M$ for $M=19,21,22$;
  - Riemann sums for $(N,T,a')=(100,4),(150,5),(200,5),(250,5),(300,6)$ with $a'=1.2248$;
  - the paper's $N=1000$ value 0.47724831593;
  - $c_*\approx0.479516$ at $s\approx1.51$, by quadrature.
- No Lean was run (another agent holds the Lean slot).

## References

- `paper/cantor-mmse-midpoint-disproof/main.tex` and `REVIEW.md`.
- `attempts/mmse-dimension-single-crossing/2026-11-28-claude-opus-5-5-midpoint-review.md` and
  `2026-12-01-claude-statement-fix.md` (retirement as statement-true).
- Y. Wu, S. Verdú, "MMSE dimension," IEEE T-IT 57(8), 2011, §V-B (midpoint remark, eq. (135)).
- Y. Wu, S. Verdú, "Rényi information dimension," IEEE T-IT 56(8), 2010 (the value of $d_R$).
