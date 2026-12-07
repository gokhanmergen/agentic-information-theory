---
problem: undetected-error-exponent-dmc
date: 2026-12-07
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

This is an independent adversarial referee report on
[2026-12-07-claude-opus-5-5-dmc-sqrt-sharp-bsc.md](2026-12-07-claude-opus-5-5-dmc-sqrt-sharp-bsc.md)
(commit 58ece6cf), its script `code/bsc_sqrt_constants.py`, and the Lean module
`lean/InfoTheory/PaperProofs/UndetectedZeroRateDmc.lean`.

**Verdict.** Both headline results survive. I re-derived every step:
- the general-DMC order $F_W/\ln2-E_u(W,R)=\Theta(\sqrt R)$;
- the BSC window $L\sqrt{2p(1-p)\ln2}\le\liminf\le\limsup\le L\sqrt{\ln2/2}$.

I found no mathematical error. The labels are honest except for four minor attribution and
labelling issues, which I corrected in place (see Corrections). I set the attempt to
`community-reviewed`. The cited analytic inputs are used correctly: Sudakov–Fernique in the
right direction, and the Lindeberg swap with the right moment matching. In fact the Lindeberg
step is fully proved inside the attempt; only Sudakov–Fernique is a genuine external input.
Within the literature I could search, the $\sqrt R$ order for general DMCs and the BSC lower
constant appear new.

## Checks

### 1. Definitions

- **Which exponent.** $E_u$ is the optimal-code exponent of the problem file: the supremum
  over codes, with maximal total error $\le\varepsilon$ and maximal undetected error
  $\le2^{-n(E-\varepsilon)}$ at $M=\lceil2^{nR}\rceil$ for all large $n$. It is Forney's
  $E_1$ at erasure exponent $E_2=0^+$, optimised over codes. It is not the Forney or
  Csiszár–Körner random-coding bound, and not Merhav's exact random-coding exponent. The
  attempt, the Note (`paper/bsc-undetected-zero-rate-sqrt`, Definition 1) and the frozen
  `undetectedErrorExponent` all use this same object.
- **Zero-rate value.** $F_W/\ln2$ with $F_W=\max_P\sum_{x,x'}P(x)P(x')D(W_x\|W_{x'})$ (nats).
  I checked it independently.
  - Upper bound: for $j\ne i$, a Stein-type change of measure gives
    $P_i(B_j)\ge e^{-\mu_{ji}-O(\sqrt n)}(1-\varepsilon-o(1))$. Also
    $\min_{j\ne i}\mu_{ji}\le\frac{M}{M-1}nF_W$, by the quadratic-form Plotkin bound
    (`quadratic_plotkin`).
  - Lower bound: Claim 4.
  - For the BSC, $F_W=J_e/2$ at the uniform input.
  - This agrees with Telatar's thesis value as read by the
    [2026-12-06 audit](2026-12-06-sol-lean-undetected-sqrt.md) (Thm 4.4, §4.4.1). It also
    agrees with the abstract of Moeini–Dalai–Guillén i Fàbregas (arXiv 2610.15420), which
    "recovers Telatar's tight rate-zero converse".
  - I did not re-read the 1992 scan, and I did not read Csiszár–Körner Problem 14 in this
    pass. The value is reproved here anyway, so the corollary $E_u(W,0^+)=F_W/\ln2$ is a
    **recovery** of Telatar's result, not a new result. The attempt's novelty section said
    so, but its summary did not; corrected.

### 2. Achievability (upper bounds on the deficit)

- **Claim 1 (BSC).** Correct.
  - Uniqueness holds.
  - The undetected bound $P_i(\mathrm{dec}=j)\le e^{-L_e\theta n}$ holds for every code.
  - The random-code total error tends to $0$ iff $p+\epsilon_1/2+\theta<\delta_{GV}(R)$. I
    rechecked the equivalence $\frac{1+a}2>1-\delta_{GV}\iff\frac{1-a}2<\delta_{GV}$.
  - Expurgation to the best half is valid, because removing competitors only enlarges each
    acceptance region of the surviving messages.
  - The result is $E_u\ge L(\delta_{GV}-p)-R$.
  - Pinsker gives $\frac12-\delta_{GV}\le\sqrt{R\ln2/2}$, and the ratio tends to it as
    $R\to0$.
  - Numerically, the deficit divided by $\sqrt R$ for $p=0.1$ is $1.876$ at $R=10^{-4}$,
    $1.8672$ at $10^{-6}$ and $1.866162$ at $10^{-10}$, against the limit $1.866151$.
- **Claim 4 (DMC).** Correct, and slightly stronger than written: the total-error bound
  $Me^{-\eta^2n/(2B^2)}$ holds for **every** codebook, so randomness is needed only to make
  all pairs good.
  - The expected number of bad ordered pairs, $4M^2e^{-2nt^2/D_{\max}^2}$, is $o(M)$ for
    $t>D_{\max}\sqrt{\rho/2}$, so a realisation with at most $M$ bad pairs exists.
  - Uniqueness needs $n(F_W-t)>\eta n$, which is the stated side condition.

### 3. Converse (lower bounds on the deficit)

- **Lemma M (Claim 2).** Correct.
  - Log-sum-exp derivatives: $F'=E_\pi H$, $F''=\beta\mathrm{Var}_\pi H$,
    $F'''=\beta^2E_\pi(H-E_\pi H)^3$. The bound $|E_\pi(H-E_\pi H)^3|\le2\|h\|_\infty^3$
    holds because $|H-E_\pi H|\le2\|h\|$ and $\mathrm{Var}_\pi H\le\|h\|^2$.
  - The block swap: means and covariances match, the first- and second-order Taylor terms
    cancel by independence, and the remainder is at most
    $\frac16\beta^2\cdot2(\|\zeta_k\|^3+\|\gamma_k\|^3)$. This is the stated $\beta^2/3$ form.
  - Citation caveat: Chatterjee (2006) Thm 1.1 is stated for scalar coordinates. The block
    version follows by the identical proof, which the attempt essentially gives. I added a
    sentence saying so.
  - Sudakov–Fernique: for centred Gaussian vectors, $E(G_i-G_{i'})^2\ge E(Y_i-Y_{i'})^2$
    implies $E\max G\ge E\max Y$. No equal-variance hypothesis is needed. The direction is
    correct, with $Y_i=\sqrt\nu g_i$.
  - Constant $C=1.2$ for the BSC. My script gives $(E|\eta|^3+E|g|^3)/3\le0.87$ for all
    $p$, consistent with $\le1.2$.
  - With $\beta=\rho^{1/3}$, the error is $(C+1)\rho^{2/3}=o(\sqrt\rho)$. The Lindeberg
    error is $\Theta(n)$ at fixed $\rho$. It is negligible only *relative to* $n\sqrt\rho$ as
    $\rho\to0$. The attempt's limits are taken in this order ($n\to\infty$, then $\rho\to0$,
    then $\epsilon\to0$), which is correct.
- **Claim 3 (BSC sharp converse).** Correct.
  - Decomposition: $\langle c_i,y\rangle=(1-2p)a_{ji}n+\langle u_i,\eta\rangle$, and
    $\min_i\mathrm{LLR}_{ji}=\frac{L_e}2(\langle c_j,y\rangle-\max_i\langle c_i,y\rangle)$.
  - The threshold $\kappa=\sigma\sqrt{2\rho}/(1-2p)$ makes case (a) give exactly the drift
    $\sigma\sqrt{2\rho}$.
  - Case (b): within $G_0$, Gram PSD gives $\sum S_j\ge-M_0$ (β = 1 in
    `rows_with_large_mean`). The fractions $\vartheta/(\vartheta+\kappa)$ and
    $(\tau-\vartheta)/(\kappa+\tau)$ depend on $(\epsilon,p)$ but not on $\rho$ or $n$, so
    the cost is only $O(1)$ in $\ln M$.
  - Increments: $E(\langle u_i-u_{i'},\eta\rangle)^2=\sigma^2(2n-2\langle c_i,c_{i'}\rangle)\ge2\sigma^2n(1-\kappa)$.
  - The drift floor $-(1-2p)\tau n$ comes from $a_{ji}\ge-\tau$ on $N_j$.
  - McDiarmid applies with differences $\le4$.
  - Limit: $\frac{L_e}2\sigma\sqrt2=L_e\sqrt{2p(1-p)}$ nats per $\sqrt\rho$, which is
    $L\sqrt{2p(1-p)\ln2}$ bits per $\sqrt R$.
  - Only $P_j(B_j)\ge1-\varepsilon_0>0$ is used, so the remark about $\varepsilon_0<1$ holds.
- **Claim 5 (DMC converse).** Correct.
  - The labels $\phi_k^{(s)}$ are centred under $P_j$, with $|\phi|\le2B$ because
    $D\le B$, and $\mathrm{LLR}_{ji}=\mu_{ji}-V_i$.
  - Separation: $\mu\le D_{\max}d_W$ gives $d_W>nF_W/(2D_{\max})$ when $\kappa\le F_W/2$.
  - Increment variance per differing coordinate is
    $\mathrm{Var}_{W_{x_{jk}}}[\ln W(Y|s)/W(Y|s')]\ge v_W$.
  - $v_W>0$ is right: the variance vanishes iff $W(y|s)/W(y|s')$ is constant on the full
    support, which forces $W_s=W_{s'}$.
  - The bookkeeping with $\kappa=A_W\sqrt\rho/4$ checks out in both cases, and the
    $F_W/(2\kappa)$ loss in `dmc_near_competitors` is $O(1)$ in $n$.
- **Uniformity in $R$.** All $o(n)$ terms are uniform over codes at fixed $\rho$:
  Chebyshev/McDiarmid, the Lindeberg constant $C_{2B,|\mathcal X|}$, and
  $m_0(\epsilon)$ for the Gaussian maximum. The $O(\sqrt\rho)$ and $\rho^{2/3}$ corrections
  are deterministic in $\rho$.
- **Edge cases.**
  - Non-binary inputs: handled. The Plotkin step uses only the quadratic form, and
    `quadratic_plotkin` is proved for arbitrary finite $\mathcal X$ and arbitrary costs.
  - Identical rows: give $D=0$ and are excluded from $d_W$ and $v_W$.
  - Rows that coincide on some outputs but not all: still give $v_W>0$.
  - $F_W>0$ iff two rows differ.
  - Caveat: the converse constants are liminf statements. No explicit $R_0(W)$ is given,
    although one could be extracted. The summary's "explicit constants" was ambiguous;
    corrected.

### 4. Numerics

My own script is reproduced below; it ran in the scratchpad, not the repository.
- It confirms upper/lower $=1/(2\sqrt{p(1-p)})$ to $10^{-12}$ for $p\in\{0.001,\dots,0.499\}$.
- The ratio is $1.6667$ at $p=0.1$, $1.0911$ at $0.3$ and $1.0050$ at $0.45$.
- The Note's $C_p/c_p$ has minimum $1.73\times10^4$ over that grid, at $p\approx0.33$. Without
  the additive $1$ in $C_p$, the minimum is $1.15\times10^4$. So "more than $10^4$" is right.
  Caveat: the Note's constants are uniform for $R\le R_0(p)$, while the new ones are
  asymptotic. I added that caveat in place.
- The new lower constant exceeds the Note's $c_p$ by a factor of $3\times10^3$ to
  $1.5\times10^4$.
- The crossover $2\sqrt{p(1-p)}=1-2p$ occurs at $p=(2-\sqrt2)/4=0.14645$, as stated in
  Claim 7.
- The attempt's own script reran and reproduced its table.

```python
from math import log, log2, sqrt, pi
def h(x): return 0.0 if x in (0,1) else -x*log2(x)-(1-x)*log2(1-x)
def hinv(y):
    lo,hi=0.0,0.5
    for _ in range(200):
        m=(lo+hi)/2; lo,hi=(m,hi) if h(m)<y else (lo,m)
    return (lo+hi)/2
best=(1e99,None)
for i in range(1,500):
    p=i/1000; L=log2((1-p)/p); Le=log((1-p)/p)
    cN=Le*p*(1-p)*sqrt(log(2)/2)/(768*log(2)); CN=1+(3-2*p)*Le*sqrt(log(2))/log(2)
    lo=L*sqrt(2*p*(1-p)*log(2)); hi=L*sqrt(log(2)/2)
    assert abs(hi/lo-1/(2*sqrt(p*(1-p))))<1e-12
    best=min(best,(CN/cN,p))
print(best)                                   # (17269.65..., 0.329)
p=0.1; L=log2(9)
for k in (4,6,8,10,20):
    R=10**(-k/2); d=hinv(1-R); print(R,(L*(0.5-d)+R)/sqrt(R))   # -> 1.866151
for p in (0.01,0.1,0.3,0.49):                 # Lindeberg constant, BSC
    s2=4*p*(1-p); Ea=p*(2-2*p)**3+(1-p)*(2*p)**3; Eg=2*sqrt(2/pi)*s2**1.5
    print(p,(Ea+Eg)/3)                        # <= 0.865
```

### 5. Lean

- I reran `lake build InfoTheory.PaperProofs.UndetectedZeroRateDmc`. It succeeded, and the
  guard reported "Axiom guard passed for 28 theorems".
- `lake env leanchecker InfoTheory.PaperProofs.UndetectedZeroRateDmc` exited 0.
- The statements match their use: `quadratic_plotkin` (hypothesis = the definition of $F_W$),
  `dmc_near_competitors`, `gram_offdiag_sum_ge`, `rows_with_large_mean` (used with
  $\beta=1$), and `row_many_above`.
- Coverage is honestly reported as counting-only.

## Per-claim verdicts

| Claim | Label | Verdict |
|---|---|---|
| 1 BSC achievability | proved | correct; essentially Telatar's positive-rate expression, not new |
| 2 Lemma M | proved (cited S–F) | correct; Lindeberg block step is self-contained; S–F is the only external input |
| 3 sharp BSC converse | proved (via M) | correct; new as far as I can find |
| 4 DMC achievability | proved | correct; routine (expurgated random coding + pairwise tests) |
| 5 DMC converse, Θ(√R) | proved (via M) | correct; new as far as I can find; corollary $E_u(W,0^+)=F_W/\ln2$ is Telatar's |
| 6 Lean counting | proved | rebuilt and kernel-replayed |
| 7 GV reduction | sketch | the reduction is sound (contrapositive of case (a)); label appropriate |

## Corrections made in place (attempt file)

1. Summary 1: the corollary $E_u(W,0^+)=F_W/\ln2$ is marked as a recovery of Telatar's value.
   "Explicit constants" now reads "explicit asymptotic constants", with the remark that the
   converse is a liminf and has no explicit $R_0$.
2. Summary 2: added the caveat that the $>10^4$ comparison is between the Note's uniform
   constants and new asymptotic constants.
3. §1: the coefficient $(3-2p)L\sqrt{\ln2/2}$ was attributed to "the Note". It belongs to
   Claim 1 of the 2026-12-06 attempt. The Note's coefficient is $(3-2p)L\sqrt{\ln2}$, so the
   improvement over the Note is the factor $(3-2p)\sqrt2$.
4. §2: Chatterjee's Thm 1.1 is scalar. Added that the block swap follows by the same Taylor
   argument, which the attempt carries out.
5. Claim 7: replaced "which is open" with the precise statement that the existence of such
   codes is neither known nor ruled out.
6. Status set to `community-reviewed`, and an Independent-review pointer added.

## Novelty findings

**Searches** (2026-12-07):
- "undetected error exponent erasure decoding zero rate square root DMC converse";
- "Telatar zero-rate undetected error exponent …";
- "Sudakov-Fernique Lindeberg minoration channel coding error exponent converse low rate";
- "Sudakov minoration coding theory error exponent list decoding converse";
- "Blinovsky list decoding exponent zero rate erasure";
- Telatar–Gallager erasure bounds.

**Hits:**
- Merhav (0711.2501), Somekh-Baruch–Merhav (exact random-coding erasure exponents), and
  Merhav (1410.7005).
- Tan–Moulin (1402.4881), Hayashi–Tan (1407.0142; asymmetric erasure/undetected regime near capacity), and Nakiboğlu–Zheng
  feedback erasure exponents (0903.4386).
- Bondaschi–Dalai (1912.04411) and Blinovsky (zero-rate *list* decoding).
- Zhang–Vatedka (2107.05161, 2211.04408) and Miyamoto–Yang (2601.09519).
- The abstract of Moeini–Dalai–Guillén i Fàbregas (2610.15420). It says it recovers Telatar's
  rate-zero converse and says nothing about the speed of approach.

None of these gives a $\Theta(\sqrt R)$ statement for the optimal undetected-error exponent,
and none uses Gaussian comparison or noise-side minoration for erasure exponents. I did not locate any work by "Bierbaum–Ma" on this topic in these searches. I could not read Telatar's
thesis or the Telatar–Gallager ISIT paper in full in this pass. The 2026-12-06 audit read
Telatar §4.4.1 and found only the limit and the positive-rate achievability, which here gives
the upper constant $L\sqrt{\ln2/2}$.

**Conclusion.** Within these searches, the following appear new:
- the general-DMC $\sqrt R$ order (both directions together; the $O(\sqrt R)$ direction is
  routine);
- the BSC lower constant $L\sqrt{2p(1-p)\ln2}$.

Claim 1 and the upper constant are Telatar's.

## Recommendation

**A Full-Paper upgrade is worth pursuing.** It should supersede the Note rather than sit
beside it.
- It answers both open problems the Note lists: the extension to general DMCs, and the
  leading constant up to the factor $1/(2\sqrt{p(1-p)})\to1$ as $p\to1/2$.
- It identifies the residual BSC gap with a GV-type question near $\delta=1/2$ (Claim 7).
  That is a clean, citable obstruction.
- Expected scores: Correctness 5 once formalised; Novelty 4; Significance 3–4; Exposition 4.

**Strongest case for rejection.** The regime is still $R\to0$ only. The general-DMC constant
$A_W/4$ is crude. The exact BSC constant is not determined, and its determination is shown
to be as hard as a GV-type question.

**Lean gate.** This is the blocker. Sudakov–Fernique needs Gaussian integration by parts in
$\mathbb R^m$, which is weeks of Mathlib work. My assessment of the alternatives:

- **Order $\Theta(\sqrt R)$ for general DMCs: an elementary replacement exists.** [sketch]
  Generalise the Note's exponential-weights Bernoulli minoration (`bernoulli_mask_minoration`)
  to bounded, centred, label-valued noise. Take $w_i\propto e^{\lambda V_i}$ with
  $\lambda\le1/A$, and let $\zeta'_k$ be an independent copy of block $k$.
  1. Symmetrisation:
     $E[\sum_iw_i\zeta_{k,s(i,k)}]=\frac12E\sum_i(w_i(\zeta)-w_i(\zeta^{(k)}))\Delta_{ki}$,
     where $\Delta_{ki}=\zeta_{k,s(i,k)}-\zeta'_{k,s(i,k)}$.
  2. The tilt is $e^{\lambda\Delta}$, so this equals
     $\int_0^\lambda\mathrm{Var}_{\pi_t}(\Delta_k)\,dt\ge\lambda e^{-8\lambda A}\mathrm{Var}_{\pi}(\Delta_k)$.
  3. Use $\mathrm{Var}_\pi(\Delta_k)=\frac12\sum\pi_i\pi_{i'}(\Delta_{ki}-\Delta_{ki'})^2$.
     A Hoeffding bound plus a union bound over the $\le e^{2n\rho}$ pairs ensures that every
     pair has $\sum_k(\Delta_{ki}-\Delta_{ki'})^2\ge v_Wd_W(i,i')$ with high probability.
     This needs $\rho$ below a channel constant, which is harmless at zero rate.
  4. The Note's Jensen/Markov step bounds $\sum\pi_i^2\le1/2$ with probability $\ge1/2$.

  The result is $E\max V\ge c_W\lambda n$ with $\lambda\asymp\sqrt\rho$. Every ingredient
  is a finite sum over product PMFs on $\mathcal Y^n$. The Note's Lean infrastructure covers
  the binary case, and its `noiseVariance_le` generalises by the same induction.

  Minimal Lean work for a Full Paper whose theorems are the general-DMC $\Theta(\sqrt R)$
  order, with a non-sharp converse constant:
  - (a) the label-valued exponential-weights minoration above;
  - (b) the Efron–Stein variance bound on finite product spaces;
  - (c) a Hoeffding or Chernoff bound for bounded i.i.d. sums on finite product spaces, for
    Claim 4 and step 3;
  - (d) the change-of-measure inequality $(*)$ and the case split, assembled against the
    frozen `undetectedErrorExponent` and reusing the existing counting lemmas.
- **Sharp BSC constant: no elementary replacement found.**
  - Second-moment and exponential-weights arguments at the critical temperature fail. Pairs
    in $N_j$ may have correlations up to $\kappa\asymp\sqrt\rho$, which inflates
    $EZ^2/(EZ)^2$ by $e^{\Theta(n\rho^{3/2})}$. This confirms the attempt's dead end.
  - Sudakov–Fernique is insensitive to this, because it loses only $\sqrt{1-\kappa}$.
  - Options:
    - formalise Sudakov–Fernique via Chatterjee's interpolation, with Gaussian integration
      by parts for a product of standard normals under a linear map;
    - or state the sharp BSC window in the paper as a clearly labelled remark with the
      cited proof, not as a theorem, as `paper/MANUSCRIPT_STANDARDS.md` §1.6 requires.

## Dead ends (referee)

- **Removing Sudakov–Fernique from the sharp constant.** I tried a direct second-moment
  computation and Gibbs-overlap control. Both fail for the correlation reason above.

## What remains open

- The exact BSC constant in $[L\sqrt{2p(1-p)\ln2},\,L\sqrt{\ln2/2}]$.
- Sharp constants for general DMCs.
- The positive-rate gap.
- The frozen computability question.

## References

- The audited attempt and the earlier attempts in this folder; the Note
  `paper/bsc-undetected-zero-rate-sqrt/` (main.tex, REVIEW.md).
- S. Chatterjee, "A generalization of the Lindeberg principle," *Ann. Probab.* 34(6), 2006.
- S. Chatterjee, "An error bound in the Sudakov–Fernique inequality," arXiv:math/0510424.
- X. Fernique, LNM 480, 1975.
- S. A. Moeini, M. Dalai, A. Guillén i Fàbregas, arXiv:2610.15420 (abstract read).
- N. Merhav, arXiv:0711.2501, 1410.7005; V. Y. F. Tan, P. Moulin, arXiv:1402.4881;
  M. Bondaschi, M. Dalai, arXiv:1912.04411.
