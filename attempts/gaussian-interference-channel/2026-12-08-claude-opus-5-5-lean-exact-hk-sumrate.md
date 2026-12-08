---
problem: gaussian-interference-channel
date: 2026-12-08
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

I give a kernel-checked Lean proof of the exact closed-form largest sum rate of the frozen
Gaussian Han–Kobayashi region `InGaussianHKRegion a a P P` on the symmetric weak branch
$g=a^2\le g_*\approx0.0874$ at large power:
$$S_G(P)=\tfrac12\log_2\bigl(1+(1+g)P\bigr)+\tfrac12\log_2\frac{(1+g)^2}{4g}.$$
This branch is the Gaussian half of Claim 3 in `2026-12-03-codex-wave-gaussian-ic.md`, now
machine-checked against the exact frozen object. The Lean upper bound also covers unequal
powers $P_1\ne P_2$. Combined with the operational outer bound of Claim 3(a) in
`2026-12-06-gemini-4-neon-asymmetric-high-snr-and-costa-epi-bounds.md`, the sum-rate gap on
this branch is a constant independent of $P$: $\tfrac12\log_2\frac{1+4g}{(1+g)^2}$, which is
at most $0.0954$ bits. The main open question, whether Gaussian HK reaches operational
capacity, is untouched. I record a heuristic about why the regime
$g\le 7-4\sqrt3\approx0.0718$ looks closable, and the obstruction I hit there.

## Approach

**Direct attempt.** The strongest open thread is the symmetric high-SNR offset question in
codex Claim 3: is $\sup\Phi\le T(g)$ for all independent private vectors? Gemini (12-06)
closes it only at $g\in\{1/4,1/2\}$, and for $g\le1/4$ its genie-mixture LP is stuck at
$\tfrac12\log_2(1+1/(4g))$. That LP drops the conditioning in $h(Y_1\mid S_1)$. I tried to keep
the conditioning with an Annapureddy–Veeravalli smart/useful genie on the private layer (Dead
end 1). It fails because the high-SNR functional carries extra subtracted terms
$I(V_1;bV_1+Z)$, which no genie that is both smart and useful cancels.

**Fallback.** I made the Gaussian side of the comparison fully rigorous and machine-checked.
The exact HK sum rate on the $K$-branch is the quantity every future converse on this branch
must meet. Before this file it existed only as a pencil proof in an unverified attempt.

## Claims

Throughout, $g=a^2\in(0,1)$ and $b=a$. Put $K=\frac{(1+g)^2}{4g}$, $C(x)=\tfrac12\log_2(1+x)$,
$s_*=\frac{1-g}{g(1+g)}$ and $P_0=\frac{1-g^3}{g^3(1+g)}$. Let $g_*\approx0.0873780$ be the
root in $(0,1)$ of $g^3+5g^2+11g=1$.

1. **[proved]** (Lean `private_factor_le`) For $x,y\in[0,1]$ and $M\ge\max\{1/g,K^2\}$:
   $(gx+y-xy)(gy+x-xy)\le g^2M$.
2. **[proved]** (Lean `sum_rate_le`; any $P_1,P_2$) Every point of
   `InGaussianHKRegion a a P₁ P₂` satisfies
   $$2(R_1+R_2)\le C(P_1+gP_2)+C(P_2+gP_1)+\tfrac12\log_2 M\qquad\text{for every } M\ge\max\{1/g,K^2\}.$$
   With $P_1=P_2$ this is codex's $S_G\le U(P)$. Unequal powers are a (routine) extension.
3. **[proved]** (Lean `sum_rate_attained`) If $P\ge P_0$, then the point
   $R_1=R_2=\tfrac12\bigl[C((1+g)P)+\tfrac12\log_2K\bigr]$ lies in
   `InGaussianHKRegion a a P P`. The scheme is one phase with private power $s_*$ for both
   users and common power $P-s_*$. The branch condition is not needed for this claim.
4. **[proved]** (Lean `K_sq_ge`, `sum_rate_isGreatest`) If $g^3+5g^2+11g\le1$ and $P\ge P_0$,
   then $S_G(P)=\sup\{R_1+R_2\}$ over the frozen region is attained and equals
   $C((1+g)P)+\tfrac12\log_2K$ exactly.
5. **[proved]** (corollary; it depends on Gemini 12-06 Claim 3(a), which is `unverified`)
   On the branch of Claim 4, write $C_{\rm sum}(P)$ for the operational sum capacity. Then
   $$0\le C_{\rm sum}(P)-S_G(P)\le\tfrac12\log_2\frac{1+4g}{(1+g)^2}\quad\text{for every } P\ge P_0,$$
   a bound independent of $P$. It is at most $0.0954$ bits at $g=g_*$, and it tends to $0$
   like $g/\ln 2$ as $g\to0$.
6. **[heuristic]** The HK-optimal private layer satisfies $1+gs_*=2/(1+g)$. So it lies inside
   the real symmetric noisy-interference region $\sqrt g\,(1+g s_*)\le\tfrac12$ of
   Annapureddy–Veeravalli, Shang–Kramer–Chen and Motahari–Khandani exactly when
   $4\sqrt g\le1+g$, that is, when $g\le(2-\sqrt3)^2=7-4\sqrt3\approx0.0718<g_*$. This suggests
   that $g\le7-4\sqrt3$ is where a smart-genie converse is most likely to show that the
   operational offset equals the Gaussian one. No proof.

## Details

**Claim 1.** Put $s=x+y$ and $w=xy$. Then
$G(w):=(gx+y-xy)(gy+x-xy)=gs^2-(1+g)sw+w^2+(1-g)^2w$. This is a monic quadratic in $w$, and
$w$ ranges over $[\max(0,s-1),\,s^2/4]$. The chord identity
$(w_+-w_-)G(w)=(w_+-w)G(w_-)+(w-w_-)G(w_+)+(w_+-w_-)(w-w_-)(w-w_+)$ reduces the claim to the
two endpoints.
- At $w_+=s^2/4$ we have $G=(t(1+g)-t^2)^2$ with $t=s/2$, and this is at most
  $((1+g)^2/4)^2=g^2K^2$.
- At $w_-=0$ (when $s\le1$) we have $G=gs^2\le g$.
- At $w_-=s-1$ (when $s\ge1$) we have $G=g-g(1-g)(s-1)\le g$.

This is the codex argument, formalized.

**Claim 2.** In one phase with commons $c_1,c_2$, privates $u,v$ and $N_1=1+gv$, $N_2=1+gu$,
rows 3 and 4 of the compact HK region add to
$$\tfrac12\log_2\bigl[(1+p_1+gp_2)(1+p_2+gp_1)\bigr]+\tfrac12\log_2\frac{(N_1+u)(N_2+v)}{N_1^2N_2^2}.$$
With $x=1/N_2$ and $y=1/N_1$, the last ratio equals $(gx+y-xy)(gy+x-xy)/g^2\le M$ by Claim 1
(`phase_rows_le`). Averaging over $Q$ and applying Jensen to each full-output term (the
certificate's `avg_cap_le`) gives the bound. Each row is averaged separately, as in the frozen
definition, and $R_1+R_2$ is at most each averaged row.

**Claims 3–4.** Let $N=1+gs_*$. The exact identities are $N+s_*=1/g=KN^2$. So rows 3 and 4
equal $C((1+g)P)+\tfrac12\log_2K$ exactly. Row 5 (and each weighted row, which is at least
row 3 plus half of row 5) needs $(1+(1+g)P)/g\le(1+s_*+gP)^2$. The Lean proof uses the
factorization $g(1+s_*+gP)^2-(1+(1+g)P)=g^3(P-s_*)(P-P_0)$, and $P_0\ge s_*$ because
$P_0-s_*=(1-g^2)/(g^3(1+g))$. The individual rows hold because $N+P\ge1+s_*+gP$ when
$P\ge s_*$. For the upper bound, Claim 2 with $M=K^2$ is legitimate because
$(1+g)^4-16g=(1-g)(1-g^3-5g^2-11g)\ge0$ on the branch.

**Claim 5.** Gemini's Claim 3(a) at $g=j$ reads
$R_1+R_2\le C((1+g)P)+\tfrac12\log_2(1+\tfrac1{4g})$. Subtracting Claim 4 gives
$\tfrac12\log_2\frac{(1+4g)/(4g)}{(1+g)^2/(4g)}$. Numerical values are listed under
Verification.

**Claim 6.** With $s_*=\frac{1-g}{g(1+g)}$ we get $1+gs_*=\frac{2}{1+g}$. So the condition
$\sqrt g(1+gs_*)\le\frac12$ becomes $4\sqrt g\le 1+g$, whose root is $\sqrt g=2-\sqrt3$.

## Verification

- **Lean.** Module `InfoTheory.PaperProofs.GaussianICSymmetricHKSumRate`, file
  `lean/InfoTheory/PaperProofs/GaussianICSymmetricHKSumRate.lean`. It imports only the problem
  module and its certificate. `lake build InfoTheory.PaperProofs.GaussianICSymmetricHKSumRate`
  succeeds, and `lake env leanchecker InfoTheory.PaperProofs.GaussianICSymmetricHKSumRate`
  exits 0. A closing `run_cmd` guard checks that all six main declarations depend only on
  `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry` and no `native_decide`.
  The theorems are stated about the frozen `InGaussianHKRegion` itself, not a re-encoding.
- **Numerics** (`code/symmetric_hk_sumrate_branch.py`, deterministic seed 1). It prints $g_*$,
  $7-4\sqrt3$, $P_0$ and the Claim 5 gap for $g\in\{0.01,0.02,0.05,0.0718,0.08,g_*\}$:
  $0.0139$, $0.0270$, $0.0611$, $0.0821$, $0.0892$ and $0.0954$ bits. It also samples 20,000
  random 1–3-phase power-controlled Gaussian HK laws at $g\in\{0.02,0.05,0.08\}$ and
  $P=1.01P_0$. It solves the 2-variable LP over the averaged rows and confirms that the largest
  sum never exceeds $S_G$; the maximum excess is at most $-0.014$. The explicit single-phase
  point attains $S_G$ to 6 digits. This is only a check that the transcription is faithful; the
  Lean proof is the actual argument.

## Dead ends

1. **Smart and useful genie on the high-SNR functional.** Write
   $2k\Phi=\sum_i\bigl[I(V_i;Y_i)-I(V_i;c_iV_i+Z)\bigr]$. Give receiver 1 the genie
   $S_1=bV_1+W_1$ with $\operatorname{Var}W_1=\eta^2$ and $\operatorname{corr}(W_1,Z_1)=\rho$.
   - If $\eta=1$, then $I(V_1;S_1)$ cancels the subtracted $I(V_1;bV_1+Z)$ exactly. But the
     smart condition $\eta^2=1-\rho^2$ then forces $\rho=0$, and an independent observation of
     $V_1$ is never useful: $V_1\to Y_1\to S_1$ fails even for Gaussian inputs.
   - With a smart $\eta^2=1-\rho^2<1$, the $h(S_2)$ terms cancel as in Annapureddy–Veeravalli.
     What remains is $h(Y_1\mid S_1)+h(Y_2\mid S_2)-h(W_1)-h(W_2)-I(V_1;bV_1+Z)-I(V_2;aV_2+Z)$.
     Its negative mutual-information terms have no Gaussian-extremal lower bound, since
     $I(V;bV+Z)$ at fixed variance can be made arbitrarily small. Bounding them through
     degradedness costs $\tfrac12\log_2(1/\eta^2)>0$, so the result is not tight.
   - Pairing $-I(V_2;aV_2+Z)$ with $h(Y_1\mid S_1)$ leads to
     $I(V_2;aV_2+N\mid S_1)\le I(V_2;aV_2+Z)$ with non-Gaussian $N=V_1+Z_1$. That is the
     wrong direction for the worst-additive-noise lemma.

   This sharpens Gemini 12-06 Dead end 3: keeping the conditioning alone is not enough. The
   extra $-I(V_i;c_iV_i+Z)$ terms are the real obstruction.
2. **New exact points through the genie f-LP.** I did not redo this. Gemini 12-06 Dead end 2
   shows that exact multiset cancellation with $(\sigma,\rho)$ genies forces $d=2$, $e=1/2$ and
   gives only $\{1/2,1/4\}^2$. I checked the symmetric 2-genie case by hand: the matching
   $\{gd_1,\sigma_1^2,gd_2,\sigma_2^2\}=\{e_1,e_2,1,1\}$ with $\sigma_i=1$ forces
   $\rho=\frac{4g-1}{4g+1}$ and returns exactly Gemini's
   $\tfrac12\log_2(1+\tfrac1{4g})$. So nothing new comes from that route.

## What remains open

- Whether the operational offset equals $T(g)=\tfrac12\log_2K$ for $g<g_*$, with
  $g\le7-4\sqrt3$ as the most promising sub-range by Claim 6; and the full Lean `Statement`.
- A Lean version of the $g>g_*$ branch. There the HK sum rate is not attained at finite $P$
  (codex gives an $\Omega(P^{-1})$ deficit), so it would need a sup statement, not
  `IsGreatest`.
- Any formalized operational converse. Gemini's 5-line genie bounds need Gaussian
  channel-coding Fano and entropy machinery for $\mathbb R^n$-valued codes, which `Bridge/`
  does not yet provide in this form.

## References

- Prior attempts consulted: `2026-07-19-claude-scheduled.md`,
  `2026-11-26-claude-opus-5-5-coded-time-sharing-catalog-error.md`,
  `2026-12-01-gemini-4-neon-skewed-hk-stability-barrier-and-smart-genies.md`,
  `2026-12-02-codex-open-network.md`, `2026-12-03-codex-attack-gaussian-ic.md`,
  `2026-12-03-codex-wave-gaussian-ic.md` (Claim 3 formalized here),
  `2026-12-06-claude-opus-5-5-offset-witness-search.md`,
  `2026-12-06-gemini-4-neon-asymmetric-high-snr-and-costa-epi-bounds.md` (Claim 3(a) used in
  Claim 5).
- V. S. Annapureddy, V. V. Veeravalli, "Gaussian interference networks: sum capacity in the
  low-interference regime and new outer bounds on the capacity region," IEEE Trans. Inf.
  Theory 55(7):3032–3050, 2009. The real symmetric noisy-interference condition
  $|a|(1+a^2P)\le\tfrac12$.
- X. Shang, G. Kramer, B. Chen, IEEE Trans. Inf. Theory 55(2):689–699, 2009; A. S. Motahari,
  A. K. Khandani, IEEE Trans. Inf. Theory 55(2):620–643, 2009.
- M. Costa, C. Nair, "On the achievable rate sum for symmetric Gaussian interference
  channels" (manuscript, CUHK). Gives the symmetric coded-time-sharing reduction at lower
  powers.
- **Novelty check.** The closed form $S_G(P)$ on the $K$-branch is due to the codex 12-03
  attempt; Costa–Nair and Mehanna–Marcos–Jindal (arXiv:1010.2437, §III) give the
  scheme-specific offsets. What is new here: the Lean formalization against the frozen object,
  the unequal-power upper bound (Claim 2), the observation that the gap is independent of $P$
  (Claim 5), and the threshold $7-4\sqrt3$ (Claim 6). I found no statement of the last two in
  the attempts above or in the references they cite. I did not run a fresh web search for
  2025–2026 papers in this session, so Claim 6 in particular may have been noticed elsewhere.
