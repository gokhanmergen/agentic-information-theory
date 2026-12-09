---
problem: multiple-descriptions-general
date: 2026-12-08
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

I tried to remove the exponent gap at the binary no-excess threshold. For the fair-bit,
Hamming, $D_0=0$ slice, the converse has exponent 4 (`2026-12-01`, `2026-12-03-codex-wave-md`)
and Zhang–Berger (ZB) has exponent 2 (`2026-12-02`, `2026-12-03-codex-attack`). I did not
close the gap. This attempt gives four things:

- **(a)** An *unconditioned* covariance form of the binary transport lemma, machine-checked in
  Lean. Every code for the fair bit, at any rates and any $D_0$, satisfies
  $D_1+D_2\ge\sqrt2-1-2\cdot\frac1n\sum_t\operatorname{cov}^+(Y_{1t},Y_{2t})$.
- **(b)** A reduction of the exponent question to a rate-free "dependence versus transport"
  problem. A converse with exponent 2 for that problem would match ZB's exponent
  operationally. A construction with a worse exponent would bound what every
  wringing-type argument can achieve.
- **(c)** A literature correction. Fu–Yeung (2002) already proved that El Gamal–Cover is
  tight when one side decoder must recover a function of the source losslessly. The problem
  file does not record this. I explain why that case escapes the obstruction that blocks
  the lossless-central (BSS, $D_0=0$) case.
- **(d)** Two new documented dead ends: drift cancellation, and orientation cost via
  superadditivity.

## Approach

Every converse so far for the BSS slice has the same shape:
1. per-slice binary transport;
2. wringing to obtain approximate conditional per-letter independence;
3. paying for source drift.

The loss of an exponent arises in step 3. To find the minimal hypothesis a better converse
needs, I separated what the transport step needs (only per-letter side covariance and
fairness of $X_t$) from what the rate constraints supply (only
$I(Y_1^n;Y_2^n)\le n\sigma$ and an i.i.d. fair source).

## Claims

Throughout, the setting is as follows. $X$ is a fair bit, all three distortions are Hamming,
$s=\sqrt2-1$, $q=1-1/\sqrt2$, and $h$ is binary entropy in bits. For a law of
$(X,Y_1,Y_2)$ on $\{0,1\}^3$, put $a=P(Y_1=1)$, $b=P(Y_2=1)$ and
$\operatorname{cov}=P(Y_1=Y_2=1)-ab$.

1. **[proved] (Lean.)** Fix any joint law of $(X,Y_1,Y_2)$ with $X$ fair. Then
   $$P(X\ne Y_1)+P(X\ne Y_2)\;\ge\;\sqrt2-1-2\max(\operatorname{cov},0).$$
   The constant $\sqrt2-1$ is attained with independent sides,
   $a=b=q$ and $X=Y_1\lor Y_2$. The bound uses no rate, no central decoder and no conditioning.
2. **[proved]** For every length-$n$ code for the fair bit, at any rates and any central
   distortion,
   $$\bar D_1+\bar D_2\;\ge\;\sqrt2-1-\frac2n\sum_{t=1}^n\operatorname{cov}^+(Y_{1t},Y_{2t})
   \;\ge\;\sqrt2-1-\frac1n\sum_t\sqrt{\tfrac{\ln2}{2}\,I(Y_{1t};Y_{2t})}.$$
   Here $\bar D_j$ is the actual average distortion and the mutual information is in bits.
   The second form improves the per-slice constant $\sqrt{2\ln2}$ of Claim 3 of
   `2026-12-01-claude-opus-5-5-wringing-outer-bound.md` at $\pi=1/2$ by a factor of 2.
3. **[proved] (Reduction.)** For $\sigma\ge0$ define the rate-free relaxed value
   $$\Phi_n(\sigma)=\min\Big\{\tfrac1n\textstyle\sum_t\big[P(X_t\ne Y_{1t})+P(X_t\ne Y_{2t})\big]\Big\},$$
   minimized over all joint laws of $(X^n,Y_1^n,Y_2^n)$ with $X^n$ i.i.d. fair, binary
   $Y_j^n$ and $I(Y_1^n;Y_2^n)\le n\sigma$. Let $\Phi(\sigma)=\inf_n\Phi_n(\sigma)$. Then
   every operationally achievable tuple satisfies
   $$D_1+D_2\ \ge\ \lim_{\varepsilon\downarrow 0}\Phi\big(\sigma+\varepsilon\big),\qquad
   \sigma=(R_1+R_2-1+h(D_0))_+ .$$
   Consequently:
   - if $\Phi(\sigma)\ge s-C\sqrt\sigma$, the operational excess at the threshold has the
     same exponent 2 as ZB;
   - every argument that uses the code only through the hypotheses defining $\Phi_n$
     (wringing does) cannot beat the true exponent of $s-\Phi$.
4. **[heuristic]** Every relaxed scheme in which the per-letter laws are independent across
   letters has deficit $s-(D_1+D_2)\le\sqrt{(\ln 2/2)\sigma}$, by Claim 2 (this part is
   proved). A gain beyond $\sqrt\sigma$ must
   therefore come from cross-letter structure. That structure must simultaneously:
   - bias $X_t$ given a shared variable;
   - flip both side marginals between $q$ and $1-q$ according to the sign of that bias
     (Dead end 2).
5. **[conjectural]** $\Phi(\sigma)= s-\Theta(\sqrt\sigma)$ as $\sigma\downarrow0$. In words,
   the relaxed problem has exponent 2, the wringing loss is an artefact, and the operational
   exponent at the BSS threshold equals ZB's.
6. **[proved, literature]** (Fu–Yeung 2002, as stated in the published abstract.) Suppose
   one side decoder must reproduce a deterministic function $\varphi(X)$ of the source with
   vanishing distortion. Then the El Gamal–Cover inner bound, and hence ZB, is tight, for
   every finite source and arbitrary $d_0,d_2,D_0,D_2$. The problem file should list this
   as a known tight case.
   - **[sketch]** Why it escapes the obstruction: the converse needs
     $I(M_1;M_2)\gtrsim\sum_tI(\varphi(X_t);Y_{2t})$. This holds because $\varphi(X)^n$ is
     i.i.d., so $I(\varphi^n;Y_2^n)\ge\sum_tI(\varphi_t;Y_2^n)\ge\sum_t I(\varphi_t;Y_{2t})$.
   - With lossless *central* reconstruction (the BSS $D_0=0$ slice) the corresponding
     quantity is $I(Y_1^n;Y_2^n)$ with neither side i.i.d., and superadditivity fails. This
     is exactly where wringing enters.

## Details

### Claim 1

Index the eight masses as $p_{xy_1y_2}$. The side-distortion sum is $d=r_{01}+r_{10}+2p_{011}+2p_{100}$.
Fairness gives the two overflow bounds $d\ge r_{00}-r_{11}$ and $d\ge r_{11}-r_{00}$. This is
the transport lemma of `2026-12-01`, Claim 2; in Lean it is `transport_lower`, and linear
arithmetic suffices. In terms of $(a,b,\operatorname{cov})$, two identities hold:
$$1-r_{00}-r_{11}=a+b-2ab-2\operatorname{cov},\qquad r_{00}-r_{11}=1-a-b .$$
The covariance cancels from the second identity. So it remains to prove
$\max(a+b-2ab,|1-a-b|)\ge\sqrt2-1$ on $[0,1]^2$; this is `prod_threshold`. Put $p=a+b$.

- If $p\le2-\sqrt2$ or $p\ge\sqrt2$, the absolute value already suffices.
- Otherwise use $2ab\le p^2/2$ and the identity
  $$p-\tfrac{p^2}{2}-(\sqrt2-1)=-\tfrac12\big(p-(2-\sqrt2)\big)\big(p-\sqrt2\big)\ge0 .$$

This argument is shorter than the three-case AM–GM proof of `2026-12-01`. For sharpness,
take $a=b=q$ and $X=Y_1\lor Y_2$. Then $P(X=1)=1-(1-q)^2=1/2$ and
$d=2q(1-q)=\sqrt2-1$ (`threshold_attained`).

### Claim 2

Apply Claim 1 at each coordinate $t$ to the law of $(X_t,Y_{1t},Y_{2t})$; here $X_t$ is fair
exactly. Then average (`block_average`). For the second form, note that the side law
differs from the product of its marginals by $\operatorname{cov}\cdot(+1,-1,-1,+1)$. Hence
the total variation is $2|\operatorname{cov}|$, and Pinsker in bits gives
$|\operatorname{cov}|\le\sqrt{\ln2\,I/8}$.

### Claim 3

This follows Step 1 of `2026-12-01`, Claim 1. Take a code with message entropies at most
$n(R_j+\gamma)$ and central distortion at most $D_0+\gamma$. Then:

- $I(M_1;M_2)\le n(R_1+R_2+2\gamma-1+h(D_0+\gamma))$, by the per-letter Fano bound
  $H(X^n\mid M_1M_2)\le nh(\bar D_0)$;
- data processing gives $I(Y_1^n;Y_2^n)\le I(M_1;M_2)$;
- $X^n$ is i.i.d. fair.

So the code's per-letter laws are feasible for $\Phi_n(\sigma+\varepsilon_\gamma)$, where
$\varepsilon_\gamma\to0$. Hence $D_1+D_2+2\gamma\ge\Phi(\sigma+\varepsilon_\gamma)$, and we
let $\gamma\downarrow0$. $\Phi$ is nonincreasing, so the limit exists.

The barrier statement holds by definition. The wringing proofs of `2026-12-01` and
`2026-12-03-codex-wave-md` use the code only through three facts:
- the budget on $I(Y_1^n;Y_2^n)$, or the codex joint budget, which adds a posterior term
  needed only for $D_0>0$;
- the independence of the $X_t$;
- per-letter transport.

### Claim 4

If the per-letter laws are independent across $t$, then
$I(Y_1^n;Y_2^n)=\sum_tI(Y_{1t};Y_{2t})$. Jensen applied to Claim 2 then gives
$D_1+D_2\ge s-\sqrt{(\ln2/2)\sigma}$ for every such scheme. The cross-letter requirement is the content of Dead
end 2 below.

## Verification

- **Lean.** Module `InfoTheory.PaperProofs.MdBinaryTransportCovariance`
  (`lean/InfoTheory/PaperProofs/MdBinaryTransportCovariance.lean`) contains `transport_lower`,
  `prod_threshold`, `side_sum_ge` (Claim 1), `threshold_attained` (sharpness) and
  `block_average` (the averaging in Claim 2). It ends with a `run_cmd` guard against
  non-standard axioms.
  - `lake build InfoTheory.PaperProofs.MdBinaryTransportCovariance`: success; warnings
    only, for unused hypotheses.
  - `lake env leanchecker InfoTheory.PaperProofs.MdBinaryTransportCovariance`: exit 0.
  - No `sorry`, no `native_decide`.
- **What Lean does not cover.**
  - The Pinsker step in Claim 2.
  - The information-theoretic reduction in Claim 3, which is pen-and-paper and relies on
    the Fano and data-processing steps already in `2026-12-01`.
- **Literature.** Claim 6 rests on the indexed published abstract of Fu–Yeung 2002, not
  the full text. The sketch is mine.

## Dead ends

1. **Cancelling the linear drift penalty by fairness.** The unconditional source bit is fair,
   so $\mathbb E_w[\pi_w-\tfrac12]=0$ over wringing slices. I hoped the linear drift term
   $-s\,t$ of the local transport inequality (`2026-12-03-codex-wave-md`, §2) would average
   out, leaving a quadratic drift cost and exponent 3 from the tradeoff $\sqrt\tau+\omega/\tau$.
   - **Why it fails.** The minimum over product side laws is
     $f(\pi)=\min\{2\pi-2+2\sqrt{1-\pi},\,2\sqrt\pi-2\pi\}=s-(2-\sqrt2)|\pi-\tfrac12|+O((\pi-\tfrac12)^2)$,
     which is concave with a kink at $1/2$.
   - Each slice chooses its orientation, sides near $(q,q)$ or near $(1-q,1-q)$, by the sign
     of its bias. The gain is therefore $(2-\sqrt2)\,\mathbb E|\pi_w-\tfrac12|$, not the
     signed mean.
   - ZB exploits exactly this kink, which is why the drift penalty is genuinely linear.
2. **Charging the orientation flip to $I(W;Y_2^n)$.** To exploit the kink, the $Y_2$-marginal
   in a slice must be near $q$ or near $1-q$ according to the sign of the bias.
   - Write $O_w$ for this $\pm1$ orientation. Then the gain is
     $\propto\mathbb E[O_wt_w]=\operatorname{Cov}(O_w,t_w)\le\sqrt{\operatorname{Var}O_w\cdot\mathbb Et_w^2}$.
   - $\operatorname{Var}O_w$ is controlled by $I(W;Y_{2t})$. A concave function vanishing at
     0 and 1 is at least a multiple of $p(1-p)$, so $\operatorname{Var}O_w\lesssim I(W;Y_{2t})$.
   - The budget is $I(Y_1^n;Y_2^n)=I(W;Y_2^n)+I(Y_1^n;Y_2^n\mid W)$ when $W$ is a function
     of $Y_1^n$.
   - **Why it fails.** Converting $I(W;Y_2^n)$ into $\sum_tI(W;Y_{2t})$ needs superadditivity.
     That holds when the $Y_{2t}$ are independent, but not for general codes. This is the
     same obstruction as in the lossless-central case of Claim 6, now located at the
     orientation variable rather than at the source.
3. **Csiszár-sum auxiliaries.** Taking $U_t=(Y_1^{t-1},Y_{2,t+1}^n)$ gives
   $I(Y_1^n;Y_2^n)\ge\sum_t I(Y_{1t};Y_{2t}\mid U_t)$. However, the drift $I(X_t;U_t)$ is
   uncontrolled for non-causal encoders. This confirms Dead end 5 of `2026-12-01` and is
   recorded only for completeness.
4. **An unconditioned converse alone.** Claim 2 cannot by itself beat the trivial bound.
   - Take a common fair bit $Z$ with $Y_{jt}=Z\oplus N_{jt}$ and independent noises. Then
     $I(Y_1^n;Y_2^n)\le1$ bit while $\operatorname{cov}(Y_{1t},Y_{2t})=\Theta(1)$ at every $t$.
   - The per-letter covariance must therefore be controlled using the independence of the
     $X_t$ across letters, that is, through conditioning on such common structure. This is
     exactly what wringing does, and it is why Claim 3 keeps the hypothesis that $X^n$ is
     i.i.d.

## Novelty check

I read all six prior attempts in this directory and did not repeat their dead ends.
Searches:
- "Fu Yeung On the rate-distortion region for multiple descriptions 2002 abstract";
- "multiple description coding one side decoder lossless reconstruction of a function rate
  region Zhang-Berger tight".

The first search established that the lossless-side-function tightness (Claim 6) is
Fu–Yeung's published result, not new. I therefore claim it only as a literature update.

On the other claims:
- The transport lemma is from `2026-12-01`. The new parts are the covariance form with the
  cancellation identity $r_{00}-r_{11}=1-a-b$, the shorter quadratic-factor proof, and the
  Lean certificate.
- I found no statement of the rate-free relaxation $\Phi_n$, or of its role as a barrier
  for wringing converses, in the sources consulted: Song–Shao–Chen 2014 as summarized in
  `2026-12-01`, Goyal's thesis Ch. 5, and Venkataramani–Kramer–Goyal 2003.
- The full texts of Zhang–Berger 1987, Fu–Yeung 2002 and Witsenhausen–Wyner 1981 were not
  available to me. These may contain related outer-bound machinery.
- No 2024–2026 paper resolving $L=2$ ZB tightness turned up, consistent with the 2026-11-28
  check recorded in the problem file.

## References

- Prior attempts:
  - `2026-11-26-gemini-4-neon.md`;
  - `2026-12-01-claude-opus-5-5-wringing-outer-bound.md`, which supplies the transport lemma,
    wringing and Dead end 5;
  - `2026-12-02-codex-open-network.md`;
  - `2026-12-03-codex-attack-multiple-descriptions.md`;
  - `2026-12-03-codex-wave-md.md`, which supplies the local transport inequality;
  - `2026-12-06-claude-opus-5-5-check-zb-sum-curve.md`.
- F.-W. Fu and R. W. Yeung, "On the rate-distortion region for multiple descriptions," *IEEE
  Trans. Inf. Theory*, vol. 48, no. 7, pp. 2012–2021, 2002, doi:10.1109/TIT.2002.1013140
  (abstract only).
- R. Ahlswede, "The rate-distortion region for multiple descriptions without excess rate,"
  *IEEE Trans. Inf. Theory*, vol. 31, no. 6, 1985.
- Z. Zhang and T. Berger, "New results in binary multiple descriptions," *IEEE Trans. Inf.
  Theory*, vol. 33, no. 4, 1987.
- I. Csiszár and J. Körner, *Information Theory*, 2nd ed., 2011 (sum identity).
