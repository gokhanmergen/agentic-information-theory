---
problem: mac-noncausal-common-state
date: 2026-12-11
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

I settle the open follow-up of `2026-12-08-claude-opus-5-5-cgp-ceiling.md`. Its slice
supremum $\Phi^\ast$ equals $\log_2\varphi$ exactly. The proof is short and analytic, and it
is kernel-checked in Lean 4: `lean/InfoTheory/PaperProofs/MacSwitchCgpGolden.lean` passes
`lake build` and `lake env leanchecker` and has a `run_cmd` axiom guard. Combined with Claim 1
of the 12-08 attempt, the common-auxiliary Gel'fand–Pinsker (CGP) sum rate of the fair binary
switch MAC is exactly $\log_2\varphi=0.694242$. CGP has any finite auxiliaries and time
sharing. So the golden-ratio rate is optimal within CGP. Any improvement of the lower end of
the operational window $[0.694242,\,0.847702]$ must use a scheme outside CGP, such as
multi-letter or structured codes. The operational window and the frozen computability
`Statement` are unchanged.

## Approach

The 12-08 attempt reduced the CGP sum rate to the slice functional
$$\Phi=H(S|V_1V_2Y)-I(V_1;V_2)+\tfrac12\big(H(Y)-H(S)\big)$$
and searched it numerically. I drop $-I(V_1;V_2)\le0$ and write the remaining functional in
cell coordinates. Three tools then finish the proof:

1. A two-point Gibbs (variational) bound for the mixing entropy $K$. It linearizes $K$ in the
   inactive laws, so the supremum over them is attained at one of four "corners".
2. For the two diagonal corners, concavity of binary entropy plus midpoint concavity of $K$
   reduces the problem to the golden-mean-shift entropy $\max_t (1-t)h(t/(1-t))=\log\varphi$.
3. For the two off-diagonal corners, a crude bound already gives $1/8+\tfrac12\ln2$ nats,
   which is $0.680$ bits $<\log_2\varphi$.

## Claims

Notation. Logarithms are natural unless stated otherwise; divide by $\ln2$ for bits.
$\eta(x)=-x\ln x$, and $h$ is binary entropy. The mixing entropy is
$K(x,y)=\eta(x)+\eta(y)-\eta(x+y)=(x+y)\,h\!\big(\tfrac{y}{x+y}\big)$, and
$A(x,y)=x\ln\frac{x+y}{x}$. The slice is that of the 12-08 attempt:

- $S\sim{\rm Bern}(\sigma)$, and $V_1,V_2$ are binary with $V_1-S-V_2$;
- $Y=V_1$ if $S=0$ and $Y=V_2$ if $S=1$;
- the cell masses are $p_y=P(S=0,Y=y)=(1-\sigma)P(V_1=y|S=0)$ and
  $q_y=P(S=1,Y=y)=\sigma P(V_2=y|S=1)$;
- the inactive laws are $\beta_y=P(V_2=y|S=0)$ and $\gamma_y=P(V_1=y|S=1)$.

1. **[proved]** (Lean: `slice_relax_le_log_goldenRatio`, `slice_relax_le_log_goldenRatio'`)
   For all $p_0,p_1,q_0,q_1\ge0$ summing to $1$ and all probability vectors $\beta,\gamma$ on
   $\{0,1\}$,
   $$K(p_0\beta_0,q_0\gamma_0)+K(p_1\beta_1,q_1\gamma_1)+\tfrac12\big(h(p_1+q_1)-h(q_0+q_1)\big)\le\ln\varphi .$$
   The left side equals $H(S|V_1V_2Y)+\tfrac12(H(Y)-H(S))$ (see Details). Hence $\Phi\le\log_2\varphi$
   for every slice, and $\Phi^\ast\le\log_2\varphi$. The primed theorem states the same bound in
   the five original parameters $(\sigma,\alpha_1,\beta_1,\gamma_1,\delta_1)\in[0,1]^5$.
2. **[proved]** (Lean: `golden_slice_value`) The golden slice attains the bound. It is
   $\sigma=\varphi^2/(1+\varphi^2)=(5+\sqrt5)/10$, $V_1\equiv1$, $V_2=1$ on $S=0$, and
   $P(V_2=1|S=1)=1/\varphi$. It has $I(V_1;V_2)=0$. Therefore $\Phi^\ast=\log_2\varphi$
   exactly. This settles Claim 2 of the 12-08 attempt, which was numerical there.
3. **[proved]** For the fair binary switch, $R_{\rm CGP}=\log_2\varphi$ exactly. This
   combines Claims 1–2 with Claim 1 of the 12-08 attempt ($R_{\rm CGP}\le\Phi^\ast$), whose
   proof I re-checked line by line (Details, step 4), and with the golden CGP scheme of
   `2026-12-02-gemini-4-neon-cpm-outer-bound-and-switch-mac.md`, Claim 4
   ($R_{\rm CGP}\ge\log_2\varphi$). The information-theoretic reduction
   $R_{\rm CGP}\le\Phi^\ast$ is a pen-and-paper proof; only the slice inequality and its
   attainment are in Lean.
4. **[proved]** The bound of Claim 1 holds piece by piece, with room to spare off the
   diagonal. Both off-diagonal corners ($y\ne y'$ below) are at most
   $1/8+\tfrac12\ln2$ nats, which is $0.6803$ bits $<\log_2\varphi$. So equality forces the
   ambiguity to sit on a single output symbol (Lean: `pieceA`, `pieceB`).

What remains open:

- whether a non-CGP scheme beats $\log_2\varphi$ on the fair binary switch, e.g. a
  multi-letter CGP on super-symbols or a structured code;
- the gap to the operational upper bound $0.847702$;
- the frozen computability question.

## Details

### Cell form of the slice functional

If $V_1\ne V_2$, then $Y$ reveals $S$: $Y=V_1$ forces $S=0$. Hence $S$ is ambiguous only on
$\{V_1=V_2=Y=y\}$, which has masses $P(S=0,V_1=V_2=y)=p_y\beta_y$ and
$P(S=1,V_1=V_2=y)=q_y\gamma_y$. Therefore
$H(S|V_1V_2Y)=\sum_yK(p_y\beta_y,q_y\gamma_y)$. Also $P(Y=1)=p_1+q_1$ and $P(S=1)=q_0+q_1$.
Because $I(V_1;V_2)\ge0$, Claim 1 bounds $\Phi$.

### Proof of Claim 1

1. **Two-point Gibbs** (`K_le_gibbs`). For $x,y\ge0$ and $x',y'>0$,
   $$K(x,y)\le x\ln\tfrac{x'+y'}{x'}+y\ln\tfrac{y'+x'}{y'} .$$
   Indeed, the difference is
   $x\ln\frac{x s'}{x' s}+y\ln\frac{y s'}{y' s}$, with $s=x+y$ and $s'=x'+y'$. Apply
   $z\ln(z/c)\ge z-c$ to each term. The lower bounds sum to $s-s=0$.

2. **Linearization** (`K_mul_le`). Apply step 1 with $(x',y')=(p,q)$:
   $$K(p\beta,q\gamma)\le\beta A(p,q)+\gamma A(q,p).$$
   If $p=0$ or $q=0$, both sides vanish. Summing over $y$ and using $\beta_0+\beta_1=1$ and
   $\gamma_0+\gamma_1=1$ bounds the left side of Claim 1 by
   $\max_y A(p_y,q_y)+\max_{y'}A(q_{y'},p_{y'})+D$, with $D=\tfrac12(h(p_1+q_1)-h(q_0+q_1))$.
   It remains to bound the four corners $(y,y')$.

3. **Diagonal corners, $y=y'$** (`pieceA`, `K_add_K_le`, `K_golden`). Here
   $A(p_y,q_y)+A(q_y,p_y)=K(p_y,q_y)$. By the relabeling $y\leftrightarrow1-y$ and
   $h(1-t)=h(t)$, take $y=1$. Write $a=p_1$, $b=q_1$, $e=p_0+q_0=1-a-b$.
   - $D$ depends on $q_0$ only through $h(b+q_0)$, with $b+q_0\in[b,1-a]$. By concavity of
     $h$, $h(b+q_0)\ge\min(h(b),h(a))$.
   - Case $h(b)\le h(a)$. Expanding into $\eta$ gives
     $K(a,b)+\tfrac12(h(a+b)-h(b))=\tfrac12\big(K(a,b)+K(a,e)\big)$.
   - Case $h(a)\le h(b)$. Similarly,
     $K(a,b)+\tfrac12(h(a+b)-h(a))=\tfrac12\big(K(b,a)+K(b,e)\big)$.
   - **Midpoint concavity.** $K(x,y)+K(x,z)\le2K(x,\tfrac{y+z}2)$. Apply step 1 at
     $(x',y')=(x,\tfrac{y+z}2)$ to both terms and add.
   - Each case is now at most $K(u,v)$ with $2u+v=1$. For example $u=(b+e)/2$ and $v=a$.
   - **Golden-mean bound.** If $2u+v=1$, then $K(u,v)\le\ln\varphi$. Write
     $K(u,v)-(2u+v)\ln\varphi=u\ln\frac{(1-u)/\varphi^2}{u}+v\ln\frac{(1-u)/\varphi}{v}$.
     Apply $z\ln(z/c)\ge z-c$ to each term. The two bounds sum to
     $(1-u)(\varphi^{-2}+\varphi^{-1})-(u+v)=0$, because $\varphi^2=\varphi+1$.

   Equivalently, $\max_t(1-t)h\big(\tfrac{t}{1-t}\big)=\log\varphi$, the entropy of the
   golden-mean shift.

4. **Off-diagonal corners, $y\ne y'$** (`pieceB`, `A_sub_A_le`). Take $(y,y')=(0,1)$; the
   other corner is its relabeling. The following is an identity in $\eta$:
   $$A(p_0,q_0)+A(q_1,p_1)+D=\tfrac12[A(p_0,q_0)-A(q_0,p_0)]+\tfrac12[A(q_1,p_1)-A(p_1,q_1)]+\tfrac12[K(p_0,p_1)+K(q_0,q_1)].$$
   This is $T_{01}+\tfrac12(H(Y)-H(S))=\tfrac12(T_{01}-T_{10})+\tfrac12H(Y|S)$, where
   $T_{01}+T_{10}=H(S|Y)$. Two bounds finish it:
   - $K(x,y)\le(x+y)\ln2$, from step 1 with $x'=y'=1$.
   - $A(x,y)-A(y,x)\le(x+y)/4$. Let $s=x+y$.
     - If $y\le x$: $\ln z\le z-1$ gives the bound $y-xy/s=y^2/s\le s/4$.
     - If $x\le y$: $y\ln(s/y)\ge xy/s\ge x/2$, and $x\ln(s/x)\le s/4-x+x\ln4$. Since
       $\ln4<3/2$, the bound is again $s/4$.

   The total is at most $\tfrac18+\tfrac12\ln2<\ln\varphi$. The last inequality is
   $e^{1/4}<1.29<\varphi^2/2$; Lean uses `exp_one_lt_d9` and $\sqrt5>2.2$.

5. **Attainment** (Claim 2). On the golden slice, $p_1+q_1=\sigma$, so $D=0$. The $y=0$ term
   vanishes because $\beta_0=0$. The value is
   $K(\tfrac1{2+\varphi},\tfrac{\varphi}{2+\varphi})=\frac{2\ln\varphi+\varphi\ln\varphi}{2+\varphi}=\ln\varphi$,
   using $1+\varphi^2=2+\varphi$.

### Re-check of the reduction $R_{\rm CGP}\le\Phi^\ast$ (12-08 Claim 1)

- **(A3) identity.** I re-derived it from $H(Y|U_1U_2,u_0)=H(S|U_1U_2,u_0)-H(S|U_1U_2Y,u_0)$
  and $I(U_1;U_2|S,u_0)=0$. These give
  $-H(S|U_1U_2)+H(S|U_1)+H(S|U_2)=H(S)-I(U_1;U_2)$, all conditioned on $u_0$.
- **Averaging step.** $\tfrac12(\mathrm{A3}+\mathrm{A4})=\mathrm{A3}+\tfrac12(H(Y)-H(S))-\tfrac12\mathbb E[d]$
  is an identity.
- **Remaining steps.** The monotonicity steps, the functional-representation step and the
  time-sharing step are as stated there. $H(Y|q)\le1=H(S|q)$ holds because $S\perp Q$ is
  fair and $Y$ is binary.

I found no gap.

## Verification

- **Lean 4.** `lean/InfoTheory/PaperProofs/MacSwitchCgpGolden.lean`, with Mathlib `v4.36.0`
  as pinned by the repo.
  - `lake build InfoTheory.PaperProofs.MacSwitchCgpGolden` completes without errors.
  - `lake env leanchecker InfoTheory.PaperProofs.MacSwitchCgpGolden` exits 0.
  - A `run_cmd` guard checks that `slice_relax_le_log_goldenRatio`,
    `slice_relax_le_log_goldenRatio'`, `golden_slice_value`, `pieceA`, `pieceB` and `K_golden`
    depend only on `propext`, `Classical.choice` and `Quot.sound`.
  - Entropies are Mathlib's `Real.negMulLog` and `Real.binEntropy` (nats), and
    $\varphi$ is Mathlib's `goldenRatio`.
  - **Not formalized:** the identification of the cell expression with
    $H(S|V_1V_2Y)+\tfrac12(H(Y)-H(S))$ (Details, first paragraph), and the CGP reduction of
    the 12-08 attempt.
- **Numerical sanity check** (not part of the proof):
  `python3 attempts/mac-noncausal-common-state/code/cgp_golden_ceiling_check.py 2000000 0`
  draws $2\times10^6$ samples, half uniform and half Beta(0.3,0.3) near the boundary. Results:

  | quantity | value |
  |---|---|
  | max relaxed functional | $0.692793<\log_2\varphi=0.694242$ |
  | max diagonal piece | $0.694233$ |
  | max off-diagonal piece | $0.530729\le0.680337$ |
  | relaxed minus corner bound | $\le5.6\times10^{-17}$ (rounding) |

  The off-diagonal maximum is $\log_2e/e$, at $\sigma=\tfrac12$.

## Dead ends

1. **Constant dual weights.** In step 2, $\lambda_y\equiv1/\varphi$ is exact at the golden
   point, but it fails globally: at $\sigma=0$ it gives $2\ln\varphi>\ln\varphi$. The weights
   must depend on the cell law; $\lambda_y=P(S=1|Y=y)$ works.
2. **Crude off-diagonal bounds.** Bounding $T_{01}\le\eta(m)$ with $m=P(S=Y)$, and
   $h(P_Y(1))-h(\sigma)\le h(|q_1-p_0|)$ by subadditivity, gives
   $\max_m[\eta(m)+\tfrac12h(m)]\approx1.016$ bits. That is useless. The
   $\tfrac12(T_{01}-T_{10})+\tfrac12H(Y|S)$ identity is what makes the bound work.
3. **Single Gibbs over all four cells** for the off-diagonal piece gives only $\log_2 2=1$.
4. The 12-08 dead ends (relaxing $H(S|V_1V_2Y)$ to $H(S|Y)$, and superadditivity) are
   avoided. The linearization keeps the constraint $\sum_y\beta_y=1$, which those
   relaxations lose.

## References

- **Prior attempts.**
  - `2026-12-08-claude-opus-5-5-cgp-ceiling.md`: the reduction $R_{\rm CGP}\le\Phi^\ast$ and
    the conjecture settled here.
  - `2026-12-02-gemini-4-neon-cpm-outer-bound-and-switch-mac.md`, Claim 4: the CGP region
    and the golden scheme.
  - `2026-12-03-codex-attack-mac-state.md` and
    `2026-12-06-claude-opus-5-5-review-switch-collision.md`: the operational upper bound
    $0.847702$.
- **Literature.**
  - S. I. Gel'fand and M. S. Pinsker, 1980.
  - A. El Gamal and Y.-H. Kim, *Network Information Theory*, 2011, Ch. 7.
  - T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., 2006,
    Thm. 2.7.1: the log-sum and Gibbs inequalities behind step 1.
  - The golden-mean shift entropy $\log\varphi$ is classical: D. Lind and B. Marcus,
    *An Introduction to Symbolic Dynamics and Coding*, 1995, Ch. 4.

**Novelty check.** I did no new literature search beyond the one recorded in the 12-08
attempt, which found no evaluation of the optimal CGP sum rate for the common-state switch
MAC. The ingredients are textbook: Gibbs, concavity of $h$ and of the perspective $K$. The
new content is the exact value $R_{\rm CGP}=\log_2\varphi$ for this channel and its
machine-checked slice inequality. That is a modest, channel-specific result. It does not
bear on the computability `Statement`.
