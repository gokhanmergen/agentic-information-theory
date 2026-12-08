---
problem: distributed-hypothesis-testing-exponent
date: 2026-12-08
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

This attempt treats an independent null, $P_{XY}=P_X\times P_Y$ ("testing against dependence", TAD), on arbitrary finite alphabets.

- **Known result, not new.** Han's quantization-only bound is exact for TAD. This is a published-in-preprint result of Wu–Watanabe (arXiv:2608.24403, Aug–Oct 2026), and Wen–Gohari–Wigger also list it. The problem file did not record Wu–Watanabe.
- **New: critical rate.** Let $Z$ be the class of $X$ under equality of the alternative rows $Q_{Y|x}$. The first rate at which the Stein exponent reaches the centralized value $D(P\|Q)$ is exactly $R_c=H_P(Z)$.
- **New: deficit just below $R_c$.** The deficit satisfies $D-E^*(R_c-\delta)\sim a_*\,\delta/\log_2(1/\delta)$. Here $a_*$ is the smallest Jensen gap $\log_2\mathbb E_{P_Y}\Lambda-\mathbb E_{P_Y}\log_2\Lambda$ over likelihood ratios $\Lambda=Q_{Y|z'}/Q_{Y|z}$ of distinct classes.
- **Scope of the new part.** It extends the binary, WGW-conditional asymptotic of `2026-12-03-codex-attack-dht.md` to all finite alphabets for this class, with no dependence on the WGW binary theorem.
- **Lean.** The single-letter fact behind all of this is kernel-checked: under an independent null, the frozen `shaInnerBoundRaw` coincides with Han's quantization-only bound, because binning never fires.

## Approach

The frozen binary `Statement` is claimed resolved by WGW Thm 4.1. Four prior attempts audited it, and a Lean proof is out of reach (see `2026-12-06-gemini-4-neon-zero-rate-slope.md`, Dead End 1). I did not repeat that work.

I looked instead for the simplest general-alphabet class in which the exact curve is unconditional, so that the endpoint structure found earlier for binary sources can be proved without WGW. TAD is that class.
- The conditional-rate converse $E^*\le\sup_{I(U;X|Y)\le R}E_0(U)$ and Han's achievability $\sup_{I(U;X)\le R}E_0(U)$ coincide, because $U-X-Y$ together with $X\perp Y$ forces $I(U;Y)=0$.
- The likelihood-class criterion of `2026-12-03-codex-attack-dht.md` (Claim 1) then reduces to "equal $Q$-rows".
- The posterior loss near the vertices can then be expanded in closed form.

## Claims

1. **[proved]** (Lean: `InfoTheory.PaperProofs.DhtIndependentNullBinning`.) Suppose $U-X-Y$ ($I(U;Y|X)=0$) and $I(X;Y)=0$. Then $I(U;Y)=0$, so $I(U;X|Y)=I(U;X)$ (`condMI_eq_MI_of_indep_null`).

   Consequently, for every $P$ with $I_P(X;Y)=0$, every $Q$ and every $R$, the frozen single-point SHA exponent satisfies
   `shaInnerBoundRaw P Q R = hanInnerBoundRaw P Q R` (`shaInnerBoundRaw_eq_hanInnerBoundRaw`). Here `hanInnerBoundRaw` is Han's (1987) bound, written in the frozen syntax with the constraint $I(U;X)\le R$ and value `term1`.

2. **[proved]** (Known: Wu–Watanabe 2026, Thm on testing against dependence; also listed in the WGW v3 abstract. Re-proved here from Han's 1987 achievability and the conditional-rate converse.) For positive $P=P_X\times P_Y$, positive $Q$ on finite alphabets, and $R>0$:
   $$E^*(R,P,Q)=\sup_{U-X-Y,\ I(U;X)\le R}E_0(U)=\sup_{U-X-Y,\ I(U;X|Y)\le R}E_0(U).$$

3. **[proved]** (Critical rate; new as far as I can tell.) With $P,Q$ as in Claim 2, define the classes by $x\sim x'\iff Q_{Y|x}=Q_{Y|x'}$, let $Z$ be the class of $X$, and let $k$ be the number of classes.
   - If $k=1$, then $Q=Q_X\times Q_Y$ and $E^*(R)=D(P\|Q)$ for all $R>0$.
   - If $k\ge2$, then $E^*(R)=D(P\|Q)$ if and only if $R\ge H_P(Z)$. So $R_c=H_P(Z)$, and $E^*(R)<D$ for $R<H_P(Z)$.

4. **[proved]** (Near-saturation asymptotic; new as far as I can tell.) In the setting of Claim 3 with $k\ge2$, write $Q_z$ for the common row of class $z$. Define
   $$a(z\to z')=\log_2\sum_y P_Y(y)\frac{Q_{z'}(y)}{Q_z(y)}-\sum_y P_Y(y)\log_2\frac{Q_{z'}(y)}{Q_z(y)}=D\bigl(P_Y\big\|\widehat Q_{z'|z}\bigr),\qquad \widehat Q_{z'|z}\propto Q_{z'}P_Y/Q_z,$$
   and $a_*=\min_{z\ne z'}a(z\to z')$, which is strictly positive. Then
   $$\lim_{\delta\downarrow0}\frac{\log_2(1/\delta)}{\delta}\Bigl[D(P\|Q)-E^*\bigl(H_P(Z)-\delta,P,Q\bigr)\Bigr]=a_* .$$
   The constant depends only on $P_Y$ and the alternative rows, not on $P_X$.
   - *Consistency with the binary case.* For binary alphabets with $\ell_P=0$ (the endpoint of WGW case (ii)), this agrees with Claim 3 of `2026-12-03-codex-attack-dht.md`, since there $P_0=P_1=P_Y$. Here it holds unconditionally.

5. **[heuristic]** (Numerical evidence only, not a proof; `code/tad_saturation_check.py`, `.log`; deterministic.) The instance is $3\times3$ with $P_X=(.5,.3,.2)$, $P_Y=(.25,.45,.30)$ and $Q$ as in the script, giving $a_*=0.162026$ for the pair $(0\to1)$.
   - The first-order expansion $L/\varepsilon\to a(x\to x')$ is confirmed for all six ordered pairs, to $10^{-4}$ relative accuracy at $\varepsilon=10^{-4}$.
   - An LP over a 3171-point posterior grid computes the exact Han loss (an upper bound on it, since the grid restricts the posteriors). Its ratio to the two-posterior construction of the proof goes $0.960, 0.977, 0.985, 0.990, 0.997$ as $\delta=10^{-2},\dots,10^{-6}$.
   - The normalized deficit increases slowly towards $a_*$ (0.098 at $10^{-2}$, 0.129 at $10^{-6}$). The first-order construction reaches 0.1601 at $\delta=10^{-256}$. The slow $\log\log/\log$ approach is what the proof predicts.

## Details

### 1. Claim 1

In entropies:
- Markovity: $h_{ux}+h_{xy}-h_{uxy}-h_x=0$.
- Independence: $h_x+h_y-h_{xy}=0$.
- The chain-rule identity $I(U;Y)=I(X;Y)+I(U;Y|X)-I(X;Y|U)$ gives $I(U;Y)\le0$, since $I(X;Y|U)\ge0$. As $I(U;Y)\ge0$, it is $0$.
- Then $I(U;X|Y)=I(U;X)+I(U;Y|X)-I(U;Y)=I(U;X)$.

In the frozen `shaInnerBoundRaw`, the feasibility constraint `rateUsed ≤ R` therefore forces `fullRate ≤ R`, so the value is always `term1`. The Lean proof is a `linarith` over pushforward entropies plus a set extensionality.

### 2. Claim 2

*Achievability* is Han (1987): $E^*\ge\sup_{I(U;X)\le R}E_0(U)$.

*Converse.* For any code, put $U_i=(M,Y^{i-1},X_{i+1}^n)$, which satisfies $U_i-X_i-Y_i$ under both hypotheses. Choose $\pi^{(i)}_{XY|U}$ optimal for $E_0(U_i)$, and build $A=P_{MX^n}\prod_i\pi^{(i)}(y_i|u_i,x_i)$.
- Induction gives $A_{M,Y^i,X^n_{i+1}}=P_{M,Y^i,X^n_{i+1}}$, hence $A_{MY^n}=P_{MY^n}$.
- Data processing then gives $D(P_{MY^n}\|Q_{MY^n})\le D(A\|Q_{MX^nY^n})=\sum_iE_0(U_i)$.
- **Correction to the cited proof.** The proof in `2026-12-06-gemini-4-neon-zero-rate-slope.md`, Step 1b, uses $Q^\circ$. It works verbatim with $Q$ itself, because $D(P_{UX}\|P_{U|X}Q_X)=D(P_X\|Q_X)$ supplies the $X$-part of $E_0$.
- Separately, $\sum_iI(U_i;X_i|Y_i)\le I(M;X^n|Y^n)\le nR$.
- Time sharing with the Stein weak converse $-\tfrac1n\log\beta\le(\tfrac1nD(P_{MY^n}\|Q_{MY^n})+\tfrac1n)/(1-\varepsilon)$ gives $E^*\le\sup_{I(U;X|Y)\le R}E_0(U)$. This is also WGW Thm 2.2.

By Claim 1 the two suprema coincide.

### 3. Reduction to classes, and Claim 3

For TAD, $P_{Y|U}=P_Y$. Write $r=P_{X|U=u}$. Then
$$E_0(U)=D(P_X\|Q_X)+\mathbb E_U f(P_{X|U}),\qquad f(r)=\min\Bigl\{\sum_xr_xD(\pi_x\|Q_{Y|x}):\ \sum_xr_x\pi_x=P_Y\Bigr\}.$$
Also $D(P\|Q)=D(P_X\|Q_X)+\sum_xP_X(x)D(P_Y\|Q_{Y|x})$. So $D-E_0(U)=\mathbb E_UL(P_{X|U})$, with
$$L(r)=\sum_xr_xD(P_Y\|Q_{Y|x})-f(r)\ge0.$$

*$L$ depends only on the class masses $r_Z$.* Averaging the rows $\pi_x$ inside a class keeps the constraint and does not increase the objective, by convexity of $D(\cdot\|Q_z)$ with a common $Q_z$. The linear term is also class-level.

*The rate can be taken at class level.* Since $I(U;X)\ge I(U;Z)$, and conversely any class-level $U'$ generated from $Z$ by private randomness satisfies $U'-Z-X$ and $U'\perp Y$, we have $I(U';X)=I(U';Z)$. Hence
$$E^*(R)=D(P\|Q)-\inf\bigl\{\mathbb E\,\tilde L(q):\ q\sim\mu,\ \mathbb E q=P_Z,\ \mathbb E H(q)\ge H(Z)-R\bigr\},$$
where the infimum is over finitely supported laws $\mu$ of class posteriors $q\in\Delta(\mathcal Z)$, and $\tilde L(q)=L(r)$ for any $r$ with class masses $q$.

*Proof of Claim 3.* `2026-12-03-codex-attack-dht.md`, Claim 1, states: $\tilde L(q)=0$ if and only if all active rows lie in one class of differences of $\log(P_{Y|x}/Q_{Y|x})$ by constants. For TAD that class relation is "$Q_x/Q_{x'}$ is constant", i.e. $Q_x=Q_{x'}$. The check file `2026-12-06-claude-opus-5-5-check-han-class-criterion.md` re-checks this numerically. So $\tilde L(q)=0$ if and only if $q$ is a vertex.
- *Reaching $D$ needs $R\ge H(Z)$.* Zero loss needs $\mathbb E H(q)=0$, i.e. $R\ge H(Z)$.
- *$R=H(Z)$ suffices.* $U=Z$ attains $D$ there.
- *Strict deficit below $H(Z)$.* For $R<H(Z)$, $\mathbb E H(q)\ge\eta>0$ forces positive mass off the vertices. $\tilde L$ is continuous (codex Claim 1) and positive off the vertices. A compactness and Carathéodory argument (as in codex) then shows that the infimum is attained and is positive.
- *If $k=1$,* then $Q_{Y|X}=Q_Y$, so $D(P\|Q)=\Delta$, which is already achievable at zero rate.

### 4. Claim 4

**(a) First-order expansion, upper bound.** Fix $z\ne z'$ and $q=(1-\varepsilon)e_z+\varepsilon e_{z'}$. The constraint forces $\pi_z=(P_Y-\varepsilon V)/(1-\varepsilon)$, where $V=\pi_{z'}$ ranges over the simplex. For small $\varepsilon$, $\pi_z$ lies in a fixed compact neighbourhood of $P_Y>0$, uniformly in $V$. There $D(\cdot\|Q_z)$ is $C^2$, so
$$(1-\varepsilon)D(\pi_z\|Q_z)+\varepsilon D(V\|Q_{z'})=(1-\varepsilon)D(P_Y\|Q_z)+\varepsilon\bigl[\langle P_Y-V,\log_2\tfrac{P_Y}{Q_z}\rangle+D(V\|Q_{z'})\bigr]+O(\varepsilon^2),$$
with the $O(\varepsilon^2)$ uniform in $V$.

The bracket equals $D(V\|\widehat Q_{z'|z})-\log_2c+D(P_Y\|Q_z)$, where $c=\sum_yQ_{z'}P_Y/Q_z$. Minimizing over $V$ gives
$$\tilde L(q)=\varepsilon\,[D(P_Y\|Q_{z'})-D(P_Y\|Q_z)+\log_2c]+O(\varepsilon^2)=\varepsilon\,a(z\to z')+O(\varepsilon^2).$$
The identity $D(P_Y\|\widehat Q)=\log_2c+\sum P_Y\log_2(Q_z/Q_{z'})$ gives the two forms of $a$.

*Positivity of $a$.* $a(z\to z')=0$ if and only if $P_Y=\widehat Q_{z'|z}$, i.e. $Q_{z'}/Q_z$ is constant, i.e. $z=z'$. So $a_*>0$.

**(b) First-order expansion, lower bound, uniform in direction.** Near $e_z$, write $q=(1-u)e_z+\sum_{j\ne z}\varepsilon_je_j$ with $u=\sum\varepsilon_j$. The feasible choice $V_j=\widehat Q_{j|z}$, $\pi_z=(P_Y-\sum\varepsilon_jV_j)/(1-u)$ bounds $f$ from above. The same Taylor step then gives
$$\tilde L(q)\ge\sum_j\varepsilon_ja(z\to j)-Cu^2\ge a_*u-Cu^2.$$

**(c) Upper bound on the deficit.** Let $(z,z')$ attain $a_*$. Use the posterior $(1-\varepsilon)e_z+\varepsilon e_{z'}$ with weight $P_Z(z)/(1-\varepsilon)$, and put the remaining mass on the vertices. This is valid for small $\varepsilon$.
- Its uncertainty is $\tfrac{P_Z(z)}{1-\varepsilon}h_2(\varepsilon)$, continuous and increasing from $0$. Choose $\varepsilon$ so that it equals $\delta$.
- Its loss is $P_Z(z)\varepsilon a_*(1+o(1))$.
- Since $\delta=P_Z(z)\varepsilon\log_2(1/\varepsilon)(1+o(1))$, the loss is $(a_*+o(1))\,\delta/\log_2(1/\delta)$.

**(d) Lower bound on the deficit.** Fix $\epsilon'\in(0,a_*)$. Choose vertex neighbourhoods $\{u<u_0\}$, where $u=1-\max_zq_z$, on which (b) gives $\tilde L\ge(a_*-\epsilon')u$. Off them, $\tilde L\ge c_0>0$ by Claim 3's positivity and compactness.

For a posterior law with mean loss $v$:
- $\mathbb E[u\,1_{\rm near}]\le v/(a_*-\epsilon')$ and $\Pr(\text{far})\le v/c_0$.
- Fano gives $H(q)\le h_2(u)+u\log_2(k-1)$.
- With concavity of $h_2$ (Jensen, setting $u=0$ off the neighbourhoods) and monotonicity of $h_2$ near $0$,
$$\delta\le\mathbb EH(q)\le h_2\bigl(v/(a_*-\epsilon')\bigr)+O(v).$$

If $v\le(a_*-\epsilon'-\gamma)\delta/\log_2(1/\delta)$ along a sequence $\delta\downarrow0$, the right side is $(1-\gamma/(a_*-\epsilon')+o(1))\delta<\delta$, a contradiction. So $\liminf v\log_2(1/\delta)/\delta\ge a_*-\epsilon'$. Let $\epsilon'\downarrow0$.

Combined with (c) and Claim 2 (with $R=H(Z)-\delta$, so $\mathbb EH(q)\ge\delta$), this proves the limit.

## Verification

- **Lean.** `lean/InfoTheory/PaperProofs/DhtIndependentNullBinning.lean` covers Claim 1 only.
  - `lake build InfoTheory.PaperProofs.DhtIndependentNullBinning` succeeds.
  - `lake env leanchecker InfoTheory.PaperProofs.DhtIndependentNullBinning` exits 0.
  - A `run_cmd` guard restricts all five declarations to `propext`, `Classical.choice` and `Quot.sound`.
  - There is no `sorry` and no `native_decide`. The frozen `Problems/` file is imported, not modified.
- **Numerics.** Claim 5 checks the expansion (a) and the two-sided asymptotic of Claim 4 on one $3\times3$ instance.
  - What the LP does not establish: it restricts posteriors to a grid, so its values are upper bounds on the loss, and they converge only slowly.
- **Not formalized.** Claims 2–4 are operational and analytic.

## Dead ends

1. **A novelty claim for the exact TAD curve.** I first derived Claim 2 as a "new exact class". A literature search found it already in Wu–Watanabe, arXiv:2608.24403 (v1 25 Aug 2026, v2 8 Oct 2026). That paper also:
   - disproves Han's lautum-information conjecture;
   - gives the exact exponent for a product of dependence and independence testing;
   - gives a converse for conditional dependence.

   It also subsumes the full-curve form of Class A in `2026-12-06-gemini-4-neon-zero-rate-slope.md`; that attempt proved only the slope, which remains correct. So Claim 2 is recorded as known.
2. **Detecting SHA suboptimality at the zero-rate slope via Watanabe's product example.** **[heuristic]** As $R\to0^+$, the sup-convolution of per-component curves puts all rate on one component. SHA with $U=(U_1,\text{const})$ appears to reproduce single-component SHA plus $\Delta_2$. The $E_0$ part is exact, by uniqueness of the product I-projection. The binning term's entropy constraint couples the components, and I did not close that step. So product-type counterexamples probably do not separate $s^*$ from $s_{\rm SHA}$, and I stopped. Kochman–Wang's ternary example remains the candidate for gemini's Open Question 1.
3. **Asymptotics for general (dependent) nulls on larger alphabets.** The same expansion works for the Han objective. But the operational curve is only known to lie between Han and $E_{\rm cond}$, and their thresholds differ: $H(Z)$ versus $H(Z|Y)$ (codex Claim 1). TAD is exactly where the two coincide, without any binary theorem.

## Novelty check

- **Searched:** "distributed hypothesis testing 'testing against dependence' error exponent optimal Han bound", plus the arXiv abstract pages of 2608.23465v3 (WGW) and 2608.24403v2 (Wu–Watanabe).
- **Reread:** all prior attempts in this folder. The codex attempt has the binary, WGW-conditional analogue of Claims 3–4. The gemini attempt has the zero-rate end and the conditional-rate converse.
- **Not found:** the general-alphabet critical rate $H_P(Z)$ with $Z$ given by equality of $Q$-rows, and the Jensen-gap coefficient $a_*$. Neither appears in these abstracts or in prior attempts. I did not read the full Wu–Watanabe text, so the novelty claim for Claims 3–4 is "to my knowledge".

## References

- Prior attempts: `2026-11-28-claude-opus-5-5-binary-claim-survey.md`, `2026-11-28-claude-opus-5-5-second-opinion.md`, `2026-12-02-codex-open-network.md`, `2026-12-03-codex-attack-dht.md` (Claims 1, 3 used), `2026-12-05-sol-lit-audit.md`, `2026-12-06-claude-opus-5-5-check-han-class-criterion.md`, `2026-12-06-gemini-4-neon-zero-rate-slope.md` (Step 1b converse, re-checked).
- H. Wu and S. Watanabe, "Distributed hypothesis testing against dependence," arXiv:2608.24403 (v2, 8 Oct 2026), unrefereed.
- Z. Wen, A. Gohari, M. Wigger, arXiv:2608.23465v3 (19 Oct 2026), Thm 2.2.
- T. S. Han, "Hypothesis testing with multiterminal data compression," IEEE Trans. IT 33(6), 1987.
- R. Ahlswede and I. Csiszár, IEEE Trans. IT 32(4), 1986.
