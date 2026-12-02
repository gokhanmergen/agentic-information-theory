---
problem: primitive-relay-channel-bsc
date: 2026-12-02
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

This is an adversarial audit of
`2026-12-01-gemini-4-neon-disproof-and-exact-slope-one.md` (hereafter "the
attempt"). I re-derived its load-bearing steps independently and wrote a fresh
script, `code/audit-2026-12-02/audit_prc_bsc.py`. I also re-ran the three
`code/wave1-nit/` scripts, compared the claims with the frozen Lean `Statement`
and the Core definitions, and searched the literature.

Both routes in the attempt disprove `Statement` correctly: the slope-one theorem
(its Claim 1) and the 2-letter witness at $p = 2/5$ (its Claim 3). I found no
mathematical error in either. I did find three labelling and over-claim problems:

- Claim 2 is a sketch, not a proof.
- The "certified for every $p \in (p^*_{\mathrm{rep},2}, 1/2)$" part of Claim 3(c)
  was checked only on a grid.
- The explicit $R_0$-intervals at $p = 0.05$ and $p = 0.1$ in Claim 1 rest on the
  unrefereed CF ceiling of `2026-11-30` Claim 3.

I corrected all three in place. A by-product of the audit is that no Wyner–Ziv
binning is needed. A relay that forwards one raw majority bit per $L$-block of a
repetition code already beats the CF ceiling, which gives a much shorter Lean
route (see Go/No-Go).

## Verdict

| Claim of the attempt | Verdict |
|---|---|
| 1. $C'_{\mathrm{BSC}}(p,p,0^+) = 1$ for all $p \in (0,1/2)$; `Statement` false at every $p$ | **SURVIVES WITH CORRECTIONS.** The asymptotic theorem is correct. The disproof at every $p$ should cite the *verified* ceiling $\overline{R}_{\mathrm{CF}} \le 1-h(p)+(1-2p)R_0$ (`2026-11-26` Claim 2), not `2026-11-30` Claim 3. The explicit finite-$n$ intervals at $p \le 0.1$ need the stronger ceiling: my recomputation shows that the $p = 0.1$, $n = 2000$ certificate does **not** beat the crude slope $0.8$. |
| 2. Second-order bound $1-h(p)+R_0-O(R_0/\sqrt{\log(1/R_0)})$ | **SURVIVES AS A SKETCH.** The constants only work up to $O(\delta^3)$ ($\ge \delta^2$ should read $\ge \delta^2 - O(\delta^3)$). The "for all small $\delta$" and "$n = A\delta^{-4}$ is large enough" conditions are asserted, not checked. Relabelled `[proved]` → `[sketch]`. |
| 3. 2-letter rep-2 witness at $p = 2/5$, gap $> 0.002879$, AM–GM ceiling | **SURVIVES.** I recomputed it independently with an exact rational joint law, 50-digit mpmath and `mpmath.iv`. The AM–GM algebra checks to $10^{-51}$, and a brute-force grid confirms the ceiling. Sub-item (c): "certified for every $p$ in an interval" is grid-only and has been reworded. |
| 4. Product-input tensorization | Survives (the steps were re-derived by hand; it is not load-bearing). |
| 5. Linear-code witnesses | Script re-run, all numbers reproduced. I did not re-derive them independently (not load-bearing). |
| 6. Extensions | It is a `[sketch]` and correctly labelled. |

**Load-bearing conclusion:** `InfoTheory.Problems.PrimitiveRelayChannelBsc.Statement` is
false. Two independent routes give this (Claim 1 + `2026-11-26` Claim 2, or Claim 3
alone). I found no break.

## Statement match

- **Units.** `mutualInfo`, `condMutualInfo` and `shannonEntropy` in
  `lean/InfoTheory/Core/Entropy.lean` use `log2`, i.e. bits. The operational rate uses
  $\lfloor 2^{nR}\rfloor$. Both sides are in bits, so there is no nats/bits mismatch.
- **CF side.** `primitiveBscCFRate` takes $J = P_X(x)W(y,y_r|x)Q(u|y_r)$ with
  $b_1 = I(X;(Y,U))$ and $b_2 = I(X;Y)+R_0-I(U;Y_r|X,Y)$.
  `condMutualInfo` on $(A,B,C)$ is $H(A,C)+H(B,C)-H(A,B,C)-H(C) = I(A;B|C)$, so
  $b_2$ is exactly the textbook CF rate. The input $P_X$ is arbitrary, not
  forced to be uniform. `primitiveBscCFRateConcave` is the time-sharing envelope.
  Any ceiling of the form $1-h(p)+\eta R_0$ that holds for every $(P_X, Q)$ is
  linear in $R_0$, so it passes to the envelope.
- **Operational side.** `IsPrimitiveBscAchievable` has the following features:
  - deterministic encoder `Fin M → Fin n → Bool`;
  - deterministic relay map `(Fin n → Bool) → Fin M₀` that sees only $Y_r^n$;
  - deterministic decoder of $(Y^n, \text{index})$;
  - **average** error;
  - "for every $\varepsilon$, every large $n$", with $M = \max(1,\lfloor 2^{nR}\rfloor)$
    and $M_0 = \max(1,\lfloor 2^{nR_0}\rfloor)$.

  This is the standard model, and random-coding existence arguments yield deterministic
  codes in it. The capacity set is bounded above (`isPrimitive_bddAbove` in
  `Known/Certificates/PrimitiveRelayChannelBsc.lean`), so the `sSup` is not junk.
- **Quantifiers.** `Statement` is $\forall p\in(0,\frac12)\ \forall R_0\ge 0:\ C = \overline{R}_{\mathrm{CF}}$.
  The attempt exhibits $(p, R_0)$ with $C > \overline{R}_{\mathrm{CF}}$, which is exactly
  $\neg$`Statement`. No relation between $p$ and $R_0$ is assumed.
- **Lemma A** (super-letter CF) matches this model. A length-$m$ code for the
  super-channel $\{0,1\}^n \to (\{0,1\}^n)^2$ is a length-$mn$ code for the base
  channel. Zero-padding handles blocklengths that are not multiples of $n$, and
  restricting to a subcode handles the exact message count $\lfloor 2^{NR}\rfloor$
  (average error at most doubles when the best half of the messages is kept). The
  citation "El Gamal–Kim Theorem 16.4" is the general CF lower bound. The
  primitive-channel specialization
  $R \le \min\{I(X;Y,\hat Y_r),\ I(X;Y)+R_0-I(Y_r;\hat Y_r|X,Y)\}$ is Kim (2007),
  Proposition 3.

## Step-by-step re-derivation

1. **[proved]** *(Reduction of $\Delta_\lambda$.)* Fix a codebook $c$, let $X = X(U)$, and let
   $J = f_c(Z^n)$ be deterministic. Then:
   - $I(X;Y,J) = n(1-h(p)) - D(P_{Y|c}\|U_n) + I(U;J|Y)$, because $X$ is a function
     of $U$ and $U - X - (Y,J)$;
   - $I(Z;J|Y) = H(J|Y)$.

   Averaging over $\mathcal C$ is legitimate because conditional MI is an average.
   For $\lambda' <$ (ratio of expectations), $\mathbb E[\mathrm{num}-\lambda'\,\mathrm{den}] > 0$ gives a codebook with
   $\mathrm{den}>0$ and ratio $>\lambda'$. (If $\mathrm{den}=0$ then $\mathrm{num}\le 0$.)
2. **[proved]** *(F1.)* The exponent identity $nR_c - n - w\log p - (n-w)\log(1-p) = c(w-nt_0)$
   holds exactly with $t_0 = p-\delta/c$. Hence $P(A_{\mathrm{false}}) \le 2^{-cK}p_{\mathrm{hit}}$ for every $n$.
3. **[proved]** *(Independence.)* Given $(U, X(U), N_1, N_2)$, the codewords $\{X(m)\}_{m\neq U}$ are
   i.i.d. uniform and independent of that tuple. So $P(A_{\mathrm{false}}\mid U,X(U),N_1,N_2)$ is a
   constant, and $A_{\mathrm{false}}\perp (U,X(U),N_1,N_2)\supseteq(B, Y)$.
   - $A_{\mathrm{false}}$ is *not* independent of $\mathcal C$, and the proof never uses
     such independence.
   - Where the script needs $P(A_{\mathrm{false}}\mid B=b)$, it uses either the conservative
     $P(A_{\mathrm{false}})/P(B=b)$, or $P(B{=}0)\,h(x/P(B{=}0)) \le h(x)$, which follows from concavity of $h$
     with $h(0)=0$. Both are valid without the independence claim.
4. **[proved]** *(Term 2, Jensen.)* Given $(X(1),Y)$, the other codewords are uniform, so
   $\mathbb E[\frac{2^n}{M}\sum_{m\ge2}W(Y|X(m))]=\frac{M-1}{M}$, and
   $\mathbb E\log(a+B)\le\log(1+a)$. For the tails:
   - lower tail: ratio $\le\rho_1=\frac{t_0(1-p)}{(1-t_0)p}<1$;
   - upper tail: ratio $\le\frac{n-w_0}{w_0+1}\frac{p^2}{(1-p)^2}$, which is $<1$ eventually iff
     $t_0>\frac{p^2}{p^2+(1-p)^2}$.

   Both are correct, so $\mathbb E D\le C_2(p,\delta)\,b(w_0)$ with **no factor $n$**.
   Since $p_{\mathrm{hit}}\ge b(w_0-K)\ge\frac12\rho_1^K b(w_0)$, Term 2 is $o(n\,p_{\mathrm{hit}})$.
   This is the key mechanism. Above-capacity random codes are resolvability codes, and their
   output divergence is carried only by the large-deviation event $\{\mathrm{wt}(N_1)\lesssim nt_0\}$.
   I re-checked the mechanism numerically (item C2 below).
5. **[proved]** *(Term 1.)* $B\perp(U,Y,\mathcal C)$ gives $I(U;B|Y,\mathcal C)=0$. The other steps:
   - $H(B|J)\le h(P(B\ne E))$ with $\{B\ne E\}\subseteq A_{\mathrm{false}}$;
   - $H(U|Y,\mathcal C)\ge \log M-n(1-h(p))\ge n\delta-1$;
   - Fano given $B=1$, with $\varepsilon\le 2^{-cK}$.

   The $\frac{1}{n p_{\mathrm{hit}}}h(2^{-cK}p_{\mathrm{hit}})$ term is $\Theta(1)\cdot 2^{-cK}d(t_0\|p)$, not $o(1)$,
   and it is correctly retained in (L-T1).
6. **[proved]** *(Term 3.)* The chain rule over $(B,J)$ gives the result:
   - 3a: $h(p_{\mathrm{hit}})\approx n\,d(t_0\|p)\,p_{\mathrm{hit}}$. This is the price of signalling the rare event,
     and it is the reason the slope is $\delta/(\delta+d)$ rather than 1.
   - 3b: correct.
   - 3c: correct.
7. **[proved]** *(Slope 1 and the disproof.)* $d(p-\delta/c\,\|\,p)=\Theta(\delta^2)$, so
   $\delta/(\delta+d)\to1$. Concavity of $C(p,p,\cdot)$ (`2026-11-26` Claim 1, verified) turns any
   finite scheme with ratio $>\lambda$ into $C(R_0)\ge 1-h(p)+\lambda R_0$ on $(0,R_0(\mathcal C^*)]$.
   No uniformity in $n$ is needed as $R_0\to0$.
   - Combined with the verified ceiling $\overline{R}_{\mathrm{CF}}(p,R_0)\le 1-h(p)+(1-2p)R_0$
     (`2026-11-26` Claim 2: Dobrushin coefficient of the backward channel $\le 1-2p$ for every input bias),
     this gives $C>\overline{R}_{\mathrm{CF}}$ for small $R_0>0$ at **every** $p$.
   - That route does not depend on the unrefereed `2026-11-30` Claim 3.
8. **[proved]** *(Cut-set consistency.)* The cut-set bound gives $C\le\min\{1-h(p)+R_0,\ 1+h(p\star p)-2h(p)\}$, so its
   right slope at 0 is exactly 1. A slope of 1 is allowed, and nothing published has a smaller slope:
   EGN Theorem 6 and Liu–Özgür both have slope 1 (`2026-11-26` Claims 6 and 8).
   Barnes–Wu–Özgür concern the other end ($R_0\to h(p\star p)$).
9. **[proved]** *(Claim 3 ceiling at $p=2/5$.)* $I(U;X|Y)-s\,I(U;Z|Y) = \mathbb E_U[G(\theta_U)]$ with
   $G(\theta)=d(x(\theta)\|\pi)-(1-s)d(y(\theta)\|\mu)-s\,d(\theta\|\mu)$, $G(\mu)=G'(\mu)=0$, and
   $(\ln2)G''=k^2\alpha^2/v(x)-(1-s)k^4\alpha^2/v(y)-s/v(t)=\frac{k^2}{1+k^2}\frac{N}{v(t)v(x)v(y)}$, where
   $N=(1+k^2)\alpha^2v(t)v(y)-k^2\alpha^2v(t)v(x)-v(x)v(y)$.
   - The attempt's closed form of $N(\mu-s)/(\alpha w^2)$ agrees with this to $4.6\times10^{-52}$ at 2000 random points (B1).
   - $(\ln 2)G''$ agrees with finite differences to $10^{-51}$ (B2).
   - The AM–GM chain is valid:
     - $q\ge\mu/(1-\mu)>0$;
     - $v(t)\le v(\mu)$ for $t\le\mu\le\frac12$;
     - $\sqrt{\alpha v(t)/v(\mu)}\ge\alpha v(t)/v(\mu)$;
     - $8=2(1-k^2)/w$;
     - $1-k^2\ge k^3$.

   Together with $I(X;Y)\le1-h(p)$, this gives $\overline R_{\mathrm{CF}}(2/5,R_0)\le1-h(2/5)+R_0/26$.
   The crude ceiling (slope $1/5$) does **not** suffice for Claim 3, so Claim 3 genuinely needs this lemma.
10. **[proved]** *(Claim 3 rates.)* Exact enumeration gives:
    - $R=\frac12I(X^2;Y^2,J)=0.041886013857678589\ldots$;
    - $R_0=\frac12I(Z^2;J|Y^2)=\frac{13}{50}h(\frac6{13})=0.258889137542080645\ldots$;
    - $R-(1-h(\frac25)+\frac{R_0}{26}) = 0.0028793337914979724335\ldots$, equal to the rational-entropy expression.

    The normalization is right: both quantities are per channel use, with $n=2$. Here $R_0$ is a
    *Wyner–Ziv* rate, so achievability needs Lemma A (CF with binning).
11. **[sketch]** *(Claim 4.)* I re-derived steps 3 and 4 (telescoping with $X^{i-1}\perp(U,Y_{r,i})\mid(Y^n,Y_r^{i-1})$
    under product inputs) and found no error. I did not write it out in full.
12. **[heuristic]** *(Claim 2.)* See the verdict table. The sketch is plausible, but its last displayed
    inequality is off by $O(\delta^3)$, and several "for $n$ large / $\delta$ small" conditions are left
    unchecked at $n=A\delta^{-4}$.

## Numerical re-check

Environment: `.venv/bin/python` (Python 3.14, mpmath 1.4.1, numpy 2.5.1). sympy is not
installed, so the symbolic identities were checked numerically at 50 digits instead.

**Their scripts (all exit 0, outputs match the attempt's Verification section):**

- `.venv/bin/python attempts/primitive-relay-channel-bsc/code/wave1-nit/certify_theorem1_slope1.py`
  (3.6 s): all six slope lines reproduced, e.g. `p=0.1, delta=0.05, K=4, n=2000: C'(0+) >= 0.608112862`.
- `.../certify_theorem2_rep2_minimal.py` (0.1 s): `gap_lin >= +0.0028793338` at $p=0.40$.
- `.../certify_theorem4_linear_codes.py` (18.5 s): all `[3,2]`, `[7,3]`, `[16,7]` and repetition lines reproduced.
- Outward rounding: every load-bearing quantity is computed in `iv` from `iv.mpf` inputs.
  - Upper bounds on $h(\cdot)$ evaluate $h$ at the interval's upper end, with an assert that it is $\le 1/2$.
  - The $\log_2(1+a)\le\log_2a+1/(a\ln2)$ switch is in the safe direction.
  - The degenerate-looking print `p_rep2* in [x, x]` is only `nstr` truncation; the sign test is done in `iv`.

  I found no wrong-direction rounding.

**My script** `.venv/bin/python attempts/primitive-relay-channel-bsc/code/audit-2026-12-02/audit_prc_bsc.py`
(44 s, all asserts pass). Key output:

```
A. R  = 0.04188601385767858900798361   R0 = 0.2588891375420806448868469
   gap R - (1-h+R0/26) = 0.0028793337914979724335 (= rational expression); iv lower end 0.00287933379149797243348...
   crude ceiling 1-h+(1/5)R0 = 0.0808  (> R: crude bound insufficient at p=2/5)
B1 max |N_direct - N_claimed| = 4.6e-52 ; B2 max |ln2 F'' - I| = 2.7e-51
B3 max_(pi,theta) G = 1.9e-16 ; max ratio I(U;X|Y)/I(U;Z|Y) = 0.0384615391 vs 1/26 = 0.0384615385
C1 p=0.1,delta=0.05,K=4,n=2000: Term1>=0.33516, Term2<=0.11133, Term3<=0.36808, slope>=0.6081128617,
   R0_min = 6.57583e-5 (both match);  vs crude ceiling (slope 0.8): mu_k = -0.0706 -> does NOT beat it
C2 exact per-codebook (n=10,p=0.15,M=12,w_n=1, collisions allowed, 400 codebooks):
   E I(U;J|Y)=0.388 >= -1.531 ; E D=1.305 <= 1.693 ; E H(J|Y)=1.687 <= 3.539
D  raw forwarding, repetition-L, 1 raw majority bit per block (R0 = 1/L, NO binning):
   p=0.40 L=9 gain/relay-bit 0.0830 > s_p=0.0385 ; p=0.47 L=101 gain 0.0738 > k=0.06 (beats crude ceiling)
E  2026-11-30 Claim 3 grid check: max [G - d(mu||1/2)] <= 1.1e-16 at p in {0.01,...,0.2}
```

I also checked the continuum statement in Claim 3(c) on a 20 000-point grid of
$(p^*_{\mathrm{rep},2},\frac12)$: the minimum gap is $3.5\times10^{-11}>0$, at the endpoint. So it is true
numerically, but it is not interval-certified.

What this establishes:

- All load-bearing numbers in Claims 1 and 3 are reproduced by independent code.
- The Term 1–3 inequalities hold on an exact small instance with a nonzero threshold and
  with codeword collisions.
- At $p=0.1$, the finite-$n$ certificate needs the $s_p$ ceiling, not the crude one.

## Literature check

Where I looked:

- Kim, "Coding techniques for primitive relay channels," Allerton 2007 (full text read).
- Mondelli–Hassani–Urbanke, arXiv:1801.03153v2 / *Algorithms* 12(10):218, 2019 (full text read).
- Tandon–Ulukus, "Capacity of a class of semi-deterministic primitive relay channels," Allerton 2010 (abstract and introduction).
- Guo–Draper–Yu, "Modulo quantization coding for Gaussian primitive relay channel with perfectly correlated noises," ISIT 2025.
- Five web searches combining "primitive relay channel", "binary symmetric", "compress-and-forward suboptimal", "slope", "small R0", "codebook structure", "list decoding" and "large deviations".
- The references already cited in the problem file: Wu–Özgür–Xie 2017, Barnes–Wu–Özgür 2017, Wu–Barnes–Özgür 2019, Liu–Özgür 2020, El Gamal–Gohari–Nair 2022.

Findings:

- **Mondelli–Hassani–Urbanke** assume BMS components and work out only *erasure* links
  with $\epsilon_{SR}<\epsilon_{SD}$ (relay stronger than destination). They compare against
  un-time-shared CF and DF. Their chaining is time-sharing across DF and CF, which needs a DF
  corner and gives nothing in the symmetric case. **They do not disprove the catalog `Statement`.**
- **Tandon–Ulukus** show CF is suboptimal for a ternary-input semi-deterministic primitive relay
  channel ($Y$ a deterministic function of $X$), not for BSC×BSC.
- **Kim 2007** shows that codebook-aware hash-and-forward gives nothing beyond time-shared CF.
  He poses as open: "How can the relay exploit the codebook structure? … Can we extend this
  idea to the case in which the relay cannot decode the codeword and instead transfer a list of
  codewords …?" The attempt's opportunistic threshold-decoding relay is one answer to this question.
- I found no source stating $C'(0^+)=1$, or any scheme beating time-shared CF, for the
  symmetric BSC primitive relay channel.

As far as these searches reach, the result appears new. That conclusion is limited by search
coverage; a referee should still look at the error-exponent and "relay with rare decoding"
literature (e.g. Tan's relay reliability-function work) before submission.

## Go/No-Go

**(a) Lean `Solutions/PrimitiveRelayChannelBsc.lean`: GO, but not via Claims 1 or 3 as written.**

- Claims 1 and 3 both need the CF/Wyner–Ziv coding theorem, and Claim 1 also needs a random-codebook
  analysis. Bridge has neither (Bridge has `shannon_channel_coding_achievability` for a general DMC
  and `shannon_channel_coding_converse`, but no binning or relay coding theorem).
- **Shortest route found in this audit (raw forwarding, item D):** a repetition-$L$ code where the relay
  sends one raw majority bit per block, so $R_0=1/L$ with no binning. The block super-channel
  $X\mapsto(Y^L,\mathrm{maj}(Z^L))$ is an ordinary DMC with input alphabet `Bool`. Its rate
  $I(X;Y^L,J)/L$ is achievable by `shannon_channel_coding_achievability`, followed by a block-to-base
  transfer like the one in `Solutions/RelayChannel.lean` and `isPrimitive_of_dmc_of_one_le`.
  Two options for the ceiling:
  - *Option 1:* $p=0.47$, $L=101$ (gain $0.0738>k=0.06$). The ceiling is then the crude one,
    $\overline R_{\mathrm{CF}}\le1-h(p)+(1-2p)R_0$ (`2026-11-26` Claim 2, via the Dobrushin coefficient of the
    backward channel and $I(U;X)\le\eta_{TV}I(U;Z)$). The remaining Lean work is an SDPI-for-MI lemma
    under the TV contraction coefficient, plus certified bounds on $\log$ of rationals for a 101-letter
    binomial sum.
  - *Option 2:* $p=2/5$, $L=9$ (gain $0.0830>s_p=1/26$). This has a tiny binomial computation but needs
    the AM–GM ceiling of step 9, a one-variable calculus argument: Taylor with integral remainder and a
    polynomial sign argument.

  Either way the formal content is: achievability of a DMC rate, a closed-form CF ceiling, and one
  certified real inequality. Mathlib's `Real.log` bounds plus `norm_num` interval lemmas would cover the
  numerics.
- Before formalizing, the achievability numbers in item D should be re-done in `iv`.
  The comparison with a ceiling is the step that needs certification; locating $L$ in float is fine.

**(b) IEEE Trans. IT manuscript: GO (conditional).** The slope-one theorem settles the first-order
behaviour of $C(R_0)$ at $R_0=0$ for the symmetric BSC primitive relay channel. It also refutes
optimality of (time-shared) CF there, and it answers in one concrete instance Kim's 2007 question on
exploiting codebook structure at a non-decoding relay. That is a genuine contribution.

Conditions:

- Write Claim 2 as a full proof or drop it.
- Use the verified crude ceiling for the every-$p$ statement, and present the $s_p$ ceiling as a separate lemma.
- Present the raw-forwarding example as the elementary witness.
- Do a fresh-context referee pass under `paper/MANUSCRIPT_STANDARDS.md`.
- Extend the literature search to rare-event and opportunistic relaying in the error-exponent literature.

Recommended catalog follow-up (for the coordinator):

- Update `problems/primitive-relay-channel-bsc.md` "What is known": $C'(0^+)=1$ and `Statement` is false.
- Flip `status` in the Lean problem module only through a statement-fix or solution PR.

## Dead ends

- **A disproof using only the crude ceiling at $p=2/5$.** The 2-letter scheme has slope
  $0.0496<k=0.2$, so Claim 3 needs the sharper $s_p$ ceiling.
- **An explicit Claim 1 certificate at $p=0.1$ against the crude ceiling.** The certified slope is
  $0.608<0.8$ at $n=2000$, and larger $n$ (slope $0.873$ at $n=20000$) would be needed. Only the asymptotic
  statement is robust without `2026-11-30` Claim 3.

## References

- Audited: `attempts/primitive-relay-channel-bsc/2026-12-01-gemini-4-neon-disproof-and-exact-slope-one.md`.
- Prior attempts: `2026-11-26-claude-opus-5-5-time-sharing-and-first-order.md` (verified; Claims 1, 2, 6, 8 used),
  `2026-11-30-gemini-4-neon-slope-and-cf-optimality.md` (unverified; Claim 3 grid-checked here only).
- Y.-H. Kim, "Coding techniques for primitive relay channels," *Proc. 45th Allerton Conf.*, 2007, pp. 129–135.
- M. Mondelli, S. H. Hassani, R. Urbanke, "A new coding paradigm for the primitive relay channel,"
  *Algorithms* 12(10):218, 2019; arXiv:1801.03153.
- R. Tandon, S. Ulukus, "Capacity of a class of semi-deterministic primitive relay channels," *Proc. 48th Allerton Conf.*, 2010.
- Y. Guo, S. C. Draper, W. Yu, "Modulo quantization coding for Gaussian primitive relay channel with perfectly correlated noises," *Proc. IEEE ISIT*, 2025.
- A. El Gamal, Y.-H. Kim, *Network Information Theory*, Cambridge Univ. Press, 2011, Ch. 16.
- Y. Polyanskiy, Y. Wu, "Strong data-processing inequalities for channels and Bayesian networks," in
  *Convexity and Concentration*, Springer, 2017 ($\eta_{KL}\le\eta_{TV}$).
