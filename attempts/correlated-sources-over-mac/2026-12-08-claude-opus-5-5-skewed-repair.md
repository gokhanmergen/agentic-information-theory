---
problem: correlated-sources-over-mac
date: 2026-12-08
attempter: claude-opus-5-5
model: claude-opus-5-5
type: new-bound
status: unverified
---

## Summary

This attempt improves the achievability side of the modified noisy Cover–El Gamal–Salehi
(CES) family, which is the strongest open quantitative thread (from
`2026-12-03-codex-attack-correlated-mac.md`, reviewed in
`2026-12-06-claude-opus-5-5-review-noisy-ces-window.md`). The earlier repair phase sends
Slepian–Wolf bins over the MAC with **fair** independent inputs, at rate $\tfrac34C_e$. A
**skewed, reflection-symmetric** product input $P(X_1=1)=1/3$, $P(X_2=1)=2/3$ does strictly
better for **every** $0<e<2/3$. This gives the closed-form bound
$$\rho^*(P,W_e)\ \ge\ \frac{I_e}{I_e+H-C_e},\qquad
I_e=h_3\!\Big(\tfrac{13}{27}-\tfrac{2e}{9}\Big)-H+\tfrac89C_e ,$$
which strictly beats $3C_e/(4H-C_e)$. It closes 35–46% of the remaining window to the
cooperative cut, for example $[0.92505,0.94272]\to[0.93292,0.94272]$ at $e=0.01$. As
$e\downarrow0$, the loss coefficient bound improves from $4/(3H)=0.8412$ to
$1/I_0=0.7455$, where $I_0=h_3(13/27)-H/9=1.341422$. The strict inequality
$I_e>\tfrac34C_e$ is kernel-checked in Lean
(`InfoTheory.PaperProofs.NoisyCesSkewedRepair.skewed_beats_fair`). The frozen Statement,
uniform upper semi-computability of $\rho^*$, is not touched.

## Approach

**Step 1: try the stated problem.** By Claim 5 of
`2026-11-26-claude-opus-5-5-lower-semicomputability.md`, the frozen Statement is equivalent
to uniform upper semi-computability of $\rho^*$. That needs a convergent family of
computable outer bounds. The prior attempts record why every known single-letter outer
bound is a fixed relaxation: Kang–Ulukus, hypercontractivity, reverse hypercontractivity
and dependence balance (`2026-12-01-…`, `2026-12-02-claude-audit.md`). The only converse
that sees reuse of a source coordinate is the stability argument of `2026-12-03-…`. It
holds on one family, and its constant $B_e$ is ineffective in practice. I had no new idea
for a convergent outer approximation. I therefore went to the quantitative thread that
`2026-12-06-…` left open: the window
$[3C_e/(4H-C_e),\,(C_e-B_e)/(H-B_e)]$ on the modified noisy CES family. That review's dead
end reads: "I did not find a scheme beating $\tfrac34C_e$ for the repair rate."

**Step 2: why skewing helps.** In the repair phase the only cost of an independent input
pair is the invalid cell $10$, whose output is pure noise. Fair inputs put mass $1/4$ on
it. Taking $X_1\sim\mathrm{Bern}(1/3)$ and $X_2\sim\mathrm{Bern}(2/3)$ cuts that mass to
$1/9$. The price is a non-uniform output, with $P(Y=1)$ close to $13/27$. These marginals
are exactly those of the source, $P(U=1)=1/3$ and $P(V=1)=2/3$. The pair is invariant
under the channel's reflection symmetry, so the two individual MAC constraints stay
equal.

## Claims

Notation. $(U,V)$ is uniform on $\{00,01,11\}$. $W_e$ is the channel of `2026-12-03-…`
Claim 1, with $0<e<2/3$: on inputs $00,01,11$ the sum $s=x_1+x_2$ goes through the ternary
symmetric channel with row $(1-e,e/2,e/2)$, the $1-e$ sitting at position $s$; input $10$
gives a uniform ternary output. Further notation:
- $H=\log_23$ and $C_e=H-H(1-e,\tfrac e2,\tfrac e2)$;
- $\delta_e=H-C_e$;
- $h_3(x)=H\big(x,\tfrac{1-x}2,\tfrac{1-x}2\big)$;
- $\mathrm{kl}_3(x)=D\big((x,\tfrac{1-x}2,\tfrac{1-x}2)\,\|\,\mathrm{unif}_3\big)$ in nats, so
  that $\ln2\,(H-h_3(x))=\mathrm{kl}_3(x)$ and $\ln2\,C_e=\mathrm{kl}_3(1-e)$.

1. **[proved]** *Closed-form repair rate.* For independent inputs
   $X_1\sim\mathrm{Bern}(1/3)$ and $X_2\sim\mathrm{Bern}(2/3)$ through $W_e$:
   $$I(X_1X_2;Y)=I_e:=h_3\!\Big(\tfrac{13}{27}-\tfrac{2e}9\Big)-H+\tfrac89C_e,\qquad
   I(X_1;Y\mid X_2)=I(X_2;Y\mid X_1)\ \ge\ I_e/2 .$$
2. **[proved; Lean: `skewed_beats_fair`]** *Strict improvement for every noise level.* For
   all $0<e<2/3$, $I_e>\tfrac34C_e$. Equivalently,
   $$\mathrm{kl}_3\!\Big(\tfrac{13}{27}-\tfrac{2e}{9}\Big)<\tfrac5{36}\,\mathrm{kl}_3(1-e).$$
3. **[proved]** *New inner bound.* For all $0<e<2/3$,
   $$\rho^*(P,W_e)\ \ge\ \frac{I_e}{I_e+\delta_e}\ >\ \frac{3C_e}{4H-C_e}.$$
   With the converse of `2026-12-03-…` Claim 1, the window is
   $[I_e/(I_e+\delta_e),\,(C_e-B_e)/(H-B_e)]$.
4. **[proved]** *Small-noise coefficient.* Combining Claim 3 with `2026-12-03-…` Claim 1:
   $$\frac1{H-B_*}\ \le\ \liminf_{e\downarrow0}\frac{1-\rho^*(P,W_e)}{e\log_2(1/e)}\ \le\
   \limsup_{e\downarrow0}\frac{1-\rho^*(P,W_e)}{e\log_2(1/e)}\ \le\ \frac1{I_0}=0.745478\ldots,$$
   where $I_0=h_3(13/27)-H/9=1.3414218\ldots$. The previous upper coefficient was
   $4/(3H)=0.841240$; the lower coefficient $1/(H-B_*)$ only marginally exceeds
   $1/H=0.630930$.
5. **[numerical]** *Optimised product repair.* Optimising over all product inputs $(a,b)$
   moves only the fourth significant digit. At $e=0$ the optimiser is
   $a^*\approx0.32831=1-b^*$ with $I(X_1X_2;Y)\approx1.341584$, compared with $1.341422$ at
   $a=1/3$. At $e=0.01$ the ratio rises from $0.932919$ to $0.932921$. Optimisers stay
   reflection-symmetric ($b^*=1-a^*$), and the sum constraint is always the binding one.
6. **[numerical]** *State-dependent repair gives nothing at $e=0$.* Suppose each repair
   slot reuses a source coordinate, with $X_1\sim p(\cdot\mid u)$ and
   $X_2\sim p(\cdot\mid v)$, and the decoder knows $(u,v)$; at $e\to0$ phase 1 almost
   reveals it. The best average rate $\sum_{s}P(s)\,I(X_1X_2;Y\mid s)$ is then
   $1.3415839$. Its optimiser is state-independent and equals the product optimum of
   Claim 5. So the obvious "use the reused letter as shared state" upgrade gives no gain.

## Details

**Claim 1.** The input cells have masses $P(00)=\tfrac29$, $P(01)=\tfrac49$,
$P(11)=\tfrac29$, $P(10)=\tfrac19$. The valid cells give sum law
$(\tfrac29,\tfrac49,\tfrac29)$. Through the ternary symmetric rows,
$P(Y=1)=\tfrac49(1-e)+\tfrac49\cdot\tfrac e2=\tfrac49-\tfrac{2e}9$. Adding $\tfrac1{27}$
from the uniform invalid row gives $P(Y=1)=p_e:=\tfrac{13}{27}-\tfrac{2e}9$. The outputs
$0$ and $2$ are equiprobable, because the input law and the channel are both invariant
under $(x_1,x_2,y)\mapsto(1-x_2,1-x_1,2-y)$. Hence $H(Y)=h_3(p_e)$. Also
$H(Y\mid X_1X_2)=\tfrac89\delta_e+\tfrac19H$, so
$I=h_3(p_e)-\tfrac89(H-C_e)-\tfrac19H=h_3(p_e)-H+\tfrac89C_e$.

For the individual terms, the reflection above maps the product law
$(\mathrm{Bern}(1/3),\mathrm{Bern}(2/3))$ to itself and swaps the users. Hence
$I(X_1;Y\mid X_2)=I(X_2;Y\mid X_1)$. For independent inputs,
$I(X_1;Y|X_2)+I(X_2;Y|X_1)=I(X_1X_2;Y)+I(X_1;X_2\mid Y)\ge I(X_1X_2;Y)$. This gives
$\ge I_e/2$. The script checks the closed form against a direct four-cell computation
to $10^{-50}$ at 9 rational $e$.

**Claim 2.** Put $t=\tfrac23-e\in(0,\tfrac23)$. Then $1-e=\tfrac13+t$ and
$p_e=\tfrac13+\tfrac{2t}9$. Two facts are needed:
- *χ² upper bound.* Using $\ln y\le y-1$ on both terms of $\mathrm{kl}_3(x)$ gives
  $\mathrm{kl}_3(x)\le 3x^2-x+\tfrac32(1-x)^2-(1-x)=\tfrac92(x-\tfrac13)^2$.
- *Binary Pinsker.* $\mathrm{kl}_3(x)$ equals the binary divergence
  $\mathrm{kl}(x\|\tfrac13)$, so $\mathrm{kl}_3(x)\ge2(x-\tfrac13)^2$.

Therefore
$$\mathrm{kl}_3(p_e)\le\tfrac92\cdot\tfrac{4t^2}{81}=\tfrac{2t^2}9=\tfrac{4t^2}{18}
<\tfrac{5t^2}{18}=\tfrac5{36}\cdot2t^2\le\tfrac5{36}\,\mathrm{kl}_3(1-e).$$
Finally, $I_e-\tfrac34C_e=\tfrac5{36}C_e-(H-h_3(p_e))$, which is
$\big[\tfrac5{36}\mathrm{kl}_3(1-e)-\mathrm{kl}_3(p_e)\big]/\ln2>0$. ∎

The Lean module `lean/InfoTheory/PaperProofs/NoisyCesSkewedRepair.lean` proves the three
pieces:
- `klTer_le_quad`, the χ² bound;
- `pinsker_klTer`, which reuses `InfoTheory.Bridge.pinsker_bool` on Bool distributions
  $(x,1-x)$ and $(1/3,2/3)$;
- `skewed_beats_fair`, the strict inequality for every $0<e<2/3$.

The identification $I_e-\tfrac34C_e=[\ldots]/\ln2$ of Claim 1 is not formalised; it is
one line of algebra.

**Claim 3.** This is the two-phase scheme of `2026-12-03-…` Claim 2 (originally
`2026-12-01-…` Claim 6), with the repair input changed.

*Phase 1.* $N$ uses of uncoded transmission $X_1=U$, $X_2=V$. Since $(U,V)\leftrightarrow
U+V$ is a bijection on the support and $Y_1$ is uniform,
$H(UV\mid Y_1)=H(S)+H(Y_1\mid S)-H(Y_1)=\delta_e$. By the reflection argument of
`2026-12-03-…`, $H(U\mid VY_1)=H(V\mid UY_1)\le\delta_e/2$.

*Phase 2.* Fix $\gamma>0$ and set $R_1=R_2=(\delta_e+\gamma)/2$. This pair lies strictly
inside the Slepian–Wolf region with decoder side information $Y_1^N$. Take
$\alpha>(\delta_e+\gamma)/I_e$. Then $(R_1/\alpha,R_2/\alpha)$ lies strictly inside the
pentagon of the product law $(\mathrm{Bern}(1/3),\mathrm{Bern}(2/3))$:
- the sum is $<I_e$;
- each coordinate is $<I_e/2\le I(X_i;Y\mid X_{3-i})$ by Claim 1.

Send the bins with an average-error MAC code of length $\lceil\alpha N\rceil$. Independent
uniform random binning makes each fixed pair of source blocks produce a uniform pair of
bin indices. Averaging over bins therefore bounds the MAC error by its average error and
the Slepian–Wolf error by its ensemble error. Some deterministic binning attains both.

*Rate.* This gives ratio $1/(1+\alpha)$. Padding and the all-$n$ extension follow
`2026-11-26-…` Claims 2–3. Letting $\gamma\to0$ and $\alpha\downarrow\delta_e/I_e$ gives
$\rho^*\ge I_e/(I_e+\delta_e)$. Strictness over $3C_e/(4H-C_e)=\tfrac34C_e/(\tfrac34C_e+\delta_e)$
is Claim 2, since $x\mapsto x/(x+\delta_e)$ is increasing. ∎

**Claim 4.** We have $\delta_e=-(1-e)\log_2(1-e)-e\log_2(e/2)=e\log_2(1/e)+O(e)$ and
$I_e\to I_0$. Claim 3 then gives $1-\rho^*\le\delta_e/(I_e+\delta_e)=\delta_e/I_0\,(1+o(1))$.
The lower coefficient is the one recorded in `2026-12-06-…` Claim 2. ∎

**Certified table** (`code/noisy_ces_skewed_repair.py`, Part 1). It uses Python `Decimal`
at 60 digits with exact rational $e$; `Decimal.ln` is correctly rounded. Every asserted
margin is $>10^{-6}$, far above the accumulated rounding error.

| $e$ | old lower $3C_e/(4H-C_e)$ | **new lower** $I_e/(I_e+\delta_e)$ | cut $C_e/H$ | fraction of window closed |
|---|---|---|---|---|
| $10^{-4}$ | 0.99867714 | **0.99882751** | 0.99900753 | 0.455 |
| $10^{-3}$ | 0.98958927 | **0.99076116** | 0.99217158 | 0.454 |
| $0.01$ | 0.92505232 | **0.93291876** | 0.94271591 | 0.445 |
| $0.05$ | 0.73570759 | **0.75770289** | 0.78775715 | 0.423 |
| $0.1$ | 0.57249580 | **0.60016079** | 0.64100375 | 0.404 |
| $0.2$ | 0.35039067 | **0.37615814** | 0.41832813 | 0.379 |
| $1/3$ | 0.16648584 | **0.18230227** | 0.21030992 | 0.361 |
| $1/2$ | 0.04075013 | **0.04528251** | 0.05360537 | 0.353 |
| $13/20$ | 0.00042331 | **0.00047363** | 0.00056433 | 0.357 |

The fraction is measured against the cut. The true converse
$(C_e-B_e)/(H-B_e)$ is lower still, so the fraction of the real window closed is
larger.

## Verification

- `python3 attempts/correlated-sources-over-mac/code/noisy_ces_skewed_repair.py`
  (output in `code/noisy_ces_skewed_repair.log`):
  - Part 1 runs under stdlib only. It certifies the table and asserts the closed form
    against a direct four-cell computation.
  - Part 2 needs numpy and scipy. It runs the Nelder–Mead product and state-dependent
    optimisations of Claims 5–6. These are float-only and support only the
    [numerical] claims.
- Lean: `lake build InfoTheory.PaperProofs.NoisyCesSkewedRepair` succeeds, and
  `lake env leanchecker InfoTheory.PaperProofs.NoisyCesSkewedRepair` exits 0. A `run_cmd`
  guard rejects any axiom beyond `propext`, `Classical.choice` and `Quot.sound`. There is
  no `sorry` and no `native_decide`.
- Not checked: the Hoeffding constant behind $B_e$ (as in `2026-12-06-…`). Claim 4's lower
  coefficient inherits that status.

## Dead ends

- **Fair repair is not optimal (corrects the 2026-12-06 dead end).** The fair product law
  wastes $1/4$ of its mass on the noise-only cell $10$. Skewing to the source marginals
  trades a slightly non-uniform output for a $1/9$ waste. A dated correction was added in
  place in `2026-12-06-claude-opus-5-5-review-noisy-ces-window.md`.
- **The same trick on the original noisy CES instance** (cell $10$ sends sum $1$ through
  the ternary symmetric channel; `2026-12-01-…` Claim 6). Fair inputs are already
  product-optimal there: the grid optimum at $e=0.01$ is $a=b=1/2$ with $1.411689$. So the
  $0.93957$ lower bound of that instance does not improve this way.
- **Using the reused source letter as decoder-known shared state in repair slots**
  (Claim 6). At $e=0$ the optimum is state-independent, so there is no gain. Each encoder
  sees only its own letter, and the state cannot remove cell $10$ without losing the
  freedom that carries the rate.
- **Sharpening the converse at small $e$ (not closed).** I tried to show that each of the
  $m=n-k$ "extra" channel uses must lose a constant $\approx H-I_0$ against the cut, which
  would pin the coefficient at $1/I_0$. A clean view: $I(UV;Y^n)\le H(Y^n)-\sum_i
  H(Y_i\mid X_i)$, and $H(Y^n)$ must reach about $kH+\delta_e(n-\sum z_i)+H\sum z_i$ while
  $Y^n$ is a noisy image of a function of $kH$ source bits. This says the noiseless image
  $T^n$ of the inputs must be a near-capacity code for the ternary symmetric channel,
  generated by two distributed encoders. Excluding partially correlated slots (between
  the product law and the source law) needs a quantitative stability statement for
  distributed near-capacity codebooks. The $B_e$ argument of `2026-12-03-…` gives this
  only with a tiny constant. **[heuristic]:** the true coefficient is $1/I_0^*$ with
  $I_0^*=1.341584$, the product sum capacity at $e=0$, but I have no proof.
- **Frozen Statement.** I found no route to a convergent sequence of computable outer
  bounds. Nothing here bears on upper semi-computability.

## Novelty check

- **Prior attempts.** I read every prior attempt in this directory, including
  `2026-12-01-gemini-4-neon-…` Claim 6, which uses fair repair on the original instance;
  `2026-12-03-codex-attack-correlated-mac.md` Claim 2, which uses fair repair on the
  modified family; and `2026-12-06-claude-opus-5-5-review-noisy-ces-window.md`, which
  records "no scheme beating $\tfrac34C_e$".
- **Literature.** The family itself was introduced in this repository (`2026-12-03`), so
  no external paper treats it. The ingredients are textbook: uncoded transmission plus
  Slepian–Wolf repair with decoder side information, and MAC coding with a non-uniform
  product input (Cover–El Gamal–Salehi 1980; El Gamal–Kim Ch. 4, 10, 14).
- **What is new.** The closed form, the all-$e$ strict improvement, and the improved
  coefficient are new relative to these attempts. They are an incremental improvement on a
  repository-constructed benchmark. They are not a new method.

## References

- Prior attempts: `2026-11-26-claude-opus-5-5-lower-semicomputability.md`,
  `2026-12-01-gemini-4-neon-reverse-hypercontractivity-outer-bound.md`,
  `2026-12-02-claude-audit.md`, `2026-12-02-codex-open-network.md`,
  `2026-12-03-codex-attack-correlated-mac.md`,
  `2026-12-06-claude-opus-5-5-review-noisy-ces-window.md`.
- T. M. Cover, A. El Gamal, M. Salehi, "Multiple access channels with arbitrarily correlated
  sources," *IEEE Trans. Inf. Theory*, vol. 26, no. 6, pp. 648–657, 1980.
- D. Slepian, J. K. Wolf, "Noiseless coding of correlated information sources," *IEEE Trans.
  Inf. Theory*, vol. 19, no. 4, pp. 471–480, 1973.
- A. El Gamal, Y.-H. Kim, *Network Information Theory*, Cambridge Univ. Press, 2011.
- I. Csiszár, J. Körner, *Information Theory*, 2nd ed., Cambridge Univ. Press, 2011
  (Pinsker's inequality).
