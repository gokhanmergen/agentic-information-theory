---
problem: essential-average-mutual-information
date: 2026-12-07
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

The first-order behaviour of Abu-Mostafa's $a(N,M)$ is already settled in every regime by two known bounds, so the open content is a second-order quantity. I make this precise and prove new facts about it.

Define the **second-order deficit**
$$\lambda(N,M) \;:=\; N\bigl(1-a(N,M)\bigr)-(N-M).$$

Main results:

- **Range.** $\tfrac{N-M}{N-1}\le\lambda(N,M)\le1$ for $2\le M<N$. Hence $a(N,\lfloor\alpha N\rfloor)\to\alpha$ and $N\,a(N,M)\to M-1$ at fixed $M$. This answers open problem 1 of the accepted Note (`paper/essential-mi-fixed-reduction`), "determine $\lim_N a(N,\lfloor\alpha N\rfloor)$", by bounds that already existed.
- **Explicit bound, uniform in $r$.** A new, Lean-verified bound holds for every $r\ge1$ and $N>r+r(2r+1)$:
  $$\lambda(N,N-r)\ \ge\ \tfrac12-\tfrac1{2r}-\frac{2r^2(r+1)(2r+1)}{N}.$$
  So $\liminf\lambda\ge\tfrac12$ whenever $r\to\infty$ and $r^4/N\to0$. In that regime the linear benchmark $(M-1)/(N-1)$ has deficit $r/(N-1)\to0$, so it fails at second order by a margin of $\tfrac12$.
- **Singleton floor in Lean.** The floor $(M-1)/N\le a(N,M)$ (Bhatt et al., Prop. 1) and the cap $\lambda\le1$ are now kernel-checked against the frozen definitions.
- **Proportional regime.** From an earlier attempt's bound I derive $\limsup\lambda(N,\lfloor\alpha N\rfloor)\le1-\alpha+\tfrac{2\alpha}{3-\alpha}<1$.
- **Numerics for $a(4,3)$.** A global search over the whole one-bomb rare-event limit class for $(4,3)$ returns exactly Family B's value $0.6394410$.

## Approach

**Research priority 1 (direct attempt).** I first re-examined the smallest open case, $a(4,3)\in[0.5658,\,0.63944]$, and the question whether $a(5,3)<1/2$. I made no progress on a matching lower bound for $a(4,3)$; see the Dead Ends section.

**Research priority 2.** I then looked for the most consequential tractable aspect of the Note's programme. The Note lists three open problems:

1. proportional reduction;
2. the remainder exponent;
3. $a(4,3)$.

The first is already answered at first order by the existing sandwich. So I reformulated it as a second-order question and proved what the existing Lean infrastructure supports:

- the singleton floor, against the frozen definitions;
- the cap $\lambda\le1$;
- a uniform-in-$r$ explicit lower bound on $\lambda$, which gives the intermediate regime.

## Claims

1. **[proved]** *(Singleton floor, Lean.)* For $2\le M\le N$, $\frac{M-1}{N}\le a(N,M)$.
   - Lean: `essentialAvgMI_ge_singleton`, stated for the frozen `essentialAvgMI`.
   - The mathematical statement is Bhatt–Nazer–Ordentlich–Polyanskiy (2021), Prop. 1. Only the formal certificate is new; the catalog had listed this bound as not certified.
   - The proof uses a single nonsingleton cell, chosen by a cyclic-window averaging lemma (`exists_window_sum_le`). It needs no sorting.
2. **[proved]** *(First order in every regime.)* For $2\le M<N$,
   $$\frac{M-1}{N}\le a(N,M)\le\frac{M-1}{N-1}.$$
   Consequently:
   - $\lim_{N\to\infty}a(N,\lfloor\alpha N\rfloor)=\alpha$ for every $\alpha\in(0,1]$;
   - $\lim_{N\to\infty}N\,a(N,M)=M-1$ at fixed $M$;
   - in deficit form, $\frac{N-M}{N-1}\le\lambda(N,M)\le1$.

   Sources and verification status:
   - The upper bound is Claim 1 of `2026-12-01-claude-main.md`. It was upgraded to a full proof in `2026-12-01-gemini-4-neon-higher-M-and-audit.md` §4.3 and accepted in `2026-12-01-claude-audit.md`. It is **not** Lean-verified.
   - The lower bound is Claim 1 above.
   - The cap $\lambda\le1$ is Lean-checked (`scaled_deficit_le_one`).
   - Remark: the accepted Note lists "determine $\lim_N a(N,\lfloor\alpha N\rfloor)$" as open. By this claim the limit is $\alpha$, and the genuine open question is $\lambda$.
3. **[proved]** *(Uniform-in-$r$ deficit bound, Lean.)* For every integer $r\ge1$ and every $N>r+r(2r+1)$,
   $$N\bigl(1-a(N,N-r)\bigr)-r\ \ge\ \frac12-\frac1{2r}-\frac{2r^2(r+1)(2r+1)}{N}.$$
   Lean: `scaled_deficit_ge`. The proof has three steps:
   - It applies the Note's uniform-marginal witness (`exists_uniform_witness_finite_loss`, relative loss $\ge c_r/(N+4r^2(r+1))$).
   - It uses the new scalar bound $c_r=r(r+1)\ln(1+1/r)\ge r+\tfrac12-\tfrac1{2r}$ (`cConst_sub_ge`). That bound comes from $\ln(1+x)\ge x-x^2/2$ (`sub_sq_div_two_le_log_one_add`).
   - It then carries out exact algebra.
4. **[proved]** *(Intermediate regime, Lean.)* Take sequences with $r_n\to\infty$, $N_n>0$ and $r_n^4/N_n\to0$. Then for every $\varepsilon>0$, eventually
   $$N_n\bigl(1-a(N_n,N_n-r_n)\bigr)-r_n\ \ge\ \tfrac12-\varepsilon.$$
   Lean: `deficit_eventually_ge`.

   For comparison, the linear benchmark has deficit $\frac{N-M}{N-1}=\frac{r}{N-1}\to0$. So $a(N,N-r)<\frac{N-r-1}{N-1}-\frac{1/2-o(1)}{N}$ throughout this regime. The Note's Corollary 1 is the fixed-$r$ case, with an inexplicit "sufficiently large $N$".
5. **[proved]** *(Proportional regime, upper bound on $\lambda$.)* For fixed $\alpha\in(0,1)$ and $M=\lfloor\alpha N\rfloor$,
   $$\limsup_{N\to\infty}\lambda(N,M)\ \le\ 1-\alpha+\frac{2\alpha}{3-\alpha}\ <\ 1.$$
   So the singleton floor is not second-order sharp at any $\alpha<1$. At fixed $M$, by contrast, $\lambda\to1$; at $M=2$ exactly, $\lambda=(N-2)/(N-1)$.

   *Derivation.* Claim 1 of `2026-12-03-codex-attack-essential-mi.md` gives $\tau\ge(s/N+\gamma)/(1+\gamma/A)$, with $s=M-1$, $A=s/(N-1)$, and $\gamma\ge rs/(2N(N-1))$ where $r=N-s$. Since $s/N=A-A/N$, this is $\tau\ge A-\frac{A^2}{N(A+\gamma)}$. Then
   $$\lambda\le\frac{N-M}{N-1}+\frac{A^2}{A+\gamma}.$$
   As $N\to\infty$, $A\to\alpha$ and $\gamma\to\alpha(1-\alpha)/2$, which gives the claim.

   I re-checked every step of that attempt's Claim 1:
   - the Bregman bound $J_R\ge\frac12\sum_c q_cv_R(c)^2$, valid because both arguments lie in $[0,1]$;
   - $\sum_cq_cv_i(c)^2\ge p_iJ_i$, from $\phi(z)\le z^2$;
   - the without-replacement variance $\mathbb E v_R^2=\frac{rs}{N(N-1)}\sum_iv_i^2$;
   - the conditional singleton bound $x_i\ge1-\tau/A$.

   This claim is a paper proof and is not Lean-checked.
6. **[heuristic]** *(Rare-event limit class for $(4,3)$; numerical evidence, not a proof.)* In the one-bomb rare-event limit used by Family B, the best 3-cell ratio is $1/(2-\rho)$ with $\rho=\max_{i<j}J_{ij}/J$. The objects are:
   - three heavy rows, with weights $w$;
   - two rare target letters, with row profiles $V_c$ and weights $\pi_c$;
   - one bomb row;
   - $J=\sum_c\pi_cD(V_c\|w)$.

   The search minimised $\rho$ over all $(w,V,\pi)$ with differential evolution, using 6 seeds and allowing exact zeros. Every seed converged to $\rho^*=0.4361341$, so $1/(2-\rho^*)=0.6394410$. This is Family B's value, and the optimiser recovered Family B's structure. So Family B is optimal within this limit class, up to optimiser error.

   The numerics are restricted to this limit class. They do not cover laws with several rare scales, several bombs at different scales, or finite information. The bound $a(4,3)\le0.63944101$ stays the best known; no improvement was found.

## Details

### Claim 1: cyclic windows

For $k\le N$ and real $J:\mathrm{Fin}\,N\to\mathbb R$, the $N$ windows $\{j,j+1,\dots,j+k-1\}$ (indices mod $N$) together cover each letter exactly $k$ times. So
$$\sum_j\sum_{i\in U_j}J_i=k\sum_iJ_i,$$
and some window satisfies $N\sum_{U_j}J\le k\sum J$.

Take $k=N-M+1$ and $J_i$ the row contributions, so that $I_{\rm nat}=\sum_iJ_i$. Merging that window into one cell and keeping all other letters as singletons loses
$$\sum_{U}J_i-J_U\le\sum_UJ_i\le\frac{N-M+1}{N}I_{\rm nat}.$$
Here $J_U\ge0$ is the pooled contribution.

Laws with zero row or column masses are handled by the Note's continuity argument (`exists_quantizer_bound_of_positive_pmf`). The ratio bound $1-\frac{N-M+1}N=\frac{M-1}N$ then passes to the `sInf` through `le_csInf`. The defining set is nonempty for $N,M\ge2$ (`ratioSet_nonempty`).

### Claim 3: algebra

Write $L=r((2r+1)^2-1)=4r^2(r+1)$, $c=c_r$ and $\delta=\tfrac12-\tfrac1{2r}\le c-r$.

From $1-a\ge c/(N+L)$:
$$N(1-a)-r\ \ge\ \frac{N(c-r)-rL}{N+L}\ \ge\ \delta-\frac{(\delta+r)L}{N}.$$
The second inequality multiplies out to $N\delta-rL-(\delta+r)L^2/N\le N(c-r)-rL$.

Finally, $(\delta+r)L\le(r+\tfrac12)\cdot4r^2(r+1)=2r^2(r+1)(2r+1)$.

### Claim 4

Choose $\varepsilon'=\min(\varepsilon,1)$. Eventually both of the following hold:
- $r\ge\max(2,2/\varepsilon)$;
- $r^4/N<\varepsilon'/24$.

Then $N>24r^4\ge r+r(2r+1)$, so Claim 3 applies. Also $\frac1{2r}\le\varepsilon/4$, and $2r^2(r+1)(2r+1)\le12r^4<\varepsilon N/2$.

### Where the deficit stands

| regime | $\lambda=N(1-a)-(N-M)$ | source |
|---|---|---|
| any $2\le M<N$ | $\frac{N-M}{N-1}\le\lambda\le1$ | Claim 2 |
| $M=2$ | $\lambda=\frac{N-2}{N-1}$ exactly | `2026-12-01-claude-main.md` Claim 2 |
| fixed $M$, $N\to\infty$ | $\lambda\to1$ | Claim 2 |
| fixed $r=N-M$ | $\lambda\to c_r-r\in[\tfrac12-\tfrac1{2r},\tfrac12)$ | accepted Note, Thm. 3; Claim 3 |
| $r\to\infty$, $r^4/N\to0$ | $\liminf\lambda\ge\tfrac12$ | Claim 4 |
| $M=\lfloor\alpha N\rfloor$ | $1-\alpha\le\liminf\lambda\le\limsup\lambda\le1-\alpha+\frac{2\alpha}{3-\alpha}$ | Claims 2, 5 |
| $(4,3)$ | $4(1-a)-1\in[0.4422,\,0.7368]$ | Gemini Family B; codex-attack Claim 2 |

The upper end of the fixed-$r$ interval uses $c_r<r+\tfrac12$. For $r\ge3$ this follows from $\ln(1+x)<x-x^2/2+x^3/3$, which gives $c_r<r+\tfrac12-\tfrac1{6r}+\tfrac1{3r^2}$. For $r=1,2$ it follows by direct evaluation: $c_1=1.386$ and $c_2=2.433$. This bound is not Lean-checked.

## Verification

- **Lean module.** `lean/InfoTheory/PaperProofs/EssentialMISecondOrder.lean`. It imports only the accepted Note's support modules.
- **Checked declarations.** `exists_window_sum_le`, `positive_singleton_loss`, `bestQuantizerRatio_ge_singleton`, `essentialAvgMI_ge_singleton`, `sub_sq_div_two_le_log_one_add`, `cConst_sub_ge`, `scaled_deficit_ge`, `scaled_deficit_le_one`, `deficit_eventually_ge`.
  - A trailing `run_cmd` guard accepts only `propext`, `Classical.choice` and `Quot.sound`.
  - There is no `sorry` and no `native_decide`.
- **Commands run** (from `lean/`, after `export PATH="$HOME/.elan/bin:$PATH"`, with `nice -n 10`):
  - `lake build InfoTheory.PaperProofs.EssentialMISecondOrder`: Build completed successfully.
  - `lake env leanchecker InfoTheory.PaperProofs.EssentialMISecondOrder`: exit 0.
- **Not verified.** Claims 2 (upper half) and 5 are paper proofs that depend on prior attempts. Claim 6 is numerical.
- **Code for Claim 6.** `attempts/essential-average-mutual-information/code/poisson_limit_43.py`, run as `python3 poisson_limit_43.py 3 2`. Parameters: 6 seeds, popsize 40, maxiter 3000, tol 1e-12. It takes a few minutes on a laptop.

## Novelty check

**Sources checked.**
- Bhatt–Nazer–Ordentlich–Polyanskiy (2021), Prop. 1 and Cor. 1: this is the singleton floor itself.
- The accepted Note (`paper/essential-mi-fixed-reduction/main.tex`): Theorems 1–3, Corollary 1, and the open problems in Section V.
- Every attempt file in `attempts/essential-average-mutual-information/`.
- The problem page's December 2026 citation search for Abu-Mostafa's chapter. That search found one citing paper (Bruno–Vaccaro 2026), which does not address $a(N,M)$.

I did not run new external web searches this session.

**What is new.**
- The formal certificate of the singleton floor against the frozen definitions.
- The explicit uniform-in-$r$ deficit bound (Claim 3) and the intermediate-regime consequence (Claim 4). The Note states only fixed-$r$ limits.
- The deficit formulation, the observation that the Note's open problem 1 is already answered at first order, and the derived proportional bound (Claim 5).

None of these is deep. They are corrections and extensions that sharpen the problem.

## Dead ends

1. **Lower bound for $a(4,3)$ by a hinge/convex-order argument.** For binary $C$, $I\le\sum_jI(f_j)$ over the $N-1$ threshold quantizers gives the exact $1/(N-1)$. For ternary $C$ there is no posterior order. Moreover, $a(4,3)<2/3$ shows that no family of three 3-cell quantizers can satisfy $I\le\frac32\max_fI(f)$ universally. Any sharp lower bound must therefore use a law-dependent family, and the rare-event extremiser is singular: $I\to0$ with a bomb row of mass $\asymp\varepsilon/\ln(1/\varepsilon)$. I found no inequality that is tight there.
2. **Zero-pattern witnesses in the proportional regime.** I generalised the Note's uniform witness to rows with zero sets of size $z\ge2$ (graphs and hypergraphs on the target letters) for $M=\alpha N$.
   - With pairwise-disjoint zero sets there can be at most $M/z$ rows.
   - With overlapping zero sets the quantizer merges sunflowers. Its loss is then $\approx(1-1/z)(r+\tfrac12)/N$, which is below the linear benchmark's $r/N$ once $r\gtrsim z$.
   - The Note's extra rows have $2r+1$ zeros each, so they carry information $\approx r(2r+1)/(NM)$. For this to be negligible against $I\approx1/M$ one needs $r^2\ll N$.

   So this family cannot beat $\lambda=1-\alpha$ in the proportional regime. That is why Claim 4 stops at $r=o(N^{1/4})$; the extra factor comes from the explicit $O(r^4/N)$ correction.
3. **Gadget-plus-geometric-unit construction for $a(5,3)<1/2$.** In an additive model, a 4-letter gadget with best 3-cell retention $g_3$ and best 2-cell retention $g_2$, plus one geometrically light unit, gives a $(5,3)$ ratio of $g_3/(1+g_3-g_2)$. This is below $1/2$ only if $g_2+g_3<1$. Family B has $g_2+g_3=1$ exactly in the limit, which is the cancellation recorded in Gemini's dead end 3. I did not find a gadget with $g_2+g_3<1$. Moreover, the additive model is itself unproved, because local-regime units and rare-event gadgets interact.
4. **Improving $a(4,3)\le0.63944$ within the one-bomb rare-event class.** By Claim 6 this is not possible within that class. Any improvement needs several rare scales or finite-information laws.

## What remains open

- The exact value of $a(4,3)\in[0.5658,\,0.63944101]$, and whether $a(N,M)<\frac{M-1}{N-1}$ holds for any $(N,M)$ with $N\ge M+2$ and $N$ small. The first unknown case is $(5,3)$.
- The proportional deficit $\lambda(\alpha)$. It lies in $[1-\alpha,\,1-\alpha+\frac{2\alpha}{3-\alpha}]$. In particular, is $\liminf\lambda\ge\tfrac12$ for $\alpha$ near $1$, matching Claim 4?
- A matching upper bound $\limsup\lambda\le\tfrac12$ in the intermediate regime $r\to\infty$, $r=o(N^{\delta})$. This would need the Note's single-merge bound with explicit $r$-dependence.
- A Lean proof of the upper bound $a(N,M)\le\frac{M-1}{N-1}$. It is needed to make Claim 2 fully formal.

## References

- Y. S. Abu-Mostafa, "Essential average mutual information," in T. M. Cover and B. Gopinath (eds.), *Open Problems in Communication and Computation*, Springer, 1987, pp. 75–76.
- A. Bhatt, B. Nazer, O. Ordentlich and Y. Polyanskiy, "Information-distilling quantizers," *IEEE Trans. Inf. Theory* 67(4):2472–2487, 2021, Prop. 1.
- Accepted Note: `paper/essential-mi-fixed-reduction/main.tex` (Theorems 1–3, Corollary 1, Section V).
- Prior attempts used:
  - `2026-12-01-claude-main.md`
  - `2026-12-01-gemini-4-neon-higher-M-and-audit.md`
  - `2026-12-01-claude-audit.md`
  - `2026-12-03-codex-attack-essential-mi.md`
  - `2026-12-06-codex-scheduled.md`
  - `2026-12-06-codex-essential-mi-fixed.md`
