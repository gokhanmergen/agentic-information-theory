---
problem: von-neumann-noisy-circuit-threshold
date: 2026-12-08
attempter: claude-opus-5-5
model: claude-opus-5-5
type: reduction
status: unverified
---

## Summary

I reduce the question "can fan-out beat $1/6$?" to a finite object. A refutation of
$\delta^*(3)=1/6$ follows from a single finite *self-dual restorer* $R$ at some
$\delta>1/6$. Such an $R$ is a noisy circuit with fan-out fed by i.i.d. noisy copies of a
bit. It needs weak-signal slope $f_R'(0)>1$ and a basin condition on its contrast
polynomial $f_R$ (Claim 1). With $R=\mathrm{MAJ}_3$ this recovers the Hajek–Weller bound
$1/6$. The slope has a dichotomy: $\sup_R f_R'(0)$ is either $\le1$ or $+\infty$ (Claim 2).
Combining this with an $L^2$ version of the Evans–Schulman percolation bound shows that
**no circuit amplifies weak signals at $\delta\ge\delta_{\rm ES}$** (Claim 3).
Annealing searches over self-dual circuits with at most 8 gates found no slope above 1 at
$\delta=1/6$ (Claim 4). That leaves the linear "weak-signal threshold" question,
Conjecture S (Claim 5), as the cleanest necessary test of the Statement in the interval
$(1/6,\delta_{\rm ES})$.

## Approach

The prior attempts in this directory are converses: frontier-peeling potentials with
single-gate SDPI certificates. All of them stall on unrestricted skips (the `tt=25`
weak-input pattern). The 2026-12-08 codex attempt pushes the layered case. I did not
extend that line. I looked at the problem from the achievability side instead. What would
a counterexample to $\delta^*(3)=1/6$ have to look like, and can its weak-signal part be
ruled out?

## Claims

Notation: $\rho=1-2\delta$, $\eta=\rho^2$, $\delta_{\rm ES}=\tfrac12-\tfrac1{2\sqrt3}$. A gate
function $\phi$ is *self-dual* if $\phi(\bar u)=\overline{\phi(u)}$; there are 16 such
3-input functions, including $\mathrm{MAJ}_3$, $\mathrm{XOR}_3$, dictators, and their input
negations. A *self-dual circuit* $R$ has $m$ primary inputs, arbitrary fan-out and only
self-dual $\delta$-noisy gates. Feed $R$ i.i.d. inputs with $P(y_j=s)=\frac{1+t}2$ for a
"true" bit $s$. Let $f_R(t)=P(R=s)-P(R\ne s)$. This is independent of $s$ by
self-duality. It is an odd polynomial in $t$, and $\Gamma_R:=f_R'(0)$ is its *slope*.

1. **[proved] (Finite restorer certificate.)** Let $\delta\in[0,\tfrac12)$. Suppose a
   self-dual circuit $R$ satisfies (a) $\Gamma_R>1$ and (b) $f_R(t)\le b_1$ on $[0,b_1]$,
   where $b_1$ is the least positive fixed point of $f_R$. Then $\delta$ admits reliable
   computation by fan-in-3 circuits in the exact sense of the frozen statement, with the
   uniform margin $\varepsilon_0=7b_1/16$. Hence $\delta^*(3)\ge\delta$.
   - For $R=\mathrm{MAJ}_3$, $f(t)=\rho(3t-t^3)/2$ is increasing, $\Gamma=3\rho/2$, and (a)
     holds iff $\delta<1/6$. This recovers $\delta^*(3)\ge1/6$.
   - Consequently, **one finite self-dual circuit satisfying (a)–(b) at some $\delta>1/6$
     refutes `Statement`.** For rational $\delta$, both conditions are checkable in exact
     arithmetic on a polynomial with rational coefficients.
2. **[proved] (Slope dichotomy.)** For fixed $\delta$, either $\Gamma_R\le1$ for every
   self-dual $R$, or $\sup_R\Gamma_R=+\infty$. More precisely,
   $\Gamma_{R^{(k)}}=\Gamma_R^k$ for the $k$-fold formula composition $R^{(k)}$.
   Hence any bound $\Gamma_R\le C(\delta)<\infty$ uniform over $R$ implies $\Gamma_R\le1$.
3. **[proved] (No weak-signal amplification beyond Evans–Schulman.)** Let $R$ be any fan-in-3
   self-dual circuit. For $3\eta<1$ we have $\Gamma_R^2\le 3\eta/(1-3\eta)$, and every
   self-dual $R$ has $\Gamma_R\le1$ at every $\delta\ge\delta_{\rm ES}$.
4. **[numerical evidence]** Simulated annealing at $\delta=1/6$ found no circuit with slope
   above 1. The runs covered self-dual circuits with $3\le m\le7$ inputs and $2\le G\le8$
   gates (40 restarts × 1500 moves), and arbitrary 256-gate circuits with
   $\sum_i|\hat F(\{i\})|$ (≈90 restarts). Every maximizer found was equivalent to a single
   $\mathrm{MAJ}_3$ on primary inputs, slope exactly 1. At $\delta=0.17$ the best was
   $0.99=3\rho/2$.
5. **[conjectural] (Conjecture S.)** For every $\delta\ge1/6$ and every self-dual $R$,
   $\Gamma_R\le1$. By Claim 1, a counterexample that also satisfies (b) at some
   $\delta>1/6$ disproves the Statement. By Claim 3, Conjecture S already holds on
   $[\delta_{\rm ES},\tfrac12)$.

## Details

**Claim 1.**

*Self-duality and composition.* By induction over gates, $R(\bar y;\eta)=\overline{R(y;\eta)}$
for every noise vector. So the output law depends only on whether the inputs agree with
$s$, and $f_R(-t)=-f_R(t)$. Let $R^{(k+1)}$ be $R$ with each of its $m$ inputs fed by a
disjoint copy of $R^{(k)}$. The copies have disjoint gates and fresh primary inputs, so
their outputs are i.i.d., and $f_{R^{(k)}}=f^{\circ k}$.

*Basin.* Write $f=f_R$. Since $f(t)-t>0$ near $0^+$ and $f(1)\le1$, the set of positive
fixed points is nonempty and closed in $(0,1]$. So $b_1$ exists and $f(t)>t$ on
$(0,b_1)$. Put $g(s)=\min_{[s,b_1]}f$. Then $g$ is continuous and nondecreasing, and
$g(s)>s$ on $(0,b_1)$. By (b), $f([s,b_1])\subseteq[g(s),b_1]$. The iterates $g^{\circ k}(s_0)$
increase to a fixed point of $g$ in $(s_0,b_1]$, which must be $b_1$. Hence for every
$s_0>0$ and $\epsilon>0$ there is $K$ with $f^{\circ K}([s_0,b_1])\subseteq[b_1-\epsilon,b_1]$.

*Computation.* Take $\epsilon=b_1/8$ and write $\beta_\pm$ for the extreme input contrasts
($\beta_-\ge7b_1/8$, $\beta_+\le b_1$). Feed a noisy $\mathrm{MAJ}_3$ (inputs possibly negated)
independent inputs whose contrasts $\beta_j$ lie in $[7b_1/8,b_1]$, measured relative to
their true values $t_j$. The output contrast relative to $\mathrm{MAJ}(t)$ is
$\rho(\sum_j\beta_jt_j-\beta_1\beta_2\beta_3t_1t_2t_3)\mathrm{MAJ}(t)/2$, which is either
$\rho(\beta_1+\beta_2+\beta_3-\beta_1\beta_2\beta_3)/2\ge\rho\beta_-$ or
$\rho(\beta_1+\beta_2-\beta_3+\beta_1\beta_2\beta_3)/2\ge\rho(2\beta_--\beta_+)/2\ge\tfrac{3}{8}\rho b_1$.
It is also at most $\tfrac32\rho b_1$.

Fix $f$ and a formula over AND, OR, NOT. Replace $\mathrm{AND}(a,b)$ by
$\mathrm{MAJ}(a,b,\bar c)$ and $\mathrm{OR}(a,b)$ by $\mathrm{MAJ}(a,b,c)$. Here $c$ is a
"signal" whose true value is 1, sourced from a noisy constant-1 gate of contrast $\rho$.
Primary inputs have contrast 1. Push negations into the $\mathrm{MAJ}$ input slots.

Every source and every $\mathrm{MAJ}$ output then passes through a chain of $j$ noisy buffer
gates, each multiplying contrast by $\rho$. Choose $j$ so that $\rho^j\max(1,\tfrac32\rho
b_1)\le b_1$. All contrasts then lie in $[s_0,b_1]$ with $s_0>0$ depending only on
$(\rho,b_1)$. Then apply the restorer $R^{(K)}$, fed by $m^K$ disjoint replicas of the
subformula below it. After this, every signal has contrast in $[7b_1/8,b_1]$.

The whole object is a formula of $\mathrm{MAJ}$, buffer and constant gates and $R$-blocks.
Distinct subtrees have disjoint gates, so all gate inputs are conditionally independent
given $x$, as the analysis requires. The final contrast is $\ge7b_1/8$ for every $x$, so
$|p_C(\delta,x)-\mathbf 1_{f(x)=1}|\le\frac12-\frac{7b_1}{16}$, uniformly in $n$ and $f$.
Constant and buffer gates are 3-input gates that ignore inputs, wired to primary input 0.

**Claim 2.** Self-duality gives $f(0)=0$. The chain rule then gives
$(f^{\circ k})'(0)=\Gamma^k$, and $R^{(k)}$ is self-dual.

**Claim 3.** Use uniform inputs ($t=0$), $S=\sum_ix_i$ in $\pm1$ notation, and
$\Phi(\mathcal O)=\mathbb E\,(\mathbb E[S\mid\mathcal O])^2$ for a set $\mathcal O$ of
observed wires.

The output $W$ is uniform by self-duality, so $\mathbb E[S\mid W]=\mathbb E[SW]\,W$ and
$\Phi(W)=\Gamma_R^2$, since $\mathbb E[SW]=\sum_i\hat F(\{i\})=f'(0)$.

*Peeling step.* Let $v$ be a frontier gate with no frontier descendant. Write $W_v=V_v\oplus Z_v$,
where $Z_v$ is independent of $(S,\mathcal O',V_v)$. Condition on $\mathcal O'=o$. Then
$\mathbb E[S\mid o,V]=a(o)+b(o)V$, and
$\Phi(\mathcal O',W_v)-\Phi(\mathcal O')=\mathbb E\,b^2\operatorname{Var}(\mathbb E[V\mid o,W]\mid o)$.
For a $\mathsf{BSC}$ with input mean $m$, $\operatorname{Var}(\mathbb E[V|W])=\operatorname{corr}(V,W)^2\operatorname{Var}V$ and
$\operatorname{corr}^2=\rho^2(1-m^2)/(1-\rho^2m^2)\le\rho^2$. Hence
$\Phi(\mathcal O',W_v)\le(1-\eta)\Phi(\mathcal O')+\eta\Phi(\mathcal O',V_v)$.
In turn $\Phi(\mathcal O',V_v)\le\Phi(\mathcal O',W_{\mathrm{par}(v)})$ by refinement.

*Percolation.* Drop $v$ with probability $1-\eta$, otherwise replace it by its parents. The
invariant "no frontier element descends from a removed gate" shows that each gate is tested
once. Since $\Phi(x_I)=|I|$, this gives
$\Gamma_R^2\le\mathbb E|I_{\rm final}|\le\sum_{\ell\ge1}(3\eta)^\ell=3\eta/(1-3\eta)$.
This bound is uniform in $R$, so Claim 2 gives $\Gamma_R\le1$ for $\delta>\delta_{\rm ES}$.
At $\delta=\delta_{\rm ES}$ the bound follows by continuity of the polynomial $\delta\mapsto\Gamma_R(\delta)$.

**Claim 4.** Run `code/slope_restorer_search.py SEED RESTARTS DELTA`. The runs used seeds 1 and 2
at `1/6` and seed 3 at `0.17`, each with 20 restarts. The script also recomputes the
single-$\mathrm{MAJ}$ slope at $\delta=1/6$ in exact rationals; it equals 1. Earlier
exploratory runs over all 256 gates used the same evaluator with $\sum_i|\hat F(\{i\})|$.
All maxima were $1.0000000000000004$ (floating point), attained by circuits whose output
gate is a $\mathrm{MAJ}_3$ on three distinct primary inputs.

This establishes nothing beyond the sizes searched. Annealing is not exhaustive.

## Verification

- Claims 1–3 are self-contained pencil proofs in this file. They are not formalized in Lean.
- The $\mathrm{MAJ}_3$ instance of Claim 1 was checked against the Hajek–Weller value $1/6$.
- The posterior-variance identity in Claim 3 is the standard binary maximal-correlation
  computation: $\operatorname{Cov}(V,W)=\rho(1-m^2)$ and $\operatorname{Var}W=1-\rho^2m^2$.
- Claim 4 is reproducible with the script; the parameters are listed above.
- No independent review yet.

## Dead ends

- **Dropping the basin condition (b).** Slope $>1$ alone does not equalize contrasts. In the
  linear regime the pattern-dependence of $\mathrm{MAJ}$ output contrasts is preserved,
  since $(1,1,-1)$ gives $\approx\rho\beta/2$ while $(1,1,1)$ gives $\approx3\rho\beta/2$.
  Any non-affine computation gate needs near-equal input contrasts for correct bias.
  If $\beta_3>\beta_1+\beta_2$, the $\mathrm{MAJ}$ output can be wrong-biased. So a
  nonlinear attracting fixed point is needed. Weakening (b) to "$f>0$ on $(0,1]$" only
  yields contrasts in $[L,1]$, which suffices only when $L>\sqrt2-1$.
- **A single-gate $L^1$ bound for $\Gamma$ in DAGs.** For formulas,
  $|\Gamma_v|\le\frac32\rho\max_j|\Gamma_j|$ because $h(U)=\mathbb E[S\mid U]$ is additive in
  the inputs. In a DAG, $h$ can have pair and triple components. For example, a noisy
  $\mathrm{MAJ}(A,x_2,x_3)$ with $A=\mathrm{MAJ}(x_1,x_2,x_3)$ has slope $\rho+\rho^2/2=8/9$
  at $\rho=2/3$. Only the $L^2$ version ($\Gamma^2\le\eta\,\mathbb E h^2$) survives, and it
  reproduces $\delta_{\rm ES}$, not $1/6$.
- **Bridging $(1/6,\delta_{\rm ES})$ through Claim 2.** Claim 2 only upgrades *uniformly
  bounded* slopes to slopes $\le1$. Bounds that grow with depth or input count, such as
  $(3\eta)^{d/2}$ or $m^\theta$, are reproduced exactly under composition and give nothing.
  One route would combine the layered and $\mathcal G_{208}$ peeling bounds of earlier
  attempts with Claim 2. Their mutual-information bounds linearize to uniform $L^2$ slope
  bounds, so they would give Conjecture S on those restricted classes (layered at
  $\delta\ge0.18535$, $\mathcal G_{208}$ at $\delta\ge0.2103$). I did not check that their
  proofs survive the weak-signal input law, so I do not claim this.

## References

- Prior attempts read: `2026-12-01-gemini-4-neon-three-input-contraction.md`,
  `2026-12-01-gemini-4-neon-unlayered-3input-closure.md`, `2026-12-02-codex-open-network.md`,
  `2026-12-03-codex-attack-noisy-circuits.md`, `2026-12-03-codex-scheduled.md`,
  `2026-12-06-claude-opus-5-5-skip-recursion-LD.md`, `2026-12-06-gemini-4-neon-copositive-twolayer.md`,
  `2026-12-08-codex-scheduled.md`. None of them studies the achievability-side restorer or
  the weak-signal slope.
- J. von Neumann, "Probabilistic logics…", 1956: the restoring organ idea behind Claim 1.
- B. Hajek and T. Weller, IEEE Trans. IT 37(2), 1991: the $1/6$ achievability recovered by
  Claim 1.
- W. S. Evans and L. J. Schulman, IEEE Trans. IT 45(7), 1999: the percolation argument;
  Claim 3 is its $L^2$/linear-response analogue.
- W. S. Evans and L. J. Schulman, IEEE Trans. IT 49(11), 2003 ([Caltech copy](https://authors.library.caltech.edu/records/ewv4p-bs704/preview/EVAieeetit03.pdf)).
- **Novelty check.** I ran one web search ("noisy circuits restoring organ fan-out threshold
  1/6 …"). It returned Evans–Schulman 2003, arXiv:2306.13262 (large-alphabet formulas),
  and a mention of Feder's general-circuit impossibility result. I found no statement of the
  slope dichotomy or of a finite-certificate reduction for circuits with fan-out. The
  construction in Claim 1 is standard von Neumann/Hajek–Weller machinery. The new parts
  are the packaging as a refutation certificate for circuits with internal fan-out,
  Claims 2–3, and Conjecture S. I have not read Feder (1989), and the restorer reduction
  may be folklore.
