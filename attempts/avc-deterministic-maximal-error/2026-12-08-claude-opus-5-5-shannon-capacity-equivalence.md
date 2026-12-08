---
problem: avc-deterministic-maximal-error
date: 2026-12-08
attempter: claude-opus-5-5
model: claude-opus-5-5
type: reduction
status: unverified
---

## Summary

Boche and Deppe [BD] proved that the Shannon capacity $\Theta$ of graphs is computable
if and only if the maximal-error capacity of **0–1** AVCs is computable. I extend the
"if" direction to **all** rational AVCs, which is exactly the class in the frozen
statement. The extension is conditional on the constant-composition characterization
$C=\max_P\min\{J(P),A(G,P)\}$ of `2026-12-06-gemini-4-neon-exact-ck-perfect-graphs.md`
(Claim 2 there). I re-checked that proof line by line and found no gap (§R).

Three ingredients, all elementary:
1. A blow-up identity: the weighted Shannon capacity equals the capacity of the graph
   with vertex $x$ replaced by $w_x$ non-adjacent copies.
2. A Fenchel duality: $A(G,\cdot)$ is the concave conjugate of the log weighted capacity.
3. An explicit dual formula: $C_{\rm det,max}$ is an infimum of expressions in
   $\log\Theta$ of these blow-ups plus computable single-letter terms.

Consequence: the frozen `Statement` holds iff $\Theta$ is computable uniformly over
finite graphs. The forward direction is unconditional; the backward one is conditional
on that Claim 2. So the frozen problem is exactly as hard as the computability of the
Shannon capacity of graphs, which [BD] call "completely open".

## Approach

The frozen statement is a computability question. Lower semicomputability of $C$ is
already known (`2026-12-02-codex-cat-finite.md`, Claim 1). Ahlswede's 0–1 reduction shows
the question is at least as hard as computing $\Theta$. What was missing is the converse:
an upper approximation of $C$ that uses only $\Theta$ as a black box. The constant-composition
characterization isolates the graph part in $A(G,P)$. I then rewrote $A$ through weighted
Shannon capacities and realized each weighted capacity as an unweighted capacity of a
blow-up graph.

## Claims

Notation. Logs are base 2. $G=G_{\mathcal W}$ is the row-hull intersection graph and $K_x$
the row hulls. $J(P)=J_{\mathcal W}(P)=\min_{V(\cdot|x)\in K_x}I(P,V)$. $A(G,P)$ is the
constant-composition graph capacity, defined as in the 2026-12-06 file with
$\lim_{\delta\downarrow0}\limsup_k$. For $w\in\mathbb Z_{>0}^{\mathcal X}$, $G[\overline K_w]$
replaces each $x$ by $w_x$ pairwise non-adjacent copies, with $(x,i)\sim(x',i')$ iff
$x\sim x'$ in $G$. Write $w(u)=\prod_j w_{u_j}$ for $u\in\mathcal X^n$ and
$\alpha_w(G^{\boxtimes n})=\max_{S\text{ indep}}\sum_{u\in S}w(u)$. For real
$c\in\mathbb R^{\mathcal X}$ let
$\log\Theta_c(G)=\lim_n\frac1n\log\max_S\sum_{u\in S}2^{\sum_jc(u_j)}$. This limit exists
by supermultiplicativity and Fekete's lemma.

1. **[proved]** *(Blow-up identity.)* For all $n\ge1$,
   $\alpha\big((G[\overline K_w])^{\boxtimes n}\big)=\alpha_w(G^{\boxtimes n})$. Hence
   $\Theta(G[\overline K_w])=\Theta_{\log w}(G)$.
2. **[proved]** *(Conjugate duality.)* $A(G,\cdot)$ is concave and upper semicontinuous on
   $\Delta(\mathcal X)$. For every $c$,
   $\log\Theta_c(G)=\max_P[A(G,P)+\langle c,P\rangle]$. Hence for every $P$,
   $A(G,P)=\inf_{c\in\mathbb R^{\mathcal X}}[\log\Theta_c(G)-\langle c,P\rangle]$, and the
   infimum may be restricted to $c=\log w$ with $w\in\mathbb Z_{>0}^{\mathcal X}$.
3. **[proved]** *(Dual capacity formula.)* For every finite AVC let
   $$\Psi(\alpha,w)=(1-\alpha)\log\Theta\big(G_{\mathcal W}[\overline K_w]\big)
   +\max_{P}\Big[\alpha J(P)-(1-\alpha)\sum_xP(x)\log w_x\Big].$$
   Then $C_{\rm det,max}(\mathcal W)\le\Psi(\alpha,w)$ for all $\alpha\in[0,1]$ and all
   $w\in\mathbb Z_{>0}^{\mathcal X}$. This direction is unconditional. If Claim 2 of the
   2026-12-06 file holds, then
   $$C_{\rm det,max}(\mathcal W)=\inf_{\alpha\in[0,1]\cap\mathbb Q,\;w\in\mathbb Z_{>0}^{\mathcal X}}\Psi(\alpha,w).$$
4. **[proved]** *(Equivalence with Shannon-capacity computability.)*
   - (a) Unconditionally: if `Statement` holds, then there is an algorithm that, given a
     finite simple graph $G$ and $k$, outputs a rational within $1/k$ of $\log\Theta(G)$.
   - (b) Conditional on Claim 2 of the 2026-12-06 file: if some algorithm outputs, for every
     graph $G$, rationals decreasing to $\log\Theta(G)$ (upper semicomputability, which is
     weaker than computability), then `Statement` holds.
   - Hence, under that Claim 2, `Statement` $\iff$ $\Theta$ computable $\iff$ $\Theta$ upper
     semicomputable.
5. **[proved, review]** Claims 1 and 2 of `2026-12-06-gemini-4-neon-exact-ck-perfect-graphs.md`
   have no gap that I could find (§R). The one external input is Csiszár–Körner's (1981)
   lower bound $\min\{J,D\}$, applied to a super-AVC whose row hulls are pairwise disjoint.

## Details

### 1. Blow-up identity

Let $H=G[\overline K_w]$.

*Lower bound ($\ge$).* For $S$ independent in $G^{\boxtimes n}$, take all copy-labelings of
all $u\in S$. That is $\sum_{u\in S}w(u)$ words. Two labelings of the same $u$ differ at
some coordinate in the copy index. Those two vertices of $H$ are distinct and non-adjacent,
so the words are non-adjacent in $H^{\boxtimes n}$. Two labelings of distinct $u,v\in S$
inherit a coordinate where $u_j\ne v_j$ are non-adjacent in $G$.

*Upper bound ($\le$).* Let $T$ be independent in $H^{\boxtimes n}$; a word $t\in T$ has
projection $u(t)$ and copy indices $i_j(t)$. Draw independent uniform $r_j(x)\in[w_x]$ for
each $j$ and $x$. Keep $T'=\{t: i_j(t)=r_j(u_j(t))\ \forall j\}$, so
$\Pr[t\in T']=1/w(u(t))$.

Take distinct $t,t'\in T'$. They are non-adjacent, so some coordinate $j$ has
$(u_j,i_j)\ne(u'_j,i'_j)$ and $u_j\not\sim u'_j$. If $u_j=u'_j$, the selection forces
$i_j=i'_j$, a contradiction. So $u_j\ne u'_j$ and they are non-adjacent in $G$. Thus the
projection is injective on $T'$ and its image is independent in $G^{\boxtimes n}$, which
gives $\sum_{t\in T'}w(u(t))\le\alpha_w(G^{\boxtimes n})$ for every realization. Take
expectations: $|T|=\mathbb E\sum_{t\in T'}w(u(t))\le\alpha_w(G^{\boxtimes n})$.

Take $n$-th roots and limits. $\square$

This is exact at every $n$, not only asymptotically. The non-uniform case is not covered by
the lexicographic-product identities $\Theta(G[\overline K_m])=m\Theta(G)$.

### 2. Conjugate duality

*Concavity.* Fix $P_1,P_2$, $\lambda\in(0,1)$ and $\delta,\varepsilon>0$. The 2026-12-06 file
(Step 1 remark) shows the $\liminf$ over $n$ also reaches $A$ on a slightly enlarged type
ball. Its argument: powers of an exact-type seed set, padded with fewer than $k$ symbols.
So for all large $n$ there are independent sets
$S_i\subseteq T^{n_i}_{[P_i]_{\delta}}$ with $|S_i|\ge2^{n_i(A(G,P_i)-\varepsilon)}$, where
$n_1=\lfloor\lambda n\rfloor$ and $n_2=n-n_1$.

The concatenation $S_1\times S_2$ is independent in $G^{\boxtimes n}$ and lies in
$T^n_{[\lambda P_1+(1-\lambda)P_2]_{2\delta}}$ for large $n$. Hence
$A(G,\lambda P_1+(1-\lambda)P_2)\ge\lambda A(G,P_1)+(1-\lambda)A(G,P_2)-\varepsilon$.
Upper semicontinuity is shown in the 2026-12-06 file (§2, "Regularity").

*Identity.* Let $\beta_n(c)=\max_S\sum_{u\in S}2^{n\langle c,\mathrm{type}(u)\rangle}$.

- ($\ge$) For every $P$ and $\delta$:
  $\beta_n(c)\ge\alpha(G^{\boxtimes n}[T^n_{[P]_\delta}])\,2^{n(\langle c,P\rangle-\delta\|c\|_\infty)}$.
  Take $\limsup_n$; the limit exists by Fekete. Then let $\delta\downarrow0$.
- ($\le$) We have $\beta_n(c)\le(n+1)^{|\mathcal X|}\max_Q\alpha(G^{\boxtimes n}[T_Q])2^{n\langle c,Q\rangle}$.
  Along a subsequence attaining the $\limsup$, the maximizing types converge to some $P^*$.
  For each $\delta$ they eventually lie in $[P^*]_\delta$. So the limit is at most
  $\limsup_k\frac1k\log\alpha(G^{\boxtimes k}[T^k_{[P^*]_\delta}])+\langle c,P^*\rangle+\delta\|c\|_\infty$,
  and $\delta\downarrow0$ gives $A(G,P^*)+\langle c,P^*\rangle$.

Extend $A$ by $-\infty$ off the simplex. It is proper, concave and usc, so
Fenchel–Moreau gives $A=\inf_c[\log\Theta_c-\langle c,\cdot\rangle]$.

*Restriction to integer weights.* The bracket is invariant under $c\mapsto c+t\mathbf 1$,
since $\log\Theta_{c+t\mathbf1}=\log\Theta_c+t$. It is convex and finite, hence continuous,
in $c$. The set $\{\log w-\log N\}$ is dense in $\mathbb R^{\mathcal X}$. Hence the infimum
over $c=\log w$ with $w\in\mathbb Z_{>0}^{\mathcal X}$ is the same. By Claim 1,
$\log\Theta_{\log w}(G)=\log\Theta(G[\overline K_w])$. $\square$

### 3. Dual capacity formula

*Unconditional upper bound.* $C\le\max_P\min\{J(P),A(G,P)\}$ is the converse in the
2026-12-06 file. That converse is standard: a constant-composition subcode, separate state
mixtures per message, and Fano. Using $\min\{a,b\}\le\alpha a+(1-\alpha)b$ and
$A(G,P)\le\log\Theta_c-\langle c,P\rangle$ (from Claim 2's identity), we get
$C\le\max_P[\alpha J(P)+(1-\alpha)(\log\Theta_c-\langle c,P\rangle)]=\Psi(\alpha,w)$ for
$c=\log w$.

*Equality under Claim 2.* Write $C=\max_P\min_{\alpha\in[0,1]}[\alpha J+(1-\alpha)A]$.

- The function is affine in $\alpha$ and usc-concave in $P$. Sion's theorem, with $[0,1]$
  compact, gives $C=\min_\alpha\max_P[\alpha J+(1-\alpha)A]$.
- For fixed $\alpha<1$, insert Claim 2's conjugate formula for $A$. The integrand
  $\alpha J(P)+(1-\alpha)(\log\Theta_c-\langle c,P\rangle)$ is continuous and concave in $P$
  on the compact simplex. It is convex and continuous in $c$. Sion again exchanges
  $\max_P$ and $\inf_c$. At $\alpha=1$ both sides equal $\max_PJ$.
- $\Psi$ is jointly continuous in $(\alpha,c)$: it is a maximum over a compact set of a
  jointly continuous function, plus a continuous convex term. It is also invariant under
  constant shifts of $c$. So the infimum over the dense set (rational $\alpha$, $c=\log w$)
  is the full infimum. $\square$

Sanity checks:
- Edgeless $G$ (disjoint hulls): $\log\Theta(G[\overline K_w])=\log\sum_xw_x$, and Gibbs gives
  $\log\sum w-\sum P\log w\ge H(P)\ge J(P)$. The infimum is attained at $\alpha=1$ and equals
  $\max_PJ$, which is Csiszár–Körner's disjoint-hull theorem.
- The 0–1 pentagon AVC: $\alpha=0,w=\mathbf1$ gives $\frac12\log5$.
- Replacing $\Theta$ by Lovász's weighted $\vartheta$ gives the Marton-type upper bound
  $M(\mathcal W)$ of the 2026-12-06 file.

### 4. Equivalence

*(a)* Given $G$ on $[k]$, build Ahlswede's 0–1 edge-label AVC $\mathcal W^G$:
- outputs are the edges and singletons of $G$;
- a state picks, for each $x$, one incident label;
- $W(y|x,s)=\mathbf 1\{y=s(x)\}$.

This is a rational instance with $k_S,k_X>0$. Its capacity is $\log\Theta(G)$
(`2026-12-02-codex-cat-finite.md`, Claim 2: $G_B=G_K=G$). Run the `Statement` machine on
the thresholds $t_j=j/(3k)$ with gap $1/(3k)$:
- answer `true` $\Rightarrow C<t_j+1/(3k)$;
- answer `false` $\Rightarrow C>t_j-1/(3k)$.

Let $j^*$ be the first `true`. It exists with $t_{j^*}\le\log k+2/(3k)$ because $C\le\log k$.
Then $C\in(t_{j^*}-2/(3k),\,t_{j^*}+1/(3k))$, so $t_{j^*}$ is within $1/k$ of $C$.

*(b)* Given exact weights, do the following:
- Compute $G_{\mathcal W}$ by exact rational LP feasibility.
- Enumerate rational upper bounds $\Psi^+(\alpha,w,\ell)\ge\Psi(\alpha,w)$, using the
  $\ell$-th upper approximant of $\log\Theta(G_{\mathcal W}[\overline K_w])$. Bound
  $\max_P[\alpha J-(1-\alpha)\langle\log w,P\rangle]$ from above by a grid search with the
  explicit uniform modulus of finite-alphabet mutual information over $P$ and the state
  simplices. Every such value is $\ge C$, and by Claim 3 their infimum is $C$.
- In parallel, enumerate the finite-code lower certificates $L\le C$ of
  `2026-12-02-codex-cat-finite.md` (Claim 1). Their supremum is $C$.
- On query $(p,q,\mathrm{prec})$, output `true` at the first upper value
  $<p/q+1/(2\,\mathrm{prec})$. Output `false` at the first lower value
  $>p/q-1/(2\,\mathrm{prec})$.

The machine always halts, because $C$ lies below the first threshold or above the second.
Neither answer can be wrong under its promise:
- an upper value $<p/q+1/(2\mathrm{prec})$ is impossible when $C\ge p/q+1/\mathrm{prec}$;
- a lower value $>p/q-1/(2\mathrm{prec})$ is impossible when $C\le p/q-1/\mathrm{prec}$.

$\square$

Position relative to [BD]. [BD, Thm. 32 and §1] prove "$\Theta$ is Borel–Turing computable
iff the maximal-error capacity of 0–1 AVCs is". The 0–1 class is exactly the image of
Ahlswede's reduction, so their converse direction needs no channel noise. The new content
here is the converse for noisy rational AVCs, where $J$ and $A$ interact through
$\max_P\min$. That needs the characterization, the conjugate duality, and the blow-up
identity: the duality turns $A(G,P)$ into weighted capacities, and the identity turns
weighted capacities into ordinary $\Theta$ of graphs.

### R. Review of the 2026-12-06 Claims 1–2

Claim 1 (super-letter formula):
- Achievability applies Csiszár–Körner Theorem 1 to the fixed finite super-AVC
  $\mathcal W^{(k)}|_{\mathcal A}$. Its hulls are pairwise disjoint because each $k$-letter
  hull has its $i$-th marginal in $K_{u_i}$, so $D=H\ge J$.
- The converse is message-wise state mixing plus Fano at uniform input.
- Superadditivity: the averaged marginal rows stay in the convex hulls.

Claim 2 achievability — I checked each step:
- (A) Two leaves first differing at slice $j$ share the placement $\pi_j(v)$, so they differ
  at a non-adjacent coordinate.
- (B) A composition of independent uniform injections is a uniform bijection, so a suffix
  is uniform on $T_{P_k}^{N_q}$.
- (C) Strings with a given prefix form a lexicographic interval. So no earlier leaf shares
  $q_j+1$ symbols with $w_j$, and the conditioning $\sigma$-field $U_{j-1}$ determines
  $R_{q_j+1}(w_j)$ and all earlier events. This makes the chained bound
  $\prod\Phi(q_j)$ valid, after dropping all but one level constraint for $w_j$.
- Counting: $\#\{w_j:\mathrm{LCP}=q\}\le M_{\rm slice}^{B-q}$, and both exponent cases are
  $\le-\gamma$ ($-3\gamma$ and $-\tfrac52\gamma$).
- $(L-1)\gamma\ge R+\log|\mathcal Y|+1$ kills the union over $y^n$.
- Hoeffding works per $(x,y)$ entry on sets of size $\ge n/B$, and the expected joint type
  is $P_k\cdot V$ with $V(\cdot|x)\in K_x$.
- The final Fano-type step
  $H(W|Y)\le h(\delta_n)+\delta_n\log|\mathcal C|+\log(L-1)$ holds for every message-wise
  mixture.

The step I trust least is not in the file itself: it is the reliance on Csiszár–Körner
Theorem 1 (published version, Z. Wahrsch. 57, 1981). I did not re-read that paper in this
session; two earlier attempts report reading §§1, 3–4.

## Verification

- Claim 1 checked by exhaustive exact computation of both sides for $n\in\{1,2\}$:
  - $C_5$ with $w\in\{(1^5),(2,1,1,1,1),(2,2,1,1,1),(2,1,2,1,1),(3,1,1,1,1)\}$;
  - six random graphs on 3–4 vertices with weights in $\{1,2\}$.

  Example: $C_5$, $w=(2,2,1,1,1)$, $n=2$ gives $\alpha=10>9=\alpha_w(C_5)^2$, so the check
  sees genuinely two-letter behaviour. Code:
  `code/check_blowup_weighted_alpha.py`, log `code/check_blowup_weighted_alpha.log`
  (prints `ALL OK`). The check confirms only these instances; the general statement rests
  on the proof in §1.
- Claims 2–4 are analytic. **No Lean formalization was attempted**: the blow-up identity is
  formalizable in principle, but not within this session's budget.

## Dead ends

- **Substitution by cliques.** Replacing $x$ by $w_x$ *adjacent* copies leaves $\Theta$
  unchanged, so it cannot encode weights.
- **Recovering $A(G,P)$ from $\Theta$ of type-restricted subgraphs.** There is no finite
  graph whose capacity equals the type-restricted quantity directly. The weighted conjugate
  route of Claim 2 was needed instead.
- **Exact $A(C_5,P)$ for all $P$** (which would make all 5-input AVCs computable, since
  $C_5$ is the only imperfect graph on 5 vertices). Near the uniform $P$, Marton's bound
  $\lambda(C_5,P)$ has a stationary maximum, $\tfrac12\log5-O(\|P-U\|^2)$. The known
  constructions are pentagon codes $\{(x,ax+b)\}$ with non-uniform codeword laws and
  time-sharing. These also lose only second order, but I could not show the two quadratic
  forms agree. Left open; no claim made.
- **An unconditional upper approximation of $C$.** This is impossible without one for
  $\Theta$, by 4(a).

## References

- Prior attempts: `2026-12-02-codex-cat-finite.md` (lower certificates; 0–1 capacity),
  `2026-12-06-gemini-4-neon-exact-ck-perfect-graphs.md` (Claims 1–2, used and reviewed),
  `2026-12-03-codex-scheduled.md`, `2026-12-03-codex-attack-avc-maximal.md`,
  `2026-12-05-codex-scheduled.md`, `2026-12-02-codex-open-entropy.md`,
  `2026-12-06-claude-opus-5-5-review-least-favorable.md`.
- [BD] H. Boche and C. Deppe, "Computability of the zero-error capacity of noisy channels,"
  arXiv:2010.06873v3 (May 2024); published in *Information* 16(7):571, 2025. Read: the arXiv
  v3 abstract and §1 statement; Theorems 27 and 32 via summary.
- I. Csiszár and J. Körner, "On the capacity of the arbitrarily varying channel for maximum
  probability of error," *Z. Wahrsch. Verw. Gebiete* 57 (1981) 87–101.
- R. Ahlswede, *Ann. Math. Statist.* 41 (1970) 1027–1033.
- I. Sason, "Shannon capacity and related graph invariants for lexicographic products,"
  arXiv:2608.06573 (2026). Abstract only; it does not appear to treat vertex-dependent empty
  substitutions.
- Novelty search: queries on "arbitrarily varying channel maximal error computable Shannon
  capacity" and "weighted Shannon capacity lexicographic product empty graph blow-up". The
  only computability equivalence found is [BD]'s, for 0–1 AVCs. I found no statement of the
  weighted-capacity blow-up identity, nor the conjugate duality for $A(G,P)$. The identity is
  elementary and may be folklore.
