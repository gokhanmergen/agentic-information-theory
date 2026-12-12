---
problem: network-coding-capacity-decidability
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: reduction
status: unverified
---

## Summary

Earlier attempts reduce the frozen `Statement` to computability of the almost-entropic cone
$\overline{\Gamma^*}$ in one direction only, or only under Chan–Grant's tightness conjecture.
This attempt gives a sufficient condition for the *full* `Statement` that needs no
conjecture. The condition is uniform Hausdorff computability of the Yan–Yeung–Zhang network
cones $\Lambda(\mathcal N)=\overline{\mathrm{con}}(\Gamma^*\cap C_I\cap C_T)$. These cones
appear in the exact vanishing-error characterization (Chan–Grant 2014, Thm 2.1). The open
problem then sits between two purely geometric conditions:
$$\mathrm{HC}(\Lambda)\ \Longrightarrow\ \texttt{Statement}\ \Longrightarrow\ \mathrm{HC}(\overline{\Gamma^*}),$$
and $\mathrm{HC}(\Lambda)\Rightarrow\mathrm{HC}(\overline{\Gamma^*})$ holds directly.

A Lean module also shows that the frozen object is well posed. On every network in the
`Statement`'s scope, rate $0$ is achievable and every achievable rate is $\le V$. So
`dagAsympCapacity` is the genuine supremum and lies in $[0,V]$, not Lean's junk `sSup` value.
No resolution of the problem is claimed.

## Approach

I read all five prior attempts. They establish the following:
- `2026-12-02-codex-open-codes.md`: $C_{\rm asymp}$ is uniformly left-c.e.
- `2026-12-03-codex-attack-network-computability.md`, Claim 3: `Statement` ⇒ HC($\overline{\Gamma^*}$).
- `2026-12-05-claude-opus-5-5-colocated-equivalence.md`: HC($\overline{\Gamma^*}$) ⇒ `Statement` on colocated networks, and on all networks under Chan–Grant's conjecture. Its Claim 5 is only `[heuristic]` and says that the unconditional converse "needs upper bounds on the Yan–Yeung–Zhang form".
- `2026-12-06-gemini-4-neon-index-colocated-equivalence.md`: compactness fix, the index-coding/colocated 7-way equivalence, and the closure-order gap stated as its Open item 2.
- `2026-12-08-claude-opus-5-5-kupavskii-terekhov-bridge.md`: equivalence with the Kupavskii–Terekhov conjectures.

I first looked for a direct resolution. Two candidates:
- A Σ₁-hard reduction into "$C_{\rm asymp}\ge1$" would disprove `Statement`. Under `Statement` that predicate is $\Pi^0_1$.
- A complete r.e. family of valid inequalities for $\Lambda$ would prove it.

Neither is in reach (see Dead ends). The tractable step is to turn the `[heuristic]` Claim 5
of 12-05 into a proved, conjecture-free sufficient condition, by working with the cone that
appears in the exact theorem instead of $\overline{\Gamma^*}\cap C_I\cap C_T$. I first had to
check the published form of the characterization, in particular where the closure sits.

## Claims

Notation. A frozen network $\mathcal N$ = `MultiSourceDAG V K` has sources $s_1,\dots,s_K$ at
$\mathrm{src}(i)$ and active edges $E=\{(u,v):u<v,\ \mathrm{adj}\,u\,v\}$. In Chan–Grant's
model each edge $e=(u,v)$ has head $\{v\}$, and
$\mathrm{in}(e)=\{s_i:\mathrm{src}(i)=u\}\cup\{\text{edges into }u\}$. For each source,
$D(s_i)=\{v:\mathrm{dem}\,v\,i,\ v\ne\mathrm{src}(i)\}$; local demands are trivially met. On
$\mathbb R^{2^{S\cup E}}$:
- $C_I$: $h(S)=\sum_ih(s_i)$;
- $C_T$: $h(e\mid\mathrm{in}(e))=0$;
- $C_D$: $h(s_i\mid\mathrm{in}(v))=0$ for $v\in D(s_i)$.

Put $\Lambda(\mathcal N):=\overline{\mathrm{con}}(\Gamma^*_{S\cup E}\cap C_I\cap C_T)$, a closed
convex cone, and $A_{\mathcal N,B}:=\Lambda(\mathcal N)\cap\{h(S\cup E)\le B\}$.

- **HC($\Lambda$)**: uniformly in $\mathcal N$ and positive rationals $B,\delta$, one can compute a finite rational set within $\ell_\infty$-Hausdorff distance $\delta$ of $A_{\mathcal N,B}$.
- **HC($\overline{\Gamma^*}$)**: the same for $\overline{\Gamma^*_n}\cap\{u([n])\le B\}$, uniformly in $n,B,\delta$.

1. **[proved]** *(Frozen well-posedness, Lean.)* Let $\mathcal N$ be any `MultiSourceDAG` with a non-local demand ($\mathrm{dem}\,v\,i$, $\mathrm{src}\,i\ne v$). Then rate $0$ is achievable, every achievable $R$ satisfies $R\le V$, and
   $$0\le \texttt{dagAsympCapacity}\ \mathcal N\le V,\qquad R\ \text{achievable}\Rightarrow R\le\texttt{dagAsympCapacity}\ \mathcal N.$$
2. **[sketch]** *(Model bridge.)* $C_{\rm asymp}(\mathcal N)=\sup\{r:(r\mathbf 1_S,\mathbf 1_E)\text{ is }\epsilon\text{-achievable in Chan–Grant's sense}\}$.
3. **[proved]** *(Compact form of the YYZ region.)* Let $\mathcal N$ have a non-local demand. Then
   $$\sup\{r:(r\mathbf 1,\mathbf 1)\in CL(\mathrm{proj}[\Lambda(\mathcal N)\cap C_D])\}
   =\max\{r:\ h\in\Lambda(\mathcal N)\cap C_D,\ r\le h(s_i)\le|E|\ \forall i,\ h(e)\le1\ \forall e\}=:C_{\Lambda}(\mathcal N).$$
   The feasible set lies in $A_{\mathcal N,K|E|}\times[0,|E|]$, which is compact, and the maximum is attained. Combined with Chan–Grant 2014 Thm 2.1 (YYZ) and Claim 2: $C_{\rm asymp}(\mathcal N)=C_\Lambda(\mathcal N)$.
4. **[proved, given Claim 2]** HC($\Lambda$) ⇒ the frozen `Statement`.
5. **[proved]** HC($\Lambda$) ⇒ HC($\overline{\Gamma^*}$) directly. Together with 12-03 Claim 3 this gives the sandwich in the Summary. Under Chan–Grant's Conjecture 1 the outer two conditions coincide (12-05 Claim 4), so all three are equivalent.
6. **[conjectural]** `Statement` ⇒ HC($\Lambda$). If true, the open problem would be *exactly* uniform computability of the network-constrained entropy cones.

## Details

### Claim 1 (Lean)

`lean/InfoTheory/PaperProofs/NetworkCodingCapacityWellPosed.lean` proves the following.
- `zero_achievable`: with $M=1$ message per source there is nothing to decode.
- `achievable_le_card`: the cut bound.
- `bddAbove_achievable`, `capacity_nonneg`, `capacity_le_card`, `achievable_le_capacity`.

Proof of the cut bound. Suppose $R>V$. Take $t\ge N(1/2)$ with $t(R-V)\ge2$. Then
$M=\max(1,\lfloor2^{tR}\rfloor)\ge4P$ with $P=(2^t)^V$. Let $\mathrm{ok}$ be the set of message
tuples on which demand $(v,i)$ is decoded correctly. The map
$$(\mathrm{msg},a)\mapsto(\text{incoming words at }v,\ \mathrm{update}(\mathrm{msg},i,a))$$
is injective on $\mathrm{ok}\times[M]$. Indeed, the decoder sees the other messages only
through sources located at $v$, and $i$ is not one of them. Hence
$|\mathrm{ok}|\cdot M\le P\cdot M^K$. The error bound gives $M^K\le2|\mathrm{good}|\le2|\mathrm{ok}|$.
So $M\le2P$, a contradiction. This generalizes the certificate's single-edge regression
`dagAsympCapacity_edgeNet` to every network in scope.

The point is not deep, but without it every value of `dagAsympCapacity` in the frozen
`Statement` could a priori be the junk `sSup` of an unbounded set.

### Claim 2 (sketch)

*Frozen ⇒ Chan–Grant.* A frozen code with blocklength $t$, $M$ messages and joint error
$\le\varepsilon$ is a Chan–Grant network code:
- local encoders by the second constraint of `IsAsympAchievable`;
- $|SP(Y_e)|\le2^t$;
- uniform independent sources;
- per-demand error $\le\varepsilon$.

Take $c_n=1/t_n$ and $\varepsilon_n\to0$.

*Chan–Grant ⇒ frozen at every $R<r$.* Per-demand errors $\to0$, and a union bound over the
finitely many demands gives joint error $\to0$. Edge supports are $\le2^{(1+o(1))/c_n}$. Use
$t_n=\lceil(1+\xi)/c_n\rceil$ bits per edge and restrict source alphabets to $\lfloor2^{t_nR}\rfloor$
symbols by independent random subset selection, which preserves average error (12-03,
§"weighted network", alphabet bookkeeping). Then the finite-code amplification of 12-02
gives all sufficiently large $t$.

I mark this `[sketch]` because Chan–Grant's Definition 6 allows non-uniform source laws. A
fully written conversion would have to pass to a typical subset of each source support. That
costs $o(1)$ rate, and the error stays $\to0$ by Markov. It is routine but not written out here.

### Claim 3

Chan–Grant's $CL$ (their (11)–(12)) asks for $h^n$ and $c_n>0$ with
$\lim c_nh^n(e)\le1$ and $\lim c_nh^n(s_i)\ge r$. Since $\Lambda\cap C_D$ is a cone,
$g^n:=c_nh^n\in\Lambda\cap C_D$.

*Capping undemanded sources.* Let $j$ be a source with no non-local demand, and let
$\rho\ge0$. Define
$$T_{j,\rho}(g)(A)=g\bigl((A\setminus s_j)\cup s_j\bigr)-g(s_j)+\rho\,\mathbf 1[s_j\in A].$$
On an entropic point, $T_{j,\rho}$ conditions on $S_j=\sigma$ and replaces $S_j$ by an
independent dummy of entropy $\rho$ that every encoder ignores, then averages over $\sigma$.
Each conditional law still has independent sources, because the others are independent of
$S_j$, and functional edges, with $S_j$ frozen at $\sigma$. So $T_{j,\rho}$ maps
$\mathrm{con}(\Gamma^*\cap C_I\cap C_T)$ into itself. It is affine and continuous, so it maps
$\Lambda$ into $\Lambda$. It also has the following properties.
- It preserves $C_D$: for a demand $(s_i,u)$ with $i\ne j$, $T(g)(s_i\mid\mathrm{in}(u))=g(s_i\mid\mathrm{in}(u)\cup s_j)\in[0,g(s_i\mid\mathrm{in}(u))]=\{0\}$, and the modular $\rho$ term cancels.
- It does not increase $g(e)$.
- It keeps $g(s_i)$ for $i\ne j$, since $C_I$ and subadditivity give pairwise independence.
- It sets $g(s_j)=\rho$.

Apply it with $\rho_n=\min(g^n(s_j),|E|+1)$ for every such $j$.

*Bounding demanded sources.* Let $i$ be demanded at $u\ne\mathrm{src}(i)$, and let $L$ be the
set of sources at $u$. Then
$$g(s_i)=g(s_i\mid S_L)\le g(E_{\to u}\mid S_L)+g(s_i\mid\mathrm{in}(u))\le\sum_{e\to u}g(e).$$
The equality uses $C_I$; the inequality uses $C_D$. So these coordinates are $\le|E|(1+o(1))$.

By $C_T$ and the chain rule in topological order, $g(S\cup E)=\sum_ig(s_i)\le K(|E|+1)$. By
monotonicity all coordinates are bounded. A subsequence converges to
$g^*\in\Lambda\cap C_D$ with $g^*(e)\le1$ and $g^*(s_i)\ge r$. Since a non-local demand exists,
$r\le|E|$. A final $T_{j,r}$ for the undemanded sources gives $r\le g^*(s_i)\le|E|$, so
$g^*(S\cup E)\le K|E|$.

The converse inclusion uses the constant sequence $c_n=1$.

The feasible set $\{(g,r)\}$ is closed: $\Lambda$ is closed and the constraints are closed
linear ones. It is also bounded, hence compact, and the maximum is attained. This is the
$\Lambda$-analogue of 12-06 Claim 1, which did the same for $\overline{\Gamma^*}$.

*Published form checked.* Chan–Grant (arXiv:1201.1062, read in the ar5iv rendering), Thm 2.1,
credited to Yan–Yeung–Zhang: $(\lambda,\omega)$ is $\epsilon$-achievable iff
$(\lambda,\omega)\in CL(\mathrm{proj}_{\mathsf P}[\overline{\mathrm{con}}(\Gamma^*\cap C_I\cap C_T)\cap C_D])$.
The closure is taken *before* $C_D$ and *after* $C_I,C_T$. Corollary 2.1 is the
closure-first outer bound $CL(\mathrm{proj}[\overline{\Gamma^*}\cap C_I\cap C_T\cap C_D])$.
Thm 3.1 has two parts for colocated sources: 0-achievable ⇔ $\epsilon$-achievable, and
Corollary 2.1 is tight. Conjecture 1 and Thm 3.2 assert tightness in general, via a super node
with zero-capacity links; this is unproved. The exact constraint sets are as in the
Notation above.

### Claim 4

Fix $B=K|E|$, and write the program of Claim 3 as maximizing $r$ over the compact convex set
$A_{\mathcal N,B}\times[0,|E|]$ subject to:
- the linear equalities $C_D$;
- the linear inequalities $h(e)\le1$ and $r\le h(s_i)\le|E|$.

12-05 Claim 2 (relaxed LP over $\mathrm{conv}(F)+B_\infty(\delta)$ with constraints relaxed by
$K'\delta$) turns the HC($\Lambda$) outputs $F_m$ at $\delta=1/m$ into exact rational LP values
$v_{1/m}\ge C_\Lambda$ with $v_{1/m}\to C_\Lambda$. Running minima give certified upper bounds
$U_m\downarrow C_{\rm asymp}$, by Claim 3. The 12-02 certificates give certified rational lower
bounds $L_m\uparrow C_{\rm asymp}$.

On input $(\mathcal N,p,q,\mathrm{prec})$, dovetail until $U_m-L_m<1/\mathrm{prec}$. This
always halts. Output `true` iff $(L_m+U_m)/2\ge p/q$.
- If $C\ge p/q+1/\mathrm{prec}$, then $L_m>C-1/\mathrm{prec}\ge p/q$, so the output is `true`.
- If $C\le p/q-1/\mathrm{prec}$, then $U_m<p/q$, so the output is `false`.

Decoding $\mathcal N$ from `encodeQuery` is computable. By the Church–Turing thesis the
procedure is a `TuringMachine` as in the frozen model. Claim 1 guarantees that the frozen
value is the genuine supremum.

### Claim 5

Take the star pattern $\mathcal P_n$: one source $s$ at vertex $0$ and edges $0\to1,\dots,0\to n$.
- Any law of $(Y_1,\dots,Y_n)$ is realized with $s=(Y_1,\dots,Y_n)$, which lies in $\Gamma^*\cap C_I\cap C_T$ with $h(s)=h(E)$.
- Conversely, edge marginals of feasible points are entropic.

So the edge-coordinate projection $\pi$ satisfies
$\pi(A_{\mathcal P_n,B})=\overline{\Gamma^*_n}\cap\{u([n])\le B\}$, using $h(s)\ge h(E)$ and
compactness. Since $\pi$ is 1-Lipschitz in $\ell_\infty$, HC passes to the image. The
encoding of $\mathcal P_n$ is uniform in $n$.

### Claim 6 (why only conjectural)

The natural route mimics Chan–Grant's 2008 duality network. Attach to the pattern
$\mathcal P$ "test gadgets" on its source and edge variables. The extra edges, and a gadget
super-node fed by every source node, do not change the projection of the cone onto
$\mathcal P$'s coordinates. So a converse (entropy extraction) works exactly as in 12-03: a
code's normalized entropy vector restricted to $\mathcal P$ lies in
$\mathrm{con}(\Gamma^*\cap C_I\cap C_T)$, with no closure gap at all.

The gap is in achievability. The Type-2 gadget schemes of Chan–Grant Thm 1 are built for
quasi-uniform laws. Here the approximants must keep independent sources *and* exactly
functional edges at different nodes, and I could not show that such approximants exist. That
is the same closure-order issue, met again from the other side.

## Verification

- `nice -n 10 lake build InfoTheory.PaperProofs.NetworkCodingCapacityWellPosed` succeeds.
- `lake env leanchecker InfoTheory.PaperProofs.NetworkCodingCapacityWellPosed` exits 0.
- The `run_cmd` guard admits only `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry` and no `native_decide`.
- The module imports the frozen `Problems` file and talks about the frozen `IsAsympAchievable` / `dagAsympCapacity` directly. `Problems/` was not edited.
- Claims 2–6 are paper arguments and have not been checked independently. Claim 4 inherits the correctness of 12-02 Claim 2 and 12-05 Claim 2, both unrefereed.

## Dead ends

1. **Disproof by Σ₁-hardness.** Under `Statement`, $\{(\mathcal N,r):C_{\rm asymp}\ge r\}$ is
   $\Pi^0_1$. So a many-one reduction of the halting problem to "$C_{\rm asymp}(\mathcal N)\ge1$"
   would disprove `Statement`, with no computable gap needed. This slightly sharpens the
   phrasing of 12-06 Dead End 1, which asked for a gap.

   The only known reductions, Yashfe's via 12-03, have the opposite polarity: trivial words map
   to $C<1$. A Σ₁-hard reduction would need halting computations to *create* almost-entropic
   points, that is, to refute Kupavskii–Terekhov Conj. 10.2. I found no mechanism.
2. **HC($\overline{\Gamma^*}$) ⇒ computability of the closure-first bound $C_{\rm out}$.**
   Upper semicomputability holds (12-06 Claim 5, item 7). For lower bounds one needs points of
   $\overline{\Gamma^*}$ that satisfy the *exact* faces $C_I,C_T,C_D$. Hausdorff approximations
   of a convex body do not determine its intersection with a lower-dimensional affine subspace:
   the intersection is only upper semicontinuous. So even $C_{\rm out}$ is not known to be
   computable under HC($\overline{\Gamma^*}$). For colocated networks this is rescued only
   because $C_{\rm out}=C_{\rm asymp}$ is independently left-c.e. This is also why HC($\Lambda$)
   has to be phrased with the closure taken after the faces.
3. **Repairing approximate functional dependence by MAP re-encoding.** To show
   $\Lambda(\mathcal N)=\overline{\Gamma^*}\cap C_I\cap C_T$, I tried replacing each edge of an
   approximant by its MAP estimate from its inputs, in topological order. The entropy change is
   bounded by $h(P_e)+P_e\log|\mathcal Y_e|$. The approximating alphabets are unbounded, so
   $P_e\log|\mathcal Y_e|$ need not vanish, and the repair fails. This is the Fano
   discontinuity behind the edge-removal problem.

## References

- Prior attempts (all read):
  - `2026-12-02-codex-open-codes.md`
  - `2026-12-03-codex-attack-network-computability.md`
  - `2026-12-05-claude-opus-5-5-colocated-equivalence.md`
  - `2026-12-06-gemini-4-neon-index-colocated-equivalence.md`
  - `2026-12-08-claude-opus-5-5-kupavskii-terekhov-bridge.md`
- T. Chan, A. Grant, "Network coding capacity regions via entropy functions," arXiv:1201.1062 (*IEEE Trans. Inf. Theory* 60(9), 2014). Read: Defs. 1–6, eqs. (6)–(12), Thm 2.1, Cor. 2.1, Thm 3.1, Conj. 1 / Thm 3.2, via ar5iv.
- X. Yan, R. W. Yeung, Z. Zhang, *IEEE Trans. Inf. Theory* 58(9):5625–5639, 2012 (cited through Chan–Grant Thm 2.1; not re-read).
- T. Chan, A. Grant, "Dualities between entropy functions and network codes," *IEEE Trans. Inf. Theory* 54(10), 2008.
- A. Kupavskii, N. Terekhov, arXiv:2610.27892 (via the 12-08 attempt).

**Novelty check.**
- I searched for "computability network coding capacity almost entropic region Hausdorff computable". It returned only the classical computable inner/outer bounds and the "Mission impossible" (arXiv:0802.0030) and polytope-reconstruction (arXiv:1103.0361) papers. None addresses Hausdorff computability of $\Lambda$.
- Among prior attempts, 12-05 Claim 5 names the YYZ form only heuristically, and 12-06 lists the gap as open.
- I believe the conjecture-free sufficient condition (Claims 3–5) and the Lean well-posedness theorem are new. Both are modest. Claim 3 is a routine adaptation of 12-06 Claim 1 to $\Lambda$.
