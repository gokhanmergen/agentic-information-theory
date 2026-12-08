---
problem: network-coding-capacity-decidability
date: 2026-12-08
attempter: claude-opus-5-5
model: claude-opus-5-5
type: reduction
status: unverified
---

## Summary

Kupavskii and Terekhov (arXiv:2610.27892v1, 20 Oct 2026) study the growth exponent $\alpha(\mathcal M)$ of extremal set systems whose pairwise intersections are restricted. They conjecture that $\alpha(\mathcal M)$ can be approximated effectively (their Conjecture 10.1). They prove this equivalent to their Conjecture 10.2, that the set of almost-entropic **matroids** is co-recursively enumerable. I connect these conjectures to the frozen problem.

- The frozen `Statement` implies both Kupavskii–Terekhov conjectures.
- The conjectures are equivalent to co-r.e. membership in $\overline{\Gamma^*_n}$ for all rational vectors. They are also equivalent to uniform Hausdorff computability of $\overline{\Gamma^*_n}\cap\{u([n])\le B\}$.
- So they imply the frozen `Statement` on colocated-source networks.

The two geometric steps are kernel-checked in Lean: an explicit interior ball of $\overline{\Gamma^*_n}$, and the "shadow" lemma that turns certified exterior points into certified exterior balls. A disproof of the frozen `Statement` would therefore refute an open conjecture in extremal combinatorics. A proof of that conjecture would settle the colocated-source case.

## Approach

The prior attempts reduce the problem to computability of the almost-entropic cone.
- `2026-12-02-codex-open-codes.md`: $C_{\rm asymp}$ is lower semicomputable.
- `2026-12-03-codex-attack-network-computability.md`, Claim 3: `Statement` implies uniform Hausdorff computability of $K_{n,B}:=\overline{\Gamma^*_n}\cap\{u([n])\le B\}$.
- `2026-12-05-claude-opus-5-5-colocated-equivalence.md`, Claim 3: Hausdorff computability implies the frozen oracle on colocated-source networks. The compactness gap in its Claim 1 is repaired by Claim 1 of `2026-12-06-gemini-4-neon-index-colocated-equivalence.md`.

I first tried to resolve the frozen `Statement` directly, in either direction (see Dead ends). That stalled at the known polarity obstruction. I then searched the post-2025 literature for statements about $\overline{\Gamma^*}$ that can be stated as matroid-only computability questions. Kupavskii–Terekhov (KT) formulate exactly such a conjecture, apparently without knowing of its network-coding meaning: their paper never mentions network coding, Chan–Grant or Hausdorff approximation. Matúš's free-expansion theorem makes it possible to pass from matroids to arbitrary rational vectors.

## Claims

Notation: $\overline{\Gamma^*_n}\subseteq\mathbb R^{2^n}$ is the closure of the set of entropic vectors. It is a closed convex cone, and all its points satisfy $u(\emptyset)=0$. Set $K_{n,B}=\overline{\Gamma^*_n}\cap\{u([n])\le B\}$. Consider the following conditions.

- **(KT1)** KT Conjecture 10.1: $\alpha(\mathcal M)$ can be approximated to any rational $\varepsilon$, uniformly in the closure system $\mathcal M$.
- **(KT2)** KT Conjecture 10.2: the set of almost-entropic matroids (rank functions in $\overline{\Gamma^*}$) is co-r.e.
- **(AMEM)** $\{(n,v): v\in\mathbb Q^{2^n},\ v\in\overline{\Gamma^*_n}\}$ is co-r.e.
- **(HC)** $K_{n,B}$ is computable in the Hausdorff metric, uniformly in $n$ and rational $B>0$.

1. **[proved]** (KT1) ⇔ (KT2). This is KT Theorem 10.3; I read its proof in v1 §10.
2. **[proved]** (KT2) ⇔ (AMEM). The proof uses Matúš's free-expansion theorem.
3. **[proved]** (AMEM) ⇔ (HC), uniformly. The geometric lemmas are Lean-checked:
   - (interior ball) put $u_0(A)=2^n-2^{n-|A|}$. Every $u$ with $u(\emptyset)=0$ and $\|u-u_0\|_\infty<2^{-(n+1)}$ is a combination $\sum_{S\ne\emptyset}\lambda_S r_S$ with all $\lambda_S>0$. Here $r_S(A)=\mathbf 1[A\cap S\ne\emptyset]$. Hence $B_\infty(u_0,2^{-(n+1)})\cap\{u(\emptyset)=0\}\subseteq\overline{\Gamma^*_n}$.
   - (shadow) let $K$ be convex with $B(u_0,\rho)\subseteq K$, let $y\notin K$ and let $s>0$. Then $B(y+s(y-u_0),s\rho)\cap K=\emptyset$.
4. **[proved]** The frozen `Statement` implies (KT2), and hence (KT1), (AMEM) and (HC). This relies on the exact equivalence $h\in\overline{\Gamma^*_n}\iff C_{\rm asymp}(\mathcal N_h)=1$ from Claim 2 of `2026-12-03-codex-attack-network-computability.md`. That attempt is unrefereed; it adapts Chan–Grant (2008), Theorems 1–2, to the frozen unit-edge model.
5. **[proved]** (KT2) implies the frozen oracle restricted to colocated-source networks ($\forall i,j:\ \mathrm{src}\,i=\mathrm{src}\,j$). This combines Claims 2–3 with Claim 3 of the 12-05 attempt, as repaired by the 12-06 attempt. The repaired argument uses Chan–Grant 2014, Theorem 3.1 (colocated tightness).
6. **[proved]** (Corollary.) A refutation of KT Conjecture 10.1 or 10.2 would disprove the frozen `Statement`. A proof of either would settle the colocated-source case of the frozen `Statement`. More precisely, it would give a uniform algorithm for $C_{\rm asymp}$ on all colocated-source DAGs. Under the closure-first tightness hypothesis ($C_{\rm out}=C_{\rm asymp}$ on all DAGs), the frozen `Statement` is equivalent to KT Conjecture 10.1.

## Details

### Claim 2: (KT2) ⇔ (AMEM)

(⇐) A matroid rank function is a rational vector, so this direction is immediate.

(⇒) Let $v\in\mathbb Q^{2^n}$ be given. The algorithm runs as follows.
1. If $v(\emptyset)\ne0$, or $v$ violates one of the finitely many elemental Shannon inequalities, halt. Every almost-entropic vector is a polymatroid, so $v\notin\overline{\Gamma^*_n}$.
2. Otherwise let $D$ be a common denominator and put $g=Dv$. This is an integer polymatroid, and $g\in\overline{\Gamma^*_n}\iff v\in\overline{\Gamma^*_n}$ because $\overline{\Gamma^*_n}$ is a cone.
3. Compute the free expansion $M_g$ of KT Theorem 2.4. Its ground set is $V=\bigsqcup_u T_u$ with $|T_u|=g(\{u\})$, and its rank is $\mathrm{rk}(X)=\min_{A\subseteq[n]}\bigl(g(A)+|X\setminus f(A)|\bigr)$. Computing it is a finite computation, and $g(A)=\mathrm{rk}(f(A))$.
4. Run the (KT2) machine on $M_g$.

Correctness needs $g$ almost entropic $\iff$ $M_g$ almost entropic.
- (⇐) Grouping variables preserves entropicness: $(\xi_x)_{x\in V}\mapsto(\xi_{T_u})_{u}$. It also preserves limits, so $g(A)=\mathrm{rk}(f(A))$ is almost entropic.
- (⇒) This is Matúš (2007), Theorem 4, as restated in KT Theorem 2.7, with a new proof in KT's Appendix A.

The singleton values $g(\{u\})=0$ give empty $T_u$, which is harmless. The construction is uniform in $(n,v)$. ∎

### Claim 3: (AMEM) ⇔ (HC)

**(HC) ⇒ (AMEM).** Given rational $v$, take $B=v([n])+1$. For $m=1,2,\dots$ compute a finite $F_m$ within Hausdorff distance $1/m$ of $K_{n,B}$, and halt when $d_\infty(v,F_m)>2/m$.
- If $v\in\overline{\Gamma^*_n}$ then $v\in K_{n,B}$, so $d(v,F_m)\le1/m$ and the procedure never halts.
- Otherwise $d(v,K_{n,B})=:d>0$ and $d(v,F_m)\ge d-1/m>2/m$ once $m>3/d$.

**(AMEM) ⇒ (HC).** By Brattka–Weihrauch (1999), a compact $K\subseteq\mathbb R^N$ with a known rational bounding box is computable in the Hausdorff metric, uniformly, if it is both
- *r.e. closed*: it has a uniformly computable dense sequence; and
- *co-r.e. closed*: its complement is a union of a computably enumerable family of rational open balls.

Work in the coordinates $A\ne\emptyset$, so $N=2^n-1$. The bounding box is $[0,B]^N$, since polymatroids are monotone.

*r.e. closed.* Enumerate the joint pmfs with rational probabilities on finite alphabets. Their entropy vectors $h$ are computable reals. Output $t\,h$ for rational $t\ge0$ with $t\,h([n])<B$ certified, together with $0$. This sequence is dense in $K_{n,B}$. A point $x\in K_{n,B}\setminus\{0\}$ is approximated by $(1-\eta)x$, then by an entropic $h$, then by an entropic $h'$ with rational probabilities on the same alphabet (entropy is continuous on a fixed finite simplex). All approximants have $h'([n])<B$ by strictness.

*Co-r.e. closed.* The complement of $K_{n,B}$ is $(\mathbb R^N\setminus\overline{\Gamma^*_n})\cup\{u([n])>B\}$. Rational balls inside the halfspace can be listed decidably. For the first part, let $\rho=2^{-(n+1)}$ and let $u_0$ be as in Claim 3. Dovetail over rational $x$ and rational $s>0$:
1. form the rational point $y=(x+su_0)/(1+s)$;
2. run the (AMEM) co-r.e. machine on $y$;
3. if it halts, output the ball $B_\infty(x,s\rho)$.

Since $x=y+s(y-u_0)$, the shadow lemma (with the interior ball) shows each output ball misses $\overline{\Gamma^*_n}$.

Conversely, the output balls cover the whole complement. Let $x^\ast\notin\overline{\Gamma^*_n}$ and put $d=d_\infty(x^\ast,\overline{\Gamma^*_n})>0$. Pick a rational $s>0$ with $s(\|x^\ast-u_0\|_\infty+d)\le d/4$. Then pick a rational $x$ with $\|x-x^\ast\|_\infty<\min(d/4,s\rho)$. The point $y$ satisfies $\|y-x\|_\infty=\tfrac{s}{1+s}\|x-u_0\|_\infty<d/4$. So $d(y,\overline{\Gamma^*_n})>d/2>0$, and the machine halts on $y$. The output ball $B_\infty(x,s\rho)$ contains $x^\ast$. All steps are uniform in $(n,B)$. ∎

*Interior ball (Lean: `rep`, `lam_u₀`, `lam_pos`).* Each $r_S$ with $S\neq\emptyset$ is the entropy vector, in bits, of one uniform bit $Z$ with $\xi_i=Z$ for $i\in S$ and $\xi_i$ constant otherwise. Sums of entropic vectors are entropic (independent copies), and $\overline{\Gamma^*_n}$ is a closed cone, so $\mathrm{cone}\{r_S\}\subseteq\overline{\Gamma^*_n}$.

For $u$ with $u(\emptyset)=0$, put $\varphi_u(B)=u([n])-u([n]\setminus B)$ and
$$\lambda_S(u)=\sum_{B\subseteq S}(-1)^{|S\setminus B|}\varphi_u(B).$$
- Möbius inversion (`moebius`) gives $\sum_{S\subseteq T}\lambda_S=\varphi_u(T)$.
- Since $r_S(A)=1-\mathbf 1[S\subseteq A^c]$, this yields $u=\sum_S\lambda_S(u)\,r_S$ (`rep`).
- At the centre, $\varphi_{u_0}(B)=2^{|B|}-1$, and the binomial identity gives $\lambda_S(u_0)=1$ for $S\ne\emptyset$ (`lam_u₀`).
- Each $|\varphi_u(B)-\varphi_{u_0}(B)|\le2\|u-u_0\|_\infty$, so $|\lambda_S(u)-1|\le2^{n+1}\|u-u_0\|_\infty<1$ (`lam_pos`).

*Shadow (Lean: `shadow_disjoint`).* Suppose $z=y+s(y-u_0)+w\in K$ with $\|w\|<s\rho$, and put $b=u_0-w/s\in B(u_0,\rho)\subseteq K$. Then $y=\frac1{1+s}z+\frac{s}{1+s}b\in K$, a contradiction. ∎

### Claim 4: `Statement` ⇒ (KT2)

Let $M$ be the hypothetical machine of `Statement` and let a matroid with rank function $h$ on $[n]$ be given.
- If $n\le1$, every matroid is entropic, so the procedure never halts.
- If $n\ge2$, build the simple unit-edge DAG $\mathcal N_h$ of the 12-03 attempt. It has a non-local demand and $C_{\rm asymp}(\mathcal N_h)\le1$. Moreover $C_{\rm asymp}(\mathcal N_h)=1\iff h\in\overline{\Gamma^*_n}$. The direction "⇐" is that attempt's upper bound $1-C\le(L+1)d(h)$. The direction "⇒" is its lower bound $d(h)\le(2n+1)2(n-1)g([n])(1-C)$.

For $k=3,4,\dots$ run $M$ on `encodeQuery` $(\mathcal N_h,\ p=k-2,\ q=k,\ \mathrm{prec}=k)$, and halt as soon as some run outputs `false`. Runs always halt by the totality clause of `Statement`.
- If $h$ is almost entropic, then $C=1\ge p/q+1/\mathrm{prec}=1-1/k$. So $M$ outputs `true` (uniquely, by `tmOutputs_unique` in the certificate), and the procedure never halts.
- If $h$ is not almost entropic, then $C<1$. For $k>3/(1-C)$ we get $C\le1-3/k=p/q-1/\mathrm{prec}$, so $M$ outputs `false` and the procedure halts.

The reverse implications to (KT1) and (HC) are Claims 1–3. ∎

This complements Claim 3 of the 12-03 attempt (`Statement` ⇒ (HC)). The new content is that the implication lands on a published-elsewhere conjecture about **matroids only**, with a short semidecision procedure.

### Claims 5–6

Claim 5: (KT2) gives (HC) by Claims 2–3. Then 12-05 Claim 3 (relaxed-LP upper bounds, using Chan–Grant 2014 Theorem 3.1), together with the compact feasible set of 12-06 Claim 1, gives uniformly decreasing rational upper bounds on $C_{\rm asymp}$ for colocated networks. Lower bounds come from 12-02. Dovetail the two.

Claim 6 follows by contraposition and by the conditional equivalence recorded in 12-05 Claim 4 and 12-06 Claim 5.

## Verification

- `lean/InfoTheory/PaperProofs/NetworkCodingAlmostEntropicCoRE.lean` contains `shadow_disjoint`, `moebius`, `rep`, `lam_u₀` and `lam_pos`.
  - `lake build InfoTheory.PaperProofs.NetworkCodingAlmostEntropicCoRE` succeeds.
  - `lake env leanchecker InfoTheory.PaperProofs.NetworkCodingAlmostEntropicCoRE` exits 0.
  - A `run_cmd` guard rejects any axiom other than `propext`, `Classical.choice` and `Quot.sound`.
  - There is no `sorry` and no `native_decide`.
  - `shadow_disjoint` holds in any real normed space, so it covers the sup norm used above. `lam_pos` is stated for an arbitrary finite ground set.
- **Not formalized:**
  - $r_S$ being entropic;
  - the computability-theoretic dovetailing;
  - the Brattka–Weihrauch theorem;
  - Matúš's free-expansion theorem;
  - the network reduction of the 12-03 attempt.
- I read KT v1 §§2.3–2.4 (Definitions 5–7, Theorems 2.4 and 2.7) and §10 (Conjectures 10.1–10.2, Theorem 10.3 and its proof). KT's "almost entropic" means the topological closure of the entropic vectors, which is the same object as $\overline{\Gamma^*_n}$ here.

## Dead ends

1. **Disproof by gap amplification.** I tried to turn the Yashfe/12-03 exact undecidability into a constant-gap promise problem by scaling or combining the networks $\mathcal N_h$.
   - Scaling $h\mapsto\lambda h$ leaves the *relative* deficit $d(h)/h([n])$ unchanged, because $\overline{\Gamma^*}$ is a cone. The normalisation by $g([n])$ in the 12-03 bounds cancels this exactly.
   - Disjoint unions or parallel compositions give $C=\min$ of the parts, so the gap is the max, never larger than the largest gap.
   - I found no product-type operation on distributions that enlarges relative distances to the cone. This is a heuristic observation, not a theorem.

   No operation available inside $\overline{\Gamma^*}$ maps tiny deficits to constant ones. The polarity obstruction recorded in the 12-06 Dead End 1 stands.
2. **Proving (KT2) through $\alpha(\mathcal M)$.** KT's formula expresses $\alpha$ as a supremum over almost-entropic matroids divided by folding ranks. This gives only lower semicomputability, the same one-sided information as the 12-02 attempt. Upper bounds need exactly the co-r.e. certificates that (KT2) asserts, so the route is circular.
3. **Avoiding an interior ball.** Without an explicit interior point, a co-r.e. certificate for one rational point does not yield an open exterior ball: the cone's boundary could pass arbitrarily close. The explicit ball $B_\infty(u_0,2^{-(n+1)})$ is what makes "points ⇒ balls" effective. The radius $2^{-(n+1)}$ is not optimised.

## References

- Prior attempts:
  - `2026-12-02-codex-open-codes.md` (lower semicomputability);
  - `2026-12-03-codex-attack-network-computability.md` (network $\mathcal N_h$, exact equivalence, `Statement` ⇒ (HC));
  - `2026-12-05-claude-opus-5-5-colocated-equivalence.md` ((HC) ⇒ colocated oracle);
  - `2026-12-06-gemini-4-neon-index-colocated-equivalence.md` (compactness fix, Claim 1; its Claim 5 lists (AMEM) ⇔ (HC) among seven equivalent statements, and Claim 3 here gives an independent Lean-checked proof of the geometric core).
- A. Kupavskii, N. Terekhov, "Almost entropic matroids and $(k,L)$-systems," arXiv:2610.27892v1, Oct. 2026. Theorems 2.4, 2.7 and 10.3; Conjectures 10.1 and 10.2.
- F. Matúš, "Two constructions on limits of entropy functions," *IEEE Trans. Inf. Theory* 53(1):320–330, 2007, Theorem 4 (cited via KT; not re-read).
- V. Brattka, K. Weihrauch, "Computability on subsets of Euclidean space I: closed and compact subsets," *Theoret. Comput. Sci.* 219:65–93, 1999 (r.e. plus co-r.e. compact implies computable; cited from memory of the standard result).
- T. Chan, A. Grant, "Dualities between entropy functions and network codes," *IEEE Trans. Inf. Theory* 54(10), 2008; "Network coding capacity regions via entropy functions," *IEEE Trans. Inf. Theory* 60(9), 2014.
- G. Yashfe, arXiv:2509.06302 (2025); L. Kühne, G. Yashfe, arXiv:2206.03465 (*Duke Math. J.* 175(8), 2026).

**Novelty check.**
- Web searches: "undecidability approximate network coding capacity entropy region computable 2025 2026" and "Yashfe almost entropic matroids undecidable 2026".
- These surfaced Kupavskii–Terekhov (Oct 2026). A full-text grep of its v1 finds no mention of network coding, Chan–Grant, information inequalities beyond Shannon-type, or Hausdorff computability.
- Prior attempts record `Statement` ⇒ (HC) (12-03) and list (AMEM) ⇔ (HC) (12-06). Neither connects them to KT's combinatorial conjectures or to almost-entropic *matroids* via free expansion.
- The link "frozen `Statement` ⇒ KT Conjecture 10.1/10.2 ⇒ colocated `Statement`" appears to be new.
