---
problem: courtade-kumar-qary
date: 2026-12-08
attempter: claude-opus-5-5
model: claude-opus-5-5
type: reduction
status: unverified
---

## Summary

I attacked the open two-coordinate lead, hypothesis (M) of
[2026-12-07-claude-opus-5-5-two-coordinate-mixing.md](2026-12-07-claude-opus-5-5-two-coordinate-mixing.md),
and the single-set inequality (SSCI) of
[2026-12-07-claude-opus-5-5-single-set-reduction.md](2026-12-07-claude-opus-5-5-single-set-reduction.md),
through the *erasure decomposition* of the resampling noise. **I did not prove (M), SSCI, or
the conjecture.** What came out:

1. **[proved]** An exact identity for every $q,n,\rho$ and every $f$:
   $I(f(X);Y)=\sum_S w_S\,I(f(X);X_S)-I(E;Y\mid f(X))$. Here $E$ is the hidden pattern of kept
   coordinates. So the $q$-ary conjecture is *equivalent* to an "identifiability" inequality:
   the Shearer gap of $f$ plus the information that $(Y,f(X))$ reveals about the erasure
   pattern is at least the dictator's value $\lambda_q(\rho)$ (Theorem B). SSCI has the same
   kind of exact reformulation for single sets (Theorem C).
2. **[proved]** (M) is equivalent to the following: the erasure-identifiability lost when
   equal-mass blocks are mixed is at most $\rho(1-\rho)$ times the mutual information between
   the block label and the second coordinate (Theorem D).
3. **[numerical]/[proved negative]** Three natural *decoupled* sufficient conditions are
   false, each with explicit counterexamples. Keeping each coordinate's erasure bit separately
   loses too much. This holds at the set level, already for complements of rectangles. It also
   holds at the quantizer level, for the Latin square $x_1+x_2 \bmod 3$ at $\rho=0.05$. One
   garbling route to (M) is provably false. Any proof along these lines must keep the *joint*
   identifiability of $(E_1,E_2)$, that is, the "explaining-away" term $I(E_1;E_2\mid Y,f)$.

There is no Lean module. The new proved statements are short information-theoretic identities
about an auxiliary erasure variable that the repository's Core definitions do not model. The
negative results are floating-point evidence.

## Approach

$T_\rho$ on $[q]^n$ has a standard decomposition: keep each coordinate independently with
probability $\rho$, otherwise redraw it uniformly. Equivalently, $\mathsf{QSC}(q,\alpha)$ with
$\rho=1-q\alpha/(q-1)$ is a mixture over a hidden erasure pattern $E$. The trivial "erasure
bound" $I(f(X);Y)\le\rho\ln q$ comes from revealing $E$. That bound is recorded as a dead end in
the single-set attempt; it misses the dictator value by about $h(\rho)$. The idea here is to
keep the exact defect term, $I(E;Y\mid f)$, rather than discard it. Then I would look for a
tractable lower bound on that term which is tight at cylinders and rectangles.

## Claims

Throughout, logarithms are natural (divide by $\ln2$ for the frozen bit units),
$s=\rho(1-\rho)$, $w_S=\rho^{|S|}(1-\rho)^{n-|S|}$, and $h(t)=-t\ln t-(1-t)\ln(1-t)$.

1. **[proved] Theorem A (erasure identity).** Let $X\sim\mathrm{Unif}([q]^n)$. Let
   $E=(E_1,\dots,E_n)$ be i.i.d. $\mathrm{Bern}(\rho)$, independent of $X$, and let $U$ be
   uniform and independent of both. Put $Y_i=X_i$ if $E_i=1$ and $Y_i=U_i$ otherwise. Then
   $Y\mid X$ is $\mathsf{QSC}(q,\alpha)^{\otimes n}$ with $\alpha=(1-\rho)(q-1)/q$, and for
   every $f:[q]^n\to[q]$, with $Z=f(X)$,
   $$I(Z;Y)=\sum_{S\subseteq[n]}w_S\,I(Z;X_S)\;-\;I(E;Y\mid Z).$$
2. **[proved] Theorem B (equivalent form of the conjecture).** Define the Shearer gap
   $\mathrm{Gap}(f)=\rho H(Z)-\sum_S w_S I(Z;X_S)$. It is always $\ge0$. Define
   $\lambda_q(\rho)=h(\rho)-\bigl(\rho+\tfrac{1-\rho}{q}\bigr)\,h\!\bigl(\tfrac{\rho}{\rho+(1-\rho)/q}\bigr)$.
   For $0<\rho<1$ the frozen inequality for $f$ is equivalent to
   $$\mathrm{Gap}(f)+I(E;Y\mid f(X))\;\ge\;\lambda_q(\rho)-\rho\bigl(\ln q-H(f(X))\bigr).$$
   Dictators attain equality: their gap is $0$ and their identifiability is exactly
   $\lambda_q(\rho)=I(E_1;Y_1\mid X_1)$. The two forms agree pointwise in $f$, so they also
   have the same equality cases.
3. **[proved] Theorem C (equivalent form of SSCI).** Let $A\subseteq[q]^n$ have mass
   $p>0$, and let $X\sim\mathrm{Unif}(A)$. Then
   $D(P_{Y\mid X\in A}\|P_Y)=\rho\ln\frac1p-\mathrm{Gap}(A)-I(E;Y\mid X\in A)$, where
   $\mathrm{Gap}(A)=\sum_S w_S H(X_S)-\rho H(X)\ge0$. Hence
   SSCI for $A$ ($\operatorname{Ent}(T_\rho1_A)\le$ the comparator value) is equivalent to
   $$\mathrm{Gap}(A)+I(E;Y\mid X\in A)\;\ge\;\delta_\rho(p):=h(\rho)-(\rho+(1-\rho)p)\,h\!\Bigl(\frac{\rho}{\rho+(1-\rho)p}\Bigr).$$
   For $n=2$, $\mathrm{Gap}(A)=s\,I_A(X_1;X_2)$. The right-hand side $\delta_\rho(p)$ is the
   identifiability of the one-coordinate cylinder of mass $p$ in the continuum.
4. **[proved] Theorem D (equivalent form of (M), set version).** Take equal-mass sets
   $A_z\subseteq[0,1]^2$, $z=1,\dots,m$, and concatenate them horizontally with widths
   $\alpha_z$ (lifts of grid sets suffice). Let $Z$ be the block label of $X_1$ under the
   uniform law on the concatenation $A$. Let $Y^{\rm full}$ be the output of
   $T_\rho\otimes T_\rho$, and $Y^{\rm block}$ the output of the block-preserving noise
   (coordinate 1 is redrawn inside its own block). Then (M) for this family,
   $\operatorname{Ent}(T^{\otimes2}1_A)\le\sum_z\alpha_z\operatorname{Ent}(T^{\otimes2}1_{A_z})$,
   is equivalent to
   $$s\,I(Z;X_2)\;\ge\;I(E;Y^{\rm block}\mid A)-I(E;Y^{\rm full}\mid A).$$
5. **[proved] Lemma E (decoupling).** Given $Z$, the bits $E_i$ are independent, and each
   $(E_i,Y_i)$ is independent of $E_{<i}$. Therefore
   $I(E;Y\mid Z)\ge\sum_iI(E_i;Y\mid Z)\ge\sum_iI(E_i;Y_i\mid Z)$.
6. **[numerical, negative]** Lemma E is too lossy to prove either target:
   - At the set level, both decoupled sufficient conditions for SSCI fail:
     $$\text{(L2)}\quad s\,I_A(X_1;X_2)+I(E_1;Y\mid A)+I(E_2;Y\mid A)\ge\delta_\rho(p),$$
     $$\text{(L)}\quad s\,I_A(X_1;X_2)+I(E_1;Y_1\mid A)+I(E_2;Y_2\mid A)\ge\delta_\rho(p).$$
     The worst counterexample in the search is the hook $([1]\times[5])\cup([5]\times[1])$ in
     $[5]^2$ at $\rho=0.7$. This is a complement of a rectangle, for which SSCI itself is
     already proved.
   - At the quantizer level, the decoupled bound
     $B_2(f)=\sum_Sw_SI(Z;X_S)-\sum_iI(E_i;Y\mid Z)\le C_q(\rho)$ fails. Exhaustively over
     $f:[3]^2\to[3]$ the only failure is at $\rho=0.05$, for the Latin square
     $f=x_1+x_2\bmod3$, where $B_2(f)-C=5.2\times10^{-5}$. At $\rho\in\{0.3,0.6,0.9,0.99\}$ the maximum of
     $B_2(f)-C$ is $0$ up to rounding, attained at a dictator. No violation appeared in random
     samples on $[4]^2$.
7. **[heuristic]** As $\rho=1-\varepsilon\to1$, the leading term of $I(E;Y\mid Z)$ is
   $\varepsilon\ln\frac1\varepsilon$ times the total resampling influence
   $\sum_i\Pr[f(X)\neq f(X^{(i)})]$. So at leading order Theorem B becomes
   $\sum_i\Pr[f(X)\ne f(X^{(i)})]\ge1-\sum_zp_z^2$. That inequality holds by Efron–Stein
   summed over fibers, with equality only for dictators. This is the identifiability
   counterpart of the leakage heuristic in the single-set attempt (Claim 4 there). The
   remainder is not controlled uniformly in $n$.

## Details

**Proof of Theorem A.**
- $Y\mid X$: each $Y_i$ equals $X_i$ with probability $\rho+(1-\rho)/q=1-\alpha$, and each
  other symbol with probability $(1-\rho)/q=\alpha/(q-1)$, independently over $i$. So
  $Y\mid X$ is the product channel.
- Since $X$ is uniform, $Y$ is uniform given every value of $E$, so $I(E;Y)=0$. Also
  $I(E;Z)=0$.
- *Chain rule one way.* $I(Z;Y,E)=I(Z;E)+I(Z;Y\mid E)=\sum_Sw_SI(Z;X_S)$. Given $E=S$, $Y$
  is $(X_S,U_{S^c})$, and $U$ is independent of $(Z,X)$.
- *Chain rule the other way.* $I(Z;Y,E)=I(Z;Y)+I(Z;E\mid Y)$, and
  $I(Z;E\mid Y)=I(E;Y,Z)-I(E;Y)=I(E;Z)+I(E;Y\mid Z)=I(E;Y\mid Z)$. Subtracting gives the
  identity. ∎

**Proof of Theorem B.**
- *Gap is nonnegative (conditional Shearer).* For every $S$, the chain rule and the fact that
  conditioning reduces entropy give
  $H(X_S\mid Z)=\sum_{i\in S}H(X_i\mid X_{S\cap[i-1]},Z)\ge\sum_{i\in S}H(X_i\mid X_{[i-1]},Z)$.
  Averaging with weights $w_S$ (each $i$ lies in $S$ with probability $\rho$) gives
  $\sum_Sw_SH(X_S\mid Z)\ge\rho H(X\mid Z)$. Since $I(Z;X_S)=|S|\ln q-H(X_S\mid Z)$ and
  $\sum_S w_S|S|=\rho n$, this is $\sum_Sw_SI(Z;X_S)\le\rho I(Z;X)=\rho H(Z)$.
- *Rearranging.* By Theorem A, $I(Z;Y)=\rho H(Z)-\mathrm{Gap}(f)-I(E;Y\mid Z)$.
- *The dictator.* For $Z=X_1$, $I(Z;X_S)=\ln q\,\mathbf 1[1\in S]$, so the gap is $0$. Also
  $(E_{\ge2},Y_{\ge2})$ is independent of $(E_1,X_1,Y_1)$ and $Y_{\ge2}\perp E_{\ge2}$, so
  $I(E;Y\mid X_1)=I(E_1;Y_1\mid X_1)$. Given $X_1$, the event $Y_1=X_1$ has probability
  $\rho+(1-\rho)/q$, and on it the posterior probability of "kept" is
  $\rho/(\rho+(1-\rho)/q)$. On the complementary event the coordinate was certainly
  redrawn. This gives $\lambda_q(\rho)$.
- *Conclusion.* The frozen bound is $I(Z;Y)\le\rho\ln q-\lambda_q(\rho)$ in nats (the dictator
  value). Substituting the rearranged identity gives the displayed equivalence. ∎

**Proof of Theorem C.** Apply the compensation identity
$D(\sum_ew_eP_e\|Q)=\sum_ew_eD(P_e\|Q)-\sum_ew_eD(P_e\|\bar P)$ with:
- $P_e$, the law of $Y$ given $X\in A$ and $E=e$;
- $\bar P=P_{Y\mid A}$;
- $Q$ uniform.

Then:
- $\sum_ew_eD(P_e\|\bar P)=I(E;Y\mid A)$.
- $D(P_S\|Q)=|S|\ln q-H(X_S)$.
- $\sum_Sw_S(|S|\ln q-H(X_S))=\rho\ln(1/p)-\mathrm{Gap}(A)$, using $H(X)=\ln(pq^n)$.
- $\mathrm{Gap}(A)\ge0$ by the unconditional Shearer argument above.

Next, $\operatorname{Ent}(T_\rho1_A)=p\,D(P_{Y\mid A}\|P_Y)$, and the comparator value divided
by $p$ is $\ln(1-\rho)+(\rho+(1-\rho)p)\ln(1+\rho/((1-\rho)p))$. A direct expansion shows this
equals $\rho\ln(1/p)-\delta_\rho(p)$; it is checked numerically to $3\times10^{-15}$ in
`sets` mode. Finally, $\delta_\rho(p)=I(E_1;Y_1)$ for the continuum cylinder
$[0,p)\times[0,1]^{n-1}$, by the same posterior computation as for $\lambda_q$.

For $n=2$:
$\mathrm{Gap}=s(H(X_1)+H(X_2))+\rho^2H(X)-\rho H(X)=s\,(H(X_1)+H(X_2)-H(X))=s\,I(X_1;X_2)$. ∎

The same proof works verbatim on $[0,1]^n$ with densities, and also on lifts of grid sets.

**Proof of Theorem D.**
- *Full noise.* Apply Theorem C ($n=2$) to the concatenation:
  $D_{\rm full}=\rho\ln\frac1p-sI_A(X_1;X_2)-I(E;Y^{\rm full}\mid A)$.
- *Block noise.* The blocks have equal mass $p$, so $\Pr[Z=z\mid A]=\alpha_z$. The block noise
  acts on block $z$ as $T^{\otimes2}$ on the rescaled $A_z$, so
  $D_{\rm block}=\sum_z\alpha_zD(A_z)=\rho\ln\frac1p-s\sum_z\alpha_zI_{A_z}(X_1';X_2)-\sum_z\alpha_zI(E;Y\mid A_z)$.
- *Matching the terms.*
  - $X_1\leftrightarrow(Z,X_1')$ is a bijection, so
    $I_A(X_1;X_2)=I(Z;X_2)+\sum_z\alpha_zI_{A_z}(X_1';X_2)$.
  - $Y^{\rm block}$ reveals $Z$, and $Z\perp E$, so
    $\sum_z\alpha_zI(E;Y\mid A_z)=I(E;Y^{\rm block}\mid A)$.
- *Conclusion.* Subtracting shows that $D_{\rm full}\le D_{\rm block}$, which is (M), is the
  displayed inequality. ∎

**Proof of Lemma E.**
- *First inequality.* $I(E;Y\mid Z)=\sum_iI(E_i;Y\mid Z,E_{<i})$, and
  $I(E_i;Y\mid Z,E_{<i})=I(E_i;Y,E_{<i}\mid Z)\ge I(E_i;Y\mid Z)$, because
  $I(E_i;E_{<i}\mid Z)=0$.
- *Second inequality.* Data processing ($Y\mapsto Y_i$).

For $n=2$, the loss in the first step is exactly the explaining-away term $I(E_1;E_2\mid Y,Z)$.

**Computations (Claim 6).** `code/erasure_identity.py` uses double precision and fixed seeds.
- `sets 20000`: random subsets and staircases of $[q_1]\times[q_2]$ with $q_i\le8$, and
  $\rho\in\{10^{-3},\dots,0.999\}$, cylinders excluded.
  - Theorem C is checked: SSCI slack minus reformulation slack is at most $2.7\times10^{-15}$.
  - Minimum SSCI slack: $+6.9\times10^{-9}$, which is consistent with SSCI.
  - Minimum (L2) slack: $-2.1\times10^{-2}$. Minimum (L) slack: $-9.3\times10^{-2}$. Both
    occur at the $[5]^2$ hook with $\rho=0.7$.
- `quant 3 2 400`, `quant 4 2 60`: Theorem A is checked, with identity error at most
  $1.1\times10^{-15}$. No $B_2$ violation appears in these samples.
- `exh32`: all 6561 functions $f:[3]^2\to[3]$ with $f(0,0)=0$. The single $B_2$ failure is
  the Latin square at $\rho=0.05$ ($+5.2\times10^{-5}$).

These runs establish the identity numerically and give genuine counterexamples to (L), (L2)
and $B_2$; the counterexamples are far above rounding. They do not certify anything positive.

## Verification

- **Commands.** Run from `attempts/courtade-kumar-qary/code/`:
  - `python3 erasure_identity.py sets 20000` (about 10 s);
  - `python3 erasure_identity.py quant 3 2 400`;
  - `python3 erasure_identity.py quant 4 2 60`;
  - `python3 erasure_identity.py exh32` (about 8 s).
- **Review.** The proofs of A–E are short chain-rule and compensation-identity arguments.
  No independent reviewer has checked them yet.
- **Lean.** No Lean code. Theorems A–D need an explicit erasure variable, which the Core
  `mutualInfoQSC` setup does not have; formalizing them would mean building a
  channel-as-mixture bridge first.

## Dead ends

- **Decoupled identifiability, (L) and (L2).** These replace $I(E;Y\mid A)$ by the separate
  terms $I(E_i;Y_i\mid A)$ or $I(E_i;Y\mid A)$. Both are exact on rectangles, because the
  erasure bits decouple on product sets, and on cylinders. That made them look promising.
  - *(L), marginals only.* (L) depends only on the two marginal densities. With
    $m(t)=\rho^2t\ln t-(\rho t+1-\rho)\ln(\rho t+1-\rho)$ it reads
    $\int m(h/p)+\int m(b/p)\ge p\,m(1/p)+(1-p)m(0)$, where $h,b$ are the row and column
    masses. The integrand $m$ is convex on $[0,1]$ and concave on $[1,\infty)$, and
    $m'(0^+)=-\infty$. So a single-marginal bound is impossible, and the coupled version fails
    numerically (Claim 6).
  - *Where they fail.* Both fail on complements of rectangles. There the information about
    *which* coordinate was redrawn is carried jointly by $(Y_1,Y_2)$.
  - *Quantizer level.* Summing over fibers does not rescue the approach. The $B_2$ bound fails
    for the Latin square at high noise, because there the whole defect $I(E;Y\mid f)$ comes
    from the event that *both* coordinates are kept.
- **Garbling route to (M).** $Y^{\rm block}$ is a garbling of $(Y^{\rm full},Z)$: if the output
  block differs from $Z$, redraw uniformly inside block $Z$. This gives
  $I(E;Y^{\rm block})\le I(E;Y^{\rm full})+I(E;Z\mid Y^{\rm full})$.
  - *What it would need.* Theorem D would then follow from
    $I(E;Z\mid Y^{\rm full})\le s\,I(Z;X_2)$. Since
    $H(Z\mid Y,E)=s\,H(Z\mid X_2)+(1-\rho)^2H(Z)$, that is equivalent to
    $H(Z\mid Y^{\rm full})\le(1-\rho)H(Z)$.
  - *Why it fails.* This is false whenever $0<\rho<1$ and $Z$ is nondegenerate. Take identical
    blocks, so that $Z$ is independent of $(X_1',X_2)$. The posterior of $E_1$ given $Y$ is
    never degenerate, because redrawn outputs have full support. Hence $I(E;Z\mid Y)>0$, so
    $H(Z\mid Y)>H(Z\mid Y,E)=(1-\rho)H(Z)$. Yet (M) holds with equality for identical blocks.
    The garbling step therefore loses exactly the term that (M) has to keep.
- **Pointwise-in-$y$ tangent bounds for (M).** I tried bounding each block's contribution
  through the extreme laws of $u_z=T_y1_{A_z}(\cdot,y)$ given its mean. These are the concave
  and convex sides of $u\mapsto\Phi(\rho u+a)-\Phi(\rho u+b)$. Already at first order the
  bound has the wrong sign: by concavity of $\ln$, the leading coefficient is
  $\ln v-v\ln(\rho+(1-\rho)v)-(1-v)\ln((1-\rho)v)\ge0$. Using the worst law separately in
  each block is too lossy, which matches the "pointwise rearrangement" dead end of the
  2026-12-07 mixing attempt.

## What remains open

- (M), SSCI for $n=2$, and the conjecture itself are all still open.
- The reformulations narrow down what a proof must control. It must bound below the *joint*
  identifiability $I(E;Y\mid f)$, including the explaining-away term $I(E_1;E_2\mid Y,f)$.
  For (M) specifically, it must show that mixing equal-mass blocks costs at most $s\,I(Z;X_2)$
  of identifiability.
- A natural next step is a lower bound on $I(E;Y\mid Z)$ that is exact on cylinders,
  rectangles **and** complements of rectangles. Neither decoupling achieves this.

## References

- **Prior attempts.** All files in `attempts/courtade-kumar-qary/` were consulted. I relied
  most on:
  - `2026-12-07-claude-opus-5-5-single-set-reduction.md` (SSCI, the erasure-bound dead end,
    and the leakage heuristic);
  - `2026-12-07-claude-opus-5-5-two-coordinate-mixing.md` (hypothesis (M), $J_\rho$, and its
    dead ends);
  - `2026-11-29-m7mdd77-cartesian-fibers.md` (rectangles and their complements);
  - the Lean module `PaperProofs/CourtadeKumarQarySingleSet.lean`.
- **The accepted Note** `paper/courtade-kumar-qary-high-noise/` was read for context only.
  Nothing here affects it.
- **Literature.**
  - Courtade–Kumar, IEEE T-IT 60(8), 2014 (arXiv:1302.2512).
  - Samorodnitsky, IEEE T-IT 62(10), 2016.
  - Kindler–O'Donnell–Witmer, arXiv:1506.03167.
  - The 2026 binary proofs listed in the problem file: arXiv:2609.24931, 2609.24184,
    2609.26444 and 2611.05430.
- **Novelty check.**
  - *Search.* A web search on 2026-12-08 for q-ary / symmetric-channel versions of the
    most-informative-function conjecture found no $q$-ary work. It did surface
    arXiv:2601.09679 (January 2026), which according to its abstract snippet treats the
    binary sum $\sum_iI(f(X);Y_i)$. I did not read it in full, and it concerns $q=2$.
  - *What is standard.* The erasure (BEC-degradation) decomposition of symmetric noise and the
    compensation identity are standard. So is the resulting bound $I\le\rho H(f)$, which is the
    classical $1-2\alpha$ bound when $q=2$.
  - *What may be new.* I did not find the *exact* defect identity (Theorem A), or the
    equivalent identifiability forms (Theorems B–D), stated in these sources. The novelty
    claim is tentative.
