---
problem: less-noisy-bc-four-receivers
date: 2026-12-01
attempter: claude-opus-5-5
model: claude-opus-5-5
type: reduction
status: unverified
---

## Summary

The problem is not decided here. What this file does:

- It proves two easy reductions. (i) For a less-noisy chain the private-message capacity is the
  multi-letter superposition region, so the Statement is equivalent to the 4-level superposition
  region *tensorizing*. (ii) Using the 3-receiver theorem of Wang–Nair, the support functions of
  $\mathcal C$ and $\mathcal R_{\rm sup}$ agree in every weight direction except the open cone
  $0<\lambda_1<\lambda_2<\lambda_3<\lambda_4$.
- It records exactly where the Wang–Nair converse breaks at $K=4$. It spells out the 4-receiver
  sufficient conditions implied by Wang–Nair's *interleavable* class, which the problem file does
  not mention. It shows that the natural "vector virtual receiver" relaxation of their argument
  gives nothing new.
- A numerical two-letter tensorization test on 300 binary-input chains found no violation.
  The test is one-sided and coarse.
- It flags three catalog errors in the problem file.

## Approach

1. Read Wang–Nair (arXiv:1001.1799, published as Nair–Wang, IEEE T-IT 57(7):4058–4062, 2011) in
   full, to locate where the converse fails for $K=4$.
2. Rewrite the capacity region in multi-letter form, so that a counterexample becomes a
   non-tensorization statement that can be checked by computation.
3. Use the solved 2- and 3-receiver cases to remove weight directions.
4. Run numerics for binary-input channels: (a) the support of $\mathcal R_{\rm sup}$ by exact
   1-D nested upper-concave envelopes, (b) a new outer bound $O(W)$ from Claim 4, and (c) a lower
   bound on the support of $\mathcal R_{\rm sup}(W\otimes W)$ over a finite cloud of input laws on
   $\{0,1\}^2$.

## Claims

Throughout, $W$ is a 4-receiver DM-BC with $Y_1\succeq Y_2\succeq Y_3\succeq Y_4$ (less noisy),
$\mathcal C(W)$ its private-message capacity region, and $\mathcal R_{\rm sup}(W)=:\mathcal S(W)$
the 4-level superposition region of the problem file. $h_A(\lambda)=\sup_{r\in A}\lambda\cdot r$
is the support function, for $\lambda\in\mathbb R^4_{\ge0}$.

1. **[proved]** (Multi-letter form.) For every $K$-receiver less-noisy chain (any $K$),
   $\mathcal C(W)=\overline{\bigcup_n \tfrac1n\mathcal S_K(W^{\otimes n})}$. Hence the Statement holds
   iff $\mathcal S_4(W^{\otimes n}) = n\,\mathcal S_4(W)$ for all $n$ and all finite 4-receiver
   less-noisy chains $W$. Equivalently, $h_{\mathcal S(W^{\otimes n})}(\lambda)=n\,h_{\mathcal S(W)}(\lambda)$
   for all $\lambda$.
2. **[proved]** (Private message sets vs. degraded message sets.) For a less-noisy chain, the
   private-message capacity region equals the capacity region with nested ("degraded") message
   sets, in which receiver $l$ must decode $M_l,\dots,M_K$. Consequently the problem file's bullet
   *"Arbitrary $K$ receivers with degraded message sets … $K$-level superposition coding achieves
   the capacity region (Nair–Wang 2011; El Gamal–Kim 2011)"* cannot be right while the problem is
   open. If the nested-message case were solved for $K=4$, so would this problem be.
3. **[proved]** (Descent-merge reduction.) If $\lambda_l\ge\lambda_{l+1}$ for some $l\in\{1,2,3\}$, or
   $\lambda_m=0$ for some $m$, then $h_{\mathcal C(W)}(\lambda)=h_{\mathcal S(W)}(\lambda)$. The same
   holds if two adjacent receivers are mutually less noisy, for example when their marginals are
   identical. The proof relies on the 3-receiver theorem of Wang–Nair. Hence the Statement
   is equivalent to $h_{\mathcal C}=h_{\mathcal S}$ on the open cone $0<\lambda_1<\lambda_2<\lambda_3<\lambda_4$.
4. **[proved]** (Merged outer bound.) $\mathcal C(W)\subseteq O(W):=\{r\ge0:\ (r_1{+}r_2,r_3,r_4)\in\mathcal S_3(Y_1,Y_3,Y_4),\
   (r_1,r_2{+}r_3,r_4)\in\mathcal S_3(Y_1,Y_2,Y_4),\ (r_1,r_2,r_3{+}r_4)\in\mathcal S_3(Y_1,Y_2,Y_3)\}$.
   Also $\mathcal S(W)\subseteq O(W)$.
5. **[proved]** (Explicit 4-receiver cases of Wang–Nair's interleavable class. These are
   corollaries of their Theorem 2; a self-contained converse is given below.) $\mathcal C(W)=\mathcal S(W)$
   whenever there is a channel $x\mapsto(Z_2,Z_3,Z_4)$, with any coupling, such that
   $(Z_l,\dots,Z_4)\succeq Y_l$ for $l=2,3,4$ and $Y_l\succeq(Z_{l+1},\dots,Z_4)$ for $l=1,2,3$.
   In particular this holds in each of these cases:
   (a) $Y_3$ is stochastically degraded w.r.t. $Y_2$;
   (b) $Y_3$ is degraded w.r.t. $Y_1$;
   (c) $Y_4$ is degraded w.r.t. $Y_2$;
   (d) some coupling of $(Y_2,Y_3)$ given $X$ has $Y_1\succeq(Y_2,Y_3)$;
   (e) some coupling has $Y_1\succeq(Y_2,Y_3,Y_4)$ and $Y_2\succeq(Y_3,Y_4)$.
6. **[proved]** (No gain from vector receivers.) The condition in Claim 5 is *equivalent* to
   Wang–Nair interleavability for $K=4$, so this relaxation of their auxiliary choice adds no new
   channels. Details are under Dead ends.
7. **[heuristic / numerical-evidence]** The test covered 300 random binary-input, ternary-output
   less-noisy chains whose middle pair $(Y_2,Y_3)$ is *not* stochastically degraded (4 random
   strictly increasing $\lambda$ each), and 2 hand-picked BEC/BEC/BSC/BSC chains (5 fixed
   increasing $\lambda$ each). On all of them the finite-cloud lower bound on
   $h_{\mathcal S(W\otimes W)}(\lambda)$ never exceeded $2h_{\mathcal S(W)}(\lambda)$. The largest
   difference over the random chains was $+1.7\cdot10^{-16}$ (float round-off), and $+3.8\cdot10^{-8}$ on one hand-picked case, which is
   within the 1-D grid error of $h_{\mathcal S(W)}$. The test is one-sided: in some cases the
   cloud lower bound falls short of $2h$ by as much as $1.6\cdot10^{-2}$, so violations smaller
   than that would be missed. **This is not evidence of tensorization at any useful precision.**

## Details

### Claim 1
*Converse.* Take a code with joint error $P_e^{(n)}\to0$. By Fano,
$nR_l\le I(M_l;Y_l^n)+n\epsilon_n\le I(M_l;Y_l^n\mid M_{l+1}^K)+n\epsilon_n$, because the messages
are independent. Set $U_l:=(M_l,\dots,M_K)$ for $2\le l\le K$. Then
$U_K\to\cdots\to U_2\to X^n$ (each is a function of the next, and $X^n=f(M_1,U_2)$), and
$I(M_1;Y_1^n|U_2)\le I(X^n;Y_1^n|U_2)$. So
$(R_l-\epsilon_n)_l\in\frac1n\mathcal S_K(W^{\otimes n})$, where the nested-conditioning form of
the problem file is obtained with $U_4'=M_4$, $U_3'=M_3$, $U_2'=M_2$.

*Achievability.* (i) Less-noisiness tensorizes. If $Y_s\succeq Y_t$ and $U\to X^n\to(Y_s^n,Y_t^n)$,
then by telescoping, with $A_r=(Y_s^{r-1},Y_{t,r+1}^n)$,
$I(U;Y_s^n)-I(U;Y_t^n)=\sum_r[I(U;Y_{s,r}|A_r)-I(U;Y_{t,r}|A_r)]\ge0$, since
$(U,A_r)\to X_r\to(Y_{s,r},Y_{t,r})$ and less-noisiness applies conditionally on each $A_r=a$.
Less-noisiness is also transitive. So $W^{\otimes n}$ is again a less-noisy chain.
(ii) On any less-noisy chain, superposition coding with successive decoding achieves $\mathcal S_K$.
Receiver $j$ decodes the cloud $U_m$, $m>j$, at rate $R_m\le I(U_m;Y_m|U_{m+1})\le I(U_m;Y_j|U_{m+1})$
(less-noisiness conditional on $U_{m+1}$). Applied to the super-letter channel $W^{\otimes n}$,
this gives $\frac1n\mathcal S_K(W^{\otimes n})\subseteq\mathcal C(W)$.

*Equivalence.* "If": if $\mathcal S(W^{\otimes n})=n\mathcal S(W)$ for all $n$, then $\mathcal C=\mathcal S$.
"Only if": $W^{\otimes n}$ is itself a finite 4-receiver less-noisy chain, and
$\mathcal C(W^{\otimes n})=n\,\mathcal C(W)$ operationally (block lengths that are multiples of $n$,
then closure). So the Statement gives $\mathcal S(W^{\otimes n})=\mathcal C(W^{\otimes n})=n\mathcal C(W)=n\mathcal S(W)$.
Both regions are closed, convex and downward-closed in $\mathbb R^4_{\ge0}$, so equality of the
regions is equivalent to equality of their support functions on $\lambda\ge0$. ∎

### Claim 2
Write $\mathcal C_{\rm DMS}$ for the nested-message region. Any DMS code is a private code, so
$\mathcal C_{\rm DMS}\subseteq\mathcal C$. The DMS converse gives the same bound
$nR_l\le I(M_l;Y_l^n|M_{l+1}^K)+n\epsilon_n$. The achievability in Claim 1 already has receiver
$l$ decode $M_{l+1},\dots,M_K$, so it is a DMS scheme. Hence
$\mathcal C=\mathcal C_{\rm DMS}=\overline{\bigcup_n\frac1n\mathcal S(W^{\otimes n})}$. ∎

The problem file gives no specific theorem for its DMS bullet. Wang–Nair (arXiv:1001.1799)
prove only $K=3$ and the interleavable class. A likely origin is a conflation with *degraded*
$K$-receiver channels (Bergmans/Gallager), or with 2-receiver results that include a common
message.

### Claim 3
By Claim 1, $h_{\mathcal C}(\lambda)=\sup_n\frac1n\sup\sum_l\lambda_l I(U_l;Y_l^n|U_{l+1})$, where the
inner supremum is over nested chains $U_4\to U_3\to U_2\to U_1:=X^n$ and $U_5:=\emptyset$.
Fix such a chain and suppose $\lambda_l\ge\lambda_{l+1}$. Conditional on $U_{l+2}=u$, the variable
$U_{l+1}$ satisfies $U_{l+1}\to X^n\to Y^n$, so the $n$-letter less-noisy property from Claim 1(i)
gives $I(U_{l+1};Y_{l+1}^n|U_{l+2})\le I(U_{l+1};Y_l^n|U_{l+2})$. The chain rule along the Markov
chain gives $I(U_l;Y_l^n|U_{l+2})=I(U_{l+1};Y_l^n|U_{l+2})+I(U_l;Y_l^n|U_{l+1})$. Therefore
$$\lambda_lI(U_l;Y_l^n|U_{l+1})+\lambda_{l+1}I(U_{l+1};Y_{l+1}^n|U_{l+2})\le\lambda_l I(U_l;Y_l^n|U_{l+2}).$$
The right-hand side, together with the other two terms, is a 3-level superposition weighted sum
for the 3-receiver less-noisy chain $W^{\otimes n}$ with receiver $l{+}1$ deleted. Transitivity
makes this a chain. By Wang–Nair's Theorem 1 combined with Claim 1 for $K=3$,
$\mathcal S_3(\cdot^{\otimes n})\subseteq n\,\mathcal S_3(\cdot)$, so the sum is at most
$n\,h_{\mathcal S_3(W_{-(l+1)})}(\lambda_{-(l+1)})$.

Finally, $\mathcal S_3(W_{-(l+1)})$ embeds into $\mathcal S_4(W)$ with $R_{l+1}=0$. To delete
receiver 2 set $U_2:=U_3$; to delete receiver 3 set $U_3:=U_4$; to delete receiver 4 set
$U_4:=\emptyset$. This proves $h_{\mathcal C}\le h_{\mathcal S}$, and $\ge$ is achievability.

For $\lambda_m=0$, drop term $m$. Then
$I(U_{m-1};Y_{m-1}|U_m)\le I(U_{m-1};Y_{m-1}|U_{m+1})$, and for $m=1$,
$I(U_2;Y_2|U_3)\le I(X;Y_2|U_3)$, so the rest is again a 3-receiver superposition sum. If $Y_l$ and
$Y_{l+1}$ are mutually less noisy, the merge inequality holds whichever of $\lambda_l$ and
$\lambda_{l+1}$ is larger: put the merged rate on the receiver with the larger weight. ∎

A remark on Wang–Nair's Remark 2: their example of a non-interleavable channel has
$Y_1\approx Y_2\approx Z_1$ and $Y_3\approx Y_4\approx Z_2$. With exact equalities that channel is
already solved by Claim 3, because adjacent receivers are mutually less noisy. Only perturbations
of it are candidates.

### Claim 4
$(r_1{+}r_2,r_3,r_4)$: in the $n$-letter expression, use the conditional $n$-letter less-noisy
inequality $I(M_2;Y_2^n|M_3^4)\le I(M_2;Y_1^n|M_3^4)$, then the chain rule. This puts
$(r_1+r_2,r_3,r_4)$ in $\frac1n\mathcal S_3(W^{\otimes n}_{1,3,4})\subseteq\mathcal S_3(W_{1,3,4})$
by Wang–Nair. The other two merges are the same argument. $\mathcal S\subseteq O$ follows from
the same inequalities in single-letter form. ∎

### Claim 5 (self-contained converse)
Let $T_l:=(Z_l,\dots,Z_4)$ for $l=2,3,4$, and $T_5:=\emptyset$. Since capacity depends only on the
marginals, couple the $Z$'s with the $Y$'s through $X$ in any way. Wang–Nair Lemma 1 holds
verbatim when either receiver is a vector: their proof flips one coordinate at a time, and only
uses the Markov chain $(M,\text{other coordinates})\to X_r\to(Y_{s,r},Y_{t,r})$ and conditional
less-noisiness. It states:

- Part 1: if $Y_s\succeq Y_t$ then $I(Y_s^{i-1};Y_{t,i}|M)\ge I(Y_t^{i-1};Y_{t,i}|M)$.
- Part 2: if $Y_s\succeq Y_t$ then $I(Y_s^{i-1};Y_{s,i}|M)\ge I(Y_t^{i-1};Y_{s,i}|M)$.

Set $U_{l,i}=(M_l^4,T_l^{i-1})$ for $l=2,3,4$. These are nested ($U_{l+1,i}$ is a function of
$U_{l,i}$).

For $2\le l\le 3$:
$$I(M_l;Y_{l,i}|M_{l+1}^4,Y_l^{i-1})=I(M_l;Y_{l,i}|M_{l+1}^4)+I(Y_l^{i-1};Y_{l,i}|M_l^4)-I(Y_l^{i-1};Y_{l,i}|M_{l+1}^4).$$
Bound the middle term above by $I(T_l^{i-1};Y_{l,i}|M_l^4)$ (Part 1, using $T_l\succeq Y_l$). Bound
the last term below by $I(T_{l+1}^{i-1};Y_{l,i}|M_{l+1}^4)$ (Part 2, using $Y_l\succeq T_{l+1}$).
The result is $I(U_{l,i};Y_{l,i})-I(U_{l+1,i};Y_{l,i})=I(U_{l,i};Y_{l,i}|U_{l+1,i})$.

For $l=4$, Part 1 alone gives the bound. For $l=1$:
$I(M_1;Y_{1,i}|M_2^4,Y_1^{i-1})\le I(X_i;Y_{1,i}|M_2^4)-I(Y_1^{i-1};Y_{1,i}|M_2^4)\le I(X_i;Y_{1,i}|U_{2,i})$
(Part 2 with $Y_1\succeq T_2$).

Time-sharing finishes the converse, and achievability is Claim 1(ii).

The listed cases come from these choices of $(T_2,T_3,T_4)$:
(a) $(Y_2,Y_3,Y_3)$ with $Y_3$ degraded from $Y_2$, so $T_2\equiv Y_2$;
(b) $(Y_1,Y_3,Y_3)$ with $Y_3$ degraded from $Y_1$;
(c) $(Y_2,Y_2,Y_4)$ with $Y_4$ degraded from $Y_2$;
(d) $T_2=(Y_2,Y_3)$, $T_3=T_4=Y_3$;
(e) $T_l=(Y_l,\dots,Y_4)$.
In cases (a)–(c), $T_2,T_3,T_4$ are given as single channels that form a degraded chain; this
is Wang–Nair's interleavable form with $V_{l-1}=T_l$. Each case was checked against all six
conditions. ∎

### Where exactly Wang–Nair's converse fails at $K=4$
Their auxiliaries are $U_{l,i}=(M_l^K,V_{l-1}^{i-1})$, the past of one virtual receiver per level.
At level $l$ the term $-I(Y_l^{i-1};Y_{l,i}|M_{l+1}^K)$ must be replaced by the *smaller*
$-I(V_l^{i-1};Y_{l,i}|M_{l+1}^K)$, which needs $Y_l\succeq V_l$. The term
$I(Y_l^{i-1};Y_{l,i}|M_l^K)$ must be replaced by the *larger* $I(V_{l-1}^{i-1};Y_{l,i}|M_l^K)$,
which needs $V_{l-1}\succeq Y_l$. Then the two pasts must recombine into
$I(U_l;Y_l|U_{l+1})$, which needs $V_l^{i-1}\to(M,V_{l-1}^{i-1})\to Y_{l,i}$, i.e. degradedness.

With $K=4$ and the obvious choice $V_\cdot=Y_2$ throughout, level 3 leaves the nonnegative defect
$D_i=I(Y_2^{i-1};Y_{3,i}|M_4)-I(Y_3^{i-1};Y_{3,i}|M_4)\ge 0$, which has the wrong sign. With
$V_\cdot=Y_3$ throughout, level 1 leaves $I(Y_2^{i-1},Y_3^{i-1};Y_{1,i}|M_2^4)-I(Y_1^{i-1};Y_{1,i}|M_2^4)$,
which can be positive unless (d) holds. The problem file attributes the obstruction to
Csiszár-sum cross-terms. That is inaccurate: Wang–Nair explicitly *avoid* the Csiszár sum lemma.

### Claim 7: numerics (binary input)
The support of $\mathcal S_4$ is computed by the nested-envelope formula. With $I_j(p)=I(X;Y_j)$:
$f_1=\lambda_1I_1-\lambda_2I_2$, $g_1=\mathrm{C}[f_1]$, $g_2=\mathrm{C}[g_1+\lambda_2I_2-\lambda_3I_3]$,
$g_3=\mathrm{C}[g_2+\lambda_3I_3-\lambda_4I_4]$, and $h=\max_p(g_3+\lambda_4I_4)$, where
$\mathrm{C}$ is the upper concave envelope. Grid envelopes are achievable values, hence lower
bounds. Less-noisiness is checked through van Dijk's criterion ($I_s-I_t$ concave in $p$) by
second differences on a grid of 20001 points. Degradedness is checked by an LP.

Code is in `code/`:
- `ln4_core.py`: mutual information, envelopes, the less-noisy check, the degradedness LP.
- `merged_outer.py`: the bound $O(W)$ against $h_{\mathcal S}$.
- `two_letter_test.py`: hand-picked chains on a cloud of 5379 laws on $\{0,1\}^2$, made of
  61×61 product laws and the simplex grid of step 1/20.
- `random_search.py 300`: seed 0, Dirichlet(0.6) rows for the 2×3 channels, chains sorted by
  capacity and filtered by the less-noisy test and by middle-pair LP residual $>10^{-3}$, with a
  51×51 + step-1/16 cloud.

Results (all numbers in bits):
- `random_search.py 300` produced 0 flags (300 accepted chains out of 4955 tries, 1200 weight vectors in all).
  The largest $h_2^{\rm lower}-2h_1$ was $+1.7\cdot10^{-16}$, which is float round-off.
- For the hand-picked chains A = (BEC .25, BEC .3, BSC .1, BSC .12) and A′ = (BEC .3, BEC .34,
  BSC .1, BSC .105), the differences ranged from $+3.8\cdot10^{-8}$ (grid noise) down to
  $-1.6\cdot10^{-2}$ (cloud too coarse).
- Middle pairs are not degraded. For A, the LP residual of BEC(.3)→BSC(.1) is 0.05; BEC(.3) is
  still less noisy than BSC(.1) because $.3\le4(.1)(.9)$.

## Verification

- Wang–Nair arXiv:1001.1799v2 was read in full: Lemma 1, Theorems 1–2, Remark 2. Claims 1–6 were
  derived by hand and nobody else has checked them.
- Sanity checks on the code: the concavity test reproduces the known threshold "BEC(e) is less
  noisy than BSC(p) iff $e\le4p(1-p)$" (the defect changes sign at $e=0.36$ for $p=0.1$), and the
  LP reproduces "BEC(e) is degraded to BSC(p) iff $e\le2p$".
- In the two-letter test, the cloud lower bound comes within $10^{-8}$ to $1.6\cdot10^{-2}$ below
  $2h_1$; how close depends on the cloud and on $\lambda$. On degraded chains, where tensorization is
  known, it never exceeded $2h_1$.
- Claim 7 is not rigorous. Grid envelopes are lower bounds, and no certified upper bound on
  $h_{\mathcal S(W)}$ was computed.

## Dead ends

1. **Vector virtual receivers (Claim 6).** Replace $V_{l-1}^{i-1}$ by a cumulative past
   $T_l^{i-1}$ with $T_l=(Z_l,\dots,Z_K)$; this forces nesting without degradedness. The converse
   then goes through under the Claim 5 conditions, and that is a genuine relaxation of how the
   condition is *stated*. But $T_{l+1}$ is a coordinate projection of $T_l$, so $X\to T_2\to T_3\to T_4$
   is automatically a degraded chain. The conditions are therefore exactly interleavability with
   $V_{l-1}=T_l$. Conversely, an interleavable chain gives $T_l:=(V_{l-1},\dots,V_{K-1})\equiv V_{l-1}$.
   No new channels result.
2. **The merged outer bound $O(W)$ (Claim 4) cannot decide anything.** It is strictly loose even for
   *degraded* chains, where $\mathcal C=\mathcal S$ is known. For BSC(.02, .05, .1, .2) and
   $\lambda=(1,1.5,2,4)$: $h_O=1.2240$ vs. $h_{\mathcal S}=1.1407$. Gaps on chains A and A′ are of
   the same size, so they carry no information about non-degraded chains.
3. **Binary-input binary-output channels do not trivially reduce to degraded ones.** Among 4000
   random 2×2 pairs, 1708 passed the concavity (less-noisy) test, and 360 of those have LP
   degradedness residual $>10^{-6}$ (up to 0.06). Example: rows (0.463, 0.537), (0.052, 0.948) vs.
   (0.216, 0.784), (0.551, 0.449). This is numerical, with a grid concavity test. So "binary output"
   is not an easy special case through degradedness.
4. **Counterexample search with another inner bound** (Marton with superposition, rate splitting)
   was not attempted. For less-noisy chains, every cloud is decodable by all stronger receivers,
   so rate splitting into common parts adds nothing to $\mathcal S$. Any gain would have to come
   from binning between the $Y_2$ and $Y_3$ layers, and no mechanism for that was found.
   By Claim 1, a counterexample is equivalent to non-tensorization, so the two-letter test is
   the cleaner search. It needs a much finer (adaptive) cloud, or a local second-order
   perturbation analysis around the product optimizer, to be sensitive.

## Catalog issues found (problem file; not edited here)

- The arXiv number "0909.2610" given for Nair–Wang is wrong; that ID is a physics paper on
  noble-gas permeability. The preprint is arXiv:1001.1799 (Wang–Nair, ISIT 2010), published as
  Nair–Wang, IEEE T-IT 57(7):4058–4062, 2011.
- The "degraded message sets, arbitrary $K$" bullet contradicts the open status (Claim 2).
- The "obstruction" bullet blames Csiszár-sum cross-terms. Wang–Nair bypass the Csiszár sum; the
  actual obstruction is the degradedness/sandwich requirement above.
- "What is known" omits Wang–Nair's Theorem 2 (the $K$-receiver interleavable class) and its
  Remark 2.

## Novelty check

Sources checked: Wang–Nair arXiv:1001.1799 in full, and web searches for "four receiver less
noisy broadcast channel", "sequence of less noisy receivers", and "k-receiver less noisy
superposition tensorization". Hits included arXiv:1812.10520 and arXiv:2010.00851; both treat
other settings. No 2012–2026 result settling $K=4$ was found. Claims 1–3 are elementary, and I
expect experts know them as folklore. I found no written statement of Claim 3 (the
strictly-increasing-cone reduction) or of Claim 2's consequence for the catalog. Claim 5 is
contained in Wang–Nair Theorem 2.

## References

- Z. V. Wang, C. Nair, "The capacity region of a class of broadcast channels with a sequence of
  less noisy receivers," ISIT 2010, arXiv:1001.1799; journal version C. Nair, Z. V. Wang, IEEE
  T-IT 57(7):4058–4062, 2011.
- J. Körner, K. Marton, "Comparison of two noisy channels," Keszthely 1975 (1977).
- M. van Dijk, "On a special class of broadcast channels with confidential messages," IEEE T-IT
  43(2):712–714, 1997 (concavity criterion for less noisy).
- A. El Gamal, Y.-H. Kim, *Network Information Theory*, CUP 2011, Ch. 5.
- No prior attempts exist for this problem.
