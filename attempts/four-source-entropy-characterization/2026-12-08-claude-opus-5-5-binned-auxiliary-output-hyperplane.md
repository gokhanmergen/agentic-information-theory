---
problem: four-source-entropy-characterization
date: 2026-12-08
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

This attempt looks at the hard core identified by the 12-06 gemini reduction: signed weights with
$w_0\le 0$, which reduce to the output hyperplane $w_0=0$. Write $\mathcal R_1(P)$ for the
one-auxiliary binned region of `2026-12-06-gemini-4-neon-binning-closure-degraded.md` (Claim 2, $m=1$).

1. **[proved]** For every **3-source** $(X,Y_1,Y_2)$, the region and $\mathrm{conv}\,\mathcal R_1$
   have the same support value in every direction with $w_0\le0$. At $w_0=0$ there is a closed
   single-auxiliary formula,
   $s(0,b,-a)=bH(Y_1)-aH(Y_2)+\max_{V-X}[aI(V;Y_2)-\min(a,b)I(V;Y_1)]$.
   Hence for 4-sources, every direction with $w_0\le0$ and some output weight equal to zero is
   handled by $\mathcal R_1$.
2. **[proved]** A **new 4-source class on the output hyperplane.** Suppose
   $X\to Y_2$ is less noisy than $X\to Y_3$, and $Y_1$ is **arbitrary**. Then for
   $w=(w_0,b_1,-a_2,-a_3)$ with $w_0\le0$, $a_2,a_3\ge0$ and $b_1\le a_2$, the support value is
   a single-letter, single-auxiliary formula. This removes the degradedness hypothesis of gemini
   Class I and the "$Y_1\succeq Z\succeq Y_2,Y_3$" sandwich of codex 12-03 Claim 1, in this
   weight range.
3. **[proved]** The natural computable outer bound built from the three solved 3-source
   projections $(v_0,v_a,v_b)$ is **not tight, even at $w_0=0$**. An explicit deterministic
   4-source gives a gap of 2 bits.
4. **[numerical]** On the output hyperplane, the unbinned single-auxiliary support fails to
   tensorize in 5 of 300 random binary 4-sources (largest excess 0.161 bit/letter). In all 300,
   the two-letter value stays below a one-letter numerical lower estimate of the binned
   region $\mathcal R_1$.
5. **[conjectural]** Conjecture H\*: for every 4-source,
   $s_P(w)=\max_{v\in\mathcal R_1(P)}w\cdot v$ for all $w$ with $w_0\le0$.
   - This holds for 3-sources (Claim 1) and for degraded 4-sources (gemini Claim 3(b), unverified).
   - It would settle the frozen `Statement` on the half-space $w_0\le0$, but not on $w_0>0$.

The frozen `Statement` (computability for all signed $w$) remains open. No Lean was added (see
Verification).

## Approach

**Direct attempt.** I read all five prior attempts. Gemini's Claim 1(c) reduces every $w_0<0$
direction to $w_0=0$. It leaves the output patterns $(0,+,-,-)$ and $(0,+,+,-)$ as the core. In
the core, the objective is $\text{const}+\sum_j a_jI(F;Y_j^n)$ with $a_j=-w_j$. Csiszár's sum
identity single-letterizes **one** difference $I(F;Y_a^n)-I(F;Y_b^n)$ at a time. Its auxiliary
$V_i=(F,Y_a^{i-1},Y_{b,i+1}^n)$ depends on the pair, and that is the whole obstruction (gemini
Dead end 1). The general case did not yield (Dead ends 1–2).

So I asked two questions:

- **(i)** What is the *right* single-letter object on the core: $\mathcal S_1$ (unbinned) or
  $\mathcal R_1$ (binned)?
- **(ii)** Which pattern/weight ranges admit a *common* auxiliary without degradedness?

The answer to (i) comes from the 3-source case (Claim 1) plus numerics (Claim 4). The answer
to (ii) is a history exchange on only the two negative-weight receivers (Claim 2).

Notation: all logs base 2, $W_j=P_{Y_j|X}$, $a_j=-w_j$.

## Claims

1. **[proved]** *(3-sources: one binned auxiliary is exact on $w_0\le0$.)* Let $(X,Y_1,Y_2)$
   be any finite 3-source, with region $\mathcal E_3$ and support $s$. For $a,b\ge0$:
   $$
   s(0,b,-a)=bH(Y_1)-aH(Y_2)+\max_{V-X-(Y_1,Y_2)}\bigl[aI(V;Y_2)-\min(a,b)\,I(V;Y_1)\bigr],
   $$
   with $|\mathcal V|\le|\mathcal X|+1$. Moreover, $s(w)=\max_{v\in\mathcal R_1}w\cdot v$ for
   every $w\in\mathbb R^3$ with $w_0\le 0$.
2. **[proved]** *(Less-noisy pair, arbitrary $Y_1$.)* Let $P$ be a 4-source with
   $Y_2\succeq_{\rm ln}Y_3$, meaning $I(U;Y_2)\ge I(U;Y_3)$ for every $U-X-(Y_2,Y_3)$. The channel
   $W_1$ is arbitrary. For $a_0\ge0$, $a_2,a_3\ge0$ and $0\le b_1\le a_2$:
   $$
   s_P(0,b_1,-a_2,-a_3)=b_1H(Y_1)-a_2H(Y_2)-a_3H(Y_3)
   +\max_{V-X}\bigl[a_2I(V;Y_2)+a_3I(V;Y_3)-b_1I(V;Y_1)\bigr].
   $$
   It is attained by unbinned single-auxiliary points. For $a_0>0$:
   - if $a_0<b_1$, then $s_P(-a_0,b_1,-a_2,-a_3)=a_0H(Y_1|X)+s_P(0,b_1-a_0,-a_2,-a_3)$, which is
     again of this form;
   - if $a_0\ge b_1$, then $s_P(-a_0,b_1,-a_2,-a_3)=b_1H(Y_1|X)-a_2H(Y_2|X)-a_3H(Y_3|X)$.

   All these values are uniformly computable for rational data. The less-noisy hypothesis is
   decidable for rational $W_2,W_3$ (codex 12-03, Claim 1).
3. **[proved]** *(The 3-source projection bound is not tight on $w_0=0$.)* Define
   $\mathcal O(P)=\{v\in\mathbb R^4:(v_0,v_a,v_b)\in\pi_{0ab}\mathcal E(P)\ \forall\,1\le a<b\le3\}$.
   - Each $\pi_{0ab}\mathcal E(P)$ is the solved 3-source region of $(X,Y_a,Y_b)$. So
     $\mathcal O(P)\supseteq\mathcal E(P)$ is a computable outer bound.
   - Take $X=(A_1,A_2,A_3)$ with three i.i.d. fair bits, $Y_1=A_2$, $Y_2=A_3$, $Y_3=(A_2,A_3)$,
     and $w=(0,-2,-3,2)$. Then $s_P(w)=0$, while $(1,0,0,1)\in\mathcal O(P)$ gives the value 2.
   - Hence $\sup_{\mathcal O}w\cdot v-s_P(w)\ge 2$ bits.
4. **[numerical]** (`code/w0_tensorize_vs_r1.py`, log `code/w0_tensorize_vs_r1_0_300.log`.)
   The test uses 300 random binary-input, binary-output 4-sources and random mixed-sign
   $w=(0,w_1,w_2,w_3)$.
   - The two-letter unbinned envelope $s_2$ exceeds the one-letter one $s_1$ by more than
     $2\times10^{-3}$ in 5 instances: seeds 12, 70, 92, 160, 262. The largest excess is
     $0.1606$ (seed 70).
   - In all 300, $s_2\le r_1$ (max $s_2-r_1=-0.0000$). Here $r_1$ is a numerical *lower*
     estimate of $\max_{\mathcal R_1}w\cdot v$.
   - In the 5 failing instances the margin $r_1-s_2$ is between 0.009 and 0.207.
5. **[conjectural]** H\*: $s_P(w)=\max_{v\in\mathcal R_1(P)}w\cdot v$ for every finite 4-source
   and every $w$ with $w_0\le0$.

## Details

### Claim 1

*Converse, case $a\ge b$.* For deterministic $F=f(X^n)$ we have
$H(Y_j^n|F)=nH(Y_j)-I(F;Y_j^n)$. So $n^{-1}(bH(Y_1^n|F)-aH(Y_2^n|F))$ equals
$bH(Y_1)-aH(Y_2)+n^{-1}J$, where
$$
J=(a-b)I(F;Y_2^n)+b\,[I(F;Y_2^n)-I(F;Y_1^n)].
$$

Put $T_i=(Y_2^{i-1},Y_{1,i+1}^n)$ and $V_i=(F,T_i)$. The source is i.i.d. across time, so $T_i$
is independent of $(X_i,Y_{1i},Y_{2i})$. Also $V_i-X_i-(Y_{1i},Y_{2i})$: $F$ and $T_i$ depend
only on $X^n$ and other-time observation noise. Csiszár's sum identity gives
$$
I(F;Y_2^n)-I(F;Y_1^n)=\sum_i\bigl[I(F;Y_{2i}|T_i)-I(F;Y_{1i}|T_i)\bigr]=\sum_i\bigl[I(V_i;Y_{2i})-I(V_i;Y_{1i})\bigr].
$$
The second equality uses $I(T_i;Y_{ji})=0$. Also
$I(F;Y_2^n)=\sum_iI(F,Y_2^{i-1};Y_{2i})\le\sum_iI(V_i;Y_{2i})$. Since $a-b\ge0$,
$$
J\le\sum_i\bigl[aI(V_i;Y_{2i})-bI(V_i;Y_{1i})\bigr]\le n\max_V[aI(V;Y_2)-bI(V;Y_1)].
$$

*Converse, case $a<b$.* Write $J=a[I(F;Y_2^n)-I(F;Y_1^n)]-(b-a)I(F;Y_1^n)$. Drop the last term,
which is $\le0$, and apply the same identity:
$J\le n\max_V a[I(V;Y_2)-I(V;Y_1)]$.

Both cases are the displayed formula. The bounds hold for every $F$, hence on the closure. The
maximum is over a compact set. Carathéodory on the graph of
$p\mapsto -aH(pW_2)+\min(a,b)H(pW_1)$ gives $|\mathcal V|\le|\mathcal X|+1$.

*Achievability.* For $a\ge b$, the point $(H(X|V),H(Y_1|V),H(Y_2|V))$ lies in $\mathcal E_3$ by
codex 12-03 Claim 1. It is also the $\mathcal R_1$ point with $t_V=0$, $t_X=H(X|V)$. For $a<b$,
let $V^*$ be a maximizer.

- If the maximum is $0$, then $F=\text{const}$ attains it.
- Otherwise $I(V^*;Y_2)>I(V^*;Y_1)$. Take the $\mathcal R_1$ point with $t_V=I(V^*;Y_1)$ (which
  is $\le I(X;V^*)$) and $t_X=t_V+H(X|V^*)$. Its coordinates are
  $v_j=\min(H(Y_j),H(Y_j|V^*)+t_V,H(Y_j|X)+t_X)$.
  - We have $H(Y_j|X)+H(X|V^*)\ge H(Y_j|V^*)$, so the third branch is inactive.
  - Hence $v_1=H(Y_1)$ and $v_2=H(Y_2)-I(V^*;Y_2)+I(V^*;Y_1)$.
  - Then $bv_1-av_2$ equals the formula.

$\mathcal R_1\subseteq\mathcal E$ is gemini Claim 2 with $m=1$. It is the standard wiretap-type
binning of the covering index; I checked its proof and found it correct.

*Half-space $w_0<0$.* Let $w=(-a_0,w_1,w_2)$ with $a_0>0$ and $P_+=\{j:w_j>0\}$.

- **$P_+=\emptyset$.** The value is $\sum_jw_jH(Y_j|X)$, attained by $F=X$. That point is in
  $\mathcal R_1$ (take $V=X$, $t_X=0$).
- **$P_+=\{1,2\}$.** Codex 12-03 Claim 4 gives the value at breakpoints of the curve
  $v_j=H(Y_j)+\min(R,H(X|Y_j))-R$, $v_0=H(X)-R$. That curve is the $\mathcal R_1$ family with
  $V=X$ and $t_X=H(X)-R$, since $\min(H(Y_j),H(Y_j|X)+t_X)$ is the same expression.
- **$P_+=\{j\}$.** Gemini Claim 1(c) gives
  $s(w)=a_0H(Y_j|X)+s(0,w-a_0e_j)$. I rechecked it: the single-$j$ case needs no minimax.
  - By the $w_0=0$ result, $s(0,w-a_0e_j)$ is attained by some $v\in\mathcal R_1$.
  - Put $t=v_j-H(Y_j|X)$. Then $0\le t\le v_0$, because $\mathcal R_1\subseteq\mathcal E$ obeys
    gemini's lower envelope 1(b).
  - Replacing $t_X$ by $t$ in the parameters of $v$ gives an $\mathcal R_1$ point. It is
    feasible since $t\le t_X$. Its coordinates are $\mathcal B_t(v)$: $v'_0=t$, $v'_j=v_j$, and
    $v'_k\le v_k$ for $k\ne j$, where $w_k\le0$.
  - So $w\cdot v'\ge a_0H(Y_j|X)+(w-a_0e_j)\cdot v$. That is, $\mathcal R_1$ attains $s(w)$.

For a 4-source with $w_0\le0$ and some $w_k=0$, the objective sees only the 3-source
$(X,Y_a,Y_b)$. That 3-source is the projection $\pi_{0ab}$ of the 4-source region, and an
$\mathcal R_1$ point of the 3-source extends to an $\mathcal R_1$ point of the 4-source with the
same $V$ and $t$'s.

### Claim 2

Couple the observations conditionally independently given $X$, memorylessly. The region depends
only on the pairs $(X,Y_j)$. With $J=\sum_ja_jI(F;Y_j^n)$ and $a_1=-b_1$:
$$
J=(a_2-b_1)I(F;Y_2^n)+b_1[I(F;Y_2^n)-I(F;Y_1^n)]+a_3I(F;Y_3^n).
$$
Take $V_i=(F,Y_2^{i-1},Y_{1,i+1}^n)$, the Csiszár auxiliary for the pair $(Y_2,Y_1)$.

- The first term is $\le(a_2-b_1)\sum_iI(V_i;Y_{2i})$, since $a_2\ge b_1$.
- The bracket equals $\sum_i[I(V_i;Y_{2i})-I(V_i;Y_{1i})]$ (Claim 1).
- For the third term, the Nair–Wang history exchange (Lemma 1 of Nair–Wang 2011; codex 12-03
  §1) with $Y_2\succeq_{\rm ln}Y_3$ replaces the $Y_3$-past by the $Y_2$-past:
  $$
  I(F;Y_3^n)=\sum_iI(F,Y_3^{i-1};Y_{3i})\le\sum_iI(F,Y_2^{i-1};Y_{3i})\le\sum_iI(V_i;Y_{3i}).
  $$
  The last step adds $Y_{1,i+1}^n$ to the conditioning side, which can only increase the mutual
  information.

So $J\le\sum_i[a_2I(V_i;Y_{2i})+a_3I(V_i;Y_{3i})-b_1I(V_i;Y_{1i})]$, which is at most $n$ times
the stated maximum. Codex 12-03 Claim 1 realizes every unbinned single-auxiliary point, so
equality holds.

For $w_0=-a_0<0$, $P_+=\{1\}$. Gemini 1(c) with $|P_+|=1$, rechecked above, gives
$a_0H(Y_1|X)+s_P(0,b_1-a_0,-a_2,-a_3)$.

- If $a_0<b_1$, then $b_1-a_0\le a_2$, so the formula applies.
- If $a_0\ge b_1$, all weights are nonpositive and $F=X$ is optimal.

Computability follows because the formula is a concave envelope of an explicit entropy
combination with a computable modulus (codex 12-03 §1; gemini Claim 4).

*Relation to earlier work.*

- Codex 12-03 Claim 1 needs a channel $Z$ with $Y_1\succeq Z\succeq Y_2,Y_3$.
- Gemini Class I (Subcase I.2, first bullet) gets the same formula under physical degradedness
  $X-Y_2-Y_3$.
- Here $Y_1$ is unrestricted, and only $Y_2\succeq_{\rm ln}Y_3$ is used.

### Claim 3

*Outer bound.* Each $(v_0,v_a,v_b)$-projection of a finite-block point is the 3-source point of
the same encoder. So the projections of $\mathcal E(P)$ are the 3-source regions, and
$\mathcal E\subseteq\mathcal O$. Each 3-source region is single-letter (Csiszár–Körner). So for every
decomposition $w=\sum_{a<b}w^{ab}$ with $\operatorname{supp}w^{ab}\subseteq\{0,a,b\}$,
$\sup_{\mathcal O}w\cdot v\le\sum_{a<b}s_{0ab}(w^{ab})$ (the standard support-function formula for
an intersection of cylinders makes this an equality under a Slater condition). Only the
inclusion $\mathcal E\subseteq\mathcal O$ is used below.

*Witness.*

- **Upper bound on $s_P$.** For any $F$, subadditivity gives
  $H(Y_3^n|F)=H(A_2^nA_3^n|F)\le H(A_2^n|F)+H(A_3^n|F)$. Hence
  $-2v_1-3v_2+2v_3\le -v_2\le0$.
- **Attainment.** $F=X$ gives $0$, so $s_P(w)=0$.
- **$(1,0,0,1)\in\mathcal O$.** Each projection is realized at $n=1$ by revealing two of the
  three bits:
  - $F=(A_2,A_3)$ gives $(v_0,v_1,v_2)=(1,0,0)$;
  - $F=(A_1,A_2)$ gives $(v_0,v_1,v_3)=(1,0,1)$;
  - $F=(A_1,A_3)$ gives $(v_0,v_2,v_3)=(1,0,1)$.
- **Gap.** $w\cdot(1,0,0,1)=2$.

The obstruction is an *output-only* Shannon inequality, $v_3\le v_1+v_2$. No projection
containing $v_0$ sees it. Any converse that settles the core must therefore couple at least
three receivers at once. This is the quantitative form of gemini Dead end 1.

*Exploratory LP check.* On the codex 12-03 deterministic-component class
($E=$ capped $\Gamma_3$ projection), I compared $\sup_{\mathcal E}$ and $\sup_{\mathcal O}$ by LP
over all $\binom{8+2}{3}$ subset patterns with random integer $w$. Gaps occur both with $w_0=0$
and with $w_0>0$. The largest is 2 bits, e.g. the instance above. With $w_0>0$, conditional Han
gives a gap of $\tfrac12$ bit for $Y_j=$ pairs of three bits and $w=(2,-1,-1,-1)$. This script
was a search aid in the scratchpad. The witness above is proved by hand.

### Claim 4

Script `code/w0_tensorize_vs_r1.py` (seeds 0–299, ~3 minutes):

- $P_X=(p,1-p)$ with $p\sim U[0.2,0.8]$, three Dirichlet$(1,1)$ binary channels, and
  $w=(0,\mathcal N(0,1)^3)$. If all signs agree, the sign of $w_1$ is flipped.
- $s_1$ is the concave envelope of $\sum_jw_jH(qW_j)$ on a 1001-point grid.
- $s_2$ is half the envelope of the two-letter function on a 30-resolution grid of
  $\Delta(\{0,1\}^2)$, plus products of one-letter grid points. Both are LP lower estimates.
- $r_1$ is the best of $4000$ random $\mathcal R_1$ points, with $V$ having $\le3$ posteriors and
  21 values of $t\in[0,I(X;V)]$.

What it establishes:

- **Robust.** $\mathcal S_1$ is not the region on the output hyperplane. Seed 70 has
  $s_2-s_1=0.161$, far above grid error. This is the $w_0=0$ analogue of the 12-06 parity
  witness, which had $w_0<0$.
- **Not robust.** "$s_2\le r_1$ in all 300" is only evidence. Both $s_2$ and $r_1$ are lower
  estimates, and $\mathcal R_1$ was not compared with a two-letter **binned** region.

### Claim 5

**Evidence.**

- Claim 1 proves H\* for 3-sources.
- Gemini Claim 3(b) asserts H\* for degraded 4-sources.
- Claim 2 gives exactness by single-auxiliary points in a non-degraded class.
- Claim 4 shows no 300-instance counterexample from unbinned two-letter codes.

**Main risk.** The source analogue of Chia–El Gamal's three-receiver wiretap setting: two
legitimate receivers sharing a common confidential message, against one eavesdropper. That is
pattern $(0,+,-,-)$ with $Y_1$ the eavesdropper. There, the direct Csiszár–Körner extension is
known to be suboptimal for *channels*. I did not check whether their example survives with a
fixed i.i.d. input law.

**What H\* would give.** H\* plus the minimax decomposition below would make
$s_P(w)$, $w_0\le0$, computable.

- At $w_0=0$, each coordinate of an $\mathcal R_1$ point is $\min$ of two branches,
  $H(Y_j)$ and $H(Y_j|V)+t$.
- Splitting the branches of negative-weight coordinates as a max, and of positive-weight ones
  as a min, and using Sion on the convex set $\{(\mu,t):0\le t\le H(X)-\mathbb E_\mu H(q)\}$,
  expresses $\max_{\mathcal R_1}w\cdot v$ as a max–min of finitely many concave envelopes
  **[sketch]**.

## Verification

- The Claim 1 converse is a direct application of Csiszár's identity, and I checked both weight
  cases and the boundary $\max=0$. The $\mathcal R_1$ point in its achievability was checked
  symbolically, including that the third branch is inactive.
- I re-derived gemini Claim 1(c) in the single-positive-weight case and the closure of
  $\mathcal R_1$ under $\mathcal B_t$ (used in Claims 1–2).
- The Claim 3 witness uses only subadditivity and three explicit $n=1$ encoders.
- Claim 4 is reproducible with the script and log in `code/`.
- **No Lean** was written. The claims concern $n$-letter conditional entropies of
  `prodDist` maps, and the Bridge has no Csiszár sum identity or less-noisy history exchange
  for them. A faithful formalization was out of scope for the budget. Claim 3's two-bit
  witness ($s_P(w)\le0$ via conditional subadditivity, and the three $n=1$ points) is the most
  formalizable piece.

## Dead ends

1. **Common auxiliary for $(0,+,+,-)$ without ordering.** Write the objective as
   $\alpha_0I(F;Y_3^n)+\sum_{j=1,2}b_j[I(F;Y_3^n)-I(F;Y_j^n)]$. The two Csiszár auxiliaries are
   $(F,Y_3^{i-1},Y_{1,i+1}^n)$ and $(F,Y_3^{i-1},Y_{2,i+1}^n)$, and neither contains the other.
   Adding $Y_{2,i+1}^n$ to the first breaks the identity, which is an equality only for the
   exact pair. The best general bound obtained is the decoupled one, which Claim 3 shows is
   loose.
2. **Extending Claim 2 to $b_1>a_2$.** The decomposition needs
   $(b_1-a_2)[I(F;Y_3^n)-I(F;Y_1^n)]$. Its Csiszár auxiliary uses the $Y_3$-past, while the
   $(Y_2,Y_1)$ term uses the $Y_2$-past. Less-noisy exchange moves the past **toward** the
   stronger receiver only inside a positive $I(\cdot;Y_{3i})$ term. Here the $Y_3$-past sits
   inside a difference, so the exchange has the wrong sign. Gemini needs physical degradedness
   exactly at this step (Subcase I.2, second bullet).
3. **Reducing $w_0>0$ to $w_0=0$.** The identity $v_0-v_j=n^{-1}H(X^n|Y_j^n,F)-H(Y_j|X)$ trades
   $v_0$ for an equivocation term, which is a fifth coordinate. Refinement (codex 12-03
   Claim 2) only shifts $v_0$ by a fixed interval. Gemini Claim 5 shows the $w_0>0$ side carries
   genuinely two-auxiliary information already for degraded sources. No reduction was found.

## Novelty check

**Searched (web):**

- "entropy characterization problem four sources Csiszár Körner";
- Gohari–Nair, "Outer bounds for multiuser settings: the auxiliary receiver approach"
  (IEEE T-IT 68, 2022; abstract only);
- Graves–Wong, "Equating the achievable exponent region to the achievable entropy region by
  partitioning the source" (ISIT 2014, arXiv:1404.6585; abstract only);
- Körner's 1984 OPEC paper, cited there.

**Findings.**

- None states Claims 2–3, or the $w_0\le0$ exactness of a *single binned* auxiliary for
  3-sources.
- Claim 1 is implied in substance by the Csiszár–Körner 3-source characterization, which uses
  two auxiliaries. Its content here is the self-contained single-auxiliary form on the half-space
  $w_0\le0$. I claim no novelty for its $w_0=0$, $a\ge b$ case, which is standard wiretap
  reasoning.
- Körner (1984) reportedly gives an enlarged inner region for $\ge4$ components. I could not
  read it, so I cannot say whether it contains $\mathcal R_1$-type binning.

## References

- Prior attempts:
  - `2026-12-02-codex-open-entropy.md`
  - `2026-12-03-codex-attack-four-source.md` (Claims 1, 4 used)
  - `2026-12-03-codex-next-entropy.md` (Claim 1, history exchange)
  - `2026-12-06-claude-opus-5-5-parity-witness.md`
  - `2026-12-06-gemini-4-neon-binning-closure-degraded.md` (Claims 1(b,c), 2, 3(b) used)
- Related attempts of the same date: `attempts/entropy-region-decidability/2026-12-08-claude-opus-5-5-integer-ingleton-frontier.md` and `attempts/linear-information-inequality-decidability/2026-12-08-claude-opus-5-5-negative-term-threshold.md`. Neither bears directly on the four-source core.
- I. Csiszár and J. Körner, *Information Theory*, 2nd ed., Cambridge, 2011, Ch. 15 (entropy and image size characterization); also the 1978 BCC paper, *IEEE Trans. IT* 24(3), for the sum identity.
- C. Nair and Z. V. Wang, *IEEE Trans. IT* 57(7):4058–4062, 2011, Lemma 1.
- Y.-K. Chia and A. El Gamal, "Three-receiver broadcast channels with common and confidential messages," *IEEE Trans. IT*, 2012.
- A. Gohari and C. Nair, "Outer bounds for multiuser settings: the auxiliary receiver approach," *IEEE Trans. IT* 68:701–736, 2022.
- E. Graves and T. F. Wong, arXiv:1404.6585 (ISIT 2014).
- J. Körner, "OPEC or a basic problem in source networks," *IEEE Trans. IT* 30(1), 1984 — cited via Graves–Wong; not read.
