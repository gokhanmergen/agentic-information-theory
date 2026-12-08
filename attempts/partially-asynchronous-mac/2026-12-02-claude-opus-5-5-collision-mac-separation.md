---
problem: partially-asynchronous-mac
date: 2026-12-02
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: community-reviewed
---

## Summary

All results are for the exact frozen model: repeated block codes, a window of $n+d$
outputs, $d=\lfloor\alpha n\rfloor$, and error at most $\varepsilon$ for **every**
$(d_1,d_2)\in\{0,\dots,d\}^2$. There are three results.

1. **A per-delay "phase-profile" outer bound for every DM-MAC.** It has a direct
   consequence. For $\alpha\ge 1/2$, the relative delay $d_1-d_2$ runs through every
   residue mod $n$, and so $\mathcal C_\alpha(W)\subseteq\mathcal C_{\rm async}(W)$.
   Up to the (expected, but here unproved) achievability of $\mathcal C_{\rm async}$ in
   the frozen model, the problem is therefore open only for $\alpha\in(0,1/2)$, not
   $(0,1)$.
2. **An explicit strict three-way separation.** The noiseless collision MAC $W_K$ has
   idle symbol $0$, $K$ data symbols, and an output that shows who transmitted alone and
   whether a collision happened. Take $K=2^{12}$, $\alpha=3/20$ and the symmetric ray.
   Then
   $$4=r_{\rm async}<4.2\le C_{\rm ray}(W_K,\tfrac{3}{20},1,1)\le 5.9608<6.00017=\tfrac12\log_2 4097\le r_{\rm sync}.$$
   So $\mathcal C_{3/20}(W_K)\not\subseteq\mathcal C_{\rm async}(W_K)$ and
   $\mathcal C_{3/20}(W_K)\subsetneq\mathcal C_{\rm sync}(W_K)$. The full chain
   $\mathcal C_{\rm async}\subsetneq\mathcal C_{3/20}\subsetneq\mathcal C_{\rm sync}$
   holds if Claim 3 also holds. In addition, $\mathcal C_{3/20}(W_K)$ is **not convex**.
3. **Non-convexity for every delay fraction.** More generally, for every $\alpha\in(0,1)$,
   $\mathcal C_\alpha(W_K)$ is non-convex and differs from $\mathcal C_{\rm sync}(W_K)$
   once $K$ is large enough.

The lower bounds come from explicit **zero-error** codes, so no random coding is used.
The upper bounds use Fano's inequality plus two new combinatorial lemmas on $\mathbb Z_n$:
a subadditivity lemma and a Fourier/Dirichlet-kernel lemma.

None of this settles the frozen `Statement`, which asks whether $C_{\rm ray}$ is
computable. What it does show is that the ray-capacity proxy is non-degenerate: it
genuinely depends on $\alpha$ and separates the two classical regions. It also locates the
open range at $\alpha<1/2$.

## Approach

Fix any code. Let $p_k^{(j)}$ ($j\in\mathbb Z_n$) be the empirical distribution of sender
$k$'s codeword symbol at position $j$ under a uniform message. This is the code's **phase
profile**. In the frozen `shiftedSym`, window position $t$ carries sender $k$'s codeword
index $(t-d_k)\bmod n$, whether that symbol comes from the previous, current or next
message. So at relative delay $\delta=d_1-d_2$, user 1's phase $j$ meets user 2's phase
$j+\delta \pmod n$. Fano's inequality turns this into one region per delay, and the
**same** profile must serve every $\delta\in\{-d,\dots,d\}$. This "one profile, many
shifts" constraint is what forbids full time-sharing.

- When the shifts cover all of $\mathbb Z_n$ ($\alpha\ge1/2$), averaging the per-delay
  bounds over the shifts plus Jensen's inequality gives $\mathcal C_{\rm async}$.
- When $\alpha<1/2$, the shifts form a band of width about $2\alpha n$. For the collision
  MAC the per-delay bounds reduce to an extremal problem about two $[0,1]$-valued
  functions on $\mathbb Z_n$ under a band of shifts. Subadditivity and Fourier arguments
  bound that problem away from the synchronous value $1/2$.
- On the achievability side, the collision MAC lets the receiver *see* each user's
  activity pattern. That pattern reveals the unknown delays, and a "periodic extension"
  erasure code then corrects the collision run left by any relative shift.

## Claims

Notation:
- $I_1(p_1\times p_2)=I(X_1;Y|X_2)$, $I_2=I(X_2;Y|X_1)$, $I_{12}=I(X_1,X_2;Y)$, all
  under the product input $p_1\times p_2$. Logs are base 2.
- $\mathcal C_{\rm async}(W)=\bigcup_{p_1p_2}\mathcal R(p_1p_2)$ and
  $\mathcal C_{\rm sync}=\operatorname{conv}\mathcal C_{\rm async}$, as in the problem
  file. $\mathcal C_\alpha(W)$ is `partAsyncMacCapacityRegion W α` and
  $C_{\rm ray}$ is `partAsyncMacRayCapacity`.

1. **[proved]** *(Per-delay profile bounds, any finite DM-MAC.)* Take any code
   $(\mathrm{enc}_1,\mathrm{enc}_2,\mathrm{dec})$ of the frozen form with blocklength $n$
   and $d<n$. Suppose its error is $\le\varepsilon$ at a delay pair $(d_1,d_2)$, and set
   $\delta=d_1-d_2$. Then, with indices mod $n$:
   $$(1-\varepsilon)\log M_1-1\le\sum_{j\in\mathbb Z_n}I_1\big(p_1^{(j)}\times p_2^{(j+\delta)}\big),\qquad
     (1-\varepsilon)\log M_2-1\le\sum_{j}I_2\big(p_1^{(j)}\times p_2^{(j+\delta)}\big),$$
   $$(1-\varepsilon)\log (M_1M_2)-1\le\sum_{j}I_{12}\big(p_1^{(j)}\times p_2^{(j+\delta)}\big).$$
2. **[proved]** For every finite DM-MAC $W$ and every $\alpha\in[1/2,1)$,
   $\mathcal C_\alpha(W)\subseteq\mathcal C_{\rm async}(W)$. Hence for $w_1,w_2>0$,
   $$C_{\rm ray}(W,\alpha,w_1,w_2)\le C^{\rm async}_{\rm ray}(W,w):=\max_{p_1,p_2}\min\Big\{\tfrac{I_1}{w_1},\tfrac{I_2}{w_2},\tfrac{I_{12}}{w_1+w_2}\Big\}.$$
   For every $\alpha\in(0,1)$, also $\mathcal C_\alpha(W)\subseteq\mathcal C_{\rm sync}(W)$.
3. **[heuristic]** For every $W$ and $\alpha<1$, $\mathcal C_{\rm async}(W)\subseteq\mathcal C_\alpha(W)$
   holds in the frozen model. This is the Poltyrev / Hui–Humblet / El Gamal–Kim / Farkas–Kói
   achievability adapted to this exact window and error criterion; it is **not** proved
   here (see Dead ends). If it holds, Claim 2 gives $\mathcal C_\alpha(W)=\mathcal C_{\rm async}(W)$
   for all $\alpha\in[1/2,1)$, and with Claim 13 the frozen question has a positive answer
   on the sub-family $a/b\ge1/2$.
4. **[proved]** *(Collision MAC $W_K$, $L=\log_2K$.)* Inputs are $\{0,1,\dots,K\}$, with
   $0$ meaning idle. The output is
   - $0$ if both users are idle;
   - $x_1$ if only user 1 is active;
   - $K+x_2$ if only user 2 is active;
   - a collision symbol $2K+1$ if both are active.

   For any product input with activity probabilities $a=1-p_1(0)$ and $b=1-p_2(0)$:
   - $I_{12}=I_1+I_2$, so every pentagon is a rectangle;
   - $I_1=(1-b)H(X_1)+b\,h(a)\le h(a)+(1-b)aL$, and symmetrically for $I_2$.

   Consequently the symmetric asynchronous value is exactly
   $r_{\rm async}:=C^{\rm async}_{\rm ray}(W_K,1,1)=1+L/4$, attained at $a=b=1/2$ with
   uniform data. Also, $(\tfrac12\log_2(K+1),\tfrac12\log_2(K+1))\in\mathcal C_{\rm sync}(W_K)$.
5. **[proved]** *(Zero-error inner bound.)* For $\alpha\in(0,1/2)$ and every
   $\lambda\in(\alpha,1-\alpha)$, the pair $((\lambda-\alpha)L,(1-\lambda-\alpha)L)$ lies in
   $\mathcal C_\alpha(W_K)$. In particular $C_{\rm ray}(W_K,\alpha,1,1)\ge(\tfrac12-\alpha)L$.
6. **[proved]** For every $\alpha\in(0,1)$: $(L,0)\in\mathcal C_\alpha(W_K)$ and
   $(0,L)\in\mathcal C_\alpha(W_K)$.
7. **[proved]** *(Worst-delay converse for $W_K$.)* For $a,c:\mathbb Z_n\to[0,1]$, define
   $$V_{n,d}(a,c):=\min_{|\delta|\le d}\min\Big\{\mathbb E[a(Q)c(Q+\delta)],\ \mathbb E[(1-a(Q))(1-c(Q+\delta))]\Big\},$$
   with $Q$ uniform on $\mathbb Z_n$, and let $c^*(\alpha):=\limsup_n\sup_{a,c}V_{n,\lfloor\alpha n\rfloor}(a,c)$.
   Then $C_{\rm ray}(W_K,\alpha,1,1)\le 1+L\,c^*(\alpha)$.
8. **[proved]** *(Subadditivity lemma.)* $\sup_{a,c}V_{n,d}(a,c)\le m^*(E_{n,d})$, where
   $E_{n,d}=\frac1n\sum_{u\in\mathbb Z_n}\max(1,\lceil |u|/(2d)\rceil)$ (with $|u|$ the
   distance to $0$ in $\mathbb Z_n$) and $m^*(E)=\frac{(2E+1)-\sqrt{4E^2+1}}{2}$.
   Hence $c^*(\alpha)\le m^*(E_\alpha)$, where
   $E_\alpha=2\int_0^{1/2}\max(1,\lceil x/(2\alpha)\rceil)\,dx$. For example,
   $E_{3/20}=7/5$ and $m^*=0.41339\ldots$. As $\alpha\to0$, $m^*(E_\alpha)=\tfrac12-\alpha+O(\alpha^2)$.
9. **[proved]** *(Fourier lemma.)* For $\alpha\in(0,1/2)$,
   $c^*(\alpha)\le\frac{1+\eta(\alpha)}{4}$ with $\eta(\alpha)=\max\{\tfrac12,\frac{\sin 2\pi\alpha}{2\pi\alpha}\}$.
   This bound is weaker than Claim 8 for small $\alpha$ but is the better one near $\alpha=1/2$.
10. **[proved]** *(Separation theorem.)*
    - (a) For $K=2^{12}$ and $\alpha=3/20$: $4<4.2\le C_{\rm ray}(W_K,\tfrac3{20},1,1)\le 5.96072<6.000176$.
      Hence $\mathcal C_{3/20}(W_K)$ contains the point $(4.2,4.2)\notin\mathcal C_{\rm async}(W_K)$,
      $\mathcal C_{3/20}(W_K)\subsetneq\mathcal C_{\rm sync}(W_K)$, and
      $\mathcal C_{3/20}(W_K)$ is not convex. With Claim 3, this becomes
      $\mathcal C_{\rm async}\subsetneq\mathcal C_{3/20}\subsetneq\mathcal C_{\rm sync}$.
    - (b) Take any $\alpha\in(0,1/4)$ and any $L$ with $L(\tfrac14-\alpha)>1$ and
      $L(\tfrac12-\min\{m^*(E_\alpha),\tfrac{1+\eta(\alpha)}4\})>1$. Then the same
      conclusions as in (a) hold.
    - (c) For every $\alpha\in(0,1)$ and all sufficiently large $L$, $\mathcal C_\alpha(W_K)$ is
      non-convex and $\neq\mathcal C_{\rm sync}(W_K)$.
11. **[conjectural]** For all sufficiently small $\alpha>0$, $c^*(\alpha)=\tfrac12-\alpha$
    (TDMA with adjacent phases is the optimal profile). Hence
    $C_{\rm ray}(W_K,\alpha,1,1)=(\tfrac12-\alpha)\log_2K+O(1)$ uniformly in $K$.
12. **[proved]** *(Relation to the frozen `Statement`.)* Claims 1–10 neither prove nor
    disprove `Statement`, which asks for computability uniformly over all rational
    instances. Claim 10 shows the ray proxy is non-degenerate on an explicit rational
    instance: weights $v\in\{0,1\}$, $a/b=3/20$, $w=(1,1)$. This is a concrete separation
    the catalog asserts without proof. Claim 2 shows the instances with $a/b\ge1/2$ reduce
    to the asynchronous ray capacity, which is computable (Claim 13), provided Claim 3 holds.
13. **[sketch]** $C^{\rm async}_{\rm ray}(W,w)$ is computable, uniformly, from rational
    $(v,w)$. The function $(p_1,p_2)\mapsto\min\{I_1/w_1,I_2/w_2,I_{12}/(w_1+w_2)\}$ has
    an explicit modulus of continuity on the product of simplices, from the standard
    continuity bounds for entropy. So a finite grid search with rational interval
    evaluation gives the value to any prescribed precision.

## Details

### Claim 1
**Window structure.** In `shiftedSym`, the symbol of sender $k$ at window position
$t\in[0,n+d)$ is $\mathrm{enc}_k(m)[(t-d_k)\bmod n]$, where $m$ is the previous, current
or next message according to whether $t<d_k$, $d_k\le t<d_k+n$, or $t\ge d_k+n$. Check:
$n-d_k+t\equiv t-d_k$ and $t-d_k-n\equiv t-d_k$. All six messages are i.i.d. uniform. So
$X_{1,t}$ and $X_{2,t}$ are independent, with laws $p_1^{(t-d_1)}$ and $p_2^{(t-d_2)}$.

**Individual bounds (single block).** Let $Z=(M_{1p},M_{1n},M_{2p},M_{2c},M_{2n})$. Fano's
inequality gives $H(M_{1c}|Y)\le 1+\varepsilon\log M_1$, so
$\log M_1\le I(M_{1c};Y|Z)+1+\varepsilon\log M_1$, using $M_{1c}\perp Z$ and
$H(M_{1c}|Y,Z)\le H(M_{1c}|Y)$. Given all six messages the channel is memoryless, so
$H(Y|M_{1c},Z)=\sum_tH(Y_t|X_{1t},X_{2t})$. Also:
- $H(Y|Z)\le\sum_tH(Y_t|Z)$;
- for $t$ outside $[d_1,d_1+n)$, $Z$ determines $(X_{1t},X_{2t})$, so the term cancels;
- for $t$ inside, $H(Y_t|Z)\le H(Y_t|X_{2t})$.

So $I(M_{1c};Y|Z)\le\sum_{t=d_1}^{d_1+n-1}I(X_{1t};Y_t|X_{2t})$. Writing $j=t-d_1$,
user 2's phase is $(t-d_2)\bmod n=j+\delta$. User 2's bound follows symmetrically
(reindex by user 2's phase).

**Sum bound (multi-block).** Here the single-block genie bound leaves extra boundary
terms, so I use $B$ consecutive blocks:
1. Transmit i.i.d. uniform messages for blocks $-1,0,\dots,B$. Sender $k$'s block $b$
   occupies $[bn+d_k,bn+d_k+n)$. The receiver observes positions $[0,Bn+d)$.
2. For $b=0,\dots,B-1$, the sub-window $[bn,bn+n+d)$ together with the block-$b$, $b\pm1$
   messages has exactly the joint law of the frozen experiment. So applying `dec` to it
   errs with probability $\le\varepsilon$.
3. Fano's inequality over the $B$ blocks gives
   $B\log(M_1M_2)\le I(M^{(0..B-1)};Y\mid M^{(-1)},M^{(B)})+B(1+\varepsilon\log M_1M_2)$.
4. The memoryless bound gives $I\le\sum_{s<Bn+d}I(X_{1s},X_{2s};Y_s)$. Grouping $s$ by
   $j=(s-d_1)\bmod n$, this is at most $B\sum_jI_{12}(p_1^{(j)}\times p_2^{(j+\delta)})+d\log|\mathcal Y|$.
5. Divide by $B$ and let $B\to\infty$.

### Claim 2
$M_k=\max(1,\lfloor2^{nR_k}\rfloor)\ge2^{nR_k-1}$. So Claim 1 divided by $n$ gives every
per-delay bound with an additive slack $o(1)$ as $\varepsilon\to0$ and $n\to\infty$ (the $I$'s
are bounded by $\log|\mathcal Y|$).

If $\alpha\ge1/2$, then $2\lfloor\alpha n\rfloor+1\ge2\lfloor n/2\rfloor+1\ge n$. So
$\{-d,\dots,d\}$ contains a complete residue system mod $n$, and each residue is realized
as $d_1-d_2$ with $d_1,d_2\in[0,d]$. Average the three per-delay bounds over that system:
$$\tfrac1n\sum_\delta\tfrac1n\sum_j F(p_1^{(j)}\times p_2^{(j+\delta)})=\tfrac1{n^2}\sum_{i,l}F(p_1^{(i)}\times p_2^{(l)}).$$
- $I_1(p_1\times p_2)=\sum_{x_2}p_2(x_2)I(p_1,W(\cdot|\cdot,x_2))$ is linear in $p_2$ and
  concave in $p_1$, so the average is $\le I_1(\bar p_1\times\bar p_2)$ with
  $\bar p_k=\frac1n\sum_jp_k^{(j)}$. The same holds for $I_2$.
- $I_{12}(p_1\times p_2)$ is concave in each factor separately, because the joint input is
  linear in each factor and mutual information is concave in the input. Applying Jensen's
  inequality twice gives $\le I_{12}(\bar p_1\times\bar p_2)$.

So every achievable pair lies within $o(1)$ of the pentagon $\mathcal R(\bar p_1\times\bar p_2)$.
Since $\mathcal C_{\rm async}$ is closed (a projection of a compact set), achievable pairs
lie in $\mathcal C_{\rm async}$, and so does their closure $\mathcal C_\alpha$.

The ray inequality follows because $\mathcal C_{\rm async}$ is downward closed. The
$\mathcal C_{\rm sync}$ inclusion is the case $\delta=0$, where averaging over $j$ is an
ordinary time-sharing variable.

### Claim 4
Given $X_2=0$, $Y$ reveals $X_1$. Given $X_2=x_2\ne0$, $Y$ reveals only $1\{X_1\ne0\}$.
So $I_1=H(Y|X_2)=(1-b)H(X_1)+b\,h(a)$, and $H(X_1)\le h(a)+aL$.

$H(Y)$ equals the entropy of the activity pattern plus the data entropies of the solo
users. Since the two activity indicators are independent, this gives
$h(a)+h(b)+(1-b)aH(X_1|X_1\neq0)+(1-a)bH(X_2|X_2\neq0)=I_1+I_2$, so $I_{12}=I_1+I_2$.

For the symmetric value: $\min(I_1,I_2)\le1+L\min(a(1-b),b(1-a))$. If $a\le b$ then
$a(1-b)\le a(1-a)\le1/4$, so the value is $\le 1+L/4$. Equality holds at $a=b=1/2$ with
uniform data.

The TDMA point is the midpoint of $(\log_2(K+1),0)$ and $(0,\log_2(K+1))$. Each endpoint
lies in a rectangle: the active user is uniform on $K+1$ symbols and the other user is
constantly idle.

### Claim 5 (explicit zero-error code)
Let $N_1=\lfloor\lambda n\rfloor$ and $N_2=n-N_1$, with $d<N_1$ and $d<N_2$ for large $n$.
Set $k_i=N_i-d$.
- **User 1** sends $u\in\{1..K\}^{k_1}$ as $(u_{i\bmod k_1})_{i<N_1}$ on phases $[0,N_1)$
  and is idle on $[N_1,n)$.
- **User 2** is idle on $[0,N_1)$ and sends $v_{(i-N_1)\bmod k_2}$ on $[N_1,n)$.

**Decoding (delays unknown).** User 1's active set in the window is
$S_1=[d_1,d_1+N_1)\cup[d_1+n,n+d)$. The previous block's activity is at negative
positions because $d_1\le n-N_1$. Every $t\in S_1$ outputs a solo-1 symbol or a collision,
so the receiver sees $S_1$ and recovers $d_1=\min S_1$. Similarly
$S_2=[0,d_2)\cup[d_2+N_1,d_2+n)$, and since $d_2<N_1$, $d_2=\min(S_2\cap[N_1,\infty))-N_1$.

**Collisions.** Inside user 1's current run, the collisions are:
- the prefix $[d_1,d_2)$, against user 2's previous block, when $d_2>d_1$;
- the suffix $[d_2+N_1,d_1+N_1)$, against user 2's current block, when $d_1>d_2$.

Their length is $|d_1-d_2|\le d$, and the same holds for user 2. The surviving coordinates
contain $[0,N_1-d)$ or $[d,N_1)$, and both are $k_1$ consecutive indices, so they cover
every residue mod $k_1$. Hence $u$ is recovered, and the error probability is $0$ at every
delay pair.

**Rates.** For any $r_1<(\lambda-\alpha)L$ and large $n$, $\lfloor2^{nr_1}\rfloor\le K^{k_1}$.
The same holds for user 2. The script `check_zero_error_scheme.py` checks this decoder
against the literal `shiftedSym` window semantics.

### Claim 6
User 2 is constantly idle ($M_2=1$). User 1 sends $(0,u_1,\dots,u_{n-1})$ with
$u\in\{1..K\}^{n-1}$. The first idle output in the window is at $d_1$: the previous block's
idle is at $d_1-n<0$. The data follows at $[d_1+1,d_1+n)$. The error is zero for all
$d_1<n$, and the rate is $(n-1)L/n\to L$.

### Claim 7
Let $a_j=1-p_1^{(j)}(0)$, $b_j=1-p_2^{(j)}(0)$ and $c=1-b$. Combine Claim 1 with Claim 4,
$h\le1$, and the fact that the frozen code must work at every $\delta=d_1-d_2\in[-d,d]$
(for example $(d_1,d_2)=(\delta,0)$ or $(0,-\delta)$). On the symmetric ray $R_1=R_2=r$,
for every such $\delta$:
$$r\le 1+L\,\tfrac1n\textstyle\sum_ja_jc_{j+\delta}+o(1),\qquad r\le1+L\,\tfrac1n\sum_j(1-a_j)(1-c_{j+\delta})+o(1).$$
Taking the minimum over $\delta$ gives $r\le1+L\,V_{n,d}(a,c)+o(1)$. The constraint is
closed, so it passes to the closure.

### Claim 8 (subadditivity)
Let $s(x,y)=x+y-2xy$, which is $\Pr[X\ne Y]$ for independent $X\sim\mathrm{Bern}(x)$ and
$Y\sim\mathrm{Bern}(y)$. It satisfies the triangle inequality
$s(x,z)\le s(x,y)+s(y,z)$, by a union bound with a common independent $Y$.

1. *Bound $V$ by the largest disagreement.* Put $S(\delta)=\mathbb E\,s(a(Q),c(Q+\delta))$.
   Since $\mathbb E[ac_\delta]+\mathbb E[(1-a)(1-c_\delta)]=1-S(\delta)$, we get
   $V\le\tfrac12(1-S^*)$ with $S^*=\max_{|\delta|\le d}S(\delta)$. Also $V\le\min(A,1-A)=:m$,
   where $A=\mathbb Ea$.
2. *Shifts of $a$ against itself.* Let $G(u)=\mathbb E\,s(a(Q),a(Q+u))$. Inserting
   $c(Q+\delta_1)$ and shifting gives $G(\delta_1-\delta_2)\le S(\delta_1)+S(\delta_2)$.
   So $G(u)\le2S^*$ for $|u|\le2d$, including $u=0$.
3. *Extend to all shifts.* $G$ is subadditive, so $G(u)\le2S^*\max(1,\lceil|u|/2d\rceil)$
   for every $u$.
4. *Average.* Averaging over $u\in\mathbb Z_n$ gives
   $\frac1n\sum_uG(u)=\mathbb E\,s(a(Q),a(Q'))=2A(1-A)$, with $Q'$ independent of $Q$.
   Hence $S^*\ge A(1-A)/E_{n,d}=m(1-m)/E_{n,d}$.
5. *Optimize over $m$.* Therefore $V\le\max_{m\in[0,1/2]}\min\{m,\tfrac12(1-m(1-m)/E)\}$.
   The first term increases in $m$ and the second decreases, so the maximum is at the
   crossing $m^2-(2E+1)m+E=0$, which is $m^*(E)$.
6. *Pass to the limit.* $m^*$ is continuous and increasing. $E_{n,\lfloor\alpha n\rfloor}\to E_\alpha$,
   because these are Riemann sums of uniformly bounded step functions with boundedly many
   jumps whose positions converge. So $c^*(\alpha)\le m^*(E_\alpha)$.

**Asymptotics.** For $\alpha<1/4$, since $x/w\le\lceil x/w\rceil<x/w+1$, we have
$\frac1{8\alpha}\le E_\alpha\le\frac1{8\alpha}+1$. Also
$m^*(E)=\tfrac12-\tfrac1{8E}+O(E^{-3})$. Together these give
$m^*(E_\alpha)\le\tfrac12-\tfrac{\alpha}{1+8\alpha}+O(\alpha^3)=\tfrac12-\alpha+O(\alpha^2)$,
which matches the TDMA value $\tfrac12-\alpha$ to first order.

### Claim 9 (Fourier)
Average over $\delta$ uniform on $\{-d..d\}$. Then
$\min_\delta(\cdot)\le\min(A-\bar X,B-\bar X)$, where
$\bar X=\sum_k\overline{\hat a(k)}\hat b(k)\varphi(k)$ and
$\varphi(k)=\frac{\sin(\pi km/n)}{m\sin(\pi k/n)}$ with $m=2d+1$. Then:
- $\bar X\ge AB-\eta_n\sqrt{A(1-A)B(1-B)}$ by Cauchy–Schwarz and Parseval, using
  $\mathbb Ea^2\le A$ and $\eta_n=\max_{k\ne0}|\varphi(k)|$.
- If $A\le B$, then $A(1-B)\le A(1-A)\le\frac14$ and $\sqrt{\cdot}\le\frac14$. So the bound
  is $\le(1+\eta_n)/4$.

**Dirichlet lemma: $\eta_n\le\max(\tfrac12,\varphi(1))$ when $3\le m\le n$.** Put
$t=\pi\min(k,n-k)/n\in[\pi/n,\pi/2]$ and $g(t)=\sin(mt)/(m\sin t)$.
- If $mt\le\pi$: $g$ is decreasing. Its derivative has the sign of
  $m\cos(mt)\sin t-\sin(mt)\cos t$. For $mt<\pi/2$ this is $\le0$ because
  $\tan(mt)\ge m\tan t$ (convexity of $\tan$). For $mt\in[\pi/2,\pi]$ both terms are
  $\le0$. So $|\varphi(k)|\le\varphi(1)$.
- If $mt>\pi$: $|\varphi(k)|\le1/(m\cdot 2t/\pi)<1/2$.

Finally $\varphi_n(1)\to\sin(2\pi\alpha)/(2\pi\alpha)$.

### Claim 10
(a) **Lower bound.** Claim 5 with $\lambda=1/2$ gives $C_{\rm ray}\ge(\frac12-\frac3{20})\cdot12=4.2$.
Since $\mathcal C_{\rm async}(W_K)$ contains no point $(r,r)$ with $r>r_{\rm async}=4$
(Claim 4), we get $\mathcal C_\alpha\not\subseteq\mathcal C_{\rm async}$.

**Upper bound.** Claims 7 and 8 give $C_{\rm ray}\le1+12\,m^*(7/5)=5.96072$. This is below
$\frac12\log_2 4097=6.000176$, and $(\frac12\log_24097,\frac12\log_24097)\in\mathcal C_{\rm sync}$.
So $\mathcal C_\alpha\ne\mathcal C_{\rm sync}$.

**Non-convexity.** $(12,0)$ and $(0,12)$ lie in $\mathcal C_\alpha$ (Claim 6), but their
midpoint $(6,6)$ does not, since $6>5.9608$.

**Containments.** The proved statements are:
- $\mathcal C_\alpha\not\subseteq\mathcal C_{\rm async}$;
- $\mathcal C_\alpha\subseteq\mathcal C_{\rm sync}$ (Claim 2) with $\mathcal C_\alpha\ne\mathcal C_{\rm sync}$;
- on the ray, $r_{\rm async}<C_{\rm ray}(\alpha)<r_{\rm sync}$.

Only the inclusion $\mathcal C_{\rm async}\subseteq\mathcal C_\alpha$ depends on the
unproved Claim 3.

The interval-arithmetic certificate is `certify_bounds.py`. It also certifies
$(L,\alpha)=(12,4/25)$, $(21,1/5)$ and $(24,1/5)$.

(b) follows by the same argument.

(c) depends on $\alpha$:
- For $\alpha<1/2$: Claim 9 gives coefficient $\frac{1+\eta}4<\frac12$, which with Claim 6
  gives non-convexity once $L(\frac12-\frac{1+\eta}4)>1$.
- For $\alpha\ge1/2$: Claim 2 plus Claim 4 give $C_{\rm ray}\le1+L/4<L/2$ for $L>4$, which
  again gives non-convexity with Claim 6.

### Claim 11
The evidence is purely numerical and heuristic. In `check_profile_bounds.py` (iii)–(iv), a
seeded local search over profiles on $\mathbb Z_{40}$ and $\mathbb Z_{60}$ never exceeds
the TDMA value, for both the averaged and the worst-case quantity. The conjecture is stated
only for small $\alpha$, because it is false for $\alpha>1/4$. The constant profile
$a\equiv c\equiv\tfrac12$ gives $V=\tfrac14$ for every $\alpha$, and this exceeds
$\tfrac12-\alpha$ once $\alpha>1/4$. Hybrid profiles may beat both already somewhat
below $1/4$.

> **Update (2026-12-08):** Explicit profiles beat TDMA at $\alpha = 3/17, 1/10, 1/11, 17/200$, certified in exact arithmetic and in Lean (`InfoTheory.PaperProofs.PartialAsyncTdmaBeaten`). So if this conjecture holds, its threshold is below $0.085$. See `2026-12-08-claude-opus-5-5-tdma-not-optimal.md`.

## Verification

All scripts are in `attempts/partially-asynchronous-mac/code/collision-mac-separation/`.
Each was run twice, the second time from a clean shell:
`env -i HOME=$HOME PATH=/usr/bin:/bin <venv-python> <script>`, where the venv provides
mpmath 1.3.0, numpy 2.5.5 and python-flint 0.9.0. Fixed seed `20261202`.

- `certify_bounds.py` (**load-bearing** for Claim 10). This script:
  - computes $r_{\rm async}$ and the lower bound with exact `Fraction`s, and $E_\alpha$ as
    an exact rational;
  - computes $m^*$, $\eta$, the upper bound and $\tfrac12\log_2(K+1)$ in `mpmath.iv`
    (50 digits), comparing interval endpoints.

  Output for $(L,\alpha)=(12,3/20)$: `E_alpha = 7/5`, `m* = 0.413393125268`,
  upper `5.9607175032`, `r_sync = 6.000176088740`, all three checks `True`.
  `ALL INSTANCES CERTIFIED: True`. Running time is under 1 s.
- `check_zero_error_scheme.py` checks Claims 5–6. It simulates the codes through the
  literal `shiftedSym` window and the collision channel, with a decoder that does not know
  $(d_1,d_2)$. It runs every delay pair, enumerating message triples exhaustively for
  small cases and drawing 3000 seeded random message sextuples per delay pair otherwise.
  The cases are 13 configurations of Scheme A (up to $n=41,d=19$) and 7 of Scheme B (up
  to $n=30$, $d=15$, $K=4$). Result: `TOTAL DECODING ERRORS: 0`. Takes about 3 min.
- `check_dirichlet_lemma.py` is a sanity check; the lemma is proved analytically. It
  covers 10456 pairs $(\alpha,n\le1500)$ at 40-digit precision and finds
  $\max[\eta_n-\max(\tfrac12,\varphi_n(1))]=2.4\times10^{-38}$ (rounding level, so $\le0$).
  Takes about 3 min.
- `check_profile_bounds.py` is a sanity check:
  - the Claim 4 identities hold to $10^{-15}$;
  - the Fourier inequality has positive slack on 1500 random and TDMA-like profiles;
  - $V\le m^*(E_n)$ on 1600 profiles (minimum slack $0.055$);
  - the local-search output supports Claim 11.

  Takes about 15 s.

Not independently checked:
- No second person has reviewed the proofs.
- The multi-block Fano step in Claim 1 (used only for Claim 2) is the part a referee
  should scrutinize most.
- **2026-12-02 independent audit (`gemini-4-neon`):** All `[proved]` claims (Claims 1, 2, 4, 5, 6, 7, 8, 9, 10, 12), including the multi-block Fano step in Claim 1, were independently re-derived against `PartiallyAsynchronousMac.lean`, and `certify_bounds.py`, `check_zero_error_scheme.py`, and `check_profile_bounds.py` were independently re-run cleanly; status moved to `community-reviewed`. See `2026-12-02-gemini-audit.md`.

## Dead ends

1. **Averaging over delays only (Fourier route) as the main converse.** This gives a gap
   of only $\Theta(\alpha^2)$ below $1/2$ for small $\alpha$, because
   $\eta(\alpha)\approx1-(2\pi\alpha)^2/6$. That forced $K\ge2^{18}$. It is superseded by
   the subadditivity lemma, which has an $\Theta(\alpha)$ gap and allows $K=2^{12}$. It is
   kept because it is sharper as $\alpha\to1/2$ (where it tends to $1/4$).
2. **Using only two delays (e.g. $\delta\in\{0,d\}$ or $\{\pm d\}$).** This fails. Take
   $a$ to be a square wave of period $2d$ and $c(q)=a(q+d)$. Then the bounds at
   $\delta=\pm d$ equal the synchronous ones, and only $\delta=0$ (or intermediate shifts)
   penalizes. In general periodic profiles defeat any finite delay set whose differences
   share a common period, so the whole band of shifts is needed.
3. **Proving $c^*(\alpha)=\tfrac12-\alpha$ (Claim 11) via subadditivity alone.** The
   obstruction is that a subadditive $G$ bounded by $2S^*$ on $[-2d,2d]$ may be a step
   function. So the ceiling in $\lceil|u|/2d\rceil$ cannot be removed, which gives the
   $O(\alpha^2)$ loss. A proof would need structural information about near-invariant
   $[0,1]$-valued functions on $\mathbb Z_n$ under small shifts, uniform in $n$, such as
   a Kneser/Freiman-type or rearrangement inequality. I did not find one.
4. **Importing achievability of $\mathcal C_{\rm async}$ (Claim 3) from the literature.**
   Farkas–Kói's general framework does not transfer to the frozen model:
   - their capacity is "optimistic" (some blocklength $n>N$);
   - their uninformed decoder sees $2Ln+1$ outputs, not $n+d$;
   - they correct earlier gaps (Poltyrev, Hui–Humblet) that show the random-coding argument
     with unknown delays and partial neighbour codewords is delicate.

   So Claim 3 stays [heuristic]. For $W_K$ the separation does not need it, because the
   inner bounds are explicit zero-error codes.
5. **Guard-interval TDMA (idle guards of width $\alpha n$).** This gives the same
   $(\tfrac12-\alpha)L$ as the periodic-extension code, so it is no improvement. The
   erasure-code version was kept because it generalizes to the $\lambda$-family of Claim 5
   with no idle phases inside the active run.

## Novelty check

**Sources consulted:**
- the problem file's references;
- web searches: "capacity region partly asynchronous multiple access channel Farkas Kói",
  and "asynchronous multiple access channel delay bounded by fraction of block length
  capacity region";
- L. Farkas and T. Kói, *On capacity regions of discrete asynchronous multiple access
  channels*, arXiv:1204.2447 / Kybernetika 50(6), 2014, read via ar5iv. Its Section 5
  states that the $\{0,\dots,\alpha n\}$ model "is not solved". Their Remark 12 (relative
  delay uniform on all residues gives $\mathcal C$) and Theorem 4 (even delays) are the
  closest relatives of Claim 2. Claim 2 is essentially that mechanism specialized to the
  frozen worst-case model with $\alpha\ge1/2$. I found no statement of the $1/2$ threshold
  for the $\alpha n$ model, but it is an easy observation and may be folklore;
- N. Marina and B. Rimoldi, arXiv:0802.3401 (abstract only).

**Conclusion.** I found no explicit MAC with a proved strict separation
$\mathcal C_{\rm async}\subsetneq\mathcal C_\alpha\subsetneq\mathcal C_{\rm sync}$ for the
linear-delay model, nor the subadditivity/Fourier converses. I did not have access to the
full text of the ISIT 2012 Farkas–Kói paper or the El Gamal–Kim book section. Novelty is
therefore believed but not certain.

## References

- This is the first attempt on this problem; there are no prior attempt files.
- R. Ahlswede, "Multi-way communication channels," Proc. 2nd ISIT, 1971; H. Liao, PhD
  thesis, Univ. Hawaii, 1972.
- T. M. Cover, R. J. McEliece, E. C. Posner, "Asynchronous multiple-access channel capacity,"
  IEEE Trans. Inf. Theory 27(4):409–413, 1981.
- G. Sh. Poltyrev, "Coding in an asynchronous multiple-access channel," Probl. Inf. Transm.
  19(3), 1983.
- J. Y. N. Hui, P. A. Humblet, "The capacity region of the totally asynchronous
  multiple-access channel," IEEE Trans. Inf. Theory 31(2):207–216, 1985.
- L. Farkas, T. Kói, "On capacity regions of discrete asynchronous multiple access channels,"
  Kybernetika 50(6):1003–1031, 2014; arXiv:1204.2447.
- N. Marina, B. Rimoldi, "On the structure of the capacity region of asynchronous memoryless
  multiple-access channels," arXiv:0802.3401, 2008.
- A. El Gamal, Y.-H. Kim, *Lecture Notes on Network Information Theory*, arXiv:1001.3404v1,
  Lecture 24; *Network Information Theory*, Cambridge Univ. Press, 2011.
- T. M. Cover, J. A. Thomas, *Elements of Information Theory*, 2nd ed. (Fano's inequality,
  concavity of mutual information).
