---
problem: correlated-sources-over-bc
date: 2026-12-02
attempter: claude-opus-5-5
model: claude-opus-5-5
type: new-bound
status: unverified
---

## Summary

Han and Costa's triangular source over the Blackwell channel is the standard example where
source–channel separation fails, but only one fact about it was known: separation cannot reach
ratio 1. This attempt puts numbers on it. Uncoded transmission reaches the optimal ratio
$\rho^*=1$, and in the frozen Lean statement `optimalBcTransmissionRatio = 1` for this rational
instance (Claim 1). The best separation-based ratio satisfies
$0.876996 \le \rho_{\rm sep} \le 0.877382$ (Claims 4–5, ball arithmetic). So separation loses at
least 12.26 % of the optimal ratio.

The same tooling gives a second result. For a rational source whose private parts are
conditionally independent given its Gács–Körner common part, sent over the same channel, we
certify $\rho^* \in [0.635781, 0.635857]$. The usual single-input cut-set bound is
$\ge 0.676542$, so it is strictly loose there (Claim 6).

On the frozen `Statement` (computability of $\rho^*_{\rm BC}$), we sketch that $\rho^*$ is
computable on the decidable class "deterministic DMBC, and $U - C - V$ with $C$ the Gács–Körner
common part" (Claim 7). None of this decides the `Statement`.

## Approach

The two channel regions are known exactly for deterministic BCs:

- the Gray–Wyner source region;
- the deterministic-BC capacity region with a common message (Han 1981). We re-derive it in
  Claim 3, with a converse that also yields the joint source–channel coding (JSCC) common-part
  converse, Claim 2.

So the separation ratio $\rho_{\rm sep}$ of the Han–Costa example, and the exact $\rho^*$ on the
Markov common-part class, are finite-dimensional optimisations over distributions on a
2-simplex. On the Blackwell channel, $X \leftrightarrow (Y_1,Y_2)$ is a bijection onto
$\{00,01,11\}$, which is exactly the support of the triangular source. Every quantity is then a
signed sum of $\varphi(t)=-t\log_2 t$ terms in the coordinates of the simplex
$\{(s_0,s_1,s_2)\}$.

- **Upper bounds.** We use Lagrangian weak duality. One affine tangent per concave or convex
  envelope reduces each bound to a maximum or minimum of an explicit function on the simplex.
  These are certified by a dyadic branch-and-bound in python-flint `arb` ball arithmetic
  (`simplexbnb.py`).
- **Lower bounds.** We evaluate explicit rational distributions in ball arithmetic.

## Claims

1. **[proved]** Take the triangular source, with Lean weights `w 0 0 = w 0 1 = w 1 1 = 1`,
   `w 1 0 = 0`, so $a=b=2$. Take the Blackwell channel, with weights `v 0 0 0 = v 1 0 1 = v 2 1 1 = 1`
   and all other entries `0`, so $c=3$, $d=e=2$; that is, $x=0\mapsto(0,0)$, $x=1\mapsto(0,1)$,
   $x=2\mapsto(1,1)$. For this pair,
   `optimalBcTransmissionRatio (sourceOfWeights w _) (dmbcOfWeights v _) = 1` exactly.
2. **[proved]** *Common-part JSCC converse, any DMBC.* Let $C$ be the Gács–Körner common part of
   $(U,V)$. If $P_{UV}$ is transmissible over $W$ at ratio $\rho$ (in the sense of
   `IsBcTransmissibleAtRatio`), then there is a $p(w,x)$ with $W - X - (Y_1,Y_2)$ such that
   $$\rho H(C)\le \min_j I(W;Y_j),\qquad \rho H(U)\le I(X;Y_1),\qquad \rho H(V)\le I(X;Y_2),$$
   $$\rho H(U,V)\le \min_j I(W;Y_j)+I(X;Y_1Y_2\mid W).$$
   This is a special case of the Gohari–Anantharam outer bound (Khezeli–Chen 2015, Thm. 2). We
   reprove it under the Lean operational definition.
3. **[proved]** *(Han 1981.)* For a deterministic BC, the common-message capacity region
   $\mathcal C(W)$ is the union over $p(w,x)$ of the triples $(R_0,R_1,R_2)\ge 0$ with
   $$R_0\le \min_j I(W;Y_j),\quad R_0+R_1\le H(Y_1),\quad R_0+R_2\le H(Y_2),\quad
   R_0+R_1+R_2\le \min_j I(W;Y_j)+H(Y_1Y_2\mid W).$$
   This result is known; a short proof is included because Claims 4–6 rely on its exact form.
4. **[proved]** *(computer-assisted)* For the instance of Claim 1, the informational-separation
   ratio satisfies $\rho_{\rm sep}\le 0.877381789613858\ldots < 0.877382$.
5. **[proved]** *(computer-assisted)* For the same instance, $\rho_{\rm sep}\ge 0.876996926858567\ldots$.
   Hence $\rho^*-\rho_{\rm sep}\ge 0.122618$.
6. **[proved]** *(computer-assisted)* Take the common-part source with weights `w 0 0 = 4`,
   `w i j = 7` for $i,j\in\{1,2\}$, and all other entries `0` (total 32). Here
   $C=\mathbf 1\{U\ge1\}$, and $U - C - V$ holds. Over the Blackwell channel,
   $$0.635781198 \le \rho^* \le 0.635856303,\qquad \rho_{\rm cs}\ge 0.676542719,$$
   where
   $\rho_{\rm cs}=\max_{p(x)}\min\{I(X;Y_1)/H(U),\,I(X;Y_2)/H(V),\,I(X;Y_1Y_2)/H(UV)\}$ is the
   single-input cut-set bound. So the cut-set bound is strictly loose, by at least 6.0 %.
7. **[sketch]** Let $\mathcal K$ be the set of rational instances where $W$ is deterministic
   (every row of `v` has exactly one nonzero entry) and $U - C - V$ holds. Membership in
   $\mathcal K$ is decidable, and on $\mathcal K$
   $$\rho^*=\max_{p(w,x),\,|\mathcal W|\le|\mathcal X|+2}\min\Big\{\tfrac{\min_j I(W;Y_j)}{H(C)},\tfrac{H(Y_1)}{H(U)},\tfrac{H(Y_2)}{H(V)},\tfrac{\min_jI(W;Y_j)+H(Y_1Y_2|W)}{H(UV)}\Big\}$$
   (a term is dropped when its denominator is 0). This value is a computable real, uniformly in
   the instance. Hence some Turing machine answers every `Statement` query whose instance lies in
   $\mathcal K$. This does **not** decide `Statement`, which quantifies over all instances.
8. **[heuristic]** The deterministic-BC common-message region (Claim 3) is essential to
   Claim 4. Replace it by cut-set-type channel constraints only, namely
   $R_0+R_1+R_2\le\log_2 3$ and $R_0+R_j\le 1$, which imply $2R_0+R_1+R_2\le 2$. Floating-point
   search then gives only $\rho_{\rm sep}\lesssim 0.9608$ for the Claim 1 instance.

## Details

### Claim 1
**Lower bound.** For $\rho\le1$ and $k=\lfloor\rho n\rfloor\le n$, use uncoded transmission:
`enc s i` $=\iota(s_i)$ for $i<k$ and $0$ otherwise, where $\iota(0,0)=0$, $\iota(0,1)=1$,
$\iota(1,1)=2$ (and $\iota(1,0)$ arbitrary). Then $(Y_{1i},Y_{2i})=s_i$ whenever
$s_i\ne(1,0)$. So the decoders `dec₁ y i = y₁ i`, `dec₂ y i = y₂ i` err only on source words
containing $(1,0)$, an event of probability $0$. Hence `bcJsccError = 0` and every $\rho\in[0,1]$
is transmissible.

**Upper bound.** Take a code with $k=\lfloor\rho n\rfloor$ and error $\le\delta$. Fano's
inequality for the joint estimate of $S^k=(U^k,V^k)$, on an alphabet of size $4^k$, gives
$$k\log_2 3=H(S^k)\le I(S^k;Y^n)+1+2\delta k\le H(Y_1^nY_2^n)+1+2\delta k\le n\log_2 3+1+2\delta k.$$
The last step holds because the Blackwell outputs lie in $\{00,01,11\}^n$. Suppose $\rho>1$.
Pick $\delta$ with $\rho(\log_2 3-2\delta)>\log_2 3$. Then
$\lfloor\rho n\rfloor(\log_23-2\delta)\le n\log_23+1$ fails for large $n$. So the transmissible
set is exactly $[0,1]$, and its `sSup` is $1$. (The certificate's `bcTransmissibleSet_bddAbove`
already gives boundedness.)

### Claim 2
Fix codes with $k=\lfloor\rho n\rfloor$ and error $\delta_n\to0$. Such codes can be extracted
from the $\forall\delta\,\exists N\,\forall n\ge N$ definition along a diagonal sequence. Every
$\epsilon_n$ below denotes a Fano term with $\epsilon_n\to0$. Since $C=f(U)=g(V)$, both receivers
decode $C^k$ with error $\le\delta_n$.

Set $W_i=(C^k,Y_1^{i-1},Y_2^{i-1})$. Then $W_i - X_i - Y_i$ holds, because the channel is
memoryless and used without feedback, and $X^n$ is a function of the source.

**Common-part bound.** For $j=1,2$,
$$kH(C)\le I(C^k;Y_j^n)+k\epsilon_n\le\sum_i I(C^k,Y_j^{i-1};Y_{ji})+k\epsilon_n\le\sum_iI(W_i;Y_{ji})+k\epsilon_n .$$

**Joint-entropy bound.** Since $C$ is a function of $U$, $kH(UV)=H(C^k)+H(U^kV^k|C^k)$. Fano's
inequality and data processing give
$$H(U^kV^k|C^k)\le I(X^n;Y^n|C^k)+k\epsilon_n=\sum_i\big[H(Y_i|W_i)-H(Y_i|X_i)\big]+k\epsilon_n=\sum_i I(X_i;Y_i|W_i)+k\epsilon_n .$$

**Individual bounds.** $kH(U)\le I(X^n;Y_1^n)+k\epsilon_n\le\sum_iI(X_i;Y_{1i})+k\epsilon_n$, and
likewise for $V$.

Now let $Q$ be uniform on $[n]$, $W=(W_Q,Q)$ and $X=X_Q$. Then $I(W_Q;Y_{jQ}|Q)\le I(W;Y_j)$,
and $\frac1n\sum_iI(X_i;Y_{1i})\le I(X;Y_1)$ by concavity in $p(x)$. All four inequalities then
hold for one common $p(w,x)$, up to $\epsilon_n$. By the support lemma, $|\mathcal W|\le|\mathcal X|+2$
suffices: it preserves $p(x)$, $H(Y_1|W)$, $H(Y_2|W)$ and $H(Y|W)$. The feasible set is therefore
compact, and passing to the limit gives the claim.

### Claim 3
**Converse.** Same steps as Claim 2, with $M_0$ in place of $C^k$ and
$W_i=(M_0,Y_1^{i-1},Y_2^{i-1})$:
- $nR_0\le I(M_0;Y_j^n)+n\epsilon_n$;
- $n(R_0+R_1+R_2)\le I(M_0;Y_1^n)+H(Y^n|M_0)+2n\epsilon_n$, and the same with $Y_2^n$, where
  $H(Y^n|M_0)=\sum_iH(Y_i|W_i)$;
- $n(R_0+R_j)\le H(Y_j^n)$.

**Achievability.** Use Marton's inner bound with a common message (El Gamal–Kim, Ch. 8) with
$U_0=W$, $U_1=Y_1$, $U_2=Y_2$; a randomised $p(x|w,y_1,y_2)$ is handled by channel prefixing.
Its five constraints become:
- $R_0+R_1\le H(Y_1)$ and $R_0+R_2\le H(Y_2)$;
- $R_0+R_1+R_2\le I(W;Y_1)+H(Y|W)$ and $R_0+R_1+R_2\le I(W;Y_2)+H(Y|W)$;
- $2R_0+R_1+R_2\le I(W;Y_1)+I(W;Y_2)+H(Y|W)$.

The last one is the sum of $R_0\le I(W;Y_2)$ and $R_0+R_1+R_2\le I(W;Y_1)+H(Y|W)$. So the outer
region is contained in Marton's region, and the two coincide.

### Claims 4–5 (separation ratio)
**Definition.** $\rho_{\rm sep}=\sup\{\rho:\ \rho\,\mathcal R_{\rm GW}(P_{UV})\cap\mathcal C(W)\neq\emptyset\}$.
Here $\mathcal R_{\rm GW}$ is the Gray–Wyner region per source symbol: the union over $W_s$ of
the orthants above $(I(UV;W_s),H(U|W_s),H(V|W_s))$. This is "informational separation" in
Tuncel's sense: a Gray–Wyner source code followed by a BC code for a common message and two
private messages. Han–Costa, as reported by Choi–Pradhan Sec. 2.4 and Khezeli–Chen Sec. IV,
showed $\rho=1$ is infeasible for this instance, hence $\rho_{\rm sep}<1$ by closedness. No
numerical value of $\rho_{\rm sep}$ was given there.

**Coordinates.** On the source side,
$\sigma=(\sigma_{00},\sigma_{01},\sigma_{11})$ with $U=1\iff 11$ and $V=0\iff 00$. On the channel
side, $\pi=(\pi_0,\pi_1,\pi_2)$ with $Y_1=1\iff x=2$ and $Y_2=0\iff x=0$. Write
$h(t)=\varphi(t)+\varphi(1-t)$, and let $a=I(UV;W_s)$ and $b=I(U;V|W_s)$.

**Upper bound (Claim 4).** Suppose $\rho\mathcal R_{\rm GW}\cap\mathcal C\ne\emptyset$. Claim 3
together with the Gray–Wyner converse gives $\rho a\le\bar I$ and
$\rho(\log_23+b)\le \bar I+H(Y|W)$, where $\bar I=\tfrac12(I(W;Y_1)+I(W;Y_2))\ge\min_j I(W;Y_j)$.
Multiply the first inequality by $\lambda_0\ge0$ and add the second. With $c=(1+\lambda_0)/2$,
$$\rho\Big[(1+\lambda_0)\log_23+\textstyle\sum_w p_w\,d(\sigma_w)\Big]\le A(\pi)+\textstyle\sum_wp_wB(\pi_w),$$
where
$$d=-(1+\lambda_0)H+h(\sigma_{00})+h(\sigma_{11}),\qquad A=c\,[h(\pi_0)+h(\pi_2)],\qquad B=-c\,[h(\pi_0)+h(\pi_2)]+H .$$
Insert affine tangents $\ell$ (for $B$) and $L$ (for $d$); they are exact on the averages
$\sum p_w\sigma_w=P$ and $\sum p_w\pi_w=\pi$. This gives
$$\rho_{\rm sep}\le\frac{\max(A+\ell)+\max(B-\ell)}{(1+\lambda_0)\log_23+L(P)+\min(d-L)} .$$
We use $\lambda_0=79/200$, $\ell=-0.5832\,(s_0+s_2)$ and $L=0.6183\,(s_0+s_2)$. The script
`cert_sep_upper.py` certifies $\max(A+\ell)\le 0.89516$, $\max(B-\ell)\le0.69994$ and
$\min(d-L)\ge-0.80520$ on the whole simplex, which gives $\rho_{\rm sep}\le0.8773818$.

The multipliers on $R_0+R_j\le H(Y_j)$ were set to $0$; the floating-point dual optimum put
them at $0$. The floating-point dual value at this $\lambda_0$ is $0.877353$.

**Lower bound (Claim 5).** `cert_lower.py` part (I) uses explicit rational $p(w_s|u,v)$, with
$|\mathcal W_s|=3$, and explicit $p(w,x)$, with $|\mathcal W|=3$. Gray–Wyner achievability plus
Claim 3 achievability show that every
$\rho<\min\{m/a,\ H(Y_1)/(a+H(U|W_s)),\ H(Y_2)/(a+H(V|W_s)),\ (m+H(Y|W))/(\log_23+b)\}$
is separation-feasible, where $m=\min_jI(W;Y_j)$. The certified value is $0.8769969\ldots$.

### Claim 6
**Upper bound.** By Claim 2, $\rho H(C)\le\bar I$ and $\rho H(UV)\le\bar I+H(Y|W)$. Hence
$\rho(\mu_0H(C)+H(UV))\le\max(A+\ell)+\max(B-\ell)$, with the same $A,B$ as above and
$c=(1+\mu_0)/2$. With $\mu_0=257/625$ and $\ell=-0.5637(s_0+s_2)$, `cert_commonpart_upper.py`
certifies $0.92465+0.67585$ over $\mu_0h(1/8)+h(1/8)+7/4$, which gives $\le0.6358563$.

**Lower bound.** Since $U-C-V$, the separation scheme with $W_s=C$ needs rates
$\rho(H(C),H(U|C),H(V|C))$, and $H(U|C)+H(V|C)+H(C)=H(UV)$. So Claim 3 with the explicit
$p(w,x)$ in `cert_lower.py` (II) shows every $\rho<0.635781198$ is achievable. This is
Khezeli–Chen Cor. 3. Its "if" direction uses a separation scheme, and the non-uniformity of the
source indices is handled in the standard way, e.g. through the equality of the maximal-error
and average-error BC capacity regions (Willems 1990).

**Cut-set value.** At $\pi=(0.3824,0.2352,0.3824)$, the value
$\min\{h(0.3824)/H(U),H(\pi)/H(UV)\}$ is $0.6765427$, certified in `cert_lower.py` (III).

### Claim 7 (sketch)
- **Membership.** Membership in $\mathcal K$ is decidable with exact rationals. Compute the
  connected components of the bipartite support graph of $w$; these give $C$. Then test
  $P(u,v)P(c)=P(u,c)P(v,c)$.
- **Formula.** The displayed formula equals $\rho^*$. The converse is Claim 2. Achievability is
  as in Claim 6: separation with $W_s=C$ plus Claim 3. The cardinality bound
  $|\mathcal X|+2$ comes from the support lemma, as in Claim 2.
- **Computability.** The objective is continuous on a compact product of simplices. It has an
  explicit modulus of continuity: entropy continuity, $|H(p)-H(q)|\le\|p-q\|_1\log(|\mathcal A|/\|p-q\|_1)$
  for $\|p-q\|_1\le1/2$, and positive constant denominators. A grid search with mesh $\eta$ and
  ball-arithmetic evaluation therefore brackets $\rho^*$ within any prescribed tolerance, and a
  Turing machine can answer every threshold query with promise gap $1/\mathrm{prec}$.

This is routine but not written out in full, hence `[sketch]`. It follows from known theorems
(Khezeli–Chen Cor. 3, Han 1981) and is recorded only to locate a computable subclass of the
frozen `Statement`.

### Claim 8
`explore/cutset_type_sep_bound.py` maximises
$\min\{\log_23/(\log_23+b),\ 2/(\log_23+a+b),\ 1/(a+H(U|W_s)),\ 1/(a+H(V|W_s))\}$ over
$|\mathcal W_s|\le4$ with Nelder–Mead, giving $0.960839$. This is floating-point and
local-search only, hence `[heuristic]`.

The naive variant at $b=0$ ($U\perp V\mid W_s$) gives $2/(\log_23+C_W)$, with Wyner common
information $C_W$. It recovers the Han–Costa infeasibility at $\rho=1$, but trading a little
$b>0$ for a smaller $a$ already pushes the bound to $\approx0.96$. The constraint
$R_0\le\min_jI(W;Y_j)$ in the *same* $W$ as the sum-rate constraint is what brings it down to
0.8774.

## Verification

All load-bearing numerics are in
`attempts/correlated-sources-over-bc/code/blackwell-separation-gap/`. They use python-flint
0.9.0 `arb` balls and exact `fmpq` inputs; the run used numpy 2.5.5 and mpmath 1.3.0 in the same
environment, but neither is used by the certificates.

- `simplexbnb.py` is a certified branch-and-bound on the 2-simplex. For each dyadic box it
  encloses $\varphi$ over the box's coordinate intervals. This uses concavity: the range is the
  union of the endpoint values, plus the peak $1/(e\ln2)$ if $1/e$ may lie inside. It prunes
  only when the enclosure is certainly below the target. Boxes are intersected with the simplex
  through the $s_1$ range $[\max(0,1-x_1-y_1),\,1-x_0-y_0]$.
- `negative_control.py` checks that targets slightly *below* the true extrema (by
  $1.2\times10^{-4}$ to $1.9\times10^{-4}$) are **not** certified.
- `cert_sep_upper.py` certifies Claim 4. `cert_commonpart_upper.py` certifies the upper bound in
  Claim 6. `cert_lower.py` certifies Claim 5 and the two lower bounds in Claim 6.

All four scripts were re-run from a clean shell
(`cd .../blackwell-separation-gap && env -i HOME=$HOME PATH=/usr/bin:/bin <venv>/bin/python -B <script>`,
where `<venv>` has python-flint 0.9.0), with these outputs:

```
=== cert_sep_upper.py           (108 s)
max(A+ell) <= 22379/25000 : True  (324093 boxes)
max(B-ell) <= 34997/50000 : True  (3770517 boxes)
min(d-L)   >= -2013/2500 : True  (5844421 boxes)
certified: rho_sep <= [0.87738178961386 +/- 5.15e-15]
=== cert_commonpart_upper.py    (8 s)
max(A+ell) <= 18493/20000 True 60861 boxes
max(B-ell) <= 13517/20000 True 671301 boxes
certified: rho* <= [0.635856302249561 +/- 7.69e-16]
=== cert_lower.py               (<1 s)
(I)  certified: rho_sep >= [0.876996926858567 +/- 1.06e-16]
(II) certified: rho* >= [0.635781198376757 +/- 3.83e-16]
(III) certified: rho_cs >= [0.676542719339686 +/- 3.50e-16]
=== negative_control.py         (2 s)
negative controls passed
```

`explore/` holds the floating-point searches. They are not load-bearing; they only *found* the
multipliers, tangents and distributions.
- `search_sep_primal.py` (seed 1, $|\mathcal W_s|=|\mathcal W|\le5$) gave 0.876315.
- `search_lower.py` (seed 5) gave 0.876998 and 0.635781.
- `dual_search.py` and `dual_search_commonpart.py` use a 500-grid on the simplex. They gave the
  dual optimum $0.87735$ at $\lambda_0\approx0.39$–$0.40$, and $0.635780$ at $\mu_0\approx0.4112$.
- `search_commonpart.py` compares the cut-set value and $\rho^*$ for $q\in\{1/8,\dots,3/4\}$.

The mathematical parts of Claims 1–3 were checked by hand only. No Lean was run, per
instructions.

**Weakest steps.**
1. Claims 4–5 rest on the cited theorems: the Gray–Wyner converse, Han's deterministic-BC
   region (reproved in Claim 3, but via Marton's inner bound as cited), and the standard
   definition of informational separation. A different operational notion of "separation"
   would need its own argument.
2. Claim 7 is only sketched.

## Dead ends

- **Naive Lagrangian with equal weights on the $R_0$ and sum-rate constraints.** We used the
  identity $a+b\ge I(U;V)$, i.e. $I(UV;W_s)+I(U;V|W_s)\ge I(U;V)$, giving
  $\rho\le\max_{p(w,x)}[H(Y)+\min_jI(W;Y_j)-\max_jI(W;Y_{\bar j}|Y_j)]/(\log_23+I(U;V))$.
  The bound is $\ge 2/1.8366>1$ and so useless. The obstruction: on inputs $\{0,2\}$ the
  Blackwell channel carries one common bit ($Y_1=Y_2$), so the numerator reaches 2. The common
  multiplier $\lambda_0$ must be strictly below the sum-rate multiplier; the optimum is
  $\lambda_0\approx0.395$.
- **Cut-set-type channel constraints only (Choi–Pradhan's style of argument).** These give only
  $\approx0.961$ (Claim 8). They are enough for infeasibility at $\rho=1$ but not for a good
  quantitative bound.
- **Closing the remaining gap $[0.876997,0.877382]$.**
  - The floating-point dual optimum with symmetric averaging $\theta=\tfrac12$ (using
    $\bar I$ in place of $\min_j$) stalls at 0.877353.
  - Adding multipliers for $R_0+R_j\le H(Y_j)$ does not help; the optimiser sets them to 0.
  - The primal search (two independent runs, auxiliaries up to size 5) reached 0.876998.

  The residual $\approx3.5\times10^{-4}$ is the duality gap from replacing $\min_j$ by an
  average with one global $\theta$, or simply an incompletely optimised primal; we did not
  determine which. Asymmetric $\theta$, or a two-$\theta$ (piecewise) dual, was not tried.
- **Exact $\rho^*=1$ beyond cut-set for non-uniform triangular-support sources.** We looked for
  sources $\sigma$ on $\{00,01,11\}$ where the Khezeli–Chen Thm. 6 condition
  $\rho\,\mathcal C(p_\sigma)\subseteq\mathcal C(W)$ pins $\rho^*=1$ while the cut-set bound
  allows $\rho>1$. For directions with no common-rate weight, the condition reduces to the
  cut-set Pareto condition; for $\sigma=((1-s)/2,(1-s)/2,s)$ it gives $\rho^*=1$ exactly as
  cut-set does. Common-rate-weighted directions were not finished. Deciding them needs an
  *exact* optimality certificate for $\sigma$, since a tolerance would not give $\rho^*=1$. This
  remains open here.

## Novelty check

Searches made (web search, 2026-12-02): "deterministic broadcast channel common message capacity
region Marton tight"; "correlated sources deterministic broadcast channel lossless transmission
separation Blackwell channel example"; "outer bound broadcast channel correlated sources
Gács–Körner common part … Kang Ulukus". We read the full text of Khezeli–Chen
(arXiv:1505.01133), Sections III–V, and the relevant section of Choi–Pradhan (arXiv:cs/0608006).
We read only the abstract of Qiu–Chen–Poor (arXiv:2609.23322, Sep. 2026).

- **Known.** All of the following are in the literature, and we claim no novelty for them:
  - the qualitative separation failure (Han–Costa 1987; Choi–Pradhan's Sec. 2.4 computation
    giving $2R_0+R_1+R_2\ge\log_23+2/3$);
  - the deterministic-BC common-message region (Han 1981);
  - the common-part outer bound (Gohari–Anantharam, as Khezeli–Chen Thm. 2);
  - optimality of separation when $U-C-V$ (Khezeli–Chen Cor. 3).
- **Believed new.** The quantitative separation interval
  $\rho_{\rm sep}\in[0.876996,0.877382]$ for the Han–Costa example, with a certified gap
  $\ge 0.1226$ to $\rho^*=1$. We also believe new the certified brackets in Claim 6, including
  strict looseness of the single-input cut-set bound by $\ge 0.0406$. In the sources we read,
  the example is treated only at $\rho=1$ (bandwidth expansion $\kappa=1$). We could not access
  Han–Costa 1987 itself; it is cited through Choi–Pradhan and Khezeli–Chen.
- **Not checked.** We did not locate the Kang–Ulukus BC outer bound mentioned in the task
  brief, so we make no claim about it. The problem file attributes JSCC outer bounds to
  "Gohari–Anantharam 2012, *Evaluation of Marton's inner bound…*". Khezeli–Chen instead
  attribute the BC-with-correlated-sources outer bound to Gohari–Anantharam, Allerton 2008 and
  *Infeasibility proof via information state*, IEEE TIT 2014. That catalog citation may deserve
  a check; we did not edit it.

## References

- T. S. Han and M. H. M. Costa, "Broadcast channels with arbitrarily correlated sources," *IEEE
  Trans. Inf. Theory*, vol. 33, no. 5, pp. 641–650, 1987. (Not read directly; content via the
  two papers below.)
- T. S. Han, "The capacity region for the deterministic broadcast channel with a common message,"
  *IEEE Trans. Inf. Theory*, vol. 27, no. 1, pp. 122–125, 1981. (Cited via Khezeli–Chen.)
- K. Khezeli and J. Chen, "Outer bounds on the admissible source region for broadcast channels
  with correlated sources," arXiv:1505.01133, 2015 (Thm. 2, Thm. 6, Cor. 3, Blackwell example
  in Sec. IV).
- S. Choi and S. S. Pradhan, "A graph-based framework for transmission of correlated sources over
  broadcast channels," arXiv:cs/0608006, 2006 (Sec. 2.4, the triangular source over Blackwell).
- A. A. Gohari and V. Anantharam, "Infeasibility proof via information state," *IEEE Trans. Inf.
  Theory*, vol. 60, no. 10, pp. 5992–6004, 2014. (Cited via Khezeli–Chen.)
- G. Kramer and C. Nair, "Comments on 'Broadcast channels with arbitrarily correlated sources',"
  *Proc. IEEE ISIT*, pp. 2777–2779, 2009.
- R. M. Gray and A. D. Wyner, "Source coding for a simple network," *Bell Syst. Tech. J.*,
  vol. 53, no. 9, pp. 1681–1721, 1974.
- K. Marton, "A coding theorem for the discrete memoryless broadcast channel," *IEEE Trans. Inf.
  Theory*, vol. 25, no. 3, pp. 306–311, 1979; and A. El Gamal and Y.-H. Kim, *Network Information
  Theory*, Cambridge Univ. Press, 2011, Ch. 8 (Marton with common message), Ch. 14.
- E. Tuncel, "Slepian–Wolf coding over broadcast channels," *IEEE Trans. Inf. Theory*, vol. 52,
  no. 4, pp. 1469–1482, 2006 (informational vs. operational separation).
- F. M. J. Willems, "The maximal-error and average-error capacity region of the broadcast channel
  are identical: a direct proof," *Problems of Control and Information Theory*, vol. 19, no. 4,
  1990 (page numbers not verified).
- Y. Qiu, W. Chen, and H. V. Poor, "The deterministic broadcast channel revisited: a bipartite
  graph approach," arXiv:2609.23322, 2026 (abstract only).
- No prior attempts exist in `attempts/correlated-sources-over-bc/`. The Lean statement and
  certificate read were `lean/InfoTheory/Problems/CorrelatedSourcesOverBc.lean` and
  `lean/InfoTheory/Known/Certificates/CorrelatedSourcesOverBc.lean`.
