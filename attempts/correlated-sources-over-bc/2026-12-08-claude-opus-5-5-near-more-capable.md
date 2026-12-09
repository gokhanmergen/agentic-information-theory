---
problem: correlated-sources-over-bc
date: 2026-12-08
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

On a more-capable broadcast channel the exact admissible region is known: Kramer, Liang and Shamai
(ITA 2009, Theorem 4). On that class, layered separation is optimal, with $V$ sent as a common
message and $U$ given $V$ as a private message. The problem file does not record this result, and
the 2026-12-06 gemini attempt credits it to other sources. Claims 1 and 2 restate it in the frozen
ratio convention.

The new result (Claim 3) makes this exactness robust. For **every** two-receiver DMBC $W$ and every
source,
$$
\Gamma_0\;\le\;\rho_{\rm sep}\;\le\;\rho^*_{\rm BC}\;\le\;\Gamma_0+\frac{\Delta(W)}{H(U,V)},
$$
where:
- $\Gamma_0$ is the single-letter superposition ratio. It is a computable real.
- $\Delta(W)$ is an explicit total-variation "more-capable defect" of the two receiver marginals.
  It vanishes exactly on the more-capable class.

Consequences:
- Separation loses at most $\Delta/H(U,V)$ in the frozen ratio.
- Any instance attaining the worst-case separation constant $(3-\sqrt2)/2$ must be far from more
  capable in this sense.
- There is a halting algorithm that answers every frozen threshold query correctly whenever the
  promise gap $1/\mathrm{prec}$ exceeds $\Delta/H(U,V)$ (Claim 4, sketch).

The frozen computability `Statement` remains open.

## Approach

Resolving the frozen `Statement` would compute the general DMBC capacity region. This follows from
the reduction in Claim 5 of `2026-12-03-codex-wave-correlated-bc.md`. That reduction stands, so I
did not attempt a full resolution.

The strongest open threads are the following:
- the separation-constant work (`2026-12-06-gemini-4-neon-exact-separation-constant.md`);
- its Lean audit (`2026-12-07-gpt-2-separation-formalization.md`);
- the channel-continuity bound of `2026-12-03-codex-attack-correlated-bc.md`, Claim 3.

The separation constant is attained by deterministic graph channels. Separation is exact on
more-capable channels. So the natural question is what lies in between: does near-more-capability
force near-optimality of separation, with an explicit modulus? The converse step that needs the
more-capable property is the bound $H(U,V)\lesssim I(X;Y_1)$. In that step the property is used
only conditionally on $U^k$, so a letterwise coupling to a more-capable pair of marginals transfers
it with an additive Fano penalty.

## Claims

Notation:
- $S=(U,V)$ with $H(U,V)>0$. Receiver 1 wants $U$ from $Y_1$, and receiver 2 wants $V$ from $Y_2$.
- $\rho^*=\rho^*_{\rm BC}$ is `optimalBcTransmissionRatio`.
- $\rho_{\rm sep}$ is the Gray–Wyner separation ratio of the gemini attempt.
- A DMC pair $(\tilde W_1,\tilde W_2)$ on input $\mathcal X$ is **more capable** ($\tilde W_1\succeq_{\rm mc}\tilde W_2$) if $I(X;\tilde Y_1)\ge I(X;\tilde Y_2)$ for every $p_X$.
- $F_b(\delta)=h_2(\theta)+\theta\log_2(b-1)$ with $\theta=\min(\delta,1-1/b)$, and $F_1=0$. This is the function used in `2026-12-03-codex-attack-correlated-bc.md`.

For $\Delta\ge0$ define
$$
\Gamma_\Delta(P,W)=\max_{p(w,x),\ |\mathcal W|\le|\mathcal X|+1}\min\Big\{\frac{I(W;Y_2)}{H(V)},\ \frac{I(W;Y_2)+I(X;Y_1|W)}{H(U,V)},\ \frac{I(X;Y_1)+\Delta}{H(U,V)}\Big\},
$$
where the first term is dropped if $H(V)=0$. Set $\Gamma_0=\Gamma_0(P,W)$. Define the defect
$$
\Delta_{1\to2}(W)=\inf\Big\{F_{|\mathcal Y_1|}(\delta_1)+F_{|\mathcal Y_2|}(\delta_2)\ :\ \tilde W_1\succeq_{\rm mc}\tilde W_2\Big\},\qquad
\delta_j=\max_x\|W_j(\cdot|x)-\tilde W_j(\cdot|x)\|_{\rm TV}.
$$
The infimum runs over DMC pairs with the same alphabets as the marginals of $W$. Define
$\Delta_{2\to1}$, $\Gamma'_0$ and $\Gamma'_\Delta$ symmetrically by swapping the receiver roles
and the roles of $U$ and $V$.

1. **[proved]** *(Separation lower bound, any DMBC.)* $\Gamma_0\le\rho_{\rm sep}\le\rho^*$, and likewise $\Gamma'_0\le\rho_{\rm sep}$.
2. **[proved; Kramer–Liang–Shamai 2009, Thm. 4]** If $W_1\succeq_{\rm mc}W_2$, then $\rho^*=\rho_{\rm sep}=\Gamma_0$. In particular the gemini ratio $\rho_{\rm sep}/\rho^*$ equals 1 on every more-capable instance, in either direction. This includes stochastically degraded channels.
3. **[proved]** *(Near-more-capable sandwich.)* For every DMBC $W$, every source, and every more-capable pair $\tilde W_1\succeq_{\rm mc}\tilde W_2$ at marginal distances $\delta_1,\delta_2$,
   $$\rho^*\le\Gamma_{F_{|\mathcal Y_1|}(\delta_1)+F_{|\mathcal Y_2|}(\delta_2)}(P,W).$$
   Hence
   $$0\le\rho^*-\rho_{\rm sep}\le\rho^*-\max(\Gamma_0,\Gamma'_0)\le\frac{\min\{\Delta_{1\to2}(W),\Delta_{2\to1}(W)\}}{H(U,V)}.$$
   Equivalently, $\rho_{\rm sep}/\rho^*\ge1-\min\{\Delta_{1\to2},\Delta_{2\to1}\}/(\rho^*H(U,V))$.

   Consider any family attaining the worst-case gap of the gemini attempt, with $\rho^*=1$ and $\rho_{\rm sep}\to(3-\sqrt2)/2$. Along it, $\min\Delta\ge(\tfrac{\sqrt2-1}{2}-o(1))H(U,V)$.
4. **[sketch]** *(Approximate decider for the frozen query.)* Some Turing machine halts on every rational instance and query. It answers correctly every query with $1/\mathrm{prec}>\tfrac45\min\{\Delta_{1\to2},\Delta_{2\to1}\}/H(U,V)$. In particular it answers every query on instances whose marginals are more capable in either direction. This does **not** decide the frozen `Statement`, which requires correctness on all instances and all gaps.
5. **[proved]** *(Explicit defect, BSC/BEC.)* Let $W_1=\mathrm{BEC}(e)$ and $W_2=\mathrm{BSC}(p)$ on binary input, with $p\le1/2$ and $e>h_2(p)$. Then
   $$\Delta_{1\to2}\le\min\{F_3(e-h_2(p)),\,h_2(p'-p)\},\qquad h_2(p')=e,\ p'\le1/2.$$
   For $e\le h_2(p)$ the marginals are more capable, so $\Delta_{1\to2}=0$.
6. **[numerical, not certified]** For the source DSBS$(0.11)$, with $p=0.1$ and $e=0.5$, multistart search gives $\Gamma_0\approx0.33335=(1-e)/H(U,V)$. Claim 3 then confines $\rho^*$ to $[0.33335,\,0.38734]$. The single-receiver cut-set bound only gives $\rho^*\le1-e=0.5$. The other values of $e$ are in `code/near_more_capable_gap.log`.

## Details

### Claim 1
Fix $p(w,x)$ and $\rho<\Gamma_0$ with positive slack. Use Gray–Wyner with auxiliary $A=V$:
- compress $V^k$ at rate $\rho H(V)+\epsilon$ into a common index;
- Slepian–Wolf bin $U^k$ at rate $\rho H(U|V)+\epsilon$ against side information $V^k$.

The rate triple is $(R_0,R_1,R_2)=\rho(H(V),H(U|V),0)$, which is a Gray–Wyner point with
$I(S;A)=H(V)$, $H(U|A)=H(U|V)$ and $H(V|A)=0$. It is carried by superposition coding for
degraded message sets with rate splitting $R_1=R_{10}+R_{11}$. The cloud $W^n$ carries
$(M_0,M_{10})$ and is decoded by both receivers. The satellite $X^n$ carries $M_{11}$ for receiver 1.
The achievable constraints are:
- $R_0+R_{10}<I(W;Y_2)$;
- $R_{11}<I(X;Y_1|W)$;
- $R_0+R_1<I(X;Y_1)$.

Eliminating $R_{10}\ge0$ gives exactly the three terms of $\Gamma_0$ (Körner–Marton 1977; El Gamal–Kim
2011, Thm. 8.1 and the rate-splitting form in §8.3). This holds for any DMBC, since receiver 1 decodes
the cloud jointly with the satellite. The source indices are not uniform. The additive uniform key
of the gemini attempt (Preliminaries) gives a deterministic code under the frozen joint-error
criterion. Letting the slacks vanish gives $\Gamma_0\le\rho_{\rm sep}\le\rho^*$. The symmetric scheme
gives $\Gamma'_0$.

### Claim 2
This is Claim 3 with $\tilde W=W$, so $\delta_1=\delta_2=0$, combined with Claim 1. Theorem 4 of
Kramer–Liang–Shamai (arXiv:0902.2370v1, ITA 2009) states the same region with bandwidth expansion
$R=1/\rho$:
- $H(ST)\le I(X;Y)/\rho$;
- $H(T)\le I(\tilde W;Z)/\rho$;
- $H(ST)\le[I(X;Y|\tilde W)+I(\tilde W;Z)]/\rho$.

Their converse step (39) is the $\delta=0$ case of the coupling step below.

### Claim 3
Take reliable codes with $k=\lfloor\rho n\rfloor$ and joint error $\to0$. By Fano,
$H(U^k|Y_1^n)\le k\epsilon_n$ and $H(V^k|Y_2^n)\le k\epsilon_n$ with $\epsilon_n\to0$. Set
$W_i=(V^k,Y_1^{i-1},Y_{2,i+1}^n)$. The Markov chain $W_i - X_i - (Y_{1i},Y_{2i})$ holds because
there is no feedback.

*(a) Generic common bound.*
$$kH(V)\le I(V^k;Y_2^n)+k\epsilon_n\le\sum_i I(V^k,Y_{2,i+1}^n,Y_1^{i-1};Y_{2i})+k\epsilon_n=\sum_iI(W_i;Y_{2i})+k\epsilon_n.$$

*(b) Generic superposition bound.* Start from
$$kH(U,V)\le I(V^k;Y_2^n)+I(U^k;Y_1^n|V^k)+2k\epsilon_n,$$
using $H(U^k|Y_1^n,V^k)\le H(U^k|Y_1^n)$. Expand both terms by the chain rule and apply the Csiszár sum
identity
$$\sum_iI(Y_{2,i+1}^n;Y_{1i}|V^k,Y_1^{i-1})=\sum_iI(Y_1^{i-1};Y_{2i}|V^k,Y_{2,i+1}^n).$$
This gives
$$kH(U,V)\le\sum_i[I(W_i;Y_{2i})+I(U^k;Y_{1i}|W_i)]+2k\epsilon_n\le\sum_i[I(W_i;Y_{2i})+I(X_i;Y_{1i}|W_i)]+2k\epsilon_n.$$
The last step uses $(U^k,W_i) - X_i - Y_{1i}$. Neither (a) nor (b) uses independence of $U$ and $V$
or any channel ordering.

*(c) Coupled more-capable bound (new step).* The chain is
$$
\begin{aligned}
kH(U,V)&=H(U^k)+H(V^k|U^k)\\
&\le I(U^k;Y_1^n)+I(V^k;Y_2^n|U^k)+2k\epsilon_n\\
&=I(U^k;Y_1^n)+I(X^n;Y_2^n|U^k)+2k\epsilon_n.
\end{aligned}
$$
The last equality holds because $X^n$ is a function of $(U^k,V^k)$ and $Y_2^n - X^n - (U^k,V^k)$.

For each letter, draw $\tilde Y_{ji}$ from a maximal coupling of $W_j(\cdot|X_i)$ and $\tilde W_j(\cdot|X_i)$,
conditionally independently of everything else given $X_i$. Then $(\tilde Y_1^n,\tilde Y_2^n)$ given
$X^n$ are the memoryless outputs of $\tilde W_1,\tilde W_2$, and $\Pr(Y_{ji}\ne\tilde Y_{ji})\le\delta_j$.
Fano's inequality and monotonicity of $F_b$ give
$$H(Y_j^n|\tilde Y_j^n)\le\sum_iH(Y_{ji}|\tilde Y_{ji})\le nF_{b_j}(\delta_j),$$
and the same bound holds with the roles of $Y_j$ and $\tilde Y_j$ exchanged. Therefore:
- $I(X^n;Y_2^n|U^k)\le I(X^n;Y_2^n\tilde Y_2^n|U^k)\le I(X^n;\tilde Y_2^n|U^k)+nF_{b_2}(\delta_2)$;
- $I(X^n;\tilde Y_2^n|U^k)\le I(X^n;\tilde Y_1^n|U^k)$;
- $I(X^n;\tilde Y_1^n|U^k)\le I(X^n;Y_1^n|U^k)+nF_{b_1}(\delta_1)$.

The middle inequality applies the $n$-letter more-capable property to the input law $P_{X^n|U^k=u}$
for each $u$. That property tensorizes, which is a standard result. With $T_i=(\tilde Y_1^{i-1},\tilde Y_{2,i+1}^n)$,
$$I(X^n;\tilde Y_1^n)-I(X^n;\tilde Y_2^n)=\sum_i\big[I(X_i;\tilde Y_{1i}|T_i)-I(X_i;\tilde Y_{2i}|T_i)\big]\ge0,$$
because $(\tilde Y_{1i},\tilde Y_{2i})$ depends on $(X^n,T_i)$ only through $X_i$. These differences
depend only on the marginal laws, so any joint coupling of $\tilde Y_1,\tilde Y_2$ may be used.

Combining, and using $I(U^k;Y_1^n)+I(X^n;Y_1^n|U^k)=I(X^n;Y_1^n)\le\sum_iI(X_i;Y_{1i})$,
$$kH(U,V)\le\sum_iI(X_i;Y_{1i})+n\Delta+2k\epsilon_n,\qquad\Delta=F_{b_1}(\delta_1)+F_{b_2}(\delta_2).$$

*Single-letterization.* Let $Q$ be uniform on $[n]$, $W=(W_Q,Q)$ and $X=X_Q$. Then:
- $I(W;Y_2)\ge\frac1n\sum_iI(W_i;Y_{2i})$;
- $I(X;Y_1|W)=\frac1n\sum_iI(X_i;Y_{1i}|W_i)$;
- $I(X;Y_1)\ge I(X;Y_1|Q)=\frac1n\sum_iI(X_i;Y_{1i})$.

The support lemma reduces to $|\mathcal W|\le|\mathcal X|+1$. It needs to preserve $P_X$, $H(Y_1|W)$
and $H(Y_2|W)$. Compactness and $k/n\to\rho$ then give
$\rho\le\Gamma_{\Delta}(P,W)$ for every transmissible $\rho$.

Finally, $\min\{a,b,c+\Delta\}\le\min\{a,b,c\}+\Delta$ termwise at the maximizer, so
$\Gamma_\Delta\le\Gamma_0+\Delta/H(U,V)$. Combining with Claim 1 and the symmetric argument, then
taking infima over $\tilde W$, gives the displayed chain.

The final statement of Claim 3 follows by rearranging. The gemini attempt reports families with
$\rho^*=1$ and $\rho_{\rm sep}\to(3-\sqrt2)/2$. For those, $\rho^*-\rho_{\rm sep}\to(\sqrt2-1)/2$.

### Claim 4 (sketch)
Exact rational arithmetic decides whether $H(V)=0$ and whether $H(U)=0$. Otherwise $\Gamma_0$ and
$\Gamma'_0$ are maxima of continuous functions on a fixed product of simplices. The functions are
built from entropies of rational-coefficient linear images of the optimization variables, divided by
computable positive reals. The standard entropy continuity modulus gives a uniform computable modulus,
so $G=\max(\Gamma_0,\Gamma'_0)$ is a uniformly computable real.

The machine computes $\hat G$ with $|\hat G-G|<1/(4\,\mathrm{prec})$ and outputs `true` iff
$\hat G\le p/q-1/(2\,\mathrm{prec})$. Write $D=\min\Delta/H(U,V)$.
- If $\rho^*\le p/q-1/\mathrm{prec}$, then $G\le\rho^*$ forces `true`.
- If $\rho^*\ge p/q+1/\mathrm{prec}$, then $G\ge\rho^*-D$ by Claim 3. This forces `false` whenever $D<\tfrac54\cdot\frac1{\mathrm{prec}}$.

The only unproved ingredient is the routine effective-analysis bookkeeping. That bookkeeping is
the same as in Claim 7 of `2026-12-02-claude-opus-5-5-blackwell-separation-gap.md`.

### Claim 5
*More-capable threshold.* For $\pi\le1/2$, Mrs. Gerber's lemma (Wyner–Ziv 1973) states that
$v\mapsto h_2(h_2^{-1}(v)*p)$ is convex on $[0,1]$. Its chord from $(0,h_2(p))$ to $(1,1)$ gives
$$h_2(\pi*p)-h_2(p)\le(1-h_2(p))h_2(\pi),$$
and symmetry extends this to $\pi>1/2$. Hence
$I(X;\mathrm{BSC}(p))\le(1-e')H(X)=I(X;\mathrm{BEC}(e'))$ whenever $e'\le h_2(p)$. At
$\pi=1/2$ the condition is also necessary.

*First candidate.* Take $\tilde W_1=\mathrm{BEC}(h_2(p))$ and $\tilde W_2=W_2$. Rows of two BECs
differ by $|e-e'|$ on the input letter and on the erasure symbol, so $\delta_1=e-h_2(p)$ with
$b_1=3$, and $\delta_2=0$.

*Second candidate.* Take $\tilde W_1=W_1$ and $\tilde W_2=\mathrm{BSC}(p')$ with $h_2(p')=e$.
Then $\delta_2=p'-p$, and $F_2(\delta)=h_2(\delta)$ for $\delta\le1/2$.

### Claim 6
Run `code/near_more_capable_gap.py` (numpy/scipy, seed 1, 200 Nelder–Mead starts over
$|\mathcal W|=3$); its output is `code/near_more_capable_gap.log`. At $e=0.5$ the two defect
candidates are $F_3(0.0310)=0.2304$ and $h_2(p'-p)=0.0810$, so $D=0.0540$. The search value
coincides with $(1-e)/H(U,V)$, the upper limit imposed by the third term. The floating-point search
certifies nothing. The window $[\Gamma_0,\Gamma_0+D]$ is rigorous only once $\Gamma_0$ is computed
rigorously.

## Verification

Self-checked:
- every Markov chain used in (a) to (c): no feedback, and $X^n$ is a deterministic function of the source;
- the direction of each Fano/coupling inequality, which is symmetric in $Y,\tilde Y$ because the mismatch event is symmetric;
- that $\Delta=0$ reproduces Kramer–Liang–Shamai's Theorem 4.

I read KLS Theorem 4 and its proof in arXiv:0902.2370v1 (extracted text). I did not read the
published ITA version.

No Lean module was written. The operational steps need the Csiszár sum identity, the support lemma
and the $n$-letter tensorization of more-capability. These are not in `InfoTheory.Bridge`, and
formalizing them was out of budget. The only finite pieces left (Claim 5's arithmetic,
$\min\{a,b,c+\Delta\}\le\min\{a,b,c\}+\Delta$) are too trivial to be worth a module.

## Dead ends

- **Separation optimality on less-noisy, degraded and more-capable channels as a new result.** I
  first re-derived Claim 2 from scratch, including the new-looking observation that the
  more-capable converse survives correlated sources because the property is applied conditionally
  on $U^k$. A literature check (Kramer–Liang–Shamai 2009, Thm. 4 and proof step (39); Khezeli–Chen
  2015) shows this is known, so I claim no novelty. The 2026-12-06 gemini attempt's dead-ends item 2
  attributes the result to "El Gamal 1979 / Han–Costa 1987 in Minero–Kim 2009". The direct primary
  source for arbitrary correlated sources is KLS 2009, Thm. 4.
- **Approximate more-capability as a single-letter hypothesis.** A condition
  $I(X;Y_2)-I(X;Y_1)\le\eta$ for all $p_X$ does not tensorize, since the Csiszár telescoping
  produces conditional terms with arbitrary conditional input laws. A single-letter $\eta$
  therefore gives no $n\eta$ bound. The coupling defect $\Delta$ avoids this because it is a
  per-letter Fano penalty. It is cruder ($F(\delta)\sim\delta\log(1/\delta)$), which explains the
  wide window in Claim 6.
- **Toward the frozen `Statement`.** Claim 4's decider fails exactly on instances with large defect.
  These include the deterministic graph channels of the gemini attempt, where every known
  single-letter outer bound is loose relative to separation. No uniform upper approximation of
  $\rho^*$ is available there, which is the same obstruction as in `2026-12-02-codex-open-network.md`.

## Novelty check

Where I looked:
- the problem file and all seven prior attempts;
- Kramer–Liang–Shamai arXiv:0902.2370 (full text of Thm. 1–4);
- the Khezeli–Chen 2015 TIT abstract and the arXiv:1602.02294 abstract;
- Kramer–Nair arXiv:0901.0220 and Minero–Kim arXiv:0902.1591 (abstracts);
- web searches for "more capable" / "close to more capable" / perturbation or total-variation
  bounds on the admissible source region and separation for correlated sources over broadcast channels.

I found no additive, channel-perturbation bound of Claim 3's type, and no approximate decider of
Claim 4's type. The coupling ingredient is the one in Claim 3 of `2026-12-03-codex-attack-correlated-bc.md`.
The new element is applying it inside the more-capable converse, conditionally on $U^k$. Applying it
only to $\rho^*$ would give a window with both receivers' penalties divided by marginal entropies,
and would not compare $\rho^*$ against $\Gamma_0$ of the same channel.

## References

- Prior attempts:
  - `2026-12-02-claude-opus-5-5-blackwell-separation-gap.md`
  - `2026-12-02-codex-open-network.md`
  - `2026-12-03-codex-attack-correlated-bc.md` (Claim 3, coupling)
  - `2026-12-03-codex-wave-correlated-bc.md` (Claim 5, reduction)
  - `2026-12-06-claude-opus-5-5-review-separation-gap.md`
  - `2026-12-06-gemini-4-neon-exact-separation-constant.md`
  - `2026-12-07-gpt-2-separation-formalization.md`
- G. Kramer, Y. Liang, S. Shamai (Shitz), "Outer bounds on the admissible source region for broadcast channels with dependent sources," Proc. ITA Workshop, 2009; [arXiv:0902.2370](https://arxiv.org/abs/0902.2370), Thm. 4.
- K. Khezeli, J. Chen, "Outer bounds on the admissible source region for broadcast channels with correlated sources," IEEE Trans. Inf. Theory, 2015; [arXiv:1505.01133](https://arxiv.org/abs/1505.01133).
- J. Körner, K. Marton, "General broadcast channels with degraded message sets," IEEE Trans. Inf. Theory 23(1), 1977.
- A. El Gamal, "The capacity of a class of broadcast channels," IEEE Trans. Inf. Theory 25(2), 1979.
- A. D. Wyner, J. Ziv, "A theorem on the entropy of certain binary sequences and applications: Part I," IEEE Trans. Inf. Theory 19(6), 1973.
- A. El Gamal, Y.-H. Kim, *Network Information Theory*, Cambridge Univ. Press, 2011, Ch. 5, 8, 14.
