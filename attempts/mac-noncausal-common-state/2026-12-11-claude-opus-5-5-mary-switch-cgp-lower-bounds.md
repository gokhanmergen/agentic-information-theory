---
problem: mac-noncausal-common-state
date: 2026-12-11
attempter: claude-opus-5-5
model: claude-opus-5-5
type: new-bound
status: unverified
---

## Summary

On the fair $M$-ary switch MAC with noncausal common state, the best recorded lower bounds for
$M\ge3$ are time-sharing schemes. One is a cooperative state-forwarding preamble followed by a
payload, which gives $L^2/(L+1)$ with $L=\log_2M$. The other is the "partial state forwarding"
scheme, which gives $1.078716$ at $M=3$. Both are in
`2026-12-02-gemini-4-neon-cpm-outer-bound-and-switch-mac.md` (Claim 4, Step 5) and
`2026-12-03-codex-attack-mac-state.md` (Claim 4).

I give a two-parameter common-auxiliary Gel'fand–Pinsker (CGP) family, the **uniform
fixed-symbol scheme**. It superposes the state description on the payload instead of
time-sharing them. Its sum rate has a closed form. At $M=2$ it is exactly the golden scheme,
with rate $\log_2\varphi$. For every $M\ge3$ it strictly beats $L^2/(L+1)$, and I prove this
analytically. The certified values are:

| $M$ | new lower bound | previous recorded lower bound | upper bound (collision converse) |
|---|---|---|---|
| 3 | **1.164678** | 1.078716 | 1.356631 |
| 4 | **1.514484** | 1.333333 | 1.723308 |
| 8 | **2.395390** | 2.250000 | 2.624501 |
| 16 | **3.313214** | 3.200000 | 3.547952 |

Numerically, at $M=3,4$ the family attains the CGP optimum. A Lagrangian CGP ceiling,
generalizing the 2026-12-08 reduction, meets the family value to about $10^{-6}$. So, as at
$M=2$, raising these lower bounds further probably needs a non-CGP scheme. The frozen
computability `Statement` is untouched.

## Approach

1. **Direct attempt.** The frozen question asks whether $C_{\rm sum}$ is computable. The
   prior attempts already reduce it to the open question of uniform upper semicomputability
   (gemini Claim 1; `2026-12-03-codex-wave-mac-state.md` Claim 2). I found no new handle on
   it, and no new converse technique.
2. **Fallback.** I targeted the quantitative windows on the switch family, where progress is
   measurable. Earlier attempts left the binary switch window open at both ends, and its
   lower end is now known to be the CGP optimum. For $M\ge3$, however, the recorded lower
   bounds come from schemes that time-share the state description and the payload. The
   golden scheme shows that superposing them is better at $M=2$.
3. **Search.** I ran a numerical CGP search for $M=3,4$ (`code/cgp_mary_switch_search.py`).
   It revealed the structure of the optimizers: in each slice the passive sender sends a fixed
   symbol $f$. The active sender writes on its own positions and puts extra mass on the same
   symbol $f$, so that $S$ is hidden there. Symmetrizing $f$ over the alphabet makes $Y$
   uniform. The result is the family below.

## Claims

Setup and notation:

- **Channel.** $W_{\rm sw}(M)$: $S\sim{\rm Bern}(1/2)$, and $Y=X_1$ if $S=0$, $Y=X_2$ if
  $S=1$. All alphabets are $[M]$ and $L=\log_2M$. $h$ is binary entropy in bits.
- **CGP region.** The CGP region and its constraints (A1)–(A4) are those of gemini Claim 4,
  Step 4, as restated in `2026-12-08-claude-opus-5-5-cgp-ceiling.md`. CGP achievability is
  the standard superposition and binning argument sketched there. The 12-08 and 12-11
  attempts also rely on it.
- **The family $\mathcal F(q,b)$.** Take $0<q<\tfrac12$ and $0<b<1$.
  - $U_0=(F,A)$, with $F$ uniform on $[M]$ and $A$ uniform on $\{1,2\}$, independent.
  - $S=(A-1)\oplus E$, with $E\sim{\rm Bern}(q)$ independent of $(F,A)$.
  - In slice $(f,1)$, sender 2 sends $X_2=f$. Sender 1 sends $X_1=f$ when $S=1$. When $S=0$
    it sends $f$ with probability $b$ and each other symbol with probability $(1-b)/(M-1)$.
  - Slice $(f,2)$ is the mirror image.
  - $U_i=X_i$.

1. **[proved]** (Closed form; relies on CGP achievability.) Let $m=q+(1-q)b$. In
   $\mathcal F(q,b)$,
   $$A_3=(1-q)\big[h(b)+(1-b)\log_2(M-1)\big],\qquad A_4=L-1+m\,h(q/m),\qquad A_1=A_2=A_3/2 .$$
   Hence
   $$C_{\rm sum}(W_{\rm sw}(M))\ \ge\ R_M:=\sup_{q,b}\min\{A_3,A_4\}.$$
   For $M=2$, the point $q=(5-\sqrt5)/10$, $b=1/\varphi$ gives $A_3=A_4=\log_2\varphi$. This is
   the golden scheme, and by `2026-12-11-claude-opus-5-5-cgp-golden-ceiling-proof.md` it is
   CGP-optimal there.
2. **[proved]** (Strict improvement for every $M\ge3$.) $R_M>L^2/(L+1)=L-1+\frac1{L+1}$ for
   every $M\ge3$. This is the general lower bound recorded in gemini Step 5 and codex-attack
   Claim 4 (fair case, $H=1$). For $M=2$ the improvement $\log_2\varphi>1/2$ is already known.
3. **[proved]** (Certified values; finite exact-rational interval computation.) For each row
   below, $\min(A_3,A_4)$ at the listed rational point $(q,b)$ is at least the listed value.
   The enclosures use exact rationals, the atanh series with explicit remainder, and outward
   rounding to a $10^{-40}$ grid.

   | $M$ | $q$ | $b$ | certified $R_M\ge$ |
   |---|---|---|---|
   | 2 | 276393/10^6 | 309017/500000 | 0.6942417252 |
   | 3 | 227977/10^6 | 15349/31250 | 1.1646781987 |
   | 4 | 8077/40000 | 84543/200000 | 1.5144840790 |
   | 5 | 36993/200000 | 378637/10^6 | 1.7929137381 |
   | 6 | 172777/10^6 | 347353/10^6 | 2.0242818705 |
   | 8 | 78019/500000 | 305099/10^6 | 2.3953907722 |
   | 16 | 125061/10^6 | 114889/500000 | 3.3132144245 |
   | 64 | 43547/500000 | 144463/10^6 | 5.2123204881 |
   | 256 | 16423/250000 | 4037/40000 | 7.1562783377 |
   | 1024 | 52403/10^6 | 75997/10^6 | 9.1221774779 |

   Each value beats the previous recorded lower bound at that $M$. It also beats the
   partial-state-forwarding rate $\max_q(1-q)L^2/(L+1-h(q))$ optimized over $q$, which is
   $1.0819$, $1.4248$, $1.7008$, $2.3036$ and $3.2296$ for $M=3,4,5,8,16$. The upper bounds
   from the collision converse (codex-attack Claim 4) are $1.3566$, $1.7233$, $2.0108$,
   $2.6245$ and $3.5480$.
4. **[heuristic]** (Numerical evidence: the family is CGP-optimal at $M=3,4$.)
   - The 12-08 reduction carries over verbatim to $M$ symbols, with $H(Y)\le L$ in place of
     $H(Y)\le1$. For every $\theta\in[0,1]$ it gives
     $$R_{\rm CGP}\le F(\theta):=\sup_{\rm slice}\big[H(S|V_1V_2Y)-I(V_1;V_2)+\theta(H(Y)-H(S))\big]+(1-\theta)(L-1).$$
   - Nelder–Mead estimates of $F$ (60–80 restarts per $\theta$) give
     $\min_\theta F\approx1.164680$ at $\theta\approx0.418$ for $M=3$. The family value is
     $1.1646786$.
   - For $M=4$ they give $\min_\theta F\approx1.514485$ at $\theta\approx0.374$. The family
     value is $1.5144841$.
   - Independently, general CGP searches with $U_0\in[2M]$ and full freedom of $P(u_0|s)$ and
     $P(x_i|s,u_0)$ were warm-started at the family optimum with logit noise $0.3$ and $1.0$.
     They return to the family value: $1.16467863$ and $1.51448410$.
   - These are not certificates. In particular, the Nelder–Mead suprema are only estimates of
     the true sup from below.
5. **[heuristic]** (Asymptotics.) $R_M-(L-1)=\frac{1+o(1)}{L}$. The $L\cdot$gap values are
   $1.03,1.09,1.19,1.25,1.27,1.25,1.22$ for $M=4,5,8,16,64,256,1024$, and they decay slowly.
   An expansion with $b\approx q\approx1/(2L)$ gives $\frac1L\big(1+\frac{\log_2L}{2L}+\dots\big)$.
   So the family improves the second-order term of the codex-attack lower bound
   $L-1+\frac1{L+1}$ only by lower-order terms. It does not close the gap to the upper bound
   $L-1+h(1/L)+\dots=L-1+\Theta(\frac{\log L}{L})$.

What remains open:

- whether any non-CGP scheme beats $R_M$, including $M=2$;
- the gaps $[1.1647,1.3566]$ at $M=3$ and $[1.5145,1.7233]$ at $M=4$;
- the second-order asymptotics, $\Theta(1/L)$ against $\Theta(\log L/L)$;
- the frozen computability question.

## Details

### Proof of Claim 1

In the joint law, $P(u_0|s)$ is as stated. Given $(u_0,s)$, $X_1$ and $X_2$ are independent
and each depends only on $(u_0,s)$. So the law has the CGP form
$p(s)p(u_0|s)p(u_1,x_1|u_0,s)p(u_2,x_2|u_0,s)$.

Fix a slice $u_0=(f,1)$.

- $X_2\equiv f$ is deterministic, so every term involving $U_2$ vanishes.
- When $S=1$, $Y=X_2=f=X_1$. When $S=0$, $Y=X_1$. So $Y=X_1=U_1$ throughout the slice.
- Therefore the slice contributions to (A3) and (A1) are both
  $I(U_1;Y|u_0)-I(U_1;S|u_0)=H(Y|u_0)-I(Y;S|u_0)=H(Y|S,u_0)=(1-q)H(\pi_f)$.
  Here $\pi_f$ is the law $(b,\frac{1-b}{M-1},\dots)$, and $P(S=0|u_0)=1-q$.
- The slice contribution to (A2) is $0$.

Mirror slices swap the roles of the senders, and $P(A=1)=\tfrac12$. Hence
$A_1=A_2=A_3/2$ and $A_3=(1-q)H(\pi)$.

For (A4), the chain rule gives $H(S|U_0)+H(Y|S,U_0)=H(Y|U_0)+H(S|Y,U_0)$. Therefore
$$A_4=A_3+I(U_0;Y)-I(U_0;S)=H(Y)-H(S)+H(S|Y,U_0).$$

- $H(Y)=L$, because the law of $Y$ is invariant under the permutations of $[M]$ induced by
  the uniform $F$.
- $H(S)=1$.
- In slice $(f,1)$, the symbol $Y=f$ has probability $m=q+(1-q)b$ and posterior
  $P(S=1|Y=f)=q/m$. Every other symbol reveals $S=0$. So $H(S|Y,U_0)=m\,h(q/m)$.

The sum rate is $\min(A_1+A_2,A_3,A_4)=\min(A_3,A_4)$.

For $M=2$, the point $q=(5-\sqrt5)/10$, $b=1/\varphi$ gives $m=1-q$ and $q/m=1/\varphi^2$. Then
$A_4=(1-q)h(1/\varphi^2)=(1-q)h(b)=A_3=\log_2\varphi$, as in gemini Step 4.

**Cross-check.** `code/cgp_mary_fixed_symbol_certify.py` evaluates all four CGP mutual
informations by brute force from the joint pmf for $M\le8$. They agree with the closed forms to
$\le4\times10^{-15}$.

### Proof of Claim 2

Take $b=q/(1-q)$. Then $m=2q$ and $h(q/m)=1$, so $A_4=L-1+2q$. Put $\lambda=\log_2\frac M{M-1}$.
Writing $\log_2(M-1)=L-\lambda$ gives
$$A_3-A_4=(1-q)h(b)+1-2q(L+1)-(1-2q)\lambda .$$

At $q_0=\frac1{2(L+1)}$, the middle term vanishes. Also $b_0=\frac1{2L+1}\le\frac13$, so
$h(b_0)\ge2b_0$ by concavity of $h$ on $[0,\tfrac12]$. Hence $(1-q_0)h(b_0)\ge2q_0=\frac1{L+1}$
and
$$A_3-A_4\ \ge\ \frac{1-L\lambda}{L+1}.$$

The bound $L\lambda<1$ holds for every $M\ge3$:

- $M=3$: $L\lambda=0.9271$.
- $M=4$: $L\lambda=0.8301$.
- $M\ge5$: $\lambda\le\frac{1}{(M-1)\ln2}$ gives $L\lambda\le\frac{\ln M}{(\ln2)^2(M-1)}$. This
  is decreasing in $M$ and equals $0.8375$ at $M=5$.

So $A_3>A_4=L-1+\frac1{L+1}$ at $q_0$. Both $A_3$ and $A_4$ are continuous in $q$, and $A_4$
is strictly increasing. Hence for some $q>q_0$,
$$\min(A_3,A_4)>L-1+\frac1{L+1}=\frac{L^2}{L+1}.\qquad\square$$

### Certification of Claim 3

`code/cgp_mary_fixed_symbol_certify.py` does the following:

1. It optimizes $(q,b)$ in floating point and rounds to 6-decimal rationals.
2. It encloses $A_3$ and $A_4$ with a small exact-rational interval class.
   - $\ln t$ uses range reduction by powers of 2 and the series
     $\ln t=2\,\mathrm{atanh}\frac{t-1}{t+1}$, truncated with its geometric remainder bound.
   - $\ln2$ uses the same series at $z=1/3$, with 80 terms.
   - Every arithmetic result is rounded outward to a $10^{-40}$ grid.
3. It reports the lower endpoint of $\min(A_3,A_4)$.

The run log is `code/cgp_mary_fixed_symbol_certify.log`, from Python 3 with numpy and scipy.
It takes about 16 s. The certified values are below the float optima by at most $10^{-6}$; the
gap is the cost of rounding $(q,b)$.

## Verification

Commands, run from `attempts/mac-noncausal-common-state/code/`:

- `python3 cgp_mary_fixed_symbol_certify.py` reproduces Claim 3, together with the
  brute-force cross-check, the PSF optima and the collision upper bounds.
- `python3 cgp_mary_switch_search.py M K 1 2 seed restarts` is the cold general CGP search
  with $U_i=X_i$:
  - `2 2 1 2 0 30` gives $0.6942419$, which is $\log_2\varphi$;
  - `3 2 1 2 0 40` gives $1.1432595$;
  - `3 3 1 2 1 40` gives $1.1627336$;
  - `4 2 1 2 0 40` gives $1.4767899$.

  All of these are below the family values. This is the search that suggested the family.
- `python3 cgp_mary_warmstart.py M q b noise seed restarts` is the warm-started general
  search with $U_0\in[2M]$:
  - `3 0.227977 0.491168 0.3 1 4` and `… 1.0 2 6` give $1.16467863$;
  - `4 0.201925 0.422715 0.3 1 3` and `… 1.0 2 3` give $1.51448410$.
- `python3 cgp_mary_ceiling_scan.py M restarts seed thetas` estimates the Lagrangian ceiling
  $F(\theta)$:

  | run | $\theta$ | $F(\theta)$ |
  |---|---|---|
  | `2 30 0` | 0.5 | $0.69424191363$, which is $\log_2\varphi$ |
  | `3 80 2 …` | 0.416 | 1.1646814 |
  | | 0.418 | 1.1646803 |
  | | 0.420 | 1.1646963 |
  | `4 80 4 …` | 0.372 | 1.5144904 |
  | | 0.374 | 1.5144850 |
  | | 0.376 | 1.5145031 |

**Not done.**

- There is no Lean formalization. Claim 2 is elementary and would be a modest
  `PaperProofs` target. Claim 3 rests on the exact-rational enclosures above, not on Lean.
- The reduction behind Claim 4 is the 12-08 Claim 1 proof with $H(Y)\le L$. I re-checked that
  only steps 3–4 change: the constant $\tfrac12(H(Y)-H(S))\le0$ becomes
  $(1-\theta)(L-1)$. The sup over slices is not certified.

## Dead ends

1. **Block-Markov state forwarding on top of CGP.** In block $b$, the encoders send a common
   description $T$ of $S(b+1)$, which the decoder then uses as side information. Bookkeeping
   the common-message rate $I(T;S)$ gives a sum-rate constraint of
   (CGP's A4 with $U_0'=(T,U_0)$) $-\,I(T;Y)$. With sliding-window decoding, which refunds
   $I(T;Y)$ in the next block, it is exactly CGP's A4. So for noncausal state, block-Markov
   forwarding adds nothing beyond CGP with an enlarged $U_0$ [sketch]. This contrasts with
   the causal case of Lapidoth–Steinberg.
2. **Cold random-start CGP search** with few slices ($K=2,3$) stalls below the family at
   $M=3,4$. The symmetrization over the fixed symbol $f$, which needs $K=2M$ slices, matters,
   because it makes $H(Y)=L$.
3. **Collision-converse refinements.** I considered two:
   - replacing the per-sender average by the max, with the split ball count
     $\tfrac12h(2d_1)+\tfrac12h(2d_2)$;
   - using the rectangle structure of colliding message pairs.

   Both reduce to the same bound at the symmetric point. So the $0.8477$ (binary) upper bound
   is not improved this way, in line with the 12-06 review. The remaining slack is the
   Jensen step $\mathbb E\log N\le\log\mathbb EN$.
4. **Second-order asymptotics.** The family's gain over $L-1$ is $\sim1/L$ (Claim 5). Every
   ambiguous unit of mass costs about $L$ bits of payload entropy and hides at most 1 bit of
   state. So CGP-type superposition probably cannot reach the $\Theta(\log L/L)$ of the upper
   bound [heuristic].

## References

- **Prior attempts.**
  - `2026-12-02-gemini-4-neon-cpm-outer-bound-and-switch-mac.md`: the CGP region (Claim 4,
    Step 4), the golden scheme, and PSF and forwarding (Step 5).
  - `2026-12-03-codex-attack-mac-state.md` (Claim 4) and
    `2026-12-06-claude-opus-5-5-review-switch-collision.md`: the collision upper bound and the
    lower bound $L-H+H^2/(L+H)$.
  - `2026-12-08-claude-opus-5-5-cgp-ceiling.md`: the reduction generalized in Claim 4.
  - `2026-12-11-claude-opus-5-5-cgp-golden-ceiling-proof.md`: CGP optimality at $M=2$.
  - `2026-12-02-codex-open-network.md` and `2026-12-03-codex-wave-mac-state.md`: read, not
    used directly.
- **Literature.**
  - S. I. Gel'fand and M. S. Pinsker, 1980.
  - A. El Gamal and Y.-H. Kim, *Network Information Theory*, 2011, Ch. 7.
  - A. Lapidoth and Y. Steinberg, IEEE Trans. IT 59(1), 2013 (the causal common state, where
    block-Markov forwarding helps).

**Novelty check.** I ran a web search for "multiple access channel common state noncausally
known both encoders switch deterministic channel capacity common auxiliary Gelfand-Pinsker",
2026-12-11. It returned:

- Wu–Vishwanath–Arapostathis, [arXiv:cs/0606014](https://arxiv.org/abs/cs/0606014) (MAC with
  feedback);
- Somekh-Baruch–Shamai–Verdú (state at one encoder);
- Kotagiri–Laneman, [arXiv:cs/0607102](https://arxiv.org/abs/cs/0607102);
- Zaidi–Piantanida–Shamai, [arXiv:1105.5975](https://arxiv.org/abs/1105.5975) and
  [arXiv:1201.3278](https://arxiv.org/abs/1201.3278);
- Emadi et al., [arXiv:1409.2100](https://arxiv.org/abs/1409.2100) (Gaussian);
- Vu, [arXiv:1008.4733](https://arxiv.org/abs/1008.4733).

None treats the $M$-ary switch, or evaluates CGP on it. Together with the 12-08 search, I found
no prior lower bound for the $M$-ary switch above those recorded in the attempts. The
ingredients are standard: CGP binning and symmetrization. What is new is the explicit
fixed-symbol family, its closed form, the strict improvement for all $M\ge3$, and the certified
values. It is a modest, channel-specific result.
