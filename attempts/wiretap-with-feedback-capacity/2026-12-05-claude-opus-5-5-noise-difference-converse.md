---
problem: wiretap-with-feedback-capacity
date: 2026-12-05
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

I tried to decide whether the Ahlswede–Cai (AC) bound is tight for the catalog's open
example: independent equal-crossover BSCs $Y=X\oplus B$, $Z=X\oplus E$. I did not decide it.
Three exact facts narrow it, for additive channels generally.

1. **Noise-difference identity.** With $D=B-E$, every feedback code satisfies
   $nR\le I(D^n;Z^n\mid M)-I(D^n;Z^n)+n\varepsilon$. The AC term is $H(D)=h(p\star p)$.
   It is attained only if Eve's output is asymptotically independent of $D^n$ and, given the
   message, asymptotically determines $D^n$.
2. **Deterministic encoders.** If the encoder uses no private randomness, then
   $nR\le H(Y^n)-H(Z^n)+nH(Z\mid X,Y)+n\varepsilon$.
   - For the equal-crossover BSC pair, without feedback $H(Y^n)=H(Z^n)$, so such codes would
     be capped at $h(p)$.
   - Beating $h(p)$ with deterministic encoders needs *feedback-created output-entropy
     asymmetry* between Bob and Eve.
   - Reaching AC this way needs an asymmetry of $h(p\star p)-h(p)$ per letter.
3. **The asymmetry is real but small at short lengths.** At $p=1/32$, numerical
   maximization over all distributions on deterministic feedback strategies gives at least
   0.0182 bit/letter at $n=2$ and 0.0271 at $n=3$. The amount needed is 0.1290.
   The normalized maximum is superadditive, so its limit exists. Whether it reaches 0.1290 is
   open.

## Approach

The AC converse is $nR\lesssim I(M;Y^n\mid Z^n)\le H(Y^n\mid Z^n)\le\sum_iH(Y_i\mid Z_i)$. For
additive channels, $Y^n$ is a bijective function of $(Z^n,D^n)$. Tracking the
noise difference turns the slack in each inequality into an explicit information quantity.

## Claims

Setting: $Y_i=X_i+B_i$ and $Z_i=X_i+E_i$ over a finite abelian group, with $(B_i,E_i)$ i.i.d.
and possibly correlated. The encoder is $X_i=f_i(M,R_A,Y^{i-1})$. Write $D_i=B_i-E_i$, so
$Y_i=Z_i+D_i$.

1. **[proved]** For every code with error $\le\varepsilon$ and leakage $I(M;Z^n)\le n\varepsilon$,
   $$n(R-\varepsilon')\ \le\ I(M;D^n\mid Z^n)\ =\ I(D^n;Z^n\mid M)-I(D^n;Z^n),$$
   with $\varepsilon'\to0$.
   *Proof.* Fano and secrecy give $nR\le I(M;Y^n\mid Z^n)+n\varepsilon'$. Given $Z^n$, the
   maps $Y^n\leftrightarrow D^n$ are bijective, so $I(M;Y^n\mid Z^n)=I(M;D^n\mid Z^n)$. Expand
   $I(M;D^n\mid Z^n)=I(D^n;M,Z^n)-I(D^n;Z^n)$ and use $I(D^n;M)=0$, since the noise is
   independent of the message. ∎
2. **[proved]** Consequently
   $R\le H(D)-\limsup\frac1n\big[I(D^n;Z^n)+H(D^n\mid Z^n,M)\big]$ along any sequence of
   good codes.
   - When $H(D)$ equals the AC value, any AC-achieving sequence must have
     $\frac1nI(D^n;Z^n)\to0$ and $\frac1nH(D^n\mid Z^n,M)\to0$.
   - For the equal-crossover BSC pair, $H(D)=h(p\star p)=H(Y\mid Z)$ under a uniform input,
     which is the AC value whenever $h(p\star p)\le1-h(p)$.
   - Only this necessary condition is claimed, not a converse.
   *Proof.* Substitute $I(D^n;Z^n\mid M)=H(D^n)-H(D^n\mid Z^n,M)$ and $H(D^n)=nH(D)$ into
   Claim 1. ∎
3. **[proved]** (Deterministic encoders.) If $R_A$ is constant, then for any DM wiretap
   channel, not only additive ones,
   $$n(R-\varepsilon')\le H(Y^n)-H(Z^n)+nH(Z\mid X,Y).$$
   *Proof.*
   - $nR\le H(Y^n\mid Z^n)+n\varepsilon'$ (AC step), and
     $H(Y^n\mid Z^n)=H(Y^n)-H(Z^n)+H(Z^n\mid Y^n)$.
   - $H(Z^n\mid Y^n)\le H(M\mid Y^n)+H(Z^n\mid Y^n,M)$. The first term is $\le n\varepsilon'$
     by Fano.
   - Given $(M,Y^n)$, the input $X^n$ is determined. The channel is memoryless and $X_i$
     depends only on the past, so $H(Z^n\mid Y^n,M)\le\sum_iH(Z_i\mid X_i,Y_i)$. This is
     $nH(Z\mid X,Y)$ in the additive case; in general it is bounded by the maximum over
     inputs. ∎

   For the equal-crossover BSC pair, $H(Z\mid X,Y)=h(p)$. Without feedback, $X^n$ reaches
   $Y^n$ and $Z^n$ through identical channels, so $H(Y^n)=H(Z^n)$ and deterministic codes
   are capped at $h(p)$. This is the same ceiling as the restricted converse in
   `2026-12-03-codex-attack-wiretap-feedback.md`, Claim 3, reached by a different route.
   With feedback, a deterministic-encoder code beats $h(p)$ only through
   $H(Y^n)-H(Z^n)>0$.
4. **[proved]** Let $\Delta_n=\max_{P_T}[H(Y^n)-H(Z^n)]$ over distributions on deterministic
   length-$n$ feedback strategies. Then $\Delta_n$ is superadditive, so
   $\delta:=\lim\Delta_n/n=\sup\Delta_n/n$ exists, and $\delta\le h(p\star p)-h(p)$. Every
   deterministic-encoder code has $R\le h(p)+\delta$.
   *Proof.* Superadditivity: concatenate independent strategy draws; the output blocks are
   independent and entropies add. Upper bound: $H(Y^n)-H(Z^n)=H(Y^n\mid Z^n)-H(Z^n\mid Y^n)$,
   with $H(Y^n\mid Z^n)\le nh(p\star p)$ and
   $H(Z^n\mid Y^n)\ge H(Z^n\mid Y^n,T)=nh(p)$. The last statement follows from Claim 3,
   applied with the code's own strategy law. ∎
5. **[numerical]** (`code/entropy_gap.py`, softmax L-BFGS multistart.) At $p=1/32$:
   $\Delta_2/2\ge0.018243$ and $\Delta_3/3\ge0.027118$. The required value is
   $h(p\star p)-h(p)=0.12903$, and the AC upper bound is $h(p\star p)=0.32961$. At
   $p=0.1$, $\Delta_2/2\ge0.022611$.
   - These are lower bounds attained by explicit strategy laws; the optimizer is local.
   - The $n=4$ run, at 32768 strategies, found only a local optimum, 0.0194, below
     $\tfrac34\Delta_3/3$.
   - The $n=2$ optimizer is a three-strategy mixture: $X_1$ uniform, and $X_2$ either
     constant or equal to $\neg Y_1$ when $X_1=0$. Feedback lets Bob's second output have
     more entropy than Eve's.
6. **[conjectural]** $\delta<h(p\star p)-h(p)$ for the equal-crossover BSC pair. In that
   case deterministic encoders cannot attain the AC bound, and any optimal scheme must spend
   private randomness. That is what the AC lower-bound scheme does.

## Details

`entropy_gap.py n p starts` enumerates all $\prod_{i<n}2^{2^i}$ deterministic strategies.
It computes their exact $Y^n$ and $Z^n$ laws and maximizes $H(Y^n)-H(Z^n)$ over the
simplex, parametrized by softmax and with an analytic gradient. Runtime is seconds for
$n\le3$ and about 15 s per start batch for $n=4$.

## Verification

Claims 1–4 are short information identities, self-checked. Claim 5 is a numerical lower
bound only: the objective is a difference of concave functions, so the computed values are
local maxima. No independent reviewer.

## Dead ends

- **Coupled converse from Claim 1 plus reliability.** Combining
  $nR\le H(Z^n\mid M)-nH(E\mid D)$ with $nR\le n-H(Y^n\mid M)$, and bounding
  $H(Z^n\mid Y^n,M)$, gives $R\le\frac12(1+h(p)-H(E\mid D))$, which is 0.565 at
  $p=1/32$. That is weaker than AC. Single-letterizing $I(D^n;Z^n\mid M)$ loses the
  feedback term $\sum_iI(Y^{i-1};Y_i\mid M,Z^{i-1})$. That term can be as large as
  $1-h(p)$ per letter, so no per-letter cap below AC follows.
- **Linear feedback masking** $X_i=C_i\oplus Y_{i-1}$. With a uniform Eve output, the
  total secrecy budget $H(C^n,B^n\mid Z^n)$ equals $nh(p)$. That is Claim 3's ceiling
  again, with no gain.

## References

- R. Ahlswede, N. Cai, "Transmission, identification and common randomness capacities for
  wire-tape channels with secure feedback from the decoder," in *General Theory of Information
  Transfer and Combinatorics*, LNCS 4123, 2006.
- E. Ardestanizadeh, M. Franceschetti, T. Javidi, Y.-H. Kim, "Wiretap channel with secure
  rate-limited feedback," IEEE Trans. IT 55(12), 2009.
- Prior attempts: `2026-12-02-codex-open-quantum.md` (additive-group lower bound
  $\min\{C_B,H(B\mid E)\}$) and `2026-12-03-codex-attack-wiretap-feedback.md` (strategy
  regularization, $L(1/32)\approx0.30592$, restricted ceiling $h(p)$).
- Novelty: the noise-difference identity and the deterministic-encoder bound are elementary.
  I did not find them in the cited works or prior attempts. No broader search was made.
