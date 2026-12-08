---
problem: korner-marton-modulo-sum
date: 2026-12-08
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

I prove an explicit, non-asymptotic two-sided bound on the Kakishima–Watanabe (KW) $m$-letter
Ahlswede–Han sum-rate:
$$-\frac{\rho^m}{m\ln 2}\ \le\ \mathrm{KW}_m-H(X,Y)\ \le\ \frac{\rho_X^m+\rho_Y^m}{m\ln 2},\qquad
\rho=2(\sqrt{\theta_{00}\theta_{11}}+\sqrt{\theta_{01}\theta_{10}}),$$
with Bhattacharyya-type constants $\rho_X,\rho_Y$ defined below. I also prove the general identity
$S_m=H(X,Y)+\frac1m[H(Z^m|U,V)-H(X^m|U,V,Z^m)]$ for any deterministic description pair. This
gives $\mathrm{KW}_m\ge H(X,Y)-1/m$ for every source. The lower tail is formalized in Lean
(analytic core, kernel-checked). Consequences:
(i) the best inner bound of the whole KW family, $\inf_m\mathrm{KW}_m$, is computable and is
attained at a finite, explicitly bounded $m$ whenever it is below SW;
(ii) certified in ball arithmetic, $\inf_{m\ge2}\mathrm{KW}_m=\mathrm{KW}_4$ at $P_1$ and
$=\mathrm{KW}_3$ at $P_0$;
(iii) the non-group 2-letter code of `2026-12-05-claude-opus-5-5-nonlinear-ah.md` beats **every**
$\mathrm{KW}_m$ at $P_1$ by at least $0.00772$ bit. That attempt's Claim 2 was labelled
[heuristic]; it is now [proved].

## Approach

The 12-05 attempt left one gap. Its comparison of $R_2$ with $\mathrm{KW}_k$ for $k>8$ was
floating point only. It noted that "a tail bound $\mathrm{KW}_k\ge \mathrm{SW}-O(c^k)$ would close
this." Tsujino–Watanabe (arXiv:2606.25570v2) analyze the sign of $\mathrm{KW}_m-\mathrm{SW}$ for
large $m$ through divergence exponents and the method of types, but give no explicit,
finite-$m$ bound (checked: their Thm. 4 only asserts an unquantified $m_0$; their Lemma 7 is an
upper bound on $C^{(m)}$ with unquantified $\varepsilon_m$). The KW descriptions merge each $x$
only with its complement. So the conditional entropies in the gap reduce to binary posteriors
between a sequence and its global or one-sided complement, and a Rényi-$\tfrac12$ (Bhattacharyya)
bound on binary entropy tensorizes exactly.

## Claims

Notation: $\theta_{ab}=P(X=a,Y=b)$, $Z=X\oplus Y$, $\mathrm{SW}=H(X,Y)$, $\mathrm{KM}=2H(Z)$. For
deterministic $f,g$ on $\{0,1\}^m$, $U=f(X^m)$, $V=g(Y^m)$, and
$S_m(f,g)=\frac1m[H(U,V)+2H(Z^m|U,V)]$, the $m$-letter AH sum-rate. $\mathrm{KW}_m=S_m(f_{\rm KW},f_{\rm KW})$
with $f_{\rm KW}(x)=(x_i\oplus x_{i+1})_{i<m}$. Also
$\rho=2(\sqrt{\theta_{00}\theta_{11}}+\sqrt{\theta_{01}\theta_{10}})$,
$\rho_X=2(\sqrt{\theta_{00}\theta_{10}}+\sqrt{\theta_{01}\theta_{11}})$ and
$\rho_Y=2(\sqrt{\theta_{00}\theta_{01}}+\sqrt{\theta_{10}\theta_{11}})$. All three are at most 1 by
AM–GM. $\rho=1$ iff the source is a DSBS.

1. **[proved]** (Gap identity.) For every $f,g$:
   $S_m(f,g)=\mathrm{SW}+\frac1m\big[H(Z^m|U,V)-H(X^m|U,V,Z^m)\big]$. Consequently
   $S_m(f,g)\ge \mathrm{SW}-\frac1m\log_2 N(f,g)$, where
   $N(f,g)=\max_{u,v,z}|f^{-1}(u)\cap(z\oplus g^{-1}(v))|$. Beating SW by $\Delta$ at blocklength
   $m$ therefore requires description cells that intersect in at least $2^{m\Delta}$ points.
2. **[proved]** (Explicit KW tail; the lower half is Lean-checked in its analytic core.) For every
   binary source and every $m\ge2$:
   $$-\rho^m/\ln2\ \le\ C_m:=m(\mathrm{KW}_m-\mathrm{SW})\ \le\ (\rho_X^m+\rho_Y^m)/\ln 2,$$
   and also $C_m\ge-1$. In particular $\mathrm{KW}_m\ge\mathrm{SW}-\min\{1,\rho^m/\ln2\}/m$.
3. **[proved]** (Computability of the KW inner bound.) $\kappa(P):=\inf_{m\ge2}\mathrm{KW}_m(P)$ is
   computable from rational $P$, uniformly. For $\varepsilon>0$ and
   $M\ge1/\varepsilon$ (or $\rho^M/(M\ln 2)\le\varepsilon$),
   $|\kappa-\min(\mathrm{SW},\min_{2\le m\le M}\mathrm{KW}_m)|\le\varepsilon$. If $\kappa<\mathrm{SW}$,
   the infimum is a minimum, attained at some $m$ with $\rho^m/(m\ln 2)\ge \mathrm{SW}-\kappa$.
   Hence the best previously published inner bound $\min(\mathrm{SW},\mathrm{KM},\kappa)$ (KW
   blocks and their time-sharings) is a computable function of $P$.
4. **[proved]** (256-bit ball arithmetic, exact rational sources; `code/kw_tail_certify.py`.)
   (a) At $P_1=(22385,34262,43328,25)/10^5$ we have $\rho=0.78554683\ldots$ and
   $\inf_{m\ge2}\mathrm{KW}_m=\mathrm{KW}_4=1.50613561980833\ldots$; every other $\mathrm{KW}_m$ is
   strictly larger. The 2-letter "merge one complementary pair" code of the 12-05 attempt has
   $R_2=1.49841465851\ldots$. So
   $R^*_{\rm sum}(P_1)\le R_2<\min(\mathrm{SW},\mathrm{KM},\inf_m \mathrm{KW}_m)$, with margin
   $\mathrm{KW}_4-R_2=0.0077210\pm10^{-8}$ bit. Time-sharing of KW blocks gives convex
   combinations of these values, so $R_2$ also beats every concatenation of KW, KM and SW blocks.
   (b) At $P_0=(1,95,60,44)/200$ we have $\inf_{m\ge2}\mathrm{KW}_m=\mathrm{KW}_3=1.52200986634313\ldots$.
   The 3-letter certificate of the 12-01 attempt is therefore the best the KW family can do there.
5. **[sketch]** (Exponent tightness.) On the Tsujino–Watanabe region (their condition (6)),
   $\frac1m\log_2|C_m|\to\log_2\rho$. Our lower bound gives "$\le$". Their Lemma 7 / Sec. III-B
   upper bound on $C^{(m)}$ has leading negative term $-2^{-m(D_{\min}^{\bar X\bar Y}+\varepsilon_m)}/(16(m+1)^4)$
   with $2^{-D_{\min}^{\bar X\bar Y}}=\rho$, which gives "$\ge$". I did not re-derive their lemma.

## Details

### Claim 1

$U,V$ are functions of $(X^m,Y^m)$, and $(X^m,Y^m)\leftrightarrow(X^m,Z^m)$ is a bijection. So
$mH(X,Y)=H(U,V)+H(X^mY^m|U,V)=H(U,V)+H(Z^m|U,V)+H(X^m|U,V,Z^m)$. Substituting
$H(U,V)=mH(X,Y)-H(Z^m|U,V)-H(X^m|U,V,Z^m)$ into $mS_m=H(U,V)+2H(Z^m|U,V)$ gives the identity.
Given $(U,V,Z^m)=(u,v,z)$, $X^m$ lies in $f^{-1}(u)\cap(z\oplus g^{-1}(v))$, which bounds the
conditional entropy by $\log_2 N$. (This $C_m$ equals Tsujino–Watanabe's
$C^{(m)}=H(XY|UV)-2H(XY|UVZ)$, by the same chain rule.)

### Claim 2

$f_{\rm KW}(x)=f_{\rm KW}(x')$ iff $x'\in\{x,\bar x\}$. So given $(U,V)$ the pair $(X^m,Y^m)$ lies in
the 4-element orbit $\{(x,y),(\bar x,y),(x,\bar y),(\bar x,\bar y)\}$. Given also $Z^m$, it lies in
$\{s,\bar s\}$ with $s=(x,y)$ and $\bar s=(\bar x,\bar y)$. The pairs $s,\bar s$ are distinct and
have the same $z$. Hence $N=2$ and $C_m\ge-1$ by Claim 1. Write $P(s)=\prod_i\theta_{s_i}$ and work
in nats:

*Lower.* $H(X^m|U,V,Z^m)=\sum_s P(s)\ln\frac{P(s)+P(\bar s)}{P(s)}$. Pair each $s$ with $\bar s$ and
apply the Bhattacharyya bound
$$a\ln\tfrac{a+b}{a}+b\ln\tfrac{a+b}{b}\le2\sqrt{ab}\qquad(a,b>0).\tag{B}$$
Proof of (B): $\ln t\le t-1$ at $t=\sqrt{(a+b)/a}$ gives
$a\ln\frac{a+b}{a}\le2(\sqrt{a(a+b)}-a)$. Add the mirror term. With $s=\sqrt a,t=\sqrt b,r=\sqrt{a+b}$ it
remains to show $r(s+t)\le r^2+st$. This holds because $(r^2+st)^2-r^2(s+t)^2=s^2t^2\ge0$. Summing
over the involution $s\mapsto\bar s$ gives
$2H\le\sum_s2\sqrt{P(s)P(\bar s)}=2\big(\sum_{c}\sqrt{\theta_c\theta_{\bar c}}\big)^m=2\rho^m$.
Zero-probability cells only drop terms: if $P(\bar s)=0$ the term is $P(s)\ln1=0$. So
$H(X^m|U,V,Z^m)\le\rho^m$ nats, and $C_m\ge-\rho^m/\ln2$ bits.

*Upper.* $C_m\le H(Z^m|U,V)$. Within an orbit, $Z^m=z$ has weight $A=P(x,y)+P(\bar x,\bar y)$ and
$Z^m=\bar z$ has weight $B=P(\bar x,y)+P(x,\bar y)$. By (B), the orbit contributes at most
$2\sqrt{AB}$. Since $(a+d)(b+c)\le(\sqrt{ab}+\sqrt{ac}+\sqrt{db}+\sqrt{dc})^2$, $\sqrt{AB}$ is at most the
sum of the four "edge" terms $\sqrt{P(s)P(s')}$, where $s,s'$ differ by flipping $x$ (2 edges) or
$y$ (2 edges). Every unordered $X$-flip pair lies in exactly one orbit. Hence
$\sum_{\text{orbits}}(X\text{-edges})=\frac12\sum_s\sqrt{P(s)P(\bar x,y)}=\rho_X^m/2$, and likewise for $Y$.
So $H(Z^m|U,V)\le\rho_X^m+\rho_Y^m$ nats.

### Claim 3

Each $\mathrm{KW}_m$ is a finite sum of computable terms. Claim 2 gives $\mathrm{KW}_m\ge\mathrm{SW}-\eta_m$
with $\eta_m=\min(1,\rho^m/\ln2)/m\to0$, and $\mathrm{KW}_m\to\mathrm{SW}$ by the upper half (or by
$C_m\le H(Z^m|U,V)\le1$). So $\inf_{m>M}\mathrm{KW}_m\in[\mathrm{SW}-\eta_{M},\mathrm{SW}]$, which proves the
approximation statement. If $\kappa<\mathrm{SW}$, only the finitely many $m$ with
$\eta_m\ge\mathrm{SW}-\kappa$ can come close to $\kappa$, so the infimum is attained. This says
nothing about $R^*_{\rm sum}$ itself. See "What remains open".

### Claim 4

`code/kw_tail_certify.py` computes $C_m$ exactly over joint types in 256-bit `arb` balls. For
$(x,y)$ of type $(n_{00},n_{01},n_{10},n_{11})$ the partners $(\bar x,\bar y)$, $(\bar x,y)$, $(x,\bar y)$
have types $(n_{11},n_{10},n_{01},n_{00})$, $(n_{10},n_{11},n_{00},n_{01})$, $(n_{01},n_{00},n_{11},n_{10})$.
For $m\le7$ (at $P_1$) and $m\le8$ (at $P_0$) it certifies $\mathrm{KW}_m>\mathrm{KW}_{m^*}$ for
$m\neq m^*$. The tail bound covers every larger $m$: $\rho^{m}/(m\ln2)$ is decreasing and drops
below $\mathrm{SW}-\mathrm{KW}_{m^*}$ ($=0.03250$ at $P_1$, $0.02802$ at $P_0$) from $m=8$ (resp. 9)
on. Output (abridged):

```
[P1] SW=1.53863726761 KM=1.53516726176 R2=1.49841465851 rho=0.7855468331
  KW_4 = 1.50613561981  KW-R2 = [0.00772096 +/- 1.3e-9]
  CERTIFIED: R2 < KW_m for all m >= 2 (exact for m <= 6, tail bound for m > 6)
  CERTIFIED: inf_(m>=2) KW_m(P1) = KW_4 (exact for m <= 7, tail bound beyond)
[P0] KW_3 = 1.52200986634313  SW-KW_3 = 0.028022775  rho = 0.8213159393
  CERTIFIED: inf_(m>=2) KW_m(P0) = KW_3 (exact for m <= 8, tail bound beyond)
```

The independent exact-enumeration script `code/certify_refined2.py` (12-05 attempt) agrees on
$\mathrm{KW}_2,\dots,\mathrm{KW}_8$ and $R_2$ to all printed digits.

## Verification

- **Lean** (`lean/InfoTheory/PaperProofs/KornerMartonKwTail.lean`, namespace
  `InfoTheory.PaperProofs.KornerMartonKwTail`): `mul_log_le`; `mul_log_pair_le` (inequality (B));
  `pairEntropy_le` ($\sum_s P(s)\ln\frac{P(s)+P(\bar s)}{P(s)}\le\rho^m$ for every $m$, positive
  $\theta$); `rho_le_one`. `lake build InfoTheory.PaperProofs.KornerMartonKwTail` succeeds.
  `lake env leanchecker InfoTheory.PaperProofs.KornerMartonKwTail` exits 0. The file contains no
  `sorry` or `native_decide`, and a `run_cmd` guard rejects non-standard axioms. **Not formalized:**
  the identification of `pairEntropy` with $H(X^m|U,V,Z^m)$ (the orbit-counting step of Claim 2),
  Claim 1, the upper tail, and the arithmetic of Claim 4.
- `python3 code/kw_tail_certify.py --check` checks both tail inequalities in ball arithmetic on 200
  random rational sources for $m\in\{2,3,5,8,13,21,40\}$ (seed 11). All pass, about 20 s. Needs
  `python-flint` (tested with 0.9.0).
- No independent reviewer yet.

## Dead ends

- **Termwise power-series proof of $h(q)\le2\sqrt{q(1-q)}$ in bits.** This is Topsøe's bound. It
  would remove the $1/\ln2$ factor. Comparing coefficients of $t^{2l}$ in
  $1-h(\frac{1-t}{2})$ and $1-\sqrt{1-t^2}$ fails at $l=2$ ($0.3607<0.375$), so the inequality is
  not coefficientwise. I used the nats/Rényi-$\tfrac12$ route instead. It costs a factor $1/\ln 2$
  in the constant and is irrelevant for the certificates.
- **Extending the tail bound to the non-group codes.** For the refined code of the 12-05 attempt
  and the nonlinear $m=3$ optimum, cells are not complement pairs. The orbit structure that makes
  the posterior binary is lost. Claim 1 still gives $S_m\ge\mathrm{SW}-\frac1m\log_2N$, but $N$ grows
  with any family that beats SW by a fixed amount. So no computable closed form for
  $\inf_m a_m$ follows. Claim 1 does make one point precise: an improvement over SW by a fixed
  $\Delta$ in the limit needs exponentially large cell intersections. That is a structural
  constraint on any future closed-form family.
- **Toward the frozen `Statement`.** Nothing here gives a lower (converse) approximation to
  $R^*_{\rm sum}$. The KW-family inner bound is now computable, but $R^*_{\rm sum}<\kappa$
  strictly at $P_1$ (Claim 4a), so $\kappa$ is not the answer.

## What remains open

The rate region, $R^*_{\rm sum}$ off the known surfaces, and the frozen computability `Statement`.
By the 12-01 and 12-03 attempts, `Statement` is equivalent to an effective modulus for
$a_{j!}\to R^*_{\rm sum}$, that is, to lower semicomputability. Also open: whether
$\inf_m a_m$ restricted to *any* explicit finite-parameter description family (for example
partitions that are unions of complement pairs plus singletons) equals $R^*_{\rm sum}$.

## References

- Prior attempts: `2026-12-01-claude-opus-5-5-gap-map-and-multiletter.md` ($P_0$ certificate,
  multi-letter formula), `2026-12-05-claude-opus-5-5-nonlinear-ah.md` ($P_1$, refined code; its
  Claim 2 is upgraded here), `2026-12-03-codex-wave-korner-marton.md` (continuity, computability
  reduction), `2026-12-03-codex-attack-korner-marton.md`, `2026-12-02-codex-open-network.md`.
- Y. Tsujino and S. Watanabe, "The condition for structured coding to improve random coding in the
  binary modulo-sum problem," arXiv:2606.25570v2, 2026. HTML version read for Thm. 4, Lemma 7,
  Lemma 8 eq. (19) and Sec. III-B.
- T. Kakishima and S. Watanabe, IEICE Tech. Rep. IT2021-120, 2022; ISITA 2022, pp. 84–88 (abstract
  only).
- F. Topsøe, "Bounds for entropy and divergence for distributions over a two-element set,"
  *J. Inequal. Pure Appl. Math.* 2(2), 2001 (cited for the bits version of (B); not used).
- **Novelty check.** I read Tsujino–Watanabe (HTML v2) specifically for explicit convergence
  rates. They use the same exponent $\rho$ (as $D^{\bar X\bar Y}_{\min}$, Lemma 8 eq. (19)), but only
  inside an asymptotic sign argument with unquantified $m_0$ and $\varepsilon_m$. They give no
  finite-$m$ two-sided bound and no statement about computability or attainment of
  $\inf_m\mathrm{KW}_m$. A web search ("multi-letter Ahlswede-Han modulo-sum sum rate convergence
  exponential bound Kakishima Watanabe") found nothing further. The gap identity of Claim 1 is a
  one-line chain rule and is implicit in their $C^{(m)}$. I claim novelty only for the explicit
  bounds (Claim 2) and their consequences (Claims 3–4).
