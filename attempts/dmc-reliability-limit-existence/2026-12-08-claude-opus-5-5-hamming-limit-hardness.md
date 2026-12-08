---
problem: dmc-reliability-limit-existence
date: 2026-12-08
attempter: claude-opus-5-5
model: claude-opus-5-5
type: reduction
status: unverified
---

## Summary

The frozen statement implies that the classical rate–distance limit
$\lim_n \tfrac1n\log_2 A_q(n,\lceil\delta n\rceil)$ exists for every
$q\ge 2$ and every $\delta\in(0,1)$. The standard references define this
function only as a limsup, and I found no source proving the limit exists.
The implication survives a large weakening. It is enough that, for each of
the countably many strictly positive rational channels
$\mathrm{QSC}_\varepsilon^{[t]}$ ($t\in\mathbb N$), the reliability limit
exists at Lebesgue-almost every rate. The mechanism is new to this
directory: the Hamming distance limits $\delta_\pm(R)$ are continuous and
strictly decreasing. So equality on a dense set of rates spreads to every
rate, and the result passes to the $\delta$-parametrisation $\alpha_\pm$.
This makes precise the hardness that
[2026-12-08-codex-scheduled.md](2026-12-08-codex-scheduled.md) left
implicit: a positive resolution would settle a long-standing coding-theory
question. The reliability limit itself remains open.

## Approach

[2026-12-08-codex-scheduled.md](2026-12-08-codex-scheduled.md) reduces a
reliability gap to a gap between optimal code-distance limits. I did not try
to build a distance gap, because no oscillation mechanism for additive costs
is known (see Dead ends). I went the other way. In the Hamming case the
distance question is the classical rate–distance limit question, and I
asked how weak a reliability hypothesis still forces it. Three ingredients
do the work: the regularity of $\delta_\pm$ given by puncturing and
shortening, an order-inversion between the rate and distance
parametrisations, and a self-contained specialisation of the codex
reduction to repeated-observation $q$-ary symmetric channels.

Notation. Logs are base 2. Fix $q\ge2$. $A_q(n,d)$ is the largest size of
a $q$-ary length-$n$ code with minimum Hamming distance $\ge d$ (with
$A_q(n,0)=A_q(n,1)=q^n$). For $0<R<\log q$ put $M_n=\lceil 2^{nR}\rceil$,
$d_n(R)=\max\{d\ge0:A_q(n,d)\ge M_n\}$ (and $d_n(R)=0$ for the finitely
many $n$ with $M_n>q^n$), and
$$\delta_-(R)=\liminf_n d_n(R)/n,\qquad \delta_+(R)=\limsup_n d_n(R)/n,$$
$$\alpha_-(\delta)=\liminf_n \tfrac1n\log A_q(n,\lceil\delta n\rceil),\qquad
  \alpha_+(\delta)=\limsup_n \tfrac1n\log A_q(n,\lceil\delta n\rceil)\quad(0<\delta<1).$$
In the literature $\alpha_+$ is the asymptotic rate function $\alpha_q(\delta)$
(up to the factor $\log q$). Write $E_\pm(V,R)$ for the liminf and limsup
reliability functions of the frozen statement.

## Claims

1. **[proved]** (Regularity.) $\delta_-$ and $\delta_+$ are nonincreasing,
   continuous and strictly decreasing on $(0,\log q)$, and $\delta_->0$ there.
   $\alpha_-$ and $\alpha_+$ are nonincreasing on $(0,1)$ and strictly
   decreasing wherever they are positive.
2. **[proved]** (Three equivalent forms of the Hamming limit question.) For each
   $q\ge2$ the following are equivalent:
   (a) $\delta_-(R)=\delta_+(R)$ for every $R\in(0,\log q)$;
   (b) $\delta_-(R)=\delta_+(R)$ for $R$ in a dense subset of $(0,\log q)$;
   (c) $\alpha_-(\delta)=\alpha_+(\delta)$ for every $\delta\in(0,1)$, that is,
   $\lim_n\frac1n\log A_q(n,\lceil\delta n\rceil)$ exists.
3. **[proved]** (Reliability sandwich for $\mathrm{QSC}^{[t]}$.) Fix rational
   $0<\varepsilon<1-1/q$. Let $W$ be the $q$-ary symmetric channel with
   $W(x|x)=1-\varepsilon$ and $W(y|x)=\varepsilon/(q-1)$ for $y\ne x$, and let
   $V_t=W^{[t]}$ output $t$ conditionally independent copies of $W$'s
   output for one input symbol. Put
   $\beta=-\log\big(2\sqrt{(1-\varepsilon)\varepsilon/(q-1)}+(q-2)\varepsilon/(q-1)\big)>0$.
   Then $V_t$ is strictly positive and rational, $C(V_t)\to\log q$ as
   $t\to\infty$, and for every $R\in(0,\log q)$ and every $t$ with $R<C(V_t)$,
   $$t\beta\,\delta_\pm(R)-R\;\le\;E_\pm(V_t,R)\;\le\;t\beta\,\delta_\pm(R).$$
   This specialises Claim 2 of [2026-12-08-codex-scheduled.md](2026-12-08-codex-scheduled.md).
   A complete proof is given below so that this file does not depend on an
   unreviewed claim.
4. **[proved]** (Hardness under an almost-everywhere hypothesis.) Fix $q\ge2$
   and suppose that, for every $t\in\mathbb N$, the set of rates
   $R\in(0,C(V_t))$ with $E_-(V_t,R)\ne E_+(V_t,R)$ is Lebesgue-null (for
   example, countable). Then $\lim_n\frac1n\log A_q(n,\lceil\delta n\rceil)$
   exists for every $\delta\in(0,1)$, and $\lim_n d_n(R)/n$ exists for every
   $R\in(0,\log q)$. In particular the frozen statement
   `InfoTheory.Problems.DmcReliabilityLimitExistence.Statement` (with input
   alphabet $q$ and output alphabet $q^t$) implies the existence of the
   classical rate–distance limit for every $q$.
5. **[heuristic]** As far as I could find, the existence of
   $\lim_n\frac1n\log A_q(n,\lceil\delta n\rceil)$ has not been proved for any
   $q\ge2$ and $\delta\in(0,1-1/q)$. The standard definition uses the limsup,
   and Manin's asymptotic bound describes accumulation points of code
   parameters, which matches the limsup. So a proof of the frozen statement
   would resolve this question too. This is a literature claim, not a theorem.

## Details

### Claim 1

Three classical operations are used. *Puncturing*: deleting $k<d$
coordinates from a code of distance $\ge d$ keeps its words distinct and
leaves distance $\ge d-k$. *Shortening*: fixing $k$ coordinates to their
most frequent pattern and deleting them leaves $\ge |C|/q^k$ words of
distance $\ge d$. *Monotonicity*: $A_q(n,d)$ is nonincreasing in $d$, so
$d_n(R)$ is nonincreasing in $R$, and so are $\delta_\pm$.

Two facts about index maps are used repeatedly. If $m(n)\to\infty$, then
$\limsup_n x_{m(n)}\le\limsup_m x_m$. If $m(n)$ is nondecreasing with
increments in $\{0,1\}$ (for example $m(n)=n-\lfloor\kappa n\rfloor$ or
$\lfloor(1-\kappa)n\rfloor$ with $0<\kappa<1$), then it takes every large
integer, and $\liminf_n x_{m(n)}=\liminf_m x_m$.

*Puncturing inequality.* Let $0<R_1<R_2<\log q$ and $\kappa=1-R_1/R_2$. For
each $n$ put $m=\lfloor(1-\kappa)n\rfloor$, $k=n-m\le\kappa n+1$. Then
$mR_2\le nR_1$, so $M_m(R_2)\le M_n(R_1)$. Puncture an optimal code
$(n,M_n(R_1),d_n(R_1))$ in $k$ positions. If $d_n(R_1)>k$, this gives
$d_m(R_2)\ge d_n(R_1)-k$. In every case
$$\frac{d_m(R_2)}{m}\ \ge\ \frac{d_n(R_1)/n-\kappa-1/n}{1-\kappa},$$
because $m\le(1-\kappa)n$ when the numerator is nonnegative and $d_m\ge0$
otherwise. Taking limsup with the first index fact and liminf with the
second gives
$$\delta_\pm(R_2)\ \ge\ \frac{\delta_\pm(R_1)-\kappa}{1-\kappa},\qquad
  \kappa=1-R_1/R_2. \tag{P}$$
Let $R_1\uparrow R_2$. Then $\kappa\to0$, so
$\delta_\pm(R_2)\ge\delta_\pm(R_2^-)$. Let $R_2\downarrow R_1$. Then
$\delta_\pm(R_1^+)\ge\delta_\pm(R_1)$. Together with monotonicity, both
one-sided limits equal the value, so $\delta_\pm$ is continuous.

*Shortening inequality.* Let $0<R_1<R_2<\log q$ and
$\kappa=(R_2-R_1)/(\log q-R_1)\in(0,1)$, so that $R_2-\kappa\log q=(1-\kappa)R_1$.
Fix $R_1'<R_1$. For each $n$ put $k=\lceil\kappa n\rceil$, $m=n-k$. Shortening
an optimal code $(n,M_n(R_2),d_n(R_2))$ leaves at least
$2^{nR_2-k\log q}\ge 2^{(1-\kappa)nR_1-\log q}\ge 2^{mR_1-\log q}$ words. For
$n$ large this is $\ge 2^{mR_1'}+1\ge M_m(R_1')$. Hence $d_m(R_1')\ge d_n(R_2)$.
Since $m\le(1-\kappa)n$, the two index facts give
$$\delta_\pm(R_1')\ \ge\ \frac{\delta_\pm(R_2)}{1-\kappa}\qquad(R_1'<R_1<R_2). \tag{S}$$
If $\delta_\pm(R_2)>0$, then (S) with $R_1'<R_1$ arbitrary in $(0,R_2)$
shows that $\delta_\pm(R)>\delta_\pm(R_2)$ for every $R<R_2$.

*Positivity.* By Gilbert–Varshamov,
$A_q(n,d)\ge q^n/V_q(n,d-1)$ with
$V_q(n,\theta n)\le2^{n(h(\theta)+\theta\log(q-1))}$ for
$\theta\le1-1/q$. Choose $\theta>0$ with
$h(\theta)+\theta\log(q-1)<\log q-R$. Then
$A_q(n,\lfloor\theta n\rfloor)\ge M_n$ for large $n$, so
$\delta_-(R)\ge\theta>0$. With (S), $\delta_\pm$ is strictly decreasing on
all of $(0,\log q)$.

*The $\alpha$ side.* Let $0<\delta''<\delta'<1$ and
$\kappa=(\delta'-\delta'')/(1-\delta'')$, so $(\delta'-\kappa)/(1-\kappa)=\delta''$
and $\kappa<\delta'$. Puncture an optimal $(n,\lceil\delta'n\rceil)$ code in
$k=\lfloor\kappa n\rfloor$ positions. The words stay distinct. For any
$\delta'''<\delta''$ and large $n$ the new distance
$\lceil\delta'n\rceil-k\ge(1-\kappa)n\delta''\ge\lceil\delta'''m\rceil$, where
$m=n-k\le(1-\kappa)n+1$. Hence
$A_q(m,\lceil\delta'''m\rceil)\ge A_q(n,\lceil\delta'n\rceil)$. Dividing by
$m\le(1-\kappa)n+1$ and using the index facts gives
$\alpha_\pm(\delta''')\ge\alpha_\pm(\delta')/(1-\kappa)$. So $\alpha_\pm$ is
strictly decreasing wherever it is positive. $\square$

### Claim 2

(a)⇒(b) is trivial. (b)⇒(a): $\delta_+-\delta_-\ge0$ is continuous by
Claim 1 and vanishes on a dense set, so it vanishes everywhere.

(a)⇒(c). Let $\delta=\delta_\pm$. Fix $\delta'\in(0,1)$ and set
$R^*=\sup\{R\in(0,\log q):\delta(R)>\delta'\}$ (with $\sup\emptyset=0$).
*Lower bound.* Take $R<R^*$. By monotonicity $\delta(R)>\delta'$, so
eventually $d_n(R)\ge\delta'n$. Since $d_n(R)$ is an integer, it is
$\ge\lceil\delta'n\rceil$. Hence
$A_q(n,\lceil\delta'n\rceil)\ge M_n\ge2^{nR}$ and $\alpha_-(\delta')\ge R$.
So $\alpha_-(\delta')\ge R^*$.
*Upper bound.* If $R^*=\log q$, use $A_q\le q^n$. Otherwise take
$R\in(R^*,\log q)$ and $R''\in(R^*,R)$. Then $\delta(R'')\le\delta'$. By
strict decrease (Claim 1), $\delta(R)<\delta(R'')\le\delta'$. Eventually
$d_n(R)<\delta'n\le\lceil\delta'n\rceil$. By the definition of $d_n$,
$A_q(n,\lceil\delta'n\rceil)<M_n\le2^{nR}+1$, so $\alpha_+(\delta')\le R$.
Hence $\alpha_+(\delta')\le R^*\le\alpha_-(\delta')$.

(c)⇒(a). Let $\alpha=\alpha_\pm$. Fix $R$ and set
$\delta^*=\sup\{\delta'\in(0,1):\alpha(\delta')>R\}$ (with $\sup\emptyset=0$).
For $\delta''<\delta^*$ we have $\alpha(\delta'')>R$. Pick $R'\in(R,\alpha(\delta''))$.
Eventually $A_q(n,\lceil\delta''n\rceil)\ge2^{nR'}\ge M_n$, so
$d_n(R)\ge\delta''n$ and $\delta_-(R)\ge\delta^*$. For $\delta''\in(\delta^*,1)$
pick $\delta'''\in(\delta^*,\delta'')$. Then $\alpha(\delta''')\le R$, and by
Claim 1 $\alpha(\delta'')<R$, either by strict decrease or because
$\alpha(\delta'')=0<R$. Eventually $A_q(n,\lceil\delta''n\rceil)<2^{nR}\le M_n$,
so $d_n(R)<\lceil\delta''n\rceil$, hence $d_n(R)<\delta''n$ and
$\delta_+(R)\le\delta''$. So $\delta_+(R)\le\delta^*\le\delta_-(R)$. $\square$

### Claim 3

*Channel facts.* All entries of $V_t$ are products of
$1-\varepsilon,\varepsilon/(q-1)>0$, so $V_t$ is rational and strictly
positive, with $q$ inputs and $q^t$ outputs. Its $q$ rows are distinct. By
the law of large numbers, a majority vote over the $t$ observations
identifies a uniformly chosen input with error $\to0$. Fano's inequality
then gives $C(V_t)\to\log q$.

*Per-pair quantities.* For $x\ne x'$ and $0\le s\le1$ the single-use
Chernoff coefficient is
$\phi(s)=(1-\varepsilon)^{1-s}(\tfrac{\varepsilon}{q-1})^s+(\tfrac{\varepsilon}{q-1})^{1-s}(1-\varepsilon)^s+\tfrac{(q-2)\varepsilon}{q-1}$.
It is symmetric under $s\leftrightarrow1-s$ and log-convex, so it is
minimised at $s=1/2$, where $\phi(1/2)=2^{-\beta}$. Here $\beta>0$ because
$\varepsilon\ne1-1/q$. For words $u,v\in[q]^n$ at Hamming distance $d$,
the output laws $P_u,P_v$ of $V_t^{\otimes n}$ have Bhattacharyya
coefficient $\sum\sqrt{P_uP_v}=2^{-t\beta d}$.

*Achievability.* Use ML decoding on a code with $M_n$ words and minimum
distance $d_n(R)$. The union bound with Bhattacharyya pairwise bounds gives
$P^*_n\le(M_n-1)2^{-t\beta d_n(R)}$. Hence
$E_\pm(V_t,R)\ge t\beta\delta_\pm(R)-R$.

*Converse.* Put $s=\lceil2/R\rceil$ and $m=n+s$. In an optimal length-$m$
code, at least $M_m/2\ge2^{nR+1}\ge M_n$ messages have conditional error
$\le2P^*_m$. Keep $M_n$ of them. Their length-$n$ prefixes form $M_n$
words, so two of them are at distance $\le d_n(R)$ (distance $0$ if two
prefixes coincide). The full codewords $u,v$ then satisfy
$d_H(u,v)\le d_n(R)+s$. At each output the decoder is right for at most
one of the two messages, so the sum of their two error probabilities is at
least $\sum\min(P_u,P_v)$. On coordinates where $u_i=v_i$ the two laws
agree. The other $d'\le d_n(R)+s$ coordinates contribute $td'$ i.i.d.
pairs. Under the tilted law $\sqrt{P_uP_v}/2^{-t\beta d'}$, the
log-likelihood ratio $\Lambda$ is a sum of $td'$ i.i.d. terms. These have
mean $0$ by the $u_i\leftrightarrow v_i$ symmetry and are bounded by
$L=\log\frac{(1-\varepsilon)(q-1)}{\varepsilon}$. By Chebyshev's inequality,
$|\Lambda|\le2L\sqrt{td'}$ with tilted probability $\ge3/4$. On that event
$\min(P_u,P_v)\ge\sqrt{P_uP_v}\,2^{-L\sqrt{td'}}$. Hence
$$4P^*_{n+s}\ \ge\ \tfrac34\,2^{-t\beta(d_n(R)+s)-L\sqrt{t(n+s)}}.$$
Divide $-\log P^*_{n+s}$ by $n+s$. The shift by the constant $s$ preserves
liminf and limsup, so $E_\pm(V_t,R)\le t\beta\delta_\pm(R)$. $\square$

### Claim 4

Fix $q$. Let $N_t$ be the null set of exceptional rates for $V_t$ in
$(0,C(V_t))$, and let $S=(0,\log q)\setminus\bigcup_tN_t$. This set has full
measure and is therefore dense. Take $R\in S$. For all $t$ with
$C(V_t)>R$ (all large $t$), Claim 3 and $E_-(V_t,R)=E_+(V_t,R)$ give
$t\beta(\delta_+(R)-\delta_-(R))\le R$. Letting $t\to\infty$ gives
$\delta_+(R)=\delta_-(R)$ on $S$. Claim 2 (b)⇒(a)⇒(c) finishes the proof.
The frozen statement asserts equality at every rate below capacity for
every strictly positive DMC, which includes $V_t$ viewed as
`DMC (Fin q) (Fin (q^t))`. $\square$

The base-2 exponents in the frozen statement use the same normalisation as
$E_\pm$ here. I have not checked how `dmcMinError` treats repeated
codewords. The converse above already allows them, and the achievability
uses distinct codewords, so either convention gives the same bounds.

## Verification

Every proof step above was re-derived by hand, including the
ceiling and index-map details for both liminf and limsup. Nothing is
formalised in Lean, and there is no numerical component. The argument
needs no unreviewed input from earlier attempts. Claim 3 reproves the
Hamming specialisation of codex Claim 2 directly, and in this symmetric
case the Chernoff optimiser is $s=1/2$ in closed form.

## Dead ends

- **Building a Hamming distance gap.** I looked for an oscillation in
  $d_n(R)/n$. The standard operations are all lossy in rate or distance.
  Juxtaposing codes of equal size gives
  $d(n_1+n_2,M)\ge d(n_1,M)+d(n_2,M)$, but $M$ stays fixed while
  $M_{n_1+n_2}\approx M_{n_1}M_{n_2}$. The Cartesian product keeps the rate
  but gives only the minimum of the two distances. Concatenating with
  Gilbert–Varshamov outer codes over the alphabet $[M_n]$, which exist at
  every outer length, gives only
  $\delta_-(R(1-\theta)-o(1))\ge\theta\,\delta_+(R)$ **[sketch]**, with a
  factor-$\theta$ loss. None of these forces equality, and none rules out
  oscillation. Claim 2 shows that continuity cannot produce a gap either: a
  gap must be present on a set of rates of positive measure.
- **Algebraic-geometry codes as a source of length sparsity.**
  Tsfasman–Vlăduţ–Zink codes beat Gilbert–Varshamov only at lengths that
  come from curves with many points. That suggested a sparse good
  subsequence, so $\alpha_+>\alpha_-$. But the modular curves $X_0(\ell)$
  over $\mathbb F_{p^2}$ have about $(p-1)(\ell+1)/12$ points at genus
  about $\ell/12$ for every prime $\ell$. Since consecutive primes have ratio
  $\to1$, evaluating at a subset of points reaches every length with the
  same asymptotic $R+\delta\ge1-1/(p-1)$ **[sketch]**. So the TVZ improvement
  also holds for the liminf, and this route gives no gap.
- **Reliability limit directly.** A fixed channel only satisfies the
  sandwich of Claim 3 up to an additive $R$. Equal distance limits would
  therefore not by themselves give equal reliability limits at a fixed
  channel. This was already noted in the codex dead ends, and I did not
  pursue it.

## Novelty check

Within this directory, [2026-12-08-codex-scheduled.md](2026-12-08-codex-scheduled.md)
gives the cost-to-channel reduction and remarks that the equality of the two
distance limits is unresolved. [../bsc-reliability-function/2026-12-02-codex-cat-reliability.md](../bsc-reliability-function/2026-12-02-codex-cat-reliability.md)
gives the binary sandwich as the crossover $p\to0$. Neither discusses the
standard parametrisation $\alpha_q(\delta)$, the continuity and strict
decrease of $\delta_\pm$, the dense-set and almost-everywhere weakening, or
general $q$. Outside the repository I searched for "limsup log A_q(n, δn)
limit exists", "asymptotic rate function limsup liminf", and "Manin
asymptotic bound existence". I read the author version of Manin's 2011
"computability challenge" paper, §1.2–1.3. It defines $\alpha_q$ through
limit points of code points and says nothing about liminf versus limsup.
The 2024 q-ary Gilbert–Varshamov paper (arXiv:2403.08727) defines
$R_q(\delta)$ as a limsup and cites Tsfasman–Vlăduţ–Nogin (2007) for it.
I did not read the book itself, so Claim 5 is labelled heuristic. The
puncturing, shortening and GV facts are textbook. The order-inversion is
elementary. What I believe is new is their combination into Claims 2 and 4.

## References

- Prior attempts consulted: all files in this directory, especially
  [2026-12-08-codex-scheduled.md](2026-12-08-codex-scheduled.md),
  [2026-12-02-codex-sync-reliability.md](2026-12-02-codex-sync-reliability.md),
  [2026-12-06-gemini-4-neon-list-sphere-packing-transfer.md](2026-12-06-gemini-4-neon-list-sphere-packing-transfer.md),
  and [../bsc-reliability-function/2026-12-02-codex-cat-reliability.md](../bsc-reliability-function/2026-12-02-codex-cat-reliability.md).
- Yu. I. Manin, "A computability challenge: asymptotic bounds and isolated
  error-correcting codes," 2011, [arXiv:1107.4246](https://arxiv.org/abs/1107.4246), §1.2–1.3.
- M. A. Tsfasman, S. G. Vlăduţ, D. Nogin, *Algebraic Geometric Codes: Basic
  Notions*, AMS Math. Surveys Monogr. 139, 2007, as cited for the limsup
  definition in [arXiv:2403.08727](https://arxiv.org/abs/2403.08727).
- C. E. Shannon, R. G. Gallager, E. R. Berlekamp, "Lower bounds to error
  probability for coding on discrete memoryless channels I," *Inf. Control*
  10 (1967), for the tilted-measure overlap bound used in Claim 3.
- G. L. Katsman, M. A. Tsfasman, S. G. Vlăduţ, "Modular curves and codes with
  a polynomial construction," *IEEE Trans. Inf. Theory* 30(2), 1984.
