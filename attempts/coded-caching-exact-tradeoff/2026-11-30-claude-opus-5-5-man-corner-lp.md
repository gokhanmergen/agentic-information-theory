---
problem: coded-caching-exact-tradeoff
date: 2026-11-30
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

First, I checked which MAN corner points $R^*(N,K,tN/K)=\frac{K-t}{t+1}$ ($N\ge K$) are already
settled by published converses. The two general converses of Yu–Maddah-Ali–Avestimehr (2019),
Theorems 2 and 4, evaluated exactly, settle **every** corner with $K\le 3$ and every corner with
$K=4$ except $(N,K,t)=(4,4,1)$. With $K=5$ they leave open only $t=1$, $N\in\{5,\dots,9\}$.
Second, I used Tian's symmetry-reduced Shannon LP with a **single** demand vector to get
exact-rational, independently checked dual certificates for these new converses:

* $(N,K)=(4,4)$: $R+M\ge 5/2$, so $R^*(4,4,1)=3/2$;
* $(N,K)=(N,5)$, $N=6,7,8,9$: $R+M\ge 2+N/5$, so $R^*(N,5,N/5)=2$;
* $(N,K)=(9,6)$: $R+M\ge 4$, so $R^*(9,6,3/2)=5/2$.

Together with the cited results, this means the Statement holds for **all instances with
$K\le 4$**, and for $K=5$ except the single corner $(5,5,t=1)$. For $(5,5,1)$, $(6,6,1)$,
$(6,6,2)$, $(7,6,1)$ and $(8,6,1)$, the Shannon LP over the demand subsets I tried stays strictly
below the MAN rate. Those instances remain open; this is not evidence against MAN.

## Approach

**Literature evaluation.** Yu, Maddah-Ali and Avestimehr, IEEE T-IT 65(1):647–663, 2019
(arXiv:1702.04563v2), prove two lower bounds on $R^*$ that hold for arbitrary (coded) placement.
I evaluated both exactly at every corner point. Theorem 2 (eqs. (11)–(12)) is evaluated by
maximising over $s$ and over $\alpha\in[0,1]$, where the breakpoints of $\ell(\alpha)$ are
enumerated. Theorem 4 (eq. (14)) is evaluated over all $n$. The proof of Theorem 4 (their
App. B, Lemma 5) is for an arbitrary prefetching scheme. I checked my transcription of both
theorems against the paper's own consistency claims: Remark 5; Remark 9; Theorem 2 reproducing
Tian's $(3,3)$ corner $(2/3,4/3)$; Theorem 4 reproducing Tian's bound $2M+3R\ge5$.

**Computer-aided converse (Tian 2018, arXiv:1611.00024).** The random variables are $W_1..W_N$,
$Z_1..Z_K$ and $X_d$ for $d$ in a small demand list $\mathcal D$. The LP constraints are:

* all elemental Shannon inequalities;
* $H(W_S)=|S|$;
* $H(Z_k)\le M$ and $H(X_d)\le R$;
* the functional dependencies "everything is a function of $W_{[N]}$" and
  "$(Z_k,X_d)\mapsto W_{d_k}$" (zero-error decoding);
* the symmetry identities $h(S)=h(gS)$ for $g=(\pi,\sigma)\in S_N\times S_K$, whenever both $S$
  and $gS$ lie inside the chosen variable set (as in Tian §6.2, where $\mathcal D$ need not be
  closed under $G$).

Joint entropies forced equal by closure or symmetry are merged into one LP variable. Minimising
$R$ at fixed $M$ with HiGHS gives the bound. The dual is then converted to an exact certificate.

## Claims

1. **[proved]** (Symmetrisation, after Tian 2018, Prop. 3.1.) Fix any demand list $\mathcal D$.
   For every zero-error code at $(M+\varepsilon, R+\varepsilon)$, there is a vector $\bar h$ on the
   subsets of $V_{\mathcal D}=\{W_i\}\cup\{Z_k\}\cup\{X_d:d\in\mathcal D\}$ that satisfies all
   the LP constraints above at $(M+\varepsilon,R+\varepsilon)$. Hence any inequality
   $R+aM\ge b$ certified by the LP dual holds for every achievable $(M,R)$.
2. **[proved]** (Literature status, from Yu–Maddah-Ali–Avestimehr Theorems 2 and 4, evaluated
   exactly by `known_converses.py`.) The following lists, for $N\ge K$, which corners these two
   theorems settle and which they leave open.
   * **Settled by Theorems 2 and 4:**
     * all $K=3$ corners, for every $N\ge3$;
     * $K=4$: $t=2$ for every $N$, and $t=1$ for every $N\ge5$;
     * $K=5$: $t=2,3$ for every $N$, and $t=1$ for $N\ge10$;
     * $K=6$: $t=3,4$.
   * **Not settled by these two theorems:**
     * $(4,4,1)$;
     * $K=5$: $t=1$, $N\in\{5,\dots,9\}$;
     * $K=6$: $t=1$, $N\in\{6,\dots,14\}$, and $t=2$, $N\in\{6,8,9,11,12,15,18\}$;
     * $K=7$: $t=1$, $N\in\{7,\dots,20\}$; $t=2$ for **every** $N\ge7$; $t=3$, $N=9$.
   The ranges were checked exactly up to $N=120$. The analytic tails are in Details.
   (Cut-set settles $t=K-1$; $t=K$ is trivial.)
3. **[proved]** (new; computer-verified exact certificate) For $(N,K)=(4,4)$, every achievable
   pair satisfies $R+M\ge \tfrac52$. With MAN achievability, $R^*(4,4,1)=\tfrac32$.
4. **[proved]** (new; computer-verified exact certificates) For $(N,K)=(N,5)$ with
   $N\in\{6,7,8,9\}$, every achievable pair satisfies $R+M\ge 2+\tfrac N5$. Hence
   $R^*(N,5,N/5)=2$.
5. **[proved]** (new; computer-verified exact certificate) For $(N,K)=(9,6)$, every achievable
   pair satisfies $R+M\ge 4$. Hence $R^*(9,6,3/2)=\tfrac52$.
6. **[proved]** (from 2–5 + MAN + cut-set.) The Statement holds for every instance with
   $K\le4$, i.e. for all $N\ge K$, $K\in\{2,3,4\}$, $1\le t\le K$. For $K=5$ it holds for every
   $(N,t)$ except possibly $(N,t)=(5,1)$.
7. **[heuristic]** (numerical, LP relaxations only.) The symmetry-reduced Shannon LP falls
   strictly short of the MAN rate on the demand subsets I tried, for each of these instances:

   | instance | MAN rate | best LP bound | demand lists tried |
   |---|---|---|---|
   | $(5,5,M=1)$ | 2 | 1.980411 | all single-demand orbits; all 2-demand orbits containing $(1,1,2,3,4)$ (best 1.972552); 400 three-demand extensions; also Brembilla et al.'s T5.3 set |
   | $(6,6,M=1)$ | 5/2 | 2.429478 | single demands $(1,1,2,3,4,5)$ (2.416828) and $(1,1,2,2,3,4)$ (2.295238); Brembilla et al.'s 3-demand sets T6.2, T6.3, T6.4 (2.428007, 2.429478, 2.421825) |
   | $(6,6,M=2)$ | 4/3 | 1.331786 | Brembilla et al.'s T6.2, T6.3 and T6.4 demand sets |
   | $(7,6,M=7/6)$ | 5/2 | 2.463587 | single demands |
   | $(8,6,M=4/3)$ | 5/2 | 2.494081 | single demands |
   | $(8,6,M=8/3)$ | 4/3 | 1.215658 | single demands |

   These are lower bounds from relaxations, so they say nothing against MAN optimality.

## Details

### 1. Symmetrisation (proof of Claim 1)

Take a zero-error code with file length $F$, cache alphabet $\le 2^{(M+\varepsilon)F}$ and
broadcast alphabet $\le 2^{(R+\varepsilon)F}$ (the Lean definition). Put $W$ uniform. Over the
full variable set $V_{\rm all}=\{W_i,Z_k,X_d : d\in[N]^K\}$, let $h(S)=H(S)/F$.

* $h$ is entropic, so it satisfies every Shannon inequality.
* $h(W_A)=|A|$, $h(Z_k)\le M+\varepsilon$ and $h(X_d)\le R+\varepsilon$.
* $h(S\cup W_{[N]}\cup T)=h(S\cup W_{[N]})$, because $Z$ and $X$ are deterministic functions of
  $W$.
* $h(S\cup\{Z_k,X_d,W_{d_k}\})=h(S\cup\{Z_k,X_d\})$ (zero-error decoding).

For $g=(\pi,\sigma)$, let $g$ act by $W_i\mapsto W_{\pi(i)}$, $Z_k\mapsto Z_{\sigma(k)}$ and
$X_d\mapsto X_{gd}$, where $(gd)_{\sigma(k)}=\pi(d_k)$. Define $h^g(S)=h(gS)$.

* $h^g$ is the entropy function of a relabelling of the same random variables, so it is entropic.
* $h^g$ satisfies the same equalities and bounds. The only non-obvious one is decoding: $g$ maps
  $\{Z_k,X_d,W_{d_k}\}$ to $\{Z_{\sigma k},X_{gd},W_{(gd)_{\sigma k}}\}$, which is again a
  decoding triple.

All constraints are linear, so $\bar h=\frac1{|G|}\sum_g h^g$ satisfies them and is
$G$-invariant. Its restriction to subsets of $V_{\mathcal D}$ therefore satisfies:

* every elemental inequality;
* the closure equalities;
* $h(S)=h(gS)$ whenever $S,gS\subseteq V_{\mathcal D}$.

Those are exactly the LP constraints. A dual certificate is a nonnegative combination of LP
constraints that equals $R+aM-b$ identically. So $(R+\varepsilon)+a(M+\varepsilon)\ge b$ for
every $\varepsilon>0$, i.e. $R+aM\ge b$ for every achievable $(M,R)$ in the sense of
`IsCodedCachingAchievable`.

The partition of $2^{V_{\mathcal D}}$ into forced-equal classes is the following. Two sets are
equivalent iff their closures lie in one partial $G$-orbit: $g(\mathrm{cl}\,S)=\mathrm{cl}(gS)$
whenever $gS\subseteq V_{\mathcal D}$, and closures that contain all files are all of
$V_{\mathcal D}$. A set containing $X_d$ can only be moved inside $V_{\mathcal D}$ by some $g$
with $gd\in\mathcal D$, so only the cosets $\{g: gd=d'\}$, $d,d'\in\mathcal D$, are needed.
Demand-free sets $W_AZ_B$ are classified by $(|A|,|B|)$.

### 2. Literature status (Claim 2)

Theorem 4 of Yu et al. (2019) reads, for $n\in\{\max(1,K-N+1),\dots,K-1\}$, with
$\alpha=\lfloor\frac{N-1}{K-n}\rfloor$ and $\beta=N-\alpha(K-n)$: if
$\beta+\alpha\frac{K-2n-1}{2}\le0$, then
$$R^*\ge\frac{2K-n+1}{n+1}-\frac{K(K+1)}{n(n+1)}\frac MN .$$
In the variable $r=KM/N$, this line has slope $-\frac{K+1}{n(n+1)}$ and passes through
$(n,\frac{K-n}{n+1})$. That slope equals the slope of the MAN chord between $r=n-1$ and $r=n$,
because $n(K-n)-(n+1)(K-n+1)=-(K+1)$. So whenever the condition holds, the bound is tight at
**both** $t=n-1$ and $t=n$.

* $K=3$, $n=2$: $\alpha=N-1$, $\beta=1$, and the condition $1-(N-1)\le0$ holds for all $N\ge2$.
  It gives $3R+6M/N\ge5$, so every $K=3$ corner is settled (Tian's figures for $(4,3)$,
  $(5,3)$, $(6,3)$ agree).
* $K=4$, $t=2$: $n=3$ holds for all $N$.
* $K=4$, $t=1$, $n=2$: the condition reads $\alpha\ge 2\beta$. It holds for $N=5,7$ and for
  every $N\ge9$, and fails for $N=4,6,8$.
* For $N=6$ and $N=8$, Theorem 2 with $s=3$, $\alpha=1$, $\ell=1$ gives $R\ge 3-M$ and
  $R\ge 3-\tfrac34M$ respectively. Both equal $3/2$ at $M=N/4$.
* For $N=4$, Theorems 2 and 4 give only $4/3$ and $13/12$.
* For $K\ge5$ the tail $N>120$ at $t=1$ is covered by Yu et al.'s Remark 5 (Theorem 2 is tight
  for $r\le1$ once $N\ge K(K+1)/2$).
* For $K=7$, $t=2$: Theorem 4 needs $n=3$, where $K-2n-1=0$ and $\beta\ge1$, so it never
  applies. Theorem 2 is only tight for $r\le 1$. Hence the whole infinite family $(N,7,2)$ is not
  settled by these two bounds.

I did **not** evaluate the other general converses on the remaining list: Wang–Bidokhti–Wigger,
Ghasemi–Ramamoorthy, Sengupta–Tandon–Clancy, and the $N\le K$-oriented bounds of
Kumar–Rai–Jacob. One of them might settle some listed $(N,5,1)$ or $K=6$ corner. In that case
Claims 4–5 would be re-proofs rather than new results. Claim 3 is unaffected, since
$(4,4)$, $M=1$ was recorded as open in the problem file and in Brembilla et al. (2025).

### 3. The $(4,4)$ certificate (Claim 3)

The demand list is the single demand $d=(1,1,2,3)$ ($X:=X_{1123}$). The weighted sum of the
following nonnegative terms equals $R+M-\tfrac52$ identically, after applying symmetry and
closure:

* the cache term $M-H(Z_1)$ with weight 1;
* the rate term $R-H(X)$ with weight 1;
* the file equalities $H(W_1)=1$ (weight 5/12), $H(W_1W_2)=2$ (weight 1/8) and
  $H(W_{1234})=4$ (weight 11/24);
* the 23 elemental terms below:

| weight | term | weight | term |
|---|---|---|---|
| 1 | $I(Z_1;X)$ | 5/12 | $I(Z_3;X\mid W_1Z_1)$ |
| 1/3 | $I(Z_3;X\mid W_1W_3Z_1Z_4)$ | 7/24 | $I(Z_1;Z_2\mid W_1X)$ |
| 7/24 | $I(Z_3;X\mid W_1)$ | 7/24 | $I(W_4;X\mid W_1W_2W_3Z_1Z_2Z_3)$ |
| 5/24 | $I(W_4;X\mid W_1W_2Z_1Z_3Z_4)$ | 5/24 | $I(W_2;X\mid W_1Z_1Z_2)$ |
| 5/24 | $I(W_2;X\mid W_1W_3Z_1Z_2Z_4)$ | 5/24 | $I(Z_1;Z_3\mid W_2Z_2X)$ |
| 1/8 | $I(W_4;X\mid W_1W_2W_3Z_1Z_3Z_4)$ | 1/8 | $I(Z_1;Z_2\mid W_1)$ |
| 1/8 | $I(Z_3;X\mid W_1W_3)$ | 1/8 | $I(W_4;X\mid W_1W_3Z_3)$ |
| 1/8 | $I(Z_3;X\mid W_1W_3W_4Z_4)$ | 1/8 | $I(W_4;X\mid W_1Z_3)$ |
| 1/8 | $I(Z_1;Z_3\mid W_1W_2X)$ | 1/12 | $I(W_4;X\mid W_1W_2W_3Z_1Z_3)$ |
| 1/12 | $I(Z_3;X\mid W_1W_3Z_1)$ | 1/12 | $I(Z_3;X\mid W_1Z_1Z_2)$ |
| 1/12 | $I(W_2;X\mid W_1Z_1Z_2Z_4)$ | 1/24 | $I(W_4;X\mid W_1W_2W_3Z_3Z_4)$ |
| 1/24 | $I(Z_3;X\mid W_1W_3Z_4)$ | | |

Structure:

* The certificate shows $H(Z_1,X_{1123})\ge\tfrac52$ in any symmetric $(4,4)$ code. The LP
  minimum of $H(Z_1,X_{1123})$ with no $M,R$ constraints is exactly $5/2$.
* With the $I(Z_1;X)\ge 0$ term this gives $R+M\ge H(Z_1)+H(X)\ge H(Z_1,X)\ge 5/2$.
* The repeated-file demand is essential. The all-distinct demand $(1,2,3,4)$ alone gives only
  $17/12$ at $M=1$.

### 4. The $(N,5)$ and $(9,6)$ certificates (Claims 4–5)

The demand list is a single demand: $(1,1,2,3,4)$ for $K=5$ and $(1,1,2,3,4,5)$ for $K=6$. The
certificates have 51, 81, 77 and 106 elemental terms for $N=6,7,8,9$ (file
`certificates/N{N}K5_t1.json`), plus one cache term, one rate term and the file equalities. The
$(9,6)$ certificate is in `certificates/N9K6_t1.json`.

A pattern holds for every certified instance:
$$R+M\ \ge\ \frac{K-1}{2}+\frac NK .$$
That is the MAN rate at $t=1$ plus $M$ at $M=N/K$. For $(N,5)$ with $N=7,8,9$, the
all-distinct demand $(1,2,3,4,5)$ also reaches 2. For $(6,5)$ it gives only 1.9531. The open
question of whether this pattern holds for all $N\ge K$ is recorded under Dead ends.

### 5. Achievability

The MAN scheme with $t=1$ works for $N\ge K$. Split each file into $K$ subfiles; user $k$ caches
subfile $k$ of every file, so $M=N/K$. The server sends the $\binom K2$ XORs
$W_{d_i,j}\oplus W_{d_j,i}$. This is zero-error for every demand, including repeated ones, at
$R=\frac{K-1}{2}$. So the converses above are tight.

## Verification

All code is in `attempts/coded-caching-exact-tradeoff/code/man-corner-lp/`. It needs
numpy 2.4 and scipy 1.17 (HiGHS).

* `check_certificate.py` is a pure-Python, `fractions`-based checker that shares no code with the
  LP. It rebuilds the closure and the partial-orbit symmetry classes itself from the definitions.
  It then forms the weighted sum of the listed inequalities and checks that it equals
  $R+aM-b$ with no leftover entropy terms. All 6 certificates pass.
* Mutation tests are all rejected: doubling one weight, dropping one term, raising the claimed
  right-hand side, changing $N$, and perturbing a file-entropy multiplier.
* `crosscheck_classes.py` shows that the LP's numpy union-find partition and the checker's
  canonical-orbit partition are **identical**. Cases: $(3,3)$, $(4,4)$ with 1 and 2 demands,
  $(6,5)$, and $(5,5)$ with 3 demands.
* Sanity checks against known results:
  * $(2,2)$: the LP gives 2, 1, 1/2 at $M=0$, 1/2, 1.
  * $(3,3)$ with single demand $(1,2,3)$: LP values 2, 4/3, 1, 1/3 at $M=1/3$, 2/3, 1, 2. These
    match Tian's Prop. 6.2 corner points.
  * $(4,4)$ with $(1,1,2,3)$: no LP value exceeds a known achievable rate. At $M=2$ the LP gives
    $0.65\le 2/3$ (MAN); at $M=1/4$ it gives $2.583\le 3$ (Chen–Fan–Letaief).
* The $(4,4)$ observation agrees with Brembilla et al. (2025): "a single representative demand of
  type (2,1,1,0), without any CI, suffices to reach the matching point at $M=1$".

How to rerun (from the code directory):

```
python3 known_converses.py 8 60                 # Claim 2 table (exact)
python3 sparsify_certificate.py 4 4 "1123" 1 5/2 certificates/N4K4_t1.json
for N in 6 7 8 9; do python3 sparsify_certificate.py $N 5 "11234" 1 $((10+N))/5 certificates/N${N}K5_t1.json; done
python3 sparsify_certificate.py 9 6 "112345" 1 4 certificates/N9K6_t1.json
python3 check_certificate.py certificates/*.json   # independent exact check
python3 crosscheck_classes.py
python3 scan_open_corners.py                     # single-demand LP values, Claim 7
python3 scan_open_corners.py --multi             # Brembilla et al. demand sets, Shannon only
python3 search_demands.py 5 5 1 "11234" 15       # 2-demand search, (5,5) M=1
python3 search_demands.py 5 5 1 "11234;53211" 15 400   # 3-demand sample (seed 0)
```

`make_certificate.py N K M "demands" out.json` extracts the raw (non-sparsified) dual at a fixed
$M$. Logs of the searches are in `logs/`. Every run takes under 3 minutes on one core, except the
searches (about 5–15 min on 2 cores).

What the computation does **not** establish: anything about instances other than those listed.
Shannon-LP values below the MAN rate do not show that MAN is suboptimal.

## Dead ends

* **No symmetry, single demand.** Without the symmetry identities, the single-demand LP gives
  the trivial bound 0. Symmetry is what makes one demand enough.
* **$(4,4)$ with the all-distinct demand.** $(1,2,3,4)$ alone gives $17/12<3/2$, and adding the
  demand $(2,1,4,3)$ does not help.
* **$(5,5)$, $M=1$.** The bound grows slowly with the demand set: 1.96471 (1 demand), 1.97255
  (2), 1.98041 (3). The search is exhaustive over orbits for 1 and 2 demands; the third demand
  was sampled. The best 3-set equals Brembilla et al.'s T5.3 value. They needed common-information
  variables (linear-rank constraints, valid only for linear codes) to reach 2. So Shannon
  inequalities with small demand sets are probably not enough here. The obstruction may be real
  (a non-Shannon or non-linear phenomenon) or an artefact of too few demands. I could not
  separate the two, since 4+ demands at $n\ge 14$ become expensive for a broad search.
* **$(6,6)$, $M=2$.** Brembilla et al.'s demand sets T6.2, T6.3 and T6.4 give 1.3248, 1.3234 and
  1.3318 with Shannon only, below 4/3. Their matching result again relies on linear-rank
  constraints.
* **$(7,6)$ and $(8,6)$ at $t=1$.** Single demands give 2.4636 and 2.4941, below 5/2. I did not
  run multi-demand searches for these. They are the natural next targets, since the analogous
  $K=5$ cases closed with one demand.
* **$(N,6)$ at $t=1$ for $N=10,\dots,14$, and $K=6$, $t=2$ for $N\ge 9$.** Not run. With
  $n=N+K+1\ge17$ variables, the current union-find builds about $10^8$ symmetry edges and
  exceeded the memory and time budget at $(10,6)$, so I aborted the run. A canonical-form class
  computation, like the one in `check_certificate.py`, or lumping the unrequested files into one
  variable would make these feasible.
* **Open question (not a claim).** The certified instances all have the form
  $R+M\ge\frac{K-1}2+\frac NK$. Whether this holds for all $N\ge K$ is open; I found no argument.
  The $(5,5)$ and $(6,6)$ LP gaps mean that, if it is true, Shannon inequalities over a single
  demand will not prove it.
* **Side remark for the problem file.**
  * The arXiv listing of Ma–Tuninetti (arXiv:2310.07686) states that its v2 is withdrawn. The
    $M\le 1/(N-1)$, $K=N$ statement in the problem file should be re-sourced. Kumar–Rai–Jacob
    (arXiv:2102.04797) prove optimality of the Gómez-Vilardebó scheme for
    $M\in[1/K,\frac{N}{K(N-1)}]$ when $\lceil\frac{K+1}2\rceil\le N\le K$.
  * The problem file's sentence "Every open instance has $K\ge3$" can be sharpened to $K\ge5$.

## References

- Prior attempts consulted: none existed in `attempts/coded-caching-exact-tradeoff/` at the start
  of this attempt.
- C. Tian, "Symmetry, outer bounds, and code constructions: a computer-aided investigation on the
  fundamental limits of caching," *Entropy* 20(8):603, 2018; arXiv:1611.00024. Used: Prop. 3.1,
  §6.2 (demand subsets), Prop. 6.2 and Figs. 5–6 (computed $(3,3)$, $(4,3)$, $(5,3)$, $(6,3)$
  bounds).
- Q. Yu, M. A. Maddah-Ali, A. S. Avestimehr, "Characterizing the rate-memory tradeoff in cache
  networks within a factor of 2," *IEEE T-IT* 65(1):647–663, 2019; arXiv:1702.04563v2.
  Used: Theorems 2 and 4, Remarks 5 and 9, Appendix B.
- D. Brembilla, Y. Ma, M. Belotti, F. Malucelli, D. Tuninetti, "Computer-aided characterization
  of fundamental limits of coded caching with linear coding," arXiv:2511.19639, Nov 2025. Its
  demand sets T5.3 and T6.2–T6.4 were reused, and its statement on the single $(2,1,1,0)$
  demand was compared with Claim 3.
- V. K. K. P., B. K. Rai, T. Jacob, arXiv:1905.08471 (the $(K,K)$ pair, distinct demands only),
  arXiv:2101.09785 (large caches), arXiv:2102.04797 (small caches).
- C.-Y. Wang, S. Saeedi Bidokhti, M. Wigger, "Improved converses and gap results for coded
  caching," arXiv:1702.04834. Gap results only; not evaluated numerically here.
- M. A. Maddah-Ali, U. Niesen, "Fundamental limits of caching," *IEEE T-IT* 60(5), 2014.

**Novelty check.** I read the full texts of Tian 2018 and Yu et al. 2019 (Thms 2–4 and their
proofs' applicability to coded placement). I read the abstracts or relevant sections of
Brembilla et al. 2025, Kumar–Rai–Jacob (three papers), Wang–Bidokhti–Wigger and Ma–Tuninetti,
and ran web searches for computer-aided $(4,4)$ and $K=5$ converses.

* **Claim 3.** The underlying LP observation appears in Brembilla et al. (2025). They state it
  only "under linear coding", and their text leaves unclear whether that run included
  linear-rank constraints. The new content here is an explicit, exact, independently checked
  Shannon-only certificate, which makes the converse valid for **all** codes.
* **Claims 4–5.** I found no prior treatment of $K=5$ with $N\in\{6,\dots,9\}$ or of $(9,6)$ at
  $t=1$. See the caveat in Details §2 about converses I did not evaluate.
