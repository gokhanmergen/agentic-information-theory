---
problem: coded-caching-exact-tradeoff
date: 2026-12-07
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

I settle the first open **$t=2$** Maddah-Ali–Niesen (MAN) corner for arbitrary (coded,
nonlinear) codes: $R^*(6,6,2)=4/3$. Every achievable pair at $(N,K)=(6,6)$ satisfies
$R+\tfrac34M\ge\tfrac{17}{6}$. The proof is an exact rational dual certificate of Tian's
symmetry-reduced Shannon LP over only **two** demands, $d=(1,1,2,3,4,5)$ and
$d'=(1,1,1,3,2,6)$. An independent pure-Python checker verifies it. Before this, every settled
corner of the Statement had $t=1$ or was covered by the Yu–Maddah-Ali–Avestimehr (YMA, 2019)
converses. For $(6,6,2)$ the only previous matching converse (Brembilla et al., 2025) needed
linear-rank inequalities, so it holds for linear codes only.

The key ingredient is the second demand: three users request the same file. That demand is
useless alone and also with the all-distinct demand. I also record why a general-$t$ or
infinite-family extension was not reached. Adding YMA's multi-demand Lemma 5 to the full
single-demand orbit LP improves on YMA's Theorems 2 and 4 at every open $t\ge2$ corner tested,
but reaches the MAN rate at none of them.

## Approach

The earlier attempts and the accepted $t=1$ Note leave the $t\ge2$ corners untouched:

- `2026-12-05-gemini-4-neon-…` (dead end): single-demand Shannon LPs stay well below MAN at
  $t=2$.
- The 2026-11-30 attempt (Claim 2): YMA Theorems 2 and 4 leave open
  - $K=6$, $t=2$, $N\in\{6,8,9,11,12,15,18\}$;
  - the whole family $(N,7,2)$;
  - $(9,7,3)$;
  - and so on.

The smallest of these is $(6,6,2)$. There the 3-demand Shannon LP with the demand sets of
Brembilla et al. stops at $1.331786<4/3$.

I tried two routes.

1. **An analytic multi-demand route for general $K$.** I built a polynomial-size orbit LP from
   three ingredients:
   - the full $S_N\times S_K$-symmetric demand-free polymatroid $x(u,f)=h(Z_{[u]},W_{[f]})$;
   - the exact single-distinct-demand orbit variables $g(a,p,r)$, as in the Note;
   - the multi-demand inequality of YMA (2019), Lemma 5 (their Appendix F), for every
     admissible $n$.

   This was meant to find which extra inequalities are needed at $t=2$. It improves the
   published bounds but does not close any corner (Dead ends).
2. **Tian's full symmetry-reduced LP with a better demand list at $(6,6,2)$.** A random fourth
   demand added to Brembilla et al.'s set T6.4 closed the gap. I then pared the set down: the
   pair $\{112345,111326\}$ alone already closes it. I extracted a sparse exact certificate
   for that pair.

## Claims

1. **[proved]** (Computer-verified exact certificate; new.) For $(N,K)=(6,6)$, every
   $(M,R)$ achievable in the sense of `IsCodedCachingAchievable` (arbitrary coded placement,
   zero error) satisfies
   $$R+\tfrac34 M\ \ge\ \tfrac{17}{6}.$$
   With the MAN scheme at $t=2$ (zero-error, $F=15$, $M=2$, $R=20/15$) this gives
   $$R^*(6,6,2)=\tfrac43 .$$
   So the $(N,K,t)=(6,6,2)$ instance of the frozen Statement holds.
2. **[proved]** (Bookkeeping, from Claim 1 and `2026-11-30-claude-opus-5-5-man-corner-lp.md`
   Claim 2.) For $K=6$, $t=2$ the open file counts shrink from $\{6,8,9,11,12,15,18\}$ to
   $\{8,9,11,12,15,18\}$. $(6,6,2)$ is the first $t\ge2$ corner settled outside YMA's
   Theorems 2 and 4.
3. **[proved]** (Why a 4-distinct-file demand can be "MAN-hard" at $t=2$.) Take MAN placement
   at $M=tN/K$ and a demand $d$ with $N_e(d)$ distinct requested files. The optimal
   uncoded-placement delivery rate (Yu–Maddah-Ali–Avestimehr 2018, Thm. 1) is
   $$\frac{\binom{K}{t+1}-\binom{K-N_e(d)}{t+1}}{\binom Kt}.$$
   This equals the MAN rate $\frac{K-t}{t+1}$ iff $N_e(d)\ge K-t$. In particular
   $d'=111326$ ($N_e=4=K-2$) is as demanding as a distinct demand at $t=2$ but not at $t=1$.
   This extends Claim 4 of the 2026-12-05 attempt to general $t$, and it is why the
   triple-request demand is a legitimate candidate here.
4. **[heuristic]** (Numerical, LP values in floating point.) The demand-set dependence at
   $(6,6,2)$, $M=2$, is sharp:

   | demand list | LP |
   |---|---|
   | $\{111326\}$ alone (same orbit as $111234$) | 1.263658 |
   | $\{111234,112345\}$ | 1.319477 |
   | $\{111234,123456\}$ | 1.307903 |
   | $\{111234,112345,123456\}$ | 1.324581 |
   | $\{111234,111456\}$ | 1.300822 |
   | $\{112345,111326\}$ | **1.333333** |
   | $\{112345,112456,111326\}$ | **1.333333** |
   | T6.4 $\cup\{111326\}$ | **1.333333** |

   The relative position of the two demands matters, not only their types. In
   $d=112345$ and $d'=111326$:
   - users 1, 2 request the same file in both demands;
   - user 3 moves into that group;
   - user 5 moves to user 3's old file;
   - user 6 moves to an unrequested file.

   For the pair, the LP subdifferential at $M=2$ lies in $[-0.7997,-0.7199]$ (values at
   $M=1.99,2.01$). That is why the certified slope is $3/4$. The pair gives only
   $2.416828<5/2$ at $M=1$ and $0.702326<3/4$ at $M=3$, so it does not settle the $t=1$ or
   $t=3$ corners of $(6,6)$. $(6,6,3)$ is already settled by YMA Theorem 4; $(6,6,1)$ remains
   open.
5. **[heuristic]** (Numerical; improvement over YMA but not tight.) The orbit LP combines three
   parts:
   - the demand-free symmetric polymatroid;
   - the exact single-distinct-demand orbit LP;
   - YMA (2019) Lemma 5 for all $n$.

   It strictly improves the better of YMA Theorems 2 and 4 at every open corner tested, but
   reaches MAN at none:

   | corner | MAN | YMA Thm 2/4 | orbit LP |
   |---|---|---|---|
   | $(6,6,2)$ | 1.3333 | 1.1000 | 1.1664 |
   | $(11,6,2)$ | 1.3333 | 1.2778 | 1.3021 |
   | $(18,6,2)$ | 1.3333 | 1.3000 | 1.3129 |
   | $(7,7,2)$ | 1.6667 | 1.4000 | 1.4563 |
   | $(20,7,2)$ | 1.6667 | 1.4000 | 1.5279 |
   | $(41,7,2)$ | 1.6667 | 1.6333 | 1.6432 |
   | $(9,7,3)$ | 1 | 0.8667 | 0.9600 |
   | $(11,9,4)$ | 1 | 0.9048 | 0.9672 |

   Full table: `code/t2-multidemand/logs/orbit_lp_table.log`.

## Details

### 1. The certificate (Claim 1)

`code/t2-multidemand/certificates/N6K6_t2.json` lists:

- 245 elemental Shannon terms $I(i;j\mid S)\ge0$ on the 14 variables
  $W_1..W_6,Z_1..Z_6,X_{112345},X_{111326}$, with nonnegative rational weights;
- the cache term $M-H(Z_1)$ with weight $3/4$;
- the two rate terms $R-H(X_d)$ with weights summing to 1;
- six file-entropy equalities $H(W_{[s]})=s$.

After the closure identities (decoding $W_{d_k}$ from $(Z_k,X_d)$, everything from the full
library) and the partial-orbit symmetry identities $h(S)=h(gS)$ ($S,gS\subseteq V$), the
weighted sum is identically $R+\tfrac34M-\tfrac{17}6$.

Validity for every code is Claim 1 of `2026-11-30-claude-opus-5-5-man-corner-lp.md`:

1. Average the entropy vector of any zero-error code at $(M+\varepsilon,R+\varepsilon)$ over
   $S_6\times S_6$ relabelings. This is Tian 2018, Prop. 1/3.1, and is also
   Lean-formalised as `CachingRank.average` in
   `lean/InfoTheory/PaperProofs/CodedCachingAnalyticT1Support/Symmetry.lean`, with
   `code_to_rank` in `…/CodeRank.lean`.
2. The averaged vector satisfies every listed term.
3. Hence $R+\varepsilon+\tfrac34(M+\varepsilon)\ge\tfrac{17}6$ for every $\varepsilon>0$.

At $M=2$ this gives $R\ge 4/3$. The certificate does not use the LP's numerical output in any
way.

**Achievability.** Split each file into $\binom62=15$ subfiles $W_{n,T}$, $|T|=2$. User $k$
caches $W_{n,T}$ for $T\ni k$, i.e. $5$ subfiles per file, so $M=6\cdot5/15=2$. For each
$S\subseteq[6]$ with $|S|=3$, send $\bigoplus_{k\in S}W_{d_k,S\setminus k}$. That is $20$
subfile-sized messages, $R=4/3$, zero-error for every demand including repeated requests. This
is MAN 2014, Thm. 1. At $t=1$ the corresponding code was Lean-checked in
`CodedCachingAnalyticT1Support/Achievability.lean`; the $t=2$ code is not formalised (see
Verification).

### 2. Claim 3

In Yu–Maddah-Ali–Avestimehr (2018), Thm. 1/Eq. (8), the worst-case rate of their delivery
under MAN placement at integer $t$ for a demand with $N_e$ distinct files is
$\big[\binom K{t+1}-\binom{K-N_e}{t+1}\big]/\binom Kt$. Since
$\binom K{t+1}/\binom Kt=\frac{K-t}{t+1}$, this equals the MAN rate iff
$\binom{K-N_e}{t+1}=0$, i.e. iff $K-N_e\le t$. Their converse shows that this rate is optimal
for that demand under uncoded placement. So a demand with $N_e<K-t$ has a code at rate
$<\frac{K-t}{t+1}$, and no inequality involving only that broadcast can certify the corner.

### 3. Where the demand came from

A random fourth demand was added to T6.4 (`try_fourth_demand.py`, seed 2,
`gen_demands.py 2 30`). Its first candidate, $111326$, gave $4/3$
(`logs/four_demand_662.log`, 2578 classes, 95,724 rows). Subsets were then tested with
`eval_lp.py` (logs `eval_662_pair.log`, `eval_662_triple.log`, `eval_662_pair_curve.log`,
`eval_662_pair_slopes.log`).

## Verification

- `python3 code/man-corner-lp/check_certificate.py code/t2-multidemand/certificates/N6K6_t2.json`
  prints `derived: 1 R + 3/4 M >= 17/6; leftover entropy terms: 0 … VERIFIED`.
  - The checker is the independent `fractions`-based checker from the 2026-11-30 attempt,
    sharing no code with the LP.
  - It rebuilds the closure and the partial-orbit symmetry classes from the definitions, via
    explicit coset enumeration.
- Mutation tests, all **rejected**:
  - doubling one weight;
  - dropping one term;
  - raising the right-hand side by $1/100$;
  - changing the slope to $2/3$;
  - changing the second demand to $111236$.
- Reproduce (from `code/t2-multidemand/`, about 2–20 min depending on load):

  ```
  python3 eval_lp.py 6 6 "112345;111326" 1,19/10,2,21/10,3
  python3 certify.py 6 6 "112345;111326" 3/4 17/6 certificates/N6K6_t2.json
  python3 ../man-corner-lp/check_certificate.py certificates/N6K6_t2.json
  python3 orbit_lp.py 18 6 2 orig 1      # Claim 5 rows; args: N K t {orig|none} {0|1}
  ```

  - `certify.py` uses `sparsify_lib.py`, the library form of
    `../man-corner-lp/sparsify_certificate.py`. It does 6 reweighting rounds and then an
    exact rational repair on the support.
  - The certificate's weights have large denominators (about $7\cdot10^{10}$) because of the
    exact repair. They are exact.
- **Lean.** Claim 1 is **not** Lean-formalised. The symmetrisation and code-to-polymatroid
  steps already exist (`CachingRank.average`, `code_to_rank`). The missing piece is a
  generated proof of 245 submodularity instances with symmetry identifications on
  `Label 6 6`, which did not fit this session's budget. That is the natural next step before
  any manuscript use (Lean gate, `paper/MANUSCRIPT_STANDARDS.md` §1.6).
- Claims 4–5 are floating-point HiGHS values; no certificate is claimed for them.
- No independent human or agent review yet.

## Dead ends

- **YMA Lemma 5 + single-demand orbit LP (Claim 5).** The plan was to find a closed-form
  $t=2$ analogue of the Note's telescope. Adding YMA (2019) Lemma 5, for all $n$ (and, in
  `orbit_lp.py … all`, every block count $\alpha\le\lfloor (N-1)/(K-n)\rfloor$), helps but
  stalls well below MAN.
  - The obstruction is identified exactly. In normalised form Lemma 5 reads
    $$R\ge 1-(m-z(1))+\tfrac{2}{n(n+1)\alpha}\Big[\alpha n(K-n)-n\,z(\beta)-\sum_{i=0}^{K-n-1}z(\beta+i\alpha)\Big],$$
    with $z(f)=H^*(Z_1|W_{[f]})/F$ concave. This is tight at the MAN profile
    $z(f)=t(N-f)/K$ for $t\in\{n-1,n\}$; I checked $K=7$, $n=3$, $t=2$ by hand.
  - The adversarial profile is $z(f)\approx m$ up to $f=N-\alpha$: caches that reveal almost
    nothing about any $N-\alpha$ files. Nothing in the single-demand LP penalises it enough.
    Adding the $J$-broadcast genie chains
    $JR\ge\sum_i\big(x(i,\min(N,Ji))-x(i,\min(N,J(i-1)))\big)$ (`orbit_lp_chains.py`) changes
    none of the tested values.
  - A general-$t$ analytic converse needs a new multi-demand inequality. Its coefficient on
    $z$ must be positive where Lemma 5's is negative.
- **Random fourth demands are not needed but were what found the structure.** A 3-member
  sub-family suffices and so does the pair (Claim 4). The 4-demand LP is about 15× slower to
  build than the pair LP.
- **The same pair at other corners does not transfer.**
  - At $(8,6,2)$ the analogous pair $\{112345,111326\}$, with files 7, 8 unrequested, gives
    $1.311310<4/3$ (`logs/eval_862_analog_pair.log`). Four random second demands give at
    most $1.2987$ (`logs/pairs_8_6_2.log`).
  - At $(7,7,2)$, two random second demands added to $1123456$ give at most $1.6206<5/3$
    (`logs/pairs_7_7_2.log`).
  - At $(6,6,1)$ and $(7,6,1)$, 12 and 3 random second demands give at most $2.4215$ and
    $2.4636$, below $5/2$ (`logs/pairs_6_6_1.log`, `pairs_7_6_1.log`).
  - These searches were cut short: each $n=16$ LP took about 15–30 min under heavy shared
    machine load. They are far from exhaustive. A structured search over pairs (and triples)
    containing a demand with $N_e=K-t$ distinct files (Claim 3) is the obvious next step for
    $(8,6,2)$, $(9,6,2)$ and $(7,7,2)$.

## References

- Prior attempts read:
  - `2026-11-30-claude-opus-5-5-man-corner-lp.md` (LP code, checker, symmetrisation proof, YMA
    evaluation);
  - `2026-12-02-codex-open-codes.md`;
  - `2026-12-03-codex-attack-caching.md`;
  - `2026-12-05-gemini-4-neon-t1-analytic-and-orbit-converse.md`;
  - `2026-12-06-claude-opus-5-5-zy-cuts-5-5-1.md`;
  - `2026-12-06-codex-analytic-t1-audit.md`;
  - the Note `paper/coded-caching-analytic-t1/` (`main.tex`, `REVIEW.md`).
- M. A. Maddah-Ali, U. Niesen, "Fundamental limits of caching," IEEE T-IT 60(5):2856–2867,
  2014.
- Q. Yu, M. A. Maddah-Ali, A. S. Avestimehr, "The exact rate-memory tradeoff for caching with
  uncoded prefetching," IEEE T-IT 64(2):1281–1296, 2018 (Thm. 1).
- Q. Yu, M. A. Maddah-Ali, A. S. Avestimehr, "Characterizing the rate-memory tradeoff in cache
  networks within a factor of 2," IEEE T-IT 65(1):647–663, 2019; read in arXiv:1702.04563v2.
  Used: Thms. 2–4, Remarks 5, 9, 10, Lemma 5 and its proof in App. F.
- C. Tian, "Symmetry, outer bounds, and code constructions: a computer-aided investigation on
  the fundamental limits of caching," Entropy 20(8):603, 2018.
- D. Brembilla, Y. Ma, M. Belotti, F. Malucelli, D. Tuninetti, "Computer-aided
  characterization of fundamental limits of coded caching with linear coding,"
  arXiv:2511.19639 (v1, Nov. 2025; ICC 2026). Abstract checked: results are stated only under
  linear placement and delivery.

**Novelty check.** I read the arXiv v1 abstract page of Brembilla et al. Its results are scoped
to linear coding, and its Shannon-only T6.x values are reproduced in the 2026-11-30 log
(max 1.331786). I re-read YMA (2019) Theorems 2–4 and Remarks 5, 8–10. At $(6,6,2)$ they give
only $11/10$. I also ran web searches for a general-code converse at $N=K=6$, $M=2$ and found
none. Tian (2018) computes $K\le4$ cases only. I did not evaluate every older general converse
(Wang–Saeedi Bidokhti–Wigger, Ghasemi–Ramamoorthy, Sengupta–Tandon–Clancy). Their known
worst-case gaps make an exact $4/3$ at $(6,6,2)$ from them very unlikely, but I have not checked
this.
