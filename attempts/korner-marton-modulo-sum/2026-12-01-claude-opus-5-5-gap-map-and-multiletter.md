---
problem: korner-marton-modulo-sum
date: 2026-12-01
attempter: claude-opus-5-5
model: claude-opus-5-5
type: numerical-evidence
status: unverified
---

## Summary

This attempt does four things. First, it updates the literature: Nair–Wang (ISIT 2020) give the
strongest sum-rate converse I could find, and Tsujino–Watanabe (arXiv:2606.25570, 2026) prove that
the Slepian–Wolf region is optimal **iff** the Csiszár–Körner condition holds. Second, it maps
numerically the gap between the best known inner and outer bounds on $R^*_{\rm sum}$ over binary
sources. Outside the SW-optimal region the gap is typically about 0.01 bit and reaches about
0.13 bit. Third, it gives an interval-arithmetic certificate that at the explicit rational source
$P_0=(1,95,60,44)/200$ a 3-letter Ahlswede–Han code beats **both** Slepian–Wolf and Körner–Marton.
Fourth, it writes down the folklore multi-letter formula $R^*=\lim_m a_m$ with $a_m$ a *finite*
minimum. That formula makes $R^*$ upper semicomputable, so only the "false" half of the Lean proxy
is open. No new converse was found. A natural "rare-event revelation" perturbation of KM is shown
numerically to be a dead end.

## Approach

1. Literature pass to pin down the current best bounds on the sum-rate.
2. Implement every bound exactly: SW $=H(X,Y)$; KM $=2H(Z)$; cut-set
   $\max(H(X|Y)+H(Y|X),H(Z))$; the Nair–Wang bound; single-letter AH with ternary auxiliaries;
   Kakishima–Watanabe $m$-letter AH (adjacent-XOR auxiliaries), using the type formula, for $m\le 32$;
   and an exhaustive search over **all** deterministic 2-letter auxiliaries.
3. Scan the source simplex, certify one instance in interval arithmetic, and try a
   perturbative improvement of KM.

## Claims

1. **(a) [proved]** For every binary source $P$, $\limsup_m a_m(P)\le R^*_{\rm sum}(P)$, where
   $a_m(P)=\min_{f,g}\frac1m\big[H(f(X^m),g(Y^m))+2H(Z^m\mid f(X^m),g(Y^m))\big]$ and the minimum
   runs over the finitely many maps $f,g:\{0,1\}^m\to[2^m]$.
   **(b) [sketch]** $a_m(P)\ge R^*_{\rm sum}(P)$ for every $m$. This is $m$-letter Ahlswede–Han
   achievability with deterministic auxiliaries. Hence $R^*_{\rm sum}=\lim_m a_m=\inf_m a_m$.
   **(c) [sketch]** Consequently $R^*_{\rm sum}$ is upper semicomputable, uniformly in the rational
   weights $w$, and upper semicontinuous on the simplex. So the set of queries on which the Lean
   `Statement` must answer `true` (those with $R^*\le p/q-1/\mathrm{prec}$) is recursively
   enumerable. Given (c), `Statement` is equivalent to uniform *lower* semicomputability of
   $R^*_{\rm sum}$ (up to the promise gap): a sequence of computable outer bounds that converges.
   This is folklore-level and I do not claim novelty.
2. **[proved]** (interval arithmetic, 200-bit `arb`) At $P_0=(\theta_{00},\theta_{01},\theta_{10},\theta_{11})=(1,95,60,44)/200$:
   $P_0$ satisfies Tsujino–Watanabe condition (6), so it is not SW-optimal. Also
   $2H(Z)=1.538385658\ldots<H(X,Y)=1.550032641\ldots$, and the 3-letter AH sum-rate with
   $U_i=X_i\oplus X_{i+1}$, $V_i=Y_i\oplus Y_{i+1}$ is $S_3=1.522009866\ldots$, which is less than
   $2H(Z)$ by $0.0163757917\pm3\cdot10^{-12}$. Given $m$-letter AH achievability
   (Claim 1b; also stated as known in Tsujino–Watanabe §II), this gives
   $R^*_{\rm sum}(P_0)<\min\{H(X,Y),2H(Z)\}$ by at least 0.0163 bit.
   Kakishima–Watanabe (2022) observed the phenomenon numerically. Tsujino–Watanabe prove strict
   improvement over **SW** only, and only for $m\ge m_0$ with $m_0$ "quite large". This
   certificate beats the *smaller* of SW and KM at $m=3$.
3. **[heuristic]** Numerical gap map. The best known inner bound is
   $\min(\mathrm{SW},\mathrm{KM},\mathrm{KW}_m:m\le 32)$ and the best known outer bound is
   $\max(\text{cut-set},\mathrm{NW})$. On sources with full support outside the SW-optimal region,
   the gap has median about 0.008–0.011 bit and maximum about 0.11–0.13 bit in my samples. The
   largest gaps occur near $\theta\approx(0.23,0.38,0.38,0.01)$ and $(0.02,0.38,0.38,0.22)$:
   $H(Z)$ is close to 1 and the source is far from both of Nair–Wang's KM-optimal surfaces.
   Inside the SW-optimal region the gap is $0$ to machine precision. That is a consistency check
   of the NW implementation against Csiszár–Körner Ex. 16.23.
4. **[heuristic]** Single-letter AH (ternary $U,V$, 60 multistarts) never beat $\min(\mathrm{SW},\mathrm{KM})$
   at the three test sources. This is consistent with the Sefidgaran–Gohari–Aref conjecture.
   The exhaustive deterministic 2-letter search ($15\times15$ partitions) beat
   $\min(\mathrm{SW},\mathrm{KM})$ on 32 of 3000 Dirichlet(1,1,1,1) sources. Thirty-one of these
   used the KW partition $\{00,11\}\{01,10\}$. One used the different partition
   $\{00,11\},\{01\},\{10\}$ on both sides.
5. **[conjectural]** Numerical evidence: no counterexample in $5\times10^5$ random sources.
   Let $\gamma_X(a)=2D(P_{Z|X=a}\|P_Z)-\log\frac{1}{P_X(a)}$, and let $\gamma_Y(b)$ be the same
   with the roles of $X$ and $Y$ swapped. If $\max(\gamma_X,\gamma_Y)>0$, then $2H(Z)\ge H(X,Y)$.
   Equivalently, the "rare-event revelation" perturbation of KM (see Dead ends) can never beat
   $\min(\mathrm{SW},\mathrm{KM})$.

## Details

### Literature state (survey part; every item cited)

- **SW optimality is now characterized.** Csiszár–Körner (2nd ed., Ex. 16.23) show that the SW
  region is optimal if $H(Z)\ge\min(H(X),H(Y))$. In the $\theta$ notation this reads
  $(\theta_{00}-\theta_{10})(\theta_{01}-\theta_{11})\ge0$ or $(\theta_{00}-\theta_{01})(\theta_{10}-\theta_{11})\ge0$.
  Tsujino–Watanabe (arXiv:2606.25570v2, Aug 2026, Thm 4 / Cor 5) prove the converse direction:
  on the complement, the KW $m$-letter AH code beats $H(X,Y)$ for all large $m$. So
  **SW is optimal iff that condition holds.**
- **KM sum-rate optimality on two codimension-1 surfaces.** Nair–Wang (ISIT 2020, pp. 2416–2420) prove the converse:
  for every $\lambda\ge1$,
  $R_X+\lambda R_Y\ge H(X,Y)+\min_{U-X-Y}[\lambda H(Z|U)-H(Y|U)]$, and the same with $X$ and $Y$ swapped. For
  $\lambda=1$ the minimum equals $-\mathfrak C_{p_X}[H(Y)-H(Z)]$, an upper concave envelope in the
  single variable $P(X=0)$. Taking $U$ constant gives $\mathrm{NW}\le H(X|Y)+H(Z)$, which equals
  $2H(Z)$ iff $Z\perp Y$. Nair–Wang (Prop. 2) show the bound equals $2H(Z)$ when $Z\perp Y$, that is
  $\theta_{00}\theta_{01}=\theta_{10}\theta_{11}$, and $(c-\frac12)(d-\frac12)>0$. The mirror case
  $Z\perp X$ is analogous. On these surfaces KM is sum-rate optimal. The Ahlswede–Han 1983 example
  source lies on the surface $Z\perp Y$. My code reproduces $\mathrm{NW}=\mathrm{KM}=0.0752447$
  there.
- **Ahlswede–Han single-letter sum-rate.** Sefidgaran–Gohari–Aref conjecture
  $I(XY;UV)+2H(Z|UV)\ge\min(H(XY),2H(Z))$, so single-letter AH would give nothing beyond SW/KM.
  The conjecture is still open as far as I can tell. Nair–Wang's slides say it has been "verified
  by numerical simulations by different groups".
- **Correction to the problem file (not edited, per instructions).** "Sefidgaran, Gohari, Aref,
  ISIT 2015, pp. 1222–1226" appears to be wrong. Tsujino–Watanabe's bibliography, Nair–Wang's
  slides and the IEEE record (DOI 10.1109/IWCIT.2015.7140207) all place it at the **Iran Workshop
  on Communication and Information Theory (IWCIT) 2015, pp. 1–6**. Kakishima–Watanabe also has a
  later version: ISITA 2022, pp. 84–88. A maintainer should add the Nair–Wang and Tsujino–Watanabe
  results to "What is known".

So, as of 2026-12-01, $R^*_{\rm sum}$ is known exactly in three cases: (i) the closed SW-optimal
region; (ii) the two KM-optimal surfaces; (iii) degenerate cases. Everywhere else it lies in
$[\max(\mathrm{CS},\mathrm{NW}),\ \min(\mathrm{SW},\mathrm{KM},\inf_m\text{AH}_m)]$ with a
strict gap between the computed bounds.

### Claim 1

**(a)** Fix $\varepsilon>0$ and $R=R_1+R_2$ achievable in the sense of `IsModuloSumAchievable`.
For all $m\ge N(\varepsilon)$ there are encoders $f=\mathrm{enc}_1$ and $g=\mathrm{enc}_2$ with
$\log M_i\le m(R_i+\varepsilon)$ and error at most $\varepsilon$. These are maps into sets of size
at most $2^{m(R_i+\varepsilon)}$. Their images have at most $2^m$ elements, because the domain has
$2^m$ elements, so they can be relabelled into $[2^m]$. Then $H(f,g)\le m(R+2\varepsilon)$. Fano gives
$H(Z^m|f,g)\le 1+\varepsilon m$. So $a_m\le R+4\varepsilon+2/m$ for all $m\ge N(\varepsilon)$, and
$\limsup a_m\le R^*$.

**(b)** Let $f,g$ be fixed and $U=f(X^m)$, $V=g(Y^m)$, applied blockwise to $n$ super-letters.
Encoders SW-encode $U^n$ and $V^n$ (sum rate $H(U,V)+\delta$). Both encoders also send $LX^{mn}$
and $LY^{mn}$ for a common uniformly random $\mathbb F_2$-linear $L:\mathbb F_2^{mn}\to\mathbb F_2^{k}$
with $k=n(H(Z^m|U,V)+\delta)$. The decoder forms $LZ^{mn}$ and decodes $Z^{mn}$ by joint typicality
with side information $(U^n,V^n)$. The error analysis needs only
$\Pr[Lz=Lz']=2^{-k}$ for $z\ne z'$ (pairwise independence of random linear hashing), exactly as
in Csiszár's linear SW coding. The total is $\frac1m[H(U,V)+2H(Z^m|U,V)]+O(\delta)$ per letter.
I mark this [sketch] because I did not write out the typicality bookkeeping. It is the routine
AH-for-super-letters step that Kakishima–Watanabe and Tsujino–Watanabe use without proof.

**(c)** $a_m(P)$ is a minimum of finitely many expressions, each a finite sum of $-p\log p$ terms
whose arguments are polynomials in the rationals $w/\sum w$. So $a_m$ is a computable real,
uniformly in $(w,m)$. An infimum of a computable sequence is upper semicomputable. Each $a_m$ is
continuous in $P$, so $\inf_m a_m$ is upper semicontinuous.

### Claim 2

`code/certify_instance.py` checks condition (6) with exact rationals. It then computes
$H(X,Y)$, $2H(Z)$ and $S_3=\frac13[H(U,V)+2H(Z^3|U,V)]$ in `arb` balls, building the 64-cell
joint pmf exactly in `Fraction`s, and asserts the strict inequalities.

Output:
`H(X,Y)=[1.55003264103476 ± 3.5e-15]`, `2H(Z)=[1.53838565802603 ± 2.5e-15]`,
`S3=[1.52200986634313 ± 1.1e-15]`, `2H(Z)−S3=[0.01637579168 ± 2.9e-12]`.

At $P_0$ the other bounds are KW$_4=1.52212$, KW$_6=1.53059$, NW$=1.43191$ and cut-set
$=1.21390$ (floating point). The remaining gap at $P_0$ is about $0.090$ bit.

### Claim 3: scan results (`code/scan.py`, NW envelope grid $N=4001$, KW $m\in\{2,3,4,6,8,12,16,24,32\}$)

| sample | points | SW-optimal | KW beats min(SW,KM) | NW > cut-set (outside SW-opt) | gap median / max (outside) |
|---|---|---|---|---|---|
| family $(a,b,b,1-a-2b)$, step 0.02/0.01 | 1176 | 397 (gap $\le 10^{-15}$) | 76 | 755 / 779 | 0.0106 / 0.1116 |
| Dirichlet(1,1,1,1), seed 0 | 1500 | 985 (gap $\le 10^{-15}$) | 67 | 515 / 515 | 0.0077 / 0.1322 |

Caveats. The grid envelope can only *over*-state the NW bound. Its accuracy was checked against a
direct two-point Carathéodory search (`code/check_nw.py`, agreement to $10^{-6}$). The inner bound
uses finitely many $m$. By Tsujino–Watanabe, KW$_m<\mathrm{SW}$ for large $m$ throughout region (6),
by amounts that shrink with $m$, so where $\mathrm{SW}<\mathrm{KM}$ the reported gap slightly
overstates the true inner–outer gap.

### Claim 5 and the rare-event computation

Take $U=X^m$ if $X^m=a^m$ and $U=*$ otherwise, with $V$ constant. The sum-rate is
$2H(Z)+\frac1m[H(U)-2I(Z^m;U)]$. With $p=P_X(a)^m$, the posterior $q_z=P(E|Z^m=z)$ depends only
on the weight of $z$. A leading-order expansion ($q_z\to0$ exponentially) gives
$H(U)-2I(Z^m;U)\approx p\,m\,[\log\frac1{P_X(a)}-2D(P_{Z|X=a}\|P_Z)]$. So the scheme beats KM for
large $m$ iff $\gamma_X(a)>0$. The expansion is [heuristic]; `code/rare_event.py::gain` evaluates
the exact finite-$m$ value and agrees in sign on the tested cases.

Revealing $X^m$ on a whole type class $T_Q$ instead of a single sequence gives an objective that
is linear in $Q$ to leading order. Its maximum is therefore at a vertex $Q=\delta_a$, so single
sequences are the best rare events of this form. The first run used $3\times10^5$ random sources (Dirichlet with
$\alpha\in\{0.2,1,3\}$, seed 5; `python -c "import rare_event; rare_event.scan_all()"`). Every source with $\gamma>0$ also had $2H(Z)\ge H(X,Y)$: the
largest value of $\mathrm{SW}-\mathrm{KM}$ seen among them was $-1.6\cdot10^{-7}$. A second run
drew $2\times10^5$ Dirichlet(1,1,1,1) samples (seed 3, `rare_event.py`). It found 59,770 region-(6)
sources with KM < SW, and none of them had $\gamma>0$.

## Verification

- `km_bounds.kw_m` (type formula) agrees with brute-force enumeration of the $m$-letter AH
  expression to $10^{-10}$ for $m=2,3,4$ on 5 random sources (`code/check_kw_bruteforce.py`).
- The NW envelope agrees with a direct 2-point search (`code/check_nw.py`).
- Sanity checks pass. On DSBS(0.1), $\mathrm{NW}=\mathrm{CS}=\mathrm{KM}=2h(0.1)$. On the AH-1983
  source, $\mathrm{NW}=\mathrm{KM}$. On the SW-optimal region, $\mathrm{NW}=H(X,Y)$.
- Claim 2 is certified in 200-bit ball arithmetic. To re-run:
  `python certify_instance.py` (needs `python-flint`).
- Not checked: Claim 1(b) bookkeeping; whether Sefidgaran–Gohari–Aref's outer bound (full text not
  accessed) is ever stronger than Nair–Wang's at $\lambda=1$. I compared against NW only.

Reproduce. All scripts live in `attempts/korner-marton-modulo-sum/code/` and run from that
directory with numpy and scipy installed.
- `python km_bounds.py`: sanity checks.
- `python scan.py 1500`: about 4 minutes; writes `scan_family1.csv` and `scan_random.csv`.
- `python scan_a2.py`, `python rare_event.py`, `python ah_single_letter.py`.
- `python certify_instance.py`.

## Dead ends

- **Rare-event revelation from the KM point** (Claim 5). The idea is to reveal $X^m$ only on a
  rare event $E$ that is highly informative about $Z^m$, which perturbs KM at exponentially small
  cost. It beats $2H(Z)$ exactly when $\gamma>0$. Numerically, $\gamma>0$ forces
  $2H(Z)\ge H(X,Y)$, so wherever KM is the better of the two classical schemes the perturbation
  never helps. Improvements over KM (KW auxiliaries, Claim 2) come from "bulk" parity structure,
  not from rare events. Obstruction: by the leading-order linearity in the revealed type, nothing
  beats single-sequence events. A proof of the inequality in Claim 5 would turn this into a
  [proved] no-go for this family.
- **A sharper converse by keeping the dropped terms in Nair–Wang's chain.** With
  $U=M_X$, $V=M_Y$, their proof gives exactly
  $n R_{\rm sum}\ge nH(XY)+[H(Z^n|U)-H(Y^n|U)]+H(V|U,Z^n)+I(U;V)-n\varepsilon_n$.
  They drop the last two terms. For the KM linear scheme both terms are $\approx0$:
  $V=M_X\oplus HZ^n$ is determined by $(U,Z^n)$, and the two syndromes are asymptotically
  independent when $2H(Z)<H(X,Y)$. So no argument that lower-bounds these terms alone can push the
  converse above NW at KM-like codes. The slack against KM off the surfaces lies in the
  single-letterized middle term, which is tight under i.i.d. auxiliaries (NW Lemma 1). I found no
  usable new inequality in the time available.
- **Searching for a better 2-letter code.** All $15^2$ deterministic partition pairs give only
  about 1% of sources an improvement over $\min(\mathrm{SW},\mathrm{KM})$. The $m=3$ search
  ($\mathrm{Bell}(8)^2\approx1.7\cdot10^7$ pairs) was not run.

## References

- No prior attempts exist in `attempts/korner-marton-modulo-sum/`.
- J. Körner, K. Marton, "How to encode the modulo-two sum of binary sources," IEEE Trans. IT 25(2):219–221, 1979.
- R. Ahlswede, T. S. Han, IEEE Trans. IT 29(3):396–412, 1983.
- I. Csiszár, J. Körner, *Information Theory*, 2nd ed., CUP 2011, Exercise 16.23.
- M. Sefidgaran, A. Gohari, M. R. Aref, "On Körner–Marton's sum modulo two problem," IWCIT 2015, pp. 1–6, DOI 10.1109/IWCIT.2015.7140207 (abstract only accessed).
- C. Nair, Y. N. Wang, "On optimal weighted-sum rates for the modulo sum problem," ISIT 2020, pp. 2416–2420 (slides accessed: https://dustin-wang.github.io/ISIT2020weightedsumrate.pdf).
- T. Kakishima, S. Watanabe, "A numerical study of multi-letter Ahlswede–Han scheme for modulo-sum problem," ISITA 2022, pp. 84–88 (not accessed; described in Tsujino–Watanabe).
- Y. Tsujino, S. Watanabe, "The condition for structured coding to improve random coding in the binary modulo-sum problem," arXiv:2606.25570v2, 2026 (full text accessed).
- Novelty check. Searched the web and arXiv for "Körner–Marton modulo-two sum outer bound", "Ahlswede–Han sum-rate conjecture", "multi-letter Ahlswede–Han", and modulo-sum outer bounds from 2023 to 2025. I read the Nair–Wang slides and the full Tsujino–Watanabe paper. I found no explicit small-$m$ certified source where AH beats $\min(\mathrm{SW},\mathrm{KM})$ (Claim 2), and no statement of the rare-event threshold $\gamma$ (Claim 5). Claim 1 is folklore (cf. Nair–Wang: "multi-letter extensions of Ahlswede–Han region tend to the capacity region").
