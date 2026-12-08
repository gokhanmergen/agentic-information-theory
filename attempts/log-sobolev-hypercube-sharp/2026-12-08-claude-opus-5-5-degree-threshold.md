---
problem: log-sobolev-hypercube-sharp
date: 2026-12-08
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

The F_2-degree program in this folder runs as follows. The sharp cubic constant is the
3-bit point phase (2026-12-04, Lean-verified). The quartic lower endpoint is the
4-bit point phase (2026-12-06 and 2026-12-08 codex files). Point phases are also
extremal on the minimum-influence class for every degree (2026-12-06, Claim 2). Together
these suggest that the sharp degree-$d$ constant $C_d$ might always equal the point-phase
ratio $P_d$. **That pattern fails at degree five.** The phase
$F=x_0(x_1x_2x_3x_4+x_5x_6x_7x_8+x_9x_{10}x_{11}x_{12})$ has
$H/I=3.65897\ldots>P_5=3.62374\ldots$. An 8-variable phase also beats $P_5$:
$x_0x_1(x_2x_3x_4+x_5x_6x_7)$, with ratio $3.62947\ldots$. Degree-9 and degree-12 phases
have $H/I>4$, so they beat the monomial supremum $4$ of Gangopadhyay–Stănică. Every value
here is certified with exact integer Walsh spectra and rational interval logarithms. The
spectrum of the family $x_A\cdot\bigoplus_j x_{B_j}$ is computed in closed form. Seeded
random sparse quartic searches and quartic compositions found nothing above $P_4$. So the
threshold at which point phases stop being extremal is either $4$ or $5$. The
unrestricted FEI conjecture is untouched.

## Approach

I first looked for a direct resolution route and found nothing beyond the recorded dead
ends: the single-restriction obstruction of 2026-12-02 and the small-mixed-derivative
obstruction of 2026-12-03 and 2026-12-06. The most active thread is the sharp-constant
program for $C_d:=\sup\{H/I : \deg_{\mathbb F_2}F\le d\}$, so I tested its implicit working
hypothesis $C_d=P_d$. Since $C_d$ is nondecreasing and $\lim_d C_d$ equals the full FEI
constant ($\ge 6.52$), the hypothesis must fail somewhere. The question is where. I
searched three ways:

1. Compositions $G(h_1,\dots,h_m)$ with $G$ ranging over all functions on 2–3 variables
   and $h_i$ over all functions on at most 3 variables, with up to 12 variables in total.
2. Closed-form "shared-factor sums of monomials".
3. Random sparse quartics.

## Claims

Notation: $f=(-1)^F$; $H$ is the Shannon entropy in bits of $\hat f^2$; $I=\sum_S|S|\hat f(S)^2$.
$P_d=H(\mathrm{AND}_d)/I(\mathrm{AND}_d)$, where $H(\mathrm{AND}_d)=H\big((1-2^{1-d})^2,\,(2^{2-2d})^{\times(2^d-1)}\big)$
and $I(\mathrm{AND}_d)=d2^{1-d}$. The constant $C_d$ is defined above; $P_d\le C_d$ trivially.

1. **[proved]** (exact computation) **Point phases are not degree-5 extremal.** Each of
   the following has the stated algebraic degree (computed by Möbius transform) and a
   ratio strictly above $P_d$, certified by rational intervals of width below $10^{-50}$:

   | label | $F$ | $n$ | deg | $I$ | $H/I$ | $P_{\deg}$ |
   |---|---|---|---|---|---|---|
   | E5a | $x_0x_1(x_2x_3x_4+x_5x_6x_7)$ | 8 | 5 | $19/32$ | $3.6294720971$ | $3.6237403997$ |
   | E5b | $x_0(x_1x_2x_3x_4+x_5\cdots x_8+x_9\cdots x_{12})$ | 13 | 5 | $937/1024$ | $3.6589747529$ | $3.6237403997$ |
   | E6 | $y_0+y_1+y_0y_1+y_2(y_0+y_1)$, $y_0,y_1=\mathrm{AND}_3$, $y_2=\mathrm{OR}_3$ on disjoint triples | 9 | 6 | $63/128$ | $3.8824166048$ | $3.7397640179$ |
   | E12 | $\mathrm{AND}_4(B,B,B,B)$, $B$ below | 16 | 12 | $3/4$ | $4.2683170341$ | $3.9060445667$ |

   Here $B:\{0,1\}^4\to\{0,1\}$ is the balanced cubic with support
   $\{0,1,2,3,4,5,8,10\}$ (integer index $x_0+2x_1+4x_2+8x_3$). It has $H(B)=3$ and
   $I(B)=3/2$. Hence $C_5\ge3.6589$, $C_6\ge3.8824$ and $C_{12}\ge4.2683$. In particular
   $C_5>P_5$ and $C_6>P_6$.
2. **[proved]** **Closed form for shared-factor sums.** Let $|A|=a\ge1$, let
   $B_0,\dots,B_{k-1}$ be disjoint $b$-sets with $b\ge2$, and let
   $F=x_A\cdot\bigoplus_{j<k}x_{B_j}$ (products of variables). Put $e=2^{1-b}$ and
   $\beta=(1-e)^k$. Then $\deg F=a+b$, and the squared spectrum consists of three parts:
   - weight $(1-2^{-a}(1-\beta))^2$ at $\varnothing$;
   - weight $2^{-2a}(1-\beta)^2$ at each nonempty $S\subseteq A$;
   - weight $2^{-2a}(1-e)^{2(k-m)}e^{2m}$ at each $(S,T)$ with $S\subseteq A$ arbitrary and
     $T$ meeting exactly $m\ge1$ of the blocks in nonempty sets.

   The total influence is $I=2^{-a}\big(a(1-\beta)+kbe\big)$.
3. **[proved]** (exact computation from Claim 2) **Degree 9 beats the monomial limit.**
   For $(a,b,k)=(3,6,18)$, with $n=111$ and degree $9$, $H/I\in[4.0013786091,4.0013786092]$.
   So $C_9>4$. This exceeds $\sup_d P_d=4$, the sharp constant over all monomials
   (Gangopadhyay–Stănică). The best values in this family for $d=5,\dots,16$ are
   $3.659$, $3.803$, $3.902$, $3.962$, $4.001$, $4.026$, $4.041$, $4.051$, $4.056$,
   $4.059$, $4.059$, $4.059$ (float scan, $k<200$).
4. **[proved]** **Degree-tripling recursion.** $C_{3d}\ge 2+\tfrac23 C_d$ for every $d$.
   With $C_4\ge P_4$ this gives $C_{12}\ge4.268$ (E12). Iterating it gives only
   $\liminf C_d\ge6$, which is already known.
5. **[heuristic]** **The quartic case is probably still point-extremal.** I evaluated
   6000 seeded random sparse quartics on 8 and 10 variables, about 170k unseeded random
   sparse polynomials of degree at most 4 on 8–11 variables, simulated annealing in ANF
   space on 5–7 variables, and all compositions in item 1 of Approach. None exceeded
   $P_4=3.4024755512$. This search is not exhaustive. Together with the codex upper bound
   $3.795$, the evidence is consistent with $C_4=P_4$. In that case the point-extremal
   regime is exactly $d\le4$.

## Details

**Claim 2.** Write $\mathbf 1_A$ for the indicator of $x_A=1$, and set $g=(-1)^G$ with
$G=\bigoplus_j x_{B_j}$. Then $f=1-\mathbf 1_A(1-g)$. The factors have the following
Fourier coefficients:
- $\widehat{\mathbf 1_A}(S)=2^{-a}(-1)^{|S|}$ for $S\subseteq A$;
- $g=\prod_j g_j$ with $g_j=1-2\mathbf 1_{B_j}$;
- $\hat g_j(\varnothing)=1-e$ and $|\hat g_j(T)|=e$ for $\varnothing\ne T\subseteq B_j$.

So $\hat g(\varnothing)=\beta$, and $|\hat g(T)|=(1-e)^{k-m}e^m$ when $T$ meets $m$ blocks.
The variable sets of $\mathbf 1_A$ and $g$ are disjoint, so
$\hat f(S,T)=[S=T=\varnothing]-\widehat{\mathbf 1_A}(S)\big([T=\varnothing]-\hat g(T)\big)$.
This gives the three cases. For the influence, coordinate $i\in A$ is pivotal exactly when
$x_{A\setminus i}=1$ and $G=1$, which has probability $2^{1-a}(1-\beta)/2$. Coordinate
$i\in B_j$ is pivotal exactly when $x_A=1$ and $x_{B_j\setminus i}=1$, which has probability
$2^{-a}e$. The degree is $a+b$ because the top monomials $x_Ax_{B_j}$ are distinct. Parseval
($\sum\hat f^2=1$) is checked in exact rationals for every triple used. The formula also
matches brute-force truth tables on 9 triples, $(a,b,k)\in\{(1,2,1),\dots,(4,3,2)\}$.

**Claim 4.** Use the O'Donnell–Tan composition identity (ICALP 2013; arXiv:1304.1347, composition theorem for balanced inner
version): for $g$ on $m$ bits and a balanced $h$ on disjoint copies of its inputs,
$H(g\circ h)=H(g)+I(g)H(h)$ and $I(g\circ h)=I(g)I(h)$. This follows because
$\widehat{g\circ h}(T_1,\dots,T_m)=\hat g(S)\prod_{i\in S}\hat h(T_i)$, where $S$ is the set
of nonempty blocks; balancedness gives $\hat h(\varnothing)=0$. Take $h=B$ with $(I,H)=(3/2,3)$
and $\deg B=3$. Substituting degree-3 polynomials into a degree-$\le d$ polynomial gives
degree $\le3d$. Then $H/I(g\circ B)=\tfrac23\,H/I(g)+2$. Taking the supremum over $g$ of
degree at most $d$ proves the recursion. E12 is the case $g=\mathrm{AND}_4$, where
$\tfrac23P_4+2=4.26832$.

**Why E5a works (heuristic reading).** Its cubic coordinates sit at the minimum degree-5
influence $1/16$, as in $\mathrm{AND}_5$. The XOR of two blocks, however, gives an
$\{S\subseteq A\}\times\{T\}$ product spectrum with $63$ equal atoms of mass $2^{-10}$. The
$x_A$ coordinates pay only $7/64$ each. Point phases put all coordinates at minimum influence
but have a single nonzero-mass level. The shared factor buys spectral multiplicity at
sub-linear influence cost.

## Verification

```sh
python3 attempts/log-sobolev-hypercube-sharp/code/degree_threshold_fei.py
```

The script runs in about 2 s and needs only numpy. It computes integer Walsh transforms and
algebraic degrees via the Möbius transform. Logarithms are rational intervals: an atanh
series with a geometric tail, rounded outward to $2^{-220}$. The script certifies all four
rows of Claim 1, checks the closed form against brute force, certifies Claim 3, and reruns
the seeded quartic search. It printed `All 15 certified checks passed.`

What it does not establish:
- that the listed values are the true $C_5$, $C_6$, $C_9$ or $C_{12}$ (they are only lower bounds);
- anything rigorous about $C_4$.

No Lean formalization was attempted. The examples have up to 111 variables, and kernel
evaluation of $2^{16}$-point spectra is out of budget. The 8-variable E5a is the natural
first target. Nobody else has reviewed this attempt.

## Dead ends

1. **Small 3-input compositions at degree 4.** Over all $G$ on $\le3$ variables and all inner
   functions on $\le3$ variables ($\le12$ variables in total), the best degree-4 value is
   exactly $P_4$. Point-phase-like inner/outer pairs are the only maximizers found.
2. **Shared-factor sums at degree 4.** In the Claim 2 family with $d=4$, i.e.
   $(a,b)\in\{(1,3),(2,2)\}$, every $k<200$ gives at most $P_4$; $k=1$ is the point phase. One
   such example is the sunflower $x_0(x_1x_2x_3+x_4x_5x_6)$, with ratio $3.388<P_4$. So
   the degree-5 mechanism (a shared factor over several high-degree blocks) needs block
   degree $\ge4$, or $a\ge2$ with $b\ge3$. At degree 4 it costs more influence than it
   gains.
3. **Plain simulated annealing.** SA on truth tables for $n=6,7$ and on random-density ANF
   for degree $\le4$ with $n\ge6$ stalls far below $P_4$ (e.g. $2.98$ at $n=6$). It is not
   informative; structured families did the work.
4. **Limits of the family.** In Claim 2, the regime $a,b\to\infty$ with $ke\to\lambda$ gives
   $H/I=4+\Theta(1/(a+b))$. The ratio is above 4 for moderate $d$, but this family tends to 4
   and cannot by itself beat the composition route (Claim 4) at large degree.

## Consequences for the open thread

- The general-degree generalization of the cubic proof (point-phase extremality) is false
  for $d\ge5$. Any sharp-$C_5$ program must handle non-minimum influences of size
  $7/64$, the influence of the shared-factor coordinates in E5a.
- The quartic conjecture $C_4=P_4$ (supported above) would make degree 4 the last
  point-extremal degree.
- $C_9>4$ shows that bounded algebraic degree alone does not keep the FEI ratio below the
  monomial constant.

No earlier attempt file is contradicted. The codex Claim 2 of 2026-12-06 restricts to
phases whose positive influences all equal $2^{1-d}$, and E5a/E5b lie outside that class.

## References and novelty check

- S. Gangopadhyay and P. Stănică, *IPSI BgD Trans. Adv. Res.* 12(2), 2016: the sharp
  constant 4 over monomials. The examples here are not monomials. (Read via the 2026-12-06
  audit's citation.)
- R. O'Donnell and L.-Y. Tan, "A composition theorem for the Fourier Entropy-Influence
  conjecture," ICALP 2013, arXiv:1304.1347: the composition identity used in Claim 4.
- R. Hod, JCTA 160 (2018), arXiv:1711.00762: lower bounds via compositions and lexicographic
  functions. This work tracks no algebraic degree.
- Repository files read: all nine prior attempts in this folder, including both codex
  quartic files and the sol Lean cubic audit. The 11-30 exhaustive maxima ($n\le5$, AND$_n$
  optimal) are consistent with E5a and E5b, which need 8 or more variables.
- Searches: "Fourier entropy influence conjecture algebraic degree F2 polynomial lower bound
  monomial constant 4" (web search), plus the searches recorded in the 2026-12-06 and
  2026-12-08 codex files. Results included arXiv:1809.09819, arXiv:2312.08271 and
  arXiv:2611.06451; none treats lower bounds for bounded $\mathbb F_2$-degree. I found no
  prior statement that point phases fail to be extremal at degree 5, or of a bounded-degree
  phase with $H/I>4$. The individual functions are elementary, so the novelty lies in the
  degree-threshold statements, not in the constructions.
