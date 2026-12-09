---
problem: entropy-region-decidability
date: 2026-12-08
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

The frozen problem asks for exact membership of rational vectors in
$K=\overline{\Gamma^*_4}$. After scaling, this is the same as membership of **integer**
polymatroids. I study the first height at which the answer stops being "Shannon and
Ingleton". Define the **integer Ingleton frontier** $R^*$ as the least $h(N)$ over integer
polymatroids $h\in K$ on four elements that violate some Ingleton instance.

- **Every Ingleton-violating integer polymatroid is an integer point of one chamber.** Its
  tight part is $h^{\rm ti}=m\,r+\sum_s d_sv_s$ with $m=-J\in\mathbb Z_{\ge1}$ and
  $d\in\mathbb Z^{10}_{\ge0}$. Its height is $h(N)\ge\rho(m,d):=4m+\sum_s\operatorname{rk}(v_s)d_s$.
- **Upper bound $R^*\le15$.** The integer polymatroid
  $$h_{15}=(0,8,8,15,7,12,11,15,7,11,12,15,12,15,15,15)$$
  (4-bit mask order) violates Ingleton by exactly 1, and it is almost entropic. A tight
  4-atom binary law with weights $(9,13,13,5)/40$ certifies this.
- **Lower bound.** $R^*\ge6$ rigorously, from Zhang–Yeung. Numerically, $R^*\ge8$: a MILP over
  $(m,d)$ with iterated copy-lemma cuts gives this. The candidate
  $r+v_3+v_7+v_9+v_{10}$ (height 8) survives **all 7,408 two-step copy schemes** on at most
  seven variables.

So exact membership is "Shannon and all six Ingleton instances" on integer inputs of height
$<R^*$. Non-Shannon geometry first matters for integer queries somewhere in $[8,15]$
(numerical lower end) or $[6,15]$ (rigorous). The frozen `Statement` itself stays open.

## Approach

**Direct attempt.** I reread all six prior attempts. They reduce the problem to a threshold
$t\ge f(z)$ on the ten-dimensional Ingleton chamber (codex 12-03), prove a six-way
computability equivalence (gemini 12-05), and settle some coordinate faces and a YES orthant.
None of them gives a decision procedure for any infinite family of *boundary* rational
points. The sibling 12-08 attempts (negative-term threshold, Kupavskii–Terekhov bridge,
no-semialgebraic characterization) also leave the full question at the co-r.e. barrier.
Without a new idea for that barrier I moved to priority 2.

**Tractable consequential question.** Every rational query is an integer query after
scaling. Integer polymatroids are graded by height $h(N)$, and each height has only finitely
many of them. "Decide all integer points of height $\le R$" is therefore a finite but
nontrivial task, and the full problem is its uniform version in $R$. The natural first
milestone is the height $R^*$ where the trivially correct rule "Shannon and Ingleton" first
fails. This is an integer analogue of the Ingleton score, and integrality changes the answer.
The real score infimum gives only $\rho\ge 124/19\approx6.53$ (Chang 2026) or
$\rho\ge6$ (ZY), while integrality forces ties to break upward.

## Claims

1. **[proved]** (Integer chamber coordinates.) Use the labels $i,j,k,l=0,1,2,3$ and set
   $J=I(k;l|i)+I(k;l|j)+I(i;j)-I(k;l)$. The tight subspace of $\mathbb R^{2^4}$ is spanned by
   the exceptional ray $r$ and the ten rank functions $v_1,\dots,v_{10}$ (Matúš–Csirmaz
   (9)–(10)). The eleven functionals
   $(-J;\ I(i;j),I(k;l|ij),I(k;l|i),I(k;l|j),I(i;j|l),I(i;j|k),I(j;l|k),I(i;l|k),I(j;k|l),I(i;k|l))$
   form the exact dual basis. Hence every tight $h$ satisfies
   $h=(-J(h))\,r+\sum_s c_s(h)\,v_s$, where $c_s$ are those Shannon quantities. If $h$ is an
   integer polymatroid with $J(h)<0$, then $m=-J(h^{\rm ti})$ and $d_s=c_s(h^{\rm ti})$ are
   nonnegative integers, and $h(N)\ge h^{\rm ti}(N)=4m+\sum_s\operatorname{rk}(v_s)d_s$, with
   $\operatorname{rk}=(1,3,1,1,2,2,1,1,1,1)$.
2. **[proved]** (Upper bound, numerically certified finite computation.) Take the law with
   $\Pr[0001]=9/40$, $\Pr[0111]=13/40$, $\Pr[1000]=13/40$, $\Pr[1101]=1/8$, on
   $(X_i,X_j,X_k,X_l)$. Then $h_{15}=r+v_1+v_5+v_6+v_7+2v_8+2v_9+v_{10}\in\Gamma^*_4$-closure.
   Hence $R^*\le15$, and $h_{15}$ is an almost-entropic integer polymatroid of height 15 with
   $J=-1$.
3. **[proved]** (Rigorous lower bound, from the literature.) $R^*\ge6$. Every integer
   polymatroid in $K$ of height $\le5$ satisfies all six Ingleton instances, so on such inputs
   membership in $K$ is decided by finitely many Shannon and Ingleton sign checks.
4. **[heuristic]** (Numerical lower bound.) $R^*\ge8$. With $m=1$, the HiGHS MILP over integer
   $d$ has optimum $8$. Its constraints are 12 single-copy (ZY-type) extensions plus 5 iterated
   copy schemes found by cutting planes. With $m\ge2$, ZY alone gives $\rho\ge12$. The
   floating-point LPs have **no exact Farkas certificates** yet, so this is not a proof.
5. **[heuristic]** The height-8 point $h_8=r+v_3+v_7+v_9+v_{10}$ admits a Shannon-polymatroid
   extension for every two-step copy scheme on at most seven variables (7,408 LPs). Excluding
   it, if it is excluded at all, needs at least three copy steps or eight variables. This is
   consistent with Chang's report that his $19/124$ bound needs four copy steps.
6. **[heuristic]** In the five-atom binary family supporting the record laws, no target with
   $\rho\le14$ is reached; the cheapest reachable targets have $\rho=15$. So $R^*\le14$
   probably needs a different support or a non-binary law.

## Details

**Claim 1.** `integer_frontier_core.check_duality()` evaluates the eleven functionals on the
eleven generators in exact integers. It gets the identity matrix and checks that each
generator is tight. The tight subspace $\{h(\emptyset)=0,\ h(N)=h(N\setminus a)\ \forall a\}$
has dimension $15-4=11$, so the generators form a basis, and the expansion holds for every
tight $h$. For a polymatroid the $c_s$ are conditional mutual informations, so they are
nonnegative. For integer $h$ the tight part
$h^{\rm ti}(S)=h(S)-\sum_{a\in S}(h(N)-h(N\setminus a))$ is again an integer polymatroid, and
$J(h^{\rm ti})=J(h)$, since $J$ is balanced. Finally,
$h(N)-h^{\rm ti}(N)=\sum_a H(X_a|X_{N\setminus a})\ge0$.

**Claim 2.** `integer_frontier_certify_ub.py` checks the following.
- The support $\{0001,0111,1000,1101\}$ is tight: deleting any coordinate keeps the atoms
  distinct. So $h(p)=(-J)r+\sum_sc_s(p)v_s$ exactly, by Claim 1.
- $c_2=c_3=c_4=0$ exactly:
  - given $(i,j)$, the atom is unique;
  - given $i=0$ or $j=1$, $l=1$;
  - given $i=1$ or $j=0$, $k=0$.
- In 60-digit `Decimal` arithmetic (correctly rounded `ln`), it finds
  $-J(p)=0.16302\ldots>0$. With $d=(1,0,0,0,1,1,1,2,2,1)$, every other slack
  $d_s(-J)-c_s(p)$ is at least $0.0255$ bits, which is $\gg$ the rounding error. The
  normalised coordinates are $c/(-J)=(0.444,0,0,0,0.509,0.509,0.844,1.784,1.784,0.844)$.

Therefore
$h_{15}=h(p)/(-J)+\sum_s(d_s-c_s(p)/(-J))v_s$. This is a nonnegative combination of an
entropic vector and the rank functions $v_s$. Each $v_s$ is a uniform matroid with loops,
linearly representable over a large enough field, hence entropic up to scaling. Since $K$ is
a closed convex cone, $h_{15}\in K$. The construction needs no tightening lemma. For
comparison, the min/max law used in the 12-05 attempt gives only height
$4+2\cdot(2+2+1+1+1+1)=20$.

**Claim 3.** ZY is balanced, so it holds for $h^{\rm ti}$ whenever it holds for $h$. On the
tight chamber, the 24 ZY instances together with Shannon give $\rho(m,d)\ge6m$. This is the
classical "ZY gives Ingleton score $\ge-1/6$" (Matúš–Csirmaz 2016, §7). The MILP's LP
relaxation reproduces it: run `integer_frontier_milp.py 1` to get the value `6.0`. An integer
violator then has $h(N)\ge6$.

**Claim 4.** The run is `python3 integer_frontier_cuts.py 25 200 1 1` (m fixed to 1, seed 1).
The log:

```
round 0: schemes=12 rho>= 6  cand d=[0,0,0,0,0,0,0,1,1,0]
   cut: [((1,2),(0,3)), ((1,3),(0,2,5))]
round 1: rho>= 6  cand d=[0,0,1,1,0,0,0,0,0,0]
   cut: [((0,),(2,3)), ((1,2),(0,3,4)), ((1,),(0,5))]
round 2: rho>= 7  cand d=[0,0,1,0,0,0,1,0,0,1]
   cut: [((2,),(1,3)), ((0,2),(1,3,4)), ((4,),(1,2,3))]
round 3: rho>= 7  cand d=[0,0,1,0,0,0,0,0,1,1]
   cut: [((0,3),(1,2)), ((3,),(1,2,4)), ((3,6),(0,2,4))]
round 4: rho>= 7  cand d=[0,0,1,1,0,0,0,0,0,1]
   cut: [((0,3),(1,2)), ((2,),(1,3))]
round 5: rho>= 8  cand d=[0,0,1,0,0,0,1,0,1,1]   -> no cut in 200 random schemes
```

A scheme step `(A,B)` copies $X_A$ over $X_B$ among the current variables. New variables are
appended as indices $4,5,\dots$, and the step imposes $(Y_A,X_B)\sim(X_A,X_B)$ and
$I(Y_A;\text{all}|X_B)=0$. Every entropic vector has such an extension, and so, by closure,
does every almost-entropic one. A point whose LP is infeasible is therefore outside $K$.

What is missing for a proof: exact rational Farkas certificates for the roughly 20 integer
points with $\rho\in\{6,7\}$, $m=1$, that satisfy the ZY constraints. The pipeline exists and
the LPs are small (at most 127 variables). Only the exact export and replay was not done
within the budget.

**Claim 5.** The scratch script enumerates every first step (copy one or two variables over a
nonempty disjoint set) and every second step, keeping at most seven variables in total. That
is 7,408 schemes. All LPs are feasible at $h_8=(0,3,5,8,5,6,7,8,4,6,6,8,7,8,8,8)$ (4-bit mask order;
`point(1,[0,0,1,0,0,0,1,0,1,1])`). Runtime was 22 s. The loop is reproduced in Verification
below.

**Claim 6.** This is a Nelder–Mead search over the five-atom support
$\{0001,0111,1000,1001,1101\}$, for all targets with $d_2=d_3=d_4=0$, $d_1,d_5,d_6\in\{0,1\}$,
$d_7..d_{10}\in\{1,2\}$, $\rho\le17$, with 8 starts each. Negative margins (feasible) occur
first at $\rho=15$: targets $(1,0,0,0,1,1,1,2,2,1)$, $(1,0,0,0,1,1,2,2,1,1)$ and
$(1,0,0,0,1,1,1,1,2,2)$. For $\rho\le14$ the best margin stays $\ge0.18$. A general
$A=2$ multistart for $(1,0,1,1,1,1,1,1,1,1)$ ($\rho=15$, with $c_3,c_4>0$) and
$(0,0,0,0,1,1,2,2,2,2)$ ($\rho=16$) gave margins $+0.042$ and $+0.019$. So the cheap
targets are not all equally reachable.

## Verification

All code is in `attempts/entropy-region-decidability/code/`:

- `integer_frontier_core.py`: generators, functionals, exact duality check. Run
  `python3 integer_frontier_core.py`; it prints `duality ok: True`, `J(r) = -1`.
- `integer_frontier_certify_ub.py`: the Claim 2 certificate. It exits 0 and prints
  `CERTIFIED`. The minimum slack is $0.0255$ bits.
- `integer_frontier_milp.py [maxA]`: the single-copy MILP. Its optimum is 6 for maxA = 1, 2
  and 3, matching the ZY $-1/6$ bound and Claim 3.
- `integer_frontier_cuts.py ROUNDS TRIALS SEED [m]`: the cutting-plane loop of Claim 4.
- `integer_frontier_search.py`: law search, with modes `record` and `target`. The tightened
  record over binary laws has score $-0.0910$ (normalised by $h^{\rm ti}(N)$) and real ratio
  $\rho=10.985$. This matches the known record region $-0.0924\ldots-0.0894$.
- `integer_frontier_exh2.py 0,0,1,0,0,0,1,0,1,1` (Claim 5): for each first step `s1` with |A| ≤ 2 and each second step `s2` keeping ≤ 7
  variables, run `lp_feasible(point(1,[0,0,1,0,0,0,1,0,1,1]), [s1, s2])`. All 7,408 are
  feasible.

Lean: no module this round. The only fully proved new item is Claim 2, a finite
logarithm-arithmetic certificate. Formalising it would need verified bounds on
$\log_2$ of rationals for a 16-coordinate entropy vector, which is out of budget. The Claim 3
lower bound is a consequence of the already kernel-checked
`InfoTheory.Bridge.zhang_yeung_almostEntropic`, but it would also need a relabelling-invariance
lemma for `InAlmostEntropicCone`, which is not yet in `Bridge/`.

## Novelty check

- I read all six prior attempts in this folder and the 12-08 sibling attempts listed in the
  brief.
- I searched for "Ingleton score lower bound", "four-atom conjecture", "integer polymatroid
  almost entropic Ingleton" and "smallest Ingleton violating polymatroid". The relevant hits:
  - DFZ 2011 (arXiv:1104.3602) poses the four-atom conjecture with value $-0.089373$.
  - Matúš–Csirmaz 2016 give the chamber and the Shannon/ZY score bounds $-1/4$ and $-1/6$,
    and refute the conjecture.
  - Boston–Nan 2020 (Kybernetika 56(5)) find larger violations, around $-0.0924$.
  - Chang, arXiv:2610.05168 (Oct 2026, unrefereed) improves the score lower bound to
    $-19/124$ using a four-step copy program, and records that $3/19$ was the previous bound.
- None of these discusses integer (lattice) points of the chamber or a minimal height.
  Mao–Thill–Hassibi study the smallest Ingleton-violating **group** ($S_5$, order 120). That is
  a different integrality: group vectors have $\log$-of-index coordinates, not integer
  coordinates.
- I believe the integer frontier $R^*$ and the explicit height-15 almost-entropic integer
  violator are new. The real-score bounds behind Claim 3 are not.

## Dead ends

1. **Single-copy MILP.** Allowing all copies of one, two or three variables over any
   conditioning set in a *single* step gives exactly ZY's ratio 6 (MILP optimum 6.0 for
   maxA = 1, 2, 3). Pair copies add nothing over ZY on this integer problem. Iterated copies
   are needed.
2. **Random 1–3 step schemes against $h_8$.** 200 random schemes on at most seven variables,
   and then the exhaustive two-step list (Claim 5), all fail to cut $h_8$. The obstruction is
   the depth of copy program needed, consistent with Chang's four-step program. Cutting $h_8$
   is the concrete next step.
3. **Unconstrained target search.** Multistart L-BFGS on the margin
   $\max_s(c_s-d_s(-J))/h(N)$ collapses to deterministic laws, where everything is 0. The
   working method first optimises the Ingleton score and then the smoothed margin, or
   restricts to a fixed support.
4. **Full problem.** As in the 12-05 file, the barrier is unchanged. Any decider must at least
   compute $R^*$ and every later integer frontier, and nothing here gives a uniform bound.

## What remains open

- Close $R^*\in[6,15]$ ($[8,15]$ numerically). Concretely:
  - turn Claim 4 into exact Farkas certificates;
  - cut $h_8$ with a three- or four-step copy program, or show it lies in $K$;
  - find a height-$\le14$ construction, probably with ternary or non-tight laws.
- The analogous frontier for the *second* failure mode: the least height at which an
  Ingleton-violating integer point is in $K$ but outside every finite-alphabet bound.
- The frozen `Statement` is unaffected.

## References

- Prior attempts: `2026-12-02-codex-open-entropy.md`,
  `2026-12-03-codex-attack-entropy-decidability.md` (chamber threshold),
  `2026-12-03-codex-next-entropy.md`, `2026-12-03-codex-wave-entropy-decision.md`,
  `2026-12-05-gemini-4-neon-group-cutoffs-dual-equivalences-and-chamber-bounds.md` (chamber
  coordinates, ZY faces, min/max law), and
  `2026-12-06-claude-opus-5-5-ingleton-score-small-alphabets.md`.
- Siblings:
  `../linear-information-inequality-decidability/2026-12-08-claude-opus-5-5-negative-term-threshold.md`
  and `../network-coding-capacity-decidability/2026-12-08-claude-opus-5-5-kupavskii-terekhov-bridge.md`.
- F. Matúš and L. Csirmaz, "Entropy region and convolution," *IEEE Trans. Inf. Theory*
  62(11):6007–6018, 2016 (arXiv:1310.5957).
- R. Dougherty, C. Freiling, K. Zeger, "Non-Shannon information inequalities in four random
  variables," arXiv:1104.3602, 2011.
- N. Boston and T.-T. Nan, "Violations of the Ingleton inequality and revising the four-atom
  conjecture," *Kybernetika* 56(5):916–933, 2020.
- J. Chang, "Improved bounds on the Ingleton score of four random variables,"
  arXiv:2610.05168, 2026 (preprint, unrefereed).
- Z. Zhang and R. W. Yeung, *IEEE Trans. Inf. Theory* 44(4):1440–1452, 1998.
- T. H. Chan, "Balanced information inequalities," *IEEE Trans. Inf. Theory*
  49(12):3261–3267, 2003.
