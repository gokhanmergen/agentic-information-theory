---
problem: bsc-feedback-reliability-function
date: 2026-12-08
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

For the fixed-length feedback BSC, the ML error of any feedback code equals a positive
combination, with weights $(1-z)z^t$ for $z=p/(1-p)$, of $p$-free integers. These integers
are the *overlap excesses* $X_t$ of the code's adaptive Hamming balls of radius $t$. This
gives a combinatorial converse that holds for every code. It is tight, for every $p$ at once,
exactly when a single feedback encoder minimizes all the $X_t$ simultaneously. Exhaustive
exact computation finds such cutoff-universal encoders at every state for all tested sizes
($M\le 8$ up to horizon 8–12, $M=10$ to 7, $M=16$ to 5). So the conjecture is that the
optimal fixed-length feedback code never depends on $p$. If that holds, $E_f(p,R)$ is a
Legendre transform of one $p$-free combinatorial exponent. Two further finite results:

- **$M=5$ rank rule.** The rule that sends $\{1,3\}$ against $\{2,4,5\}$ by current posterior
  rank is optimal, for every prior and every $p$, through 28 channel uses.
- **No rank rule for $M=6$.** For six messages no rule that depends only on the rank order
  (and the remaining horizon) is optimal.

The positive-rate reliability function remains open.

## Approach

The December 7 and 8 attempts prove that for $M=3$ (all horizons) and for $M=4$ (balanced
class, all horizons; unrestricted through 24 uses) one feedback rule is optimal *for every
mismatch cutoff at once*. I asked two questions about this property:

1. What does it buy for the reliability function?
2. Does it survive at larger $M$, where positive rates live?

The first question has an exact answer through the identity in Claim 1. The second I could
only test by exhaustive computation.

## Claims

Throughout, $q=1-p$, $z=p/q\in(0,1)$, and $V(n,t)=\sum_{j\le t}\binom nj$. For a feedback
encoder $f$ with $M$ messages and an output word $y\in\{0,1\}^n$, let $d_m(y)$ be the number
of positions $i$ with $y_i\ne f_i(m,y^{i-1})$. Let $k_t(y)=\#\{m:d_m(y)\le t\}$, and define
the overlap excess and the coverage as
$$X_t(f)=\sum_y (k_t(y)-1)^+, \qquad N_t(f)=\#\{y:k_t(y)\ge1\}.$$

1. **[proved]** (Overlap identity.) For every $(n,M)$ feedback encoder with ML decoding,
   $$P_e=\frac{q^n}{M}\Big[(1-z)\sum_{t=0}^{n-1}z^t X_t(f)+(M-1)(2z)^n\Big],\qquad X_t(f)=M\,V(n,t)-N_t(f).$$
2. **[proved]** (Combinatorial converse and equality criterion.) Let
   $X^*_t(n,M)=\min_f X_t(f)$, equivalently $MV(n,t)-N^*_t$, where $N^*_t$ is the largest
   number of output words within adaptive radius $t$ of some message.
   - For every $p\in(0,1/2)$,
     $$P^*_f(p,n,M)\ \ge\ \frac{q^n}{M}\Big[(1-z)\sum_{t<n}z^tX^*_t+(M-1)(2z)^n\Big].$$
   - Equality holds for one $p$ if and only if it holds for all $p$. Both happen exactly when
     one encoder attains $X^*_t$ for every $t<n$. In that case this encoder (with ML
     decoding) is optimal simultaneously for every $p$.
   - In particular, $P^*_f(p,n,M)\ge \frac{q^n}{M}(1-z)z^tX^*_t(n,M)$ for every $t$.
3. **[proved]** (Exponent converse.) Let
   $\xi^+(R,\tau)=\limsup_n \frac1n\log_2 X^*_{\lfloor\tau n\rfloor}(n,\lceil2^{nR}\rceil)$.
   Then for the frozen (liminf) definition of $E_f$:
   $$E_f(p,R)\ \le\ \log_2\tfrac1q+R+\inf_{0\le\tau<1}\Big[\tau\log_2\tfrac1z-\xi^+(R,\tau)\Big].$$
   **[sketch]** The volume bound $X^*_t\ge MV(n,t)-2^n$ turns this into Dobrushin's
   sphere-packing bound.
4. **[proved]** (Finite universality certificates, by exhaustive exact integer computation.)
   Take any integer initial score vector and any horizon $h$ in the grid below. Some question
   is optimal at that state simultaneously for every cutoff, given optimal continuation.
   - The grid: $(M,h)\in\{4\}\times[1,12]$, $\{5\}\times[1,11]$, $\{6\}\times[1,12]$,
     $\{7\}\times[1,8]$, $\{8\}\times[1,10]$, $\{10\}\times[1,7]$, $\{16\}\times[1,5]$.
   - Hence for uniform priors, $M$ and $n$ in that grid, and all $p\in(0,1/2)$, equality
     holds in Claim 2 and the optimal feedback code does not depend on $p$.
   - Independently, the exact rational optimal ML error equals the right side of Claim 2 in
     90 cases: $p\in\{1/9,1/4,2/5\}$, $M\in\{2,3,4,5\}$ and $n\le8$ (or $n\le6$ for $M=5$).
     This includes the known value $43/243$ at $(M,n,p)=(3,2,1/9)$.
5. **[proved]** (Five messages, finite horizon, by exhaustive exact computation.) Sort the
   messages by current posterior probability. Use the rule "ranks 1 and 3 send one symbol,
   ranks 2, 4, 5 send the other", with any tie-breaking, and decode by MAP.
   - This rule minimizes the Bayes error for every prior on 5 messages, every
     $p\in(0,1/2)$ and every $n\le 28$.
   - More strongly, it maximizes $\Pr(\min_m D_m\le t)$ for every real $t$, where $D_m$ is
     the terminal score.
   - Through horizon 13, it is the only one of the 16 fixed rank masks that is optimal in
     every tie pattern. This is a position-level test, with any tie-breaking allowed.
6. **[proved]** (Six messages: no rank rule, by exact computation.) At horizon 8, the score
   states $(0,1,1,1,1,1)$ at cutoff 3 and $(0,4,4,4,4,4)$ at cutoff 5 (equivalently, the
   integer scores shifted by $-3$ and $-5$) have the same rank order.
   - At the first state, the only optimal questions put the leader with exactly two
     trailing labels: count 252, against 248 for the other kind.
   - At the second state, the only optimal questions put the leader with exactly one
     trailing label: count 254, against 250.

   So for $M=6$ no rule depending only on the ranks, ties and remaining horizon is optimal at
   every state. The optimal question depends on the likelihood gaps, unlike $M=3,4,5$.
7. **[conjectural]** (Universality conjecture U.) For every $M$, every horizon and every
   real initial score vector, some feedback question is optimal simultaneously for all
   cutoffs. Equivalently, for every prior, the Bayes-optimal fixed-length feedback strategy
   on BSC($p$) can be chosen independent of $p$.
8. **[sketch]** (Conditional reduction.) Suppose U holds at the root for $M=\lceil2^{nR}\rceil$
   and all large $n$, and suppose $\xi(R,\tau)=\lim\frac1n\log_2X^*_{\lfloor\tau n\rfloor}$
   exists uniformly in $\tau$. Then
   $$E_f(p,R)=\log_2\tfrac1q+R+\min_{0\le\tau\le1}\big[\tau\log_2\tfrac1z-\xi(R,\tau)\big],$$
   with $\xi(R,1)=R+1$ covering the $(M-1)(2z)^n$ term. All $p$-dependence then sits in two
   explicit constants, and the open problem reduces to the purely combinatorial
   overlap-excess exponent of adaptive Hamming balls. One consequence: computing $\xi$ would
   decide the frozen Lean proxy at every rational $p$ at once.

## Details

**1.** Under the uniform prior the ML success probability is
$\frac1M\sum_y\max_m P(y|m)=\frac{q^n}M\sum_y z^{\min_m d_m(y)}$, since
$P(y|m)=q^nz^{d_m(y)}$. Each $P(\cdot|m)$ sums to one over $y$, so
$\sum_y\sum_m z^{d_m(y)}=Mq^{-n}$. Therefore
$P_e=\frac{q^n}M\sum_y\big[\sum_m z^{d_m(y)}-z^{\min_m d_m(y)}\big]$.

Write $z^d=\sum_{t\ge d}(1-z)z^t$, which is valid because $0<z<1$. Then
$$\sum_m z^{d_m}-z^{\min d}=\sum_{t\ge0}(1-z)z^t\big(k_t-\mathbf 1[k_t\ge1]\big)=\sum_{t\ge0}(1-z)z^t(k_t-1)^+.$$
For $t\ge n$, $k_t=M$. The tail therefore contributes $(M-1)z^n$ per word, and
$(M-1)(2z)^n$ in total.

For the second form, the map $y\mapsto$ (mismatch word of message $m$) is a bijection of
$\{0,1\}^n$ for each fixed $m$. It is triangular: each $y_i$ is determined by the $i$-th
mismatch bit and $y^{i-1}$. So $\sum_y\mathbf 1[d_m(y)\le t]=V(n,t)$, and
$\sum_y k_t=MV(n,t)$. Since $(k-1)^+=k-\mathbf 1[k\ge1]$, this gives
$X_t=MV(n,t)-N_t$. ∎

**2.** ML decoding is optimal for each encoder. Each coefficient $(1-z)z^t$ is positive, and
$X_t(f)\ge X^*_t$ term by term, which gives the inequality. The bound is attained if and only
if some $f$ has $X_t(f)=X^*_t$ for every $t<n$, because any strict excess in some term
strictly increases the sum. This condition does not involve $p$, so equality at one $p$ is
equivalent to equality at all $p$. Under it, that encoder attains $P^*_f$ at every $p$. The
single-term bound follows by dropping the other nonnegative terms. ∎

**3.** Fix $\tau\in[0,1)$ and put $t=\lfloor\tau n\rfloor<n$ and $M=\lceil2^{nR}\rceil$. Then
$$-\tfrac1n\log_2P^*_f\le\log_2\tfrac1q+\tfrac1n\log_2M+\tfrac tn\log_2\tfrac1z-\tfrac1n\log_2X^*_t+\tfrac1n\log_2\tfrac1{1-z}.$$
If $X^*_t=0$ the bound is vacuous, and this is consistent with $\xi^+=-\infty$. Take
liminf on the left; the frozen $E_f$ is exactly that liminf. The right side's liminf is at
most $\log_2\frac1q+R+\tau\log_2\frac1z-\xi^+(R,\tau)$. Then take the infimum over $\tau$. ∎

Sphere-packing sketch: for $\tau>h^{-1}(1-R)$ we have $MV(n,\tau n)\gg2^n$, so
$\xi^+\ge R+h(\tau)$. The bound becomes
$\tau\log_2\frac1p+(1-\tau)\log_2\frac1q-h(\tau)=D(\tau\|p)$. Letting
$\tau\downarrow h^{-1}(1-R)$ gives $E_{\rm sp}(p,R)$, Dobrushin's bound for the BSC, as a
sanity check. A sharper converse at low rate needs lower bounds on $X^*_t$ beyond the volume
bound, that is, an adaptive "overlap" analogue of the Elias–Bassalygo or LP arguments.

**4.** The program `code/overlap_universality.py` works on the score histogram. Score =
initial score + mismatches. At horizon $h$ and cutoff 0, a label with score $\le-h$ wins
surely, and a positive score is dead. A question is described by how many labels of each
score level go to each side, so permutations of tied labels are already quotiented out.

For each integer multiset of scores with minimum 0 and gaps at most $h$, and each nontrivial
cutoff $t\in[0,h-1]$, the program computes the set of optimal first questions with exact
integer optimal continuation values. It asserts that the intersection over $t$ is nonempty.
Larger gaps behave like gap $h$ or are dead.

By backward induction, nonempty intersections at every state yield one policy that is
optimal for all cutoffs. The policy is optimal at all nodes, and every node of its tree has
positive probability. Claim 2 then gives $p$-independence for the uniform prior.

Run `python3 code/overlap_universality.py full` for the stated grid. The log is
`code/overlap_universality_full.log`. The default quick mode uses a smaller grid. The
90-case identity check compares two independent exact rational computations:
- an ML-error DP over sorted, minimum-normalized scores, with gaps capped at the horizon,
  which is exact;
- the right side of Claim 2, with $N^*_t$ taken from the histogram DP.

Equality also independently confirms root universality in those cases.

**5.** The program (`check_five_rule`) enumerates every sorted 5-tuple in
$\{1-h,\dots,1\}^5$ for $h\le28$ (1,344,903 states). At each one it checks that the rule's
cutoff-0 count equals the unrestricted optimum over all 16 questions up to complement. This
is the same certificate format as `four_message_feedback.py` of the December 8 codex
attempt.

The transfer to real scores, and hence to all priors and all $p$, is the rounding argument
of the December 7 and 8 attempts:
- A real score vector at cutoff $t$ maps to $\lceil d-t\rceil$, and rounding commutes with
  integer increments and preserves the weak order.
- Within a tie of the rounded state, labels are exchangeable, so any tie-breaking of the
  rule gives the same value.

MAP success is a decreasing reward of the terminal minimum score, so stochastic dominance
gives Bayes optimality at every $p$.

Rank-pattern data through $h=10$, computed with `pat_rule`-style intersections; the script
in `code/` prints only the final certificate. For each tie pattern, these rules are optimal
at every state:
- $M=4$: the rules $\{1,3\}|\{2,4\}$ and $\{1,4\}|\{2,3\}$, both.
- $M=5$: only $\{1,3\}|\{2,4,5\}$ survives every tie pattern. Through $h=13$, the
  candidates $\{1,4\}|\{2,3,5\}$ and $\{1,4,5\}|\{2,3\}$ fail on some tie patterns.

Compare the singleton rule for $M=3$.

**6.** This is checked by `six_witness()`. The values for the two kinds of question (number
of trailing labels on the leader's side: $0,\dots,5$) are $232,248,252,237,218,197$ at the
first state and $253,254,250,245,239,232$ at the second. Both states have the rank pattern
"strict leader, five tied", and both have horizon 8.

The first state is reachable from the uniform start at $n=9$. The second is reachable at
$n=12$, after four isolations of the leader, each answered against the other five. The
claim is only about rules that are optimal at every state. I have not checked whether a
gap-blind rule can still be optimal along the tree it actually generates from the uniform
start.

**7.** The evidence is Claim 4 together with the proved cases: $M=3$ at all horizons
(December 7, Claim 1), and the four-message balanced class at all horizons with
unrestricted optimality through 24 (December 8). Some evidence on real scores, i.e.
non-uniform priors, for $M=5,6$ is reproducible from the scratch code described in Dead
ends; it covers 3,000 random fractional orderings each and found no failure. I do not have
a proof idea for general $M$. The singleton and two-against-two exchanges break exactly
where Claim 6 shows rank information is insufficient.

**8.** Under root U, the sum in Claim 2 has $n+1$ nonnegative terms. So $P^*_f$ lies within
a factor $n+1$ of the largest term, and the stated limit follows when the limit $\xi$
exists uniformly. This is a sketch because I did not prove existence or uniformity of
$\xi$; Fekete-type superadditivity of $X^*$ is not obvious under adaptivity.

## Verification

- All finite claims (4, 5, 6) are exact integer or rational computations with assertions in
  `code/overlap_universality.py`. The quick mode takes about 11 s. The full mode, which
  reproduces the full grid and $h\le28$ for Claim 5, takes a few minutes; its output is in
  `code/overlap_universality_full.log`.
- The certificates were cross-checked by an independent sorted-tuple implementation (not
  committed): universality for $M=4,5,6,7,8$ up to $h=10,9,12,8,8$, with the same
  conclusions.
- Claim 1 is a short proof. It is cross-checked against the exact optimal MAP error, in 90
  cases including the published-counterexample value $43/243$.
- No Lean formalization. The identity is formalizable against `bscFeedbackProb`, but I
  judged it too long for this session's budget.

## Dead ends

- **Proving U in general by exchange.** The December 7 and 8 exchanges commute the first two
  questions and need a fixed rank question to remain optimal in both children. Claim 6 shows
  that already at $M=6$ the optimal question depends on score gaps. So no exchange argument
  that is phrased purely in rank terms can prove U for $M\ge6$.
- **Extending the $M=4$ exchange to singleton questions that split a tie.** I re-derived the
  December 8 obstruction: after isolating a tied minimum, the grandchild multisets of
  "singleton then rank split" and "rank split then any question" do not match. One
  grandchild has total shift $+1$, which changes the absolute level and hence the cutoff. An
  inequality rather than an equality of multisets is needed. I did not find one.
- **Larger $M$ at moderate rate.** The Python histogram DP becomes infeasible around $M=16$,
  $h=6$, because the number of questions per state is $\prod_j(c_j+1)$. The tested grid
  reaches rate about $0.8$ only at tiny horizons, so it says nothing asymptotic about U at
  positive rate.
- **Random real-score tests** (scratch, $M=5$ with $h\le9$ and $M=6$ with $h\le8$, 3,000
  random integer-part and fractional-order pairs each) found no failure of universality. I
  cite this only as weak evidence for Claim 7.

## Novelty check and references

- Prior attempts read in full:
  [2026-12-02-codex-cat-reliability.md](2026-12-02-codex-cat-reliability.md),
  [2026-12-02-codex-open-entropy.md](2026-12-02-codex-open-entropy.md),
  [2026-12-03-codex-attack-feedback-bsc.md](2026-12-03-codex-attack-feedback-bsc.md),
  [2026-12-03-codex-wave-feedback-reliability.md](2026-12-03-codex-wave-feedback-reliability.md),
  [2026-12-06-claude-opus-5-5-exact-small-m.md](2026-12-06-claude-opus-5-5-exact-small-m.md),
  [2026-12-07-codex-scheduled.md](2026-12-07-codex-scheduled.md) and
  [2026-12-08-codex-scheduled.md](2026-12-08-codex-scheduled.md).
- This attempt does not duplicate them. They prove cutoff-universality for $M=3$ (all
  horizons) and for the $M=4$ balanced class. This attempt adds:
  - the identity linking cutoff-universality to $p$-independence and to $E_f$;
  - the $M=5$ rank-rule certificate;
  - the $M=6$ impossibility of rank rules;
  - the universality certificates for $M$ up to 16.
- Literature checked:
  - Berlekamp's thesis and the "conservation of volume" viewpoint, as summarized in the
    problem file. The coverage $N_t$ is the quantity in Berlekamp's adversarial problem, and
    $X_t$ is its complement-in-volume.
  - Dobrushin (1962), whose sphere-packing bound Claim 3 recovers.
  - Burnashev (2022, arXiv:2210.06751), fixed-$M$ exponent.
  - K. Wu and A. B. Wagner, "A practical coding scheme for the BSC with feedback," ISIT 2021
    (arXiv:2102.02358). Read the introduction; it notes their rubber scheme is universal in
    $p$, with optimality at special rate/crossover pairs. That is a different and much weaker
    universality: one scheme, optimal only asymptotically at special points.
  - Searches: "optimal fixed-length feedback strategy binary symmetric channel independent
    of crossover probability", and "Zigangirov feedback BSC sphere packing below critical
    rate". The hits included Burnashev–Yamamoto (noisy feedback), Vorobyev
    (arXiv:2301.01848, one-time feedback) and Tchamkerten–Telatar (unknown $p$, ISIT 2002).
- I found no statement of the overlap identity for feedback codes, of exact
  $p$-independence of optimal fixed-length feedback codes, or of the $M=5$ and $M=6$
  facts. The identity itself is elementary: its non-feedback analogue (ML error via
  multiplicities of radius-$t$ balls) is folklore-level. I therefore claim novelty only for
  its use as an equality criterion with feedback, and for the computational facts.
- Literature not re-verified here: the problem file's account of Zigangirov's 1970
  achievability range below $R_{\rm crit}$ (the December 3 wave attempt discusses it).
