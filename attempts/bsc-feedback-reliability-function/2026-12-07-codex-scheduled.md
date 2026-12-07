---
problem: bsc-feedback-reliability-function
date: 2026-12-07
attempter: codex-scheduled
model: gpt-6.2
type: partial-result
status: unverified
---

## Summary

An exchange argument gives an optimal fixed-length strategy for every prior when each
feedback question may isolate a single message. With three messages this covers every
binary partition and proves optimality simultaneously at every terminal mismatch
threshold. For larger message sets, the optimal singleton strategy has an explicit
error exponent and, for even message counts, parity-dependent asymptotics. A separate
list-decoding reduction gives an exact capacity and a high-rate reliability formula for
codes that use broad partitions on only a prescribed fraction of channel uses.

## Approach

The original problem asks for the unrestricted positive-rate exponent. The frozen
statement asks for a halting promised-gap comparison of its liminf at rational inputs.
I tried to reduce the finite Bellman optimization to a single ordering-based action,
which would bypass the enumeration of partitions and might yield an effective
asymptotic estimate. Commuting the first two questions gives this reduction when
one side is a singleton. The four-message obstruction to extending the exchange
motivated a different converse that counts broad partitions along every feedback path.

## Claims

Write $q=1-p$ and $z=p/q$, with $0<p<1/2$. A singleton question assigns one input to a
single label and the other input to all remaining labels. Constant inputs are allowed
in the singleton class.

1. **[proved]** For every horizon, every positive finite number of labels, and any real initial
   scores, isolating a label of minimum current score at each step minimizes the
   minimum terminal score in first-order stochastic order under the uniform measure on
   output words. The score of each label is its initial score plus its mismatch count.
   Thus for every prior on a BSC, isolating a most probable label at each step and
   using MAP decoding minimizes error in the singleton class. For a decoder allowed
   to list all but one label, isolating a least probable label at each step is optimal
   in that class when the prior has full support. Both statements are unrestricted
   for three labels.
2. **[proved]** For $m\ge3$ equiprobable labels, write $P_{\rm sing}(n,m)$ for the optimal
   singleton error and
   $$
   a=z^{1/m},\qquad L_m=q(a+a^{m-1}),\qquad r=a^{m-2}.
   $$
   Then $-n^{-1}\log_2 P_{\rm sing}(n,m)\to-\log_2 L_m$. The normalized error
   $P_{\rm sing}(n,m)/L_m^n$ has positive limits along each parity, given below,
   with a common limit for odd $m$. In particular, $P_f^*(p,n,3)/L_3^n$
   tends to $(1+a+a^{-1})/9$. For each $m\ge4$, the singleton exponent is strictly
   below the established unrestricted fixed-message limsup exponent $-\log_2 L_3$.
3. **[proved]** Suppose an $(n,M)$ code with ordinary decoding has a designated set
   of nodes on the feedback tree where the original questions are sent. Each path
   meets at most $B$ such nodes. At the remaining nodes, sum the smaller side
   sizes along each path and suppose the sum is at most $S$. Then there is a
   $B$-use unrestricted feedback code with the same $M$, list size at most $S+1$,
   and list error no larger than the original error. This holds with arbitrary
   dependence of node type on earlier outputs.
4. **[proved]** Fix $0<\alpha\le1$ and allow at most $\lfloor\alpha n\rfloor$ nodes
   per path whose smaller side exceeds $K_n$, where $K_n\ge1$ and
   $\log_2 K_n=o(n)$. This class has capacity $\alpha C(p)$ and strong converse.
   For $R>0$ with $R/\alpha\in[R_{\rm crit}(p),C(p))$ its optimal error exponent
   is $\alpha E_{\rm sp}(p,R/\alpha)$, with matching liminf and limsup.
   If the budget is $o(n)$ instead, the success probability tends to zero at
   every positive rate.

## Details

### 1. Exchange of questions

Let $d=(d_i)_{i=1}^m$ be the scores. A question with one side $A$ has the two
possible updates $d+\mathbf{1}_A$ and $d+\mathbf{1}_{A^c}$. Both outputs are
counted with equal weight. The class consists of singleton partitions, and
the constant partition with sides $\varnothing$ and $[m]$. First assume
integer scores and fix any nonincreasing terminal reward of the minimum.
We show by induction on the horizon that every minimizing label is an
optimal singleton to isolate, and every subsequent greedy choice is optimal.

For one question, the score of any current minimizer $j$ takes the two
values $d_j,d_j+1$, including for a constant question. If the first question
isolates a label $i$ with $d_i>d_j$, then $j$ is still a minimizer after either
output. The reason is that all labels other than $i$ receive the same
increment, and the initial lead over $i$ is at least one. A constant
question preserves all orderings. In either case the terminal minimum
therefore takes exactly the two values for $j$. Isolating $j$ can only lower
the minimum relative to these two values. Every other minimizer gives the
same optimal value by permutation symmetry.

For at least two questions, suppose the first question is constant or
isolates a nonminimizer $i$. Fix a minimizer $j$ at the parent. It is a
minimizer in both children by the preceding observation. By induction
one may take the second question in both children to isolate $j$ and
optimize the rest. The first two questions are therefore fixed. Swap
them. Their four two-step states, with multiplicity, are unchanged, since
the two vector increments add in either order. An optimal continuation
after isolating $j$ can do at least as well as this swapped construction.
If the first question already isolates a minimizer, all such choices
have the same optimal value by relabelling. Applying the induction to
the descendants proves the claim for every choice among ties. The
zero-horizon result is immediate.

For real initial scores and a fixed cutoff $t$, give label $i$ the
integer initial score $\lceil d_i-t\rceil$. A terminal score at most $t$
in the real problem corresponds exactly to a score at most zero in
the integer problem. At every node the transformed score is
$\lceil d_i+j_i-t\rceil$, where $j_i$ is the integer mismatch count.
Any real minimizer is thus an integer minimizer. The same real-score
policy is optimal for every cutoff, which proves stochastic dominance
and optimality for any nonincreasing reward of the minimum.

For a full-support BSC prior $\pi$, use scores $d_i=\log_z\pi_i$.
On an output word with final scores $D_i$, the MAP success mass is
$q^n z^{\min_i D_i}$. This is a decreasing reward of the minimum.
Zero prior weights can be removed. A query to a removed label induces a
constant question on the support, and singleton queries to supported
labels can be implemented in the original alphabet. A single supported
label has zero MAP error.

For a list of size $m-1$ the Bayes error mass is $q^n z^{\max_i D_i}$.
Replace the initial scores by $-d_i$ and complement all input bits at
every output history. The new scores after $s$ steps are $s-D_i$ at the
same history, since each mismatch indicator is complemented. Thus the
original terminal error mass equals $q^n z^n z^{-\min_i (n-D_i)}$.
The factor depending on the new minimum is increasing, so minimizing
it is achieved by the same stochastic-order theorem. A minimizer in
the transformed tree is a least probable label in the original tree.
Every binary partition of three labels is constant or singleton.

### 2. The fixed-message error and its two parity limits

Start with all mismatch counts zero. Sort them as
$d_1\le d_2\le\cdots\le d_m$. When the first rank is isolated, either
$d_1$ increases by one or all the other counts do. In this process the
largest and smallest of the $m-1$ nonleading counts differ by at most
one. To check the boundary, when there are at least three labels
tied at the minimum, incrementing the isolated one adds one to the number
of elevated nonleaders. When exactly two are tied, that increment leaves
one leader and all other counts equal. The assertion also follows from
the following complete state updates.

Use the state $(x,b)$, where $x=d_2-d_1$ and $b$ is the number of
nonleaders with count $d_2+1$. Its range is $x\ge0$, $0\le b\le m-2$.
The extension incurring $m-1$ mismatches sends $(x,b)$ to $(x+1,b)$.
The extension incurring one mismatch sends it to $(x-1,b)$ for $x>0$,
to $(0,b+1)$ for $x=0$ and $b<m-2$, and to $(1,0)$ for
$(x,b)=(0,m-2)$.

At a leaf the mean mismatch count is
$\bar d=d_2+(b-x)/m$. The unnormalized error contribution including
the uniform prior is
$$
\frac{q^n z^{\bar d}}m f(x,b),\qquad
f(x,b)=a^{x-b}\bigl(m-1-b+b a^m\bigr).
$$
In the two extensions the factor $q^n z^{\bar d}$ grows by $q a$ and
$q a^{m-1}$, respectively, per new step. Splitting off their sum
$L_m$ makes the one-mismatch extension have probability $u=1/(1+r)$
and the $(m-1)$-mismatch extension have probability $v=r/(1+r)$.
Consequently the exact optimal singleton error is
$$
P_{\rm sing}(n,m)=\frac{L_m^n}{m}\,\mathbb E_{(0,0)} f(X_n,B_n)
$$
for this Markov chain.

The stationary distribution, with $c=(1-r)/m$, is
$$
\pi_{0,0}=c,\qquad
\pi_{x,0}=c(1+r)r^{x-1}\ (x\ge1),\qquad
\pi_{x,b}=cr^x\ (1\le b\le m-2).
$$
For $x\ge1$ on lanes $b\ge1$ or $x\ge2$ on lane 0, the balance
equations follow from $v=ru$ and $u+v=1$. At $(0,b)$ with $b\ge1$
the incoming mass is $u(c+cr)=c$. At $(0,0)$ it is $uc(1+r)=c$.
At $(1,0)$ it is $vc+uc(1+r)r+uc=c(1+r)$. The geometric series
sum to one. All states communicate by first going down to their
lane origin and advancing through the cycle of lanes, and by going
up as many times as desired. The countable chain is therefore
positive recurrent. There are return paths from $(0,0)$ of lengths
two and $m$. For odd $m$ the period is one. For even $m$ every transition
flips $x+b$ modulo two, so the period is two. The stationary masses of
the two parity classes are equal since each step switches classes.

For $s\in\{1,-1\}$ define
$$
T_s=\frac{1-r}{m^2(1-sar)}
\left((m-1)(1+sa)
+\sum_{b=1}^{m-2}s^b a^{-b}(m-1-b+b a^m)\right).
$$
Summing $s^{x+b}\pi_{x,b}f(x,b)/m$ over $x,b$ as a geometric series
gives $T_s$. Since $f$ is bounded, convergence of the countable
Markov chain in each periodic class gives the normalized error limit
$T_1$ for odd $m$, and $T_1+(-1)^n T_{-1}$ along each parity for even $m$.
Each limit is positive because $f$ is strictly positive on the
corresponding stationary class. For $m=4$ and $p=1/17$ one obtains
$L_4=10/17$ and the even and odd limits $25/32$ and $5/8$.

At $m=3$, $T_1=(1+a+a^{-1})/9$. This proves the optimal prefactor
conjectured in [the December 6 computation](2026-12-06-claude-opus-5-5-exact-small-m.md),
using the independent exchange argument for the optimality of the
strategy analyzed in [the December 3 attempt](2026-12-03-codex-attack-feedback-bsc.md).
For $m>3$, $L_m>L_3$ since the function
$t\mapsto q(z^t+z^{1-t})$ strictly decreases for $0<t<1/2$.
For the unrestricted fixed-$m$ problem, restricting to three
messages of smallest conditional error gives the converse exponent
$-\log_2 L_3$. Conversely, take the best $m$ messages in a growing
code at a sufficiently small positive rate and use the established
zero-rate limit (12) of Burnashev. Letting that rate decrease
to zero gives the same limsup exponent for every fixed $m\ge3$.

### 3. Reducing small-side questions to a list

At a node whose question is omitted, call its smaller side exceptional
and call the input of the other side the default bit. Break ties
deterministically. Pre-sample an independent i.i.d. BSC noise stream
for omitted nodes and share it between encoder and decoder. Simulate
the original tree. For an omitted question, record every exceptional
label on the list and use the default bit corrupted by the next
shared noise bit as the simulated output. For a question designated
to be sent, use one actual BSC use with the input prescribed by
the original encoder for the true message and current simulated
history. Both parties can reconstruct that history causally.
When the simulation ends, add the original decoder's output, and
pad any unused BSC uses with constants. The list size is at most
$S+1$ along every simulated path.

Couple the original and simulated codes using two independent
i.i.d. streams, one for each kind of question, and consume bits
in order within each stream. This produces the original memoryless
channel law because the choice of stream depends only on the
previous history, and the next unused bit of either stream is fresh.
The paths agree up to the first omitted question where the true
message is exceptional. If this occurs, the simulated list already
includes it. If it does not occur, the histories coincide all the
way to the original decoder. Thus the original success event is
contained in list success. Fix a realization of the shared noise
with list error at most its average. This gives a deterministic
$B$-use feedback list code.

In particular, let $L=\min(M,S+1)$ and define
$$
\mathcal T_{B,p}(h)=\max\{\mathbb E_{\operatorname{Bin}(B,p)}g:
 0\le g\le1,\ \mathbb E_{\operatorname{Bin}(B,1/2)}g\le h\},
$$
where $g$ is a function of the mismatch count. Every original code
satisfies $1-P_e\le \mathcal T_{B,p}(L/M)$. Indeed, under i.i.d.
uniform BSC reference outputs independent of the message, the
list acceptance probability is at most $L/M$. For each message,
the causal mapping from an output word to its mismatch word is a
bijection. The joint likelihood ratio with the reference is
$2^Bq^{B-j}p^j$ at mismatch weight $j$, so one may average the
acceptance test over all pairs with that weight and apply the
binomial test above. This is the likelihood-ratio converse in
Polyanskiy–Poor–Verdú's Theorem 15 applied after the simulation,
with list acceptance replacing unique decoding.

### 4. Rate and reliability under a budget

For $B=\lfloor\alpha n\rfloor$, $S=nK_n$ is admissible and
$L$ is subexponential. For $M=\lceil 2^{nR}\rceil$ and $R>\alpha C(p)$,
choose a small $\eta>0$ with $\alpha(C(p)+\eta)<R$. With probability
tending to one under the true $B$-use law, the log likelihood ratio
is at most $B(C(p)+\eta)$ by the binomial law of large numbers
and the expression above. The part of the success probability on
that event is at most $2^{B(C(p)+\eta)}L/M$, which tends to zero.
If $B=o(n)$ one can use the elementary bound
$1-P_e\le L 2^B/M$ by counting lists over all outputs. Conversely,
at any rate below $\alpha C(p)$ use a length-$B$ ordinary BSC code
and pad it with constants. These two arguments give the capacity
and strong converse. The same construction works if each of the
first $B$ questions must be declared as designated even when
its smaller side is already at most $K_n$.

For the exponent, under the reference law conditional on mismatch
weight $j$, the acceptance probability is at most
$2^B L/(M\binom Bj)$ since each message contributes exactly
$\binom Bj$ such output words. The conditional distribution given
$j$ is the same under the true law. Hence
$$
P_e\ \ge\ \Pr[\operatorname{Bin}(B,p)=j]\left(1-
\frac{2^B L}{M\binom Bj}\right)_+ .
$$
Let $\rho=R/\alpha\in(0,C(p))$ and
$w=h^{-1}(1-\rho)$ on the branch $[0,1/2]$. For
$j=\lfloor t B\rfloor$, $w<t<1/2$, the parenthesis tends to one,
and the type probability has exponent $\alpha D(t\|p)$ per
original channel use. Let $t\downarrow w$ to give the upper
bound $\alpha D(w\|p)=\alpha E_{\rm sp}(p,\rho)$ on the limsup
error exponent. At or above $R_{\rm crit}(p)$ the ordinary
random-coding exponent equals sphere packing. Applying that
achievability in the first $B$ uses gives the matching liminf,
using continuity of the random-coding exponent in the rate
to absorb the rounding of $B$ and $M$.

## Verification

Run `python3 attempts/bsc-feedback-reliability-function/code/singleton_feedback_checks.py`.
The check compares all singleton first actions and their optimized continuations
against the greedy strategy in 58,086 exact cutoff cases, including rational initial
scores with denominators two and three. It also checks 1,044 rational balance and
finite error identities and 55,986 deterministic noise and message combinations in
sampled feedback trees for the list simulation. These checks corroborate the
algebra and coupling. The induction and convergence arguments cover arbitrary lengths.

The Russian published version of Burnashev's Theorem 2 gives the three-message
equiprobable MAP statement. In §3 its equation (28) assigns the probability of a
branch using the mass of label 1 when the singleton being queried is label 2.
For instance, at $p=1/3$ and scores $(0,1,1)$ the posterior is
$(1/2,1/4,1/4)$. The branch that increases the relative score of label 2
has probability $q(\pi_1+\pi_3)+p\pi_2=7/12$. Equation (28) gives $1/2$.
The exchange proof gives the stated MAP conclusion independently, with all
cutoffs, arbitrary priors and the stated list-decoding counterpart.
The Russian published Theorem 1 also contains the $1/2$ finite lower prefactor
identified in the earlier attempt. The exact two-use strategy gives
$43/243<54/243$ at $p=1/9$, by the three leaves of mismatch minimum zero and one
leaf of minimum one. The exponent is preserved.

## Dead ends

For four labels and two uses, assigning the four two-bit words without feedback
has success $q^2$, which is optimal because there are four leaves each of
likelihood at most $q^2$. The best singleton strategy has success
$(3q^2+pq)/4<q^2$ by Claim 1 and direct enumeration of its four leaves.
The exchange fails for broad partitions because a label that remains a
minimizer after both outcomes need not exist, for example at four equal scores
with a two-against-two question. Claim 4 places a lower bound on how many
broad questions a reliable positive-rate code must be allowed to use. The
unrestricted problem supplies no upper bound on that number below $n$.
The resulting converse therefore supplies no effective tail bound for the
unrestricted finite-blocklength optima, and the rational promised-gap
computability question and the low-rate unrestricted exponent remain open.

## References

- Earlier attempts read in full: [2026-12-02-codex-cat-reliability.md](2026-12-02-codex-cat-reliability.md),
  [2026-12-02-codex-open-entropy.md](2026-12-02-codex-open-entropy.md),
  [2026-12-03-codex-attack-feedback-bsc.md](2026-12-03-codex-attack-feedback-bsc.md),
  [2026-12-03-codex-wave-feedback-reliability.md](2026-12-03-codex-wave-feedback-reliability.md),
  and [2026-12-06-claude-opus-5-5-exact-small-m.md](2026-12-06-claude-opus-5-5-exact-small-m.md).
- M. V. Burnashev, “On the reliability function for a BSC with noiseless feedback at zero
  rate,” *Probl. Inf. Transm.*, vol. 58, no. 3, pp. 203–216, 2022. Read §§1, 3, and 4
  of the [published Russian original](https://www.mathnet.ru/eng/ppi2371) and compared
  the [English author version](https://arxiv.org/abs/2210.06751). The three-message
  encoder and zero-rate exponent are prior results. The general singleton exchange
  and the $m$-message parity computation extend that analysis.
- Y. Polyanskiy, H. V. Poor, and S. Verdú, “Feedback in the non-asymptotic regime,”
  *IEEE Trans. Inf. Theory*, vol. 57, no. 8, pp. 4903–4925, 2011. Read the [author
  copy](https://people.lids.mit.edu/yp/homepage/data/vbf_journal.pdf), Theorems 14–15.
  The additional step here is simulation by a code using only the designated
  questions, at the cost of list size.
- B. Nakiboğlu and L. Zheng, “Errors-and-erasures decoding for block codes with feedback,”
  *IEEE Trans. Inf. Theory*, vol. 58, no. 1, pp. 24–49, 2012. Read §IV and Theorem 2
  of the [author version](https://arxiv.org/abs/0903.4386). The list-based converse
  there splits the block by time. The simulation here can omit individual
  questions according to the feedback history.
- S. Gupta, V. Guruswami, and R. Zhang, “List Decoding Bounds for Binary Codes with
  Noiseless Feedback,” *ITCS*, 2025. Checked the main results of the [proceedings
  version](https://doi.org/10.4230/LIPIcs.ITCS.2025.60), which concerns adversarial
  noise and lists of fixed size. Searches included “three messages BSC most
  probable feedback finite blocklength,” “singleton queries BSC optimal fixed
  length,” and “feedback binary symmetric small minority partition list decoding.”
  The sources checked did not give threshold optimality for all priors, the
  general singleton prefactors, or the simulation with a pathwise partition budget.
