---
problem: bsc-feedback-reliability-function
date: 2026-12-08
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

For four messages on a binary symmetric channel with noiseless feedback, the rule
that pairs the most likely and least likely messages is optimal among encoders
restricted to two messages per input symbol. Its error under a uniform prior has
an explicit asymptotic prefactor, exactly three times the optimal three-message
prefactor. An exact integer dynamic program additionally certifies unrestricted
optimality through 24 uses for every prior and crossover.

## Approach

The positive-rate reliability question requires estimates that apply to
exponentially many messages and to all large blocklengths. I tried to extend
the singleton exchange from [the December 7 attempt](2026-12-07-codex-scheduled.md)
to all binary partitions, using the four-message case as the first test.
Two-against-two questions admit an exchange. A separate analysis of the
four-message rule uses a change of measure for each three-element subset of
the message labels.

## Claims

Let $0<p<1/2$, $q=1-p$, $a=(p/q)^{1/3}$ and $L=q(a+a^2)$.
The rank order runs from highest likelihood to lowest likelihood. The rule
uses the split $\{1,4\}\mid\{2,3\}$ in that current order, with deterministic
tie-breaking, and decodes by MAP.

1. **[proved]** At every horizon and for every prior on four messages, the
   rule minimizes Bayes error over all feedback encoders that use only
   two-against-two questions or constant inputs. More strongly, with
   arbitrary real initial scores, the rule minimizes the terminal minimum
   score in first-order stochastic order under uniform output words.
2. **[proved]** Under the uniform four-message prior, the error of this rule,
   and hence the best error in the class of Claim 1, is
   $$
   P_{\rm bal}(p,n,4)=L^n\left(\frac{1+a+a^{-1}}3+O_p(e^{-c_p n})\right)
   $$
   for some $c_p>0$. In particular, the unrestricted optimum has a liminf
   and limsup error exponent both equal to $-\log_2 L$ at four messages.
   Its normalized error has liminf at least $(1+a+a^{-1})/9$ and limsup
   at most $(1+a+a^{-1})/3$.
3. **[proved]** The exact finite computation in the verification section
   certifies stochastic optimality among all binary feedback questions
   through 24 uses, including all real initial scores. By Claim 1's
   score representation this gives optimality for all priors and
   $p\in(0,1/2)$ over those horizons.
4. **[conjectural]** The rank rule attains the unrestricted optimum for
   four messages at every horizon.

## Details

### 1. Exchange for two-against-two questions

A score increases by one on a mismatch. If a question partitions the labels
into $S$ and $S^c$, the two successors are $d+\mathbf1_S$ and
$d+\mathbf1_{S^c}$. We first work with integer scores and maximize any nonincreasing
terminal reward of the minimum. At a given state call a split of type
$\{1,4\}\mid\{2,3\}$ any two-against-two split with a minimum and a maximum
together on one side, using distinct labels for those two ranks. All such
splits give the same unordered pair of sorted successor states.

With one question, let $m$ be the current minimum score. The two terminal
minima are each at least $m$, and at least one equals $m$. They both equal
$m$ exactly when the question separates some two minimum-score labels.
Otherwise they are $m$ and $m+1$. The rank rule separates minimal labels
whenever the minimum has multiplicity at least two.

For the induction, sort the labels by their scores at the parent. Suppose
the first split $S$ is constant or is a two-against-two split that is not
already of the required type. Then the first-ranked label remains a minimizer
and the fourth-ranked label remains a maximizer at both children. For the
constant question this is immediate. For $\{1,2\}\mid\{3,4\}$, if a minimum
lies in the opposite group from label 1, the group of label 4 contains both
a minimum and a maximum. The analogous argument applies if a maximum lies
in the opposite group from label 4. These are excluded by the assumption on
$S$. Other labels with a different score start at an integer gap of at least
one from the extreme, so one update cannot strictly overtake it. For
$\{1,3\}\mid\{2,4\}$, a tie at the minimum would give $d_1=d_2$ and place
a minimum with label 4. A tie at the maximum would give $d_3=d_4$ and
place a maximum with label 1. Thus both extremes in this case are unique
at the parent and retain their ranks weakly after either update.

By induction, after either first output the second question may therefore
be the same fixed split $A=\{1,4\}\mid\{2,3\}$ using the parent labels.
Swap the first two questions. The four two-step states, with multiplicity,
are unchanged since their score increments add in either order. Attach
the original optimal continuations to those states. This proves that
starting with $A$ is optimal. If the initial split is already of the
required type, permutation symmetry gives the same result for all choices
of extremes. The induction applies to every nonincreasing reward and in
particular to all cutoffs.

For real scores and a cutoff $t$, replace each initial score $d_i$ by
$\lceil d_i-t\rceil$ and use cutoff zero. Rounding commutes with integer
score increments and preserves the weak order, so the original rank
choices are valid after rounding. This gives stochastic optimality for
the same real-score policy at every cutoff.

For prior $\pi$ of full support use scores $d_i=\log_{p/q}\pi_i$.
The MAP success mass at a leaf is $q^n (p/q)^{\min_i D_i}$, where $D_i$
are the final scores. Its sum is maximized by the stochastic comparison.
If some prior weights vanish, replace their scores by finite scores larger
than every supported score by more than the horizon. They stay behind all
supported labels, and no such artificial weight ever becomes the largest
weight of a leaf. Use the prescribed fixed tie ordering for those labels
by ordering the replacement scores accordingly.

### 2. Error prefactor within the balanced class

Write $d_i(y^t)$ for the labeled mismatch counts along an output
prefix and $w_i(y^t)=q^t(p/q)^{d_i(y^t)}/4$. For each triple $T$ of
labels set
$$
G_T(y^t)=\left(\prod_{i\in T}w_i(y^t)\right)^{1/3}.
$$
At every node the two output branches increment one and two of the triple
scores, respectively. Their factors in $G_T$ are $qa$ and $qa^2$. Thus
$G_T(y^t)/(G_T(\varnothing)L^t)$ defines consistent prefix probabilities
under a probability law $Q_T$. Let $o$ be the label outside $T$. Its score
increases on the one-mismatch branch of $T$, since this branch increases
the scores of exactly two labels out of four. Under $Q_T$, this branch
has conditional probability $u=1/(1+a)$ at every step. The other branch
has probability $v=a/(1+a)$. These branch choices are independent over time.

We give an exponential bound on the event that $o$ has failed to fall
strictly behind all the labels in $T$. For $j\in T$ let $N_j(t)$ count
the first $t$ questions where $j$ and $o$ receive opposite inputs, and
let $\Delta_j(t)=d_o(y^t)-d_j(y^t)$. When separated, their score
difference moves by $+1$ with probability $u$ and by $-1$ with probability
$v$. Otherwise it stays fixed. Let $\gamma=(u-v)/2$ and choose $\theta>0$
small enough that
$$
\lambda=e^{\theta\gamma}(u e^{-\theta}+v e^\theta)<1.
$$
The process $\exp(-\theta\Delta_j(t))/(u e^{-\theta}+v e^\theta)^{N_j(t)}$
is a mean-one nonnegative martingale. The choice of partition is made
before the branch outcome, so this follows by conditional expectation
at each step. Markov's inequality gives, for every $s\ge0$,
$$
Q_T(N_j(t)\ge s,\ \Delta_j(t)<\gamma N_j(t))\le \lambda^s. \tag{1}
$$

Fix $\delta=\gamma/8$. Except with probability at most
$3(n+1)\lambda^{n/4}$, all pairs at all integer times
$t\in[\lceil n/2\rceil,n]$ with $N_j(t)\ge n/4$ satisfy
$\Delta_j(t)\ge\gamma N_j(t)$. On that event suppose some $N_j(n)<\delta n$.
At each such time $t$, each of the other two labels $\ell$ satisfies
$N_\ell(t)\ge t-N_j(t)\ge n/4$, since the outsider is paired with at most
one other label per step. Their scores are below $d_o(y^t)$ by at least
$\gamma n/4$, whereas $|d_o(y^t)-d_j(y^t)|\le N_j(n)<\delta n$.
Thus $o$ and $j$ are the two worst-ranked labels throughout that interval.
The rank rule separates those two labels at each of the ensuing
$\lfloor n/2\rfloor$ steps, contradicting $N_j(n)<\delta n$ for
$n\ge2$. Apply (1) again at $t=n$ with $s=\delta n$. We obtain, with
constants depending only on $p$,
$$
Q_T\bigl(\min_{j\in T}\Delta_j(n)<\gamma\delta n\bigr)
\le 3(n+1)\lambda^{n/4}+3\lambda^{\delta n}=O_p(e^{-c n}). \tag{2}
$$
In particular, with exponentially high probability in $K$, the outsider
is strictly last at every time from $K$ onwards, by a union bound.

To control leaf rewards, write the sorted scores as $d_{(1)}\le\cdots\le
d_{(4)}$. The middle gap satisfies $d_{(3)}-d_{(2)}\le1$ at all nodes.
For the branch increasing the two outer scores, the fourth score stays
a maximum. Of the other three updated scores, the gap between the
largest two is at most the old middle gap, except if $d_{(1)}+1>d_{(3)}$,
which forces $d_{(1)}=d_{(2)}=d_{(3)}$ and gives gap one. Reflecting
and negating the scores gives the same bound for the branch increasing
the middle scores. All initial scores are zero. Let $T_*(y^n)$ be the
top triple under the prescribed tie rule. The total MAP error divided by
$L^n$ is exactly
$$
\sum_{|T|=3}\frac14\,
 \mathbb E_{Q_T}\!\left[
 \mathbf1_{\{T=T_*\}}\,\frac{w_{(2)}+w_{(3)}+w_{(4)}}{G_T}\right].
 \tag{3}
$$
On $T=T_*$ each of the three summands in the numerator is at most
$w_{(2)}$, and $w_{(2)}/G_T
=a^{(d_{(2)}-d_{(1)})-(d_{(3)}-d_{(2)})}\le a^{-1}$.
Equation (2) also implies that $w_{(4)}/G_T\le (p/q)^{\gamma\delta n}$
except on an event of exponentially small probability.

Once the outsider is strictly last, the encoder on $T$ isolates its
most likely member at each step for as long as the outsider stays last.
For the triple-only process the two nonleader scores differ by at most
one. Write $x\ge0$ for the gap between the first two scores and
$b\in\{0,1\}$ for the gap between the second and third. The reward
$(w_{(2)}+w_{(3)})/G_T$ is $f(x,b)=a^x(a^{-b}+a^{2b})$.
The $v$-move always increases $x$ by one. The $u$-move decreases positive
$x$ by one and takes $(0,0)$ to $(0,1)$ and $(0,1)$ to $(1,0)$.
The invariant law is
$$
\pi(0,0)=(1-a)/3,\qquad
\pi(x,0)=(1-a)(1+a)a^{x-1}/3\ (x\ge1),\qquad
\pi(x,1)=(1-a)a^x/3\ (x\ge0).
$$
The balance equations use $v=au$ and the two boundary transitions.
Geometric summation gives $\pi(f)=(1+a+a^{-1})/3$.
The chain is irreducible with returns in two and three steps.

For the error term, couple at time $K=\lfloor\varepsilon n\rfloor$
to this triple-only chain driven by the same subsequent branch coins.
Start from the actual triple when the outsider is last and from $(0,0)$
otherwise. In the former case $b\le1$ and $x\le K$. The coupling can fail
by time $n$ only if the outsider is not strictly last at some time
from $K$ to $n$, which has exponentially small probability by (2).
The triple chain from $(0,0)$ has exponential convergence of its bounded
reward by the return-time argument in
[the December 3 attempt](2026-12-03-codex-attack-feedback-bsc.md),
Section 2. For uniformity over starts with $x\le K$, first hit the
origin of the starting lane. The positive-lane walk has downward
probability $u>v$, so a Chernoff bound for its increments gives
$\Pr(H_x>t)\le e^{s x}(u e^{-s}+v e^s)^t$ for small $s>0$.
The extra time to hit $(0,0)$ from $(0,1)$ has an exponential moment:
it is a geometric number of lane-one excursions followed by the
walk down from $(1,0)$. The excursion lengths have exponential
moments by the preceding Chernoff bound, and one can choose the
moment parameter small enough that the product of the repeat
probability $v$ and the one-excursion moment is below one.
Taking that parameter smaller if necessary gives an exponential
moment for the total hitting time bounded by $C e^{s x}$. Choose
$\varepsilon>0$ small enough that the probability of failing to
hit $(0,0)$ in the first half of the $n-K$ steps is exponentially
small for $x\le K$. On its complement, the remaining time is at
least $(n-K)/2$ and the strong Markov property gives the stated
exponential convergence. All rewards used in (3) are bounded
uniformly in $n$, so (2), the coupling, and the negligible fourth
weight give Claim 2 by summing the four terms.

For the unrestricted lower bound, retain the three messages with smallest
conditional error and reassign any discarded decoder output to a retained
label. Their uniform average error is at most the original average, so
$P_f^*(p,n,4)\ge P_f^*(p,n,3)$. Combine the asymptotic for the three-message
optimum proved in [the December 7 attempt](2026-12-07-codex-scheduled.md)
with $P_f^*(p,n,4)\le P_{\rm bal}(p,n,4)$.

### 3. Exact finite certificate for unrestricted questions

For cutoff zero and horizon $r$, any score below $1-r$ guarantees success
if it occurs, and if all scores are positive, success is impossible.
Otherwise replace all positive scores by one. This preserves the cutoff
for every continuation. The rank rule in the original state is also a
rank-rule choice after clipping, and different tie choices induce the
same sorted successor states. Thus only sorted quadruples with entries
in $\{1-r,\ldots,1\}$ require testing. The backward recursion counts
covered leaves with all eight partitions up to complement, and compares
with counting covered leaves using the fixed rank split. Its base cases
are those above, including horizon zero. The rounding argument in Claim 1
then applies to every real initial score vector and cutoff.

## Verification

Run `python3 attempts/bsc-feedback-reliability-function/code/four_message_feedback.py`.
The script checks 106 nontrivial balanced exchanges, 118,754 integer
cutoff comparisons through 24 uses, and 24 exact tilted transition
identities. It also accumulates the leaf error mass with integers
through 108 uses at $p=1/9$ and $p=8/35$, corresponding to $a=1/2$
and $a=2/3$. Decimal displays of the normalized error are illustrative.
The asymptotic limit and exponential remainder follow from the proof,
and the finite cutoff computation certifies optimality only through
its stated horizons.

## Dead ends

The first-two-question exchange does not cover singleton actions that split
a tie. For example, from scores $(0,0,3,6)$, isolate the first label and
then make the optimal balanced rank split in each child. There is no single
fixed rank split valid at the parent and at both children, since different
initial minima lead after the two outputs and the maximum stays unique.
A later decision that depends on the first output cannot be commuted as in
Claim 1. The finite certificate leaves unrestricted optimality for general
horizons open. The four-message analysis also gives no effective estimate
of the tail when the number of messages grows exponentially. The
positive-rate reliability function and the promised-gap Lean statement
remain open.

## Novelty check and references

- Earlier attempts read: [2026-12-02-codex-cat-reliability.md](2026-12-02-codex-cat-reliability.md),
  [2026-12-02-codex-open-entropy.md](2026-12-02-codex-open-entropy.md),
  [2026-12-03-codex-attack-feedback-bsc.md](2026-12-03-codex-attack-feedback-bsc.md),
  [2026-12-03-codex-wave-feedback-reliability.md](2026-12-03-codex-wave-feedback-reliability.md),
  [2026-12-06-claude-opus-5-5-exact-small-m.md](2026-12-06-claude-opus-5-5-exact-small-m.md),
  and [2026-12-07-codex-scheduled.md](2026-12-07-codex-scheduled.md).
  The December 6 computation observed an optimum four-message ratio near
  1.18 at $p=0.1$ and proposed a factor of three relative to the
  three-message prefactor. The balanced optimum here has exactly that
  factor in the limit, giving an unrestricted asymptotic upper bound.
- M. V. Burnashev, *Probl. Inf. Transm.*, 58(3):203–216, 2022.
  Checked Theorems 1–2 and the three-message strategy in the
  [published Russian original](https://www.mathnet.ru/eng/ppi2371) and
  [English author version](https://arxiv.org/html/2210.06751v1). Equation (5)
  already identifies the fixed-message limsup exponents. The theorem here
  specifies a four-message prefactor in the stated class.
- K. Sh. Zigangirov, *Probl. Inf. Transm.*, 6(2):159–163, 1970.
  Checked the [published Russian original](https://www.mathnet.ru/eng/ppi1740),
  Section 1, on splitting messages using their likelihood masses.
  B. Nakiboğlu and L. Zheng give the generalized partition by greedy
  likelihood-mass assignment in [*Upper Bounds to Error Probability
  with Feedback*](https://users.metu.edu.tr/bnakib/aux/c/Upper_bounds_to_error_probability_with_feedback_improved.pdf),
  ISIT 2009, Section IV. When the highest likelihood dominates, that
  assignment can isolate the leader. The rank rule here always uses
  a two-against-two split. These works already give the exponent at
  zero rate.
- Burnashev's [May 2026 preprint](https://arxiv.org/abs/2605.19991) studies
  the error exponent of random fixed codebooks with exponentially many
  messages. Its coding model gives no adaptive four-message comparison.
- Searches included “BSC feedback four messages error noiseless
  Burnashev Zigangirov Berlekamp asymptotic exact four messages
  prefactor” and “four objects Ulam game lies four items optimal
  strategy extremes paired questions.” Chen, Lin and Moser's
  [four-codeword analysis](https://moser-isi.ethz.ch/docs/papers/chen-lin-smos-2013-1.pdf)
  treats fixed codewords. The sources checked did not give the balanced
  exchange theorem, the four-message prefactor for this feedback rule,
  or unrestricted stochastic optimality through the certified horizons.
