---
problem: insertion-deletion-channel
date: 2026-12-08
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

For every finite blocklength $n\ge2$, Gallager's maximized block mutual
information violates the conjectured Jensen inequality on sufficiently
short chords from the noiseless vertex along any ray with both edit types.
One deletion and one random-pair replacement can corrupt an output of the
original length. Their contribution gives an exact logarithmic term in the
finite-block expansion. When both edit probabilities scale as $1/n$, the
limiting Jensen gap is expressed by the entropy of a difference of
independent Poisson counts. It has a negative and a positive regime along
every mixed-edit ray. Removing the block boundaries recovers the true
capacity's low-noise coefficient and gives the opposite Jensen sign in
the negative-gap regime.

## Approach

I tested joint convexity of the finite-block upper bounds that define
capacity by an infimum. I separated output lengths to isolate edits with
zero net length change. Then I analyzed growing blocks with bounded expected
edit counts. Sparse edits can be parsed into local ambiguity windows given
the input and output. An input entropy bound transfers the average window
statistics to fair inputs, including for block-capacity optimizers.

## Claims

Let $J_n(p_d,p_i)=\max_P I_P(X^n;Y)$ for the exact Gallager channel in
`idsProb`. All entropies and logarithms are in bits. Let $c_n$ be
$\mathbb E\log_2 M$ for a single deletion at a uniform position of a fair
$n$-bit word, where $M$ counts compatible edit locations. Set
$c=\sum_{m\ge1}m2^{-(m+1)}\log_2 m$.

1. **[proved]** For fixed $n\ge2$ and fixed $d,i\ge0$, as $t\downarrow0$,
   $$
   J_n(td,ti)=n-tn(d+i)(1+\log_2 n-c_n)
        -2di B_n\,t^2\log_2(1/t)+O(t^2),
     \qquad B_n=n^2-2n+2-2^{1-n}.
   $$
   For endpoints $t(d,i)$ and $t(d',i')$ and weight $0<\lambda<1$,
   the Jensen gap (weighted endpoint values minus the mixture value) is
   $-2B_n\lambda(1-\lambda)(d-d')(i-i')t^2\log_2(1/t)+O(t^2)$.
   In particular, any mixed-edit ray gives violations with one endpoint
   at the noiseless vertex for all sufficiently small $t>0$. The same
   sign holds for pairs of rays with both coordinates ordered strictly
   in the same direction, even with two interior endpoints.
2. **[proved]** Uniformly for $(\alpha,\beta)$ in compact subsets of the
   nonnegative quadrant, as $n\to\infty$,
   $$
   J_n(\alpha/n,\beta/n)
     =n-(\alpha+\beta)\log_2 n + F(\alpha,\beta)+o(1),
   $$
   where, with $0\log_2 0=0$,
   $$
   F(\alpha,\beta)=
      H(N_I-N_D)+\alpha\log_2\alpha+\beta\log_2\beta
          -(\alpha+\beta)(1+\log_2 e-c),
      \qquad N_D\sim\operatorname{Pois}(\alpha),\quad
             N_I\sim\operatorname{Pois}(\beta)
   $$
   and the two counts are independent. Fair i.i.d. input achieves the
   same expansion to an additive $o(1)$ bits per block.
3. **[proved]** For fixed $d,i>0$ and $0<\lambda<1$, the Jensen gap of
   $J_n$ on the chord from $(0,0)$ to $(rd/n,ri/n)$ converges to
   $G(r)=\lambda F(rd,ri)-F(\lambda rd,\lambda ri)$. As $r\downarrow0$,
   $$
   G(r)=-2di\lambda(1-\lambda)r^2\log_2(1/r)+O(r^2).
   $$
   As $r\to\infty$, $G(r)=\lambda r(d+i)\log_2(1/\lambda)+O(\log r)$.
   Thus any sufficiently small fixed $r>0$ gives violations for all
   sufficiently large $n$, and any sufficiently large fixed $r$ gives the
   conjectured sign for all sufficiently large $n$.

4. **[proved]** Uniformly as $a=p_d+p_i\downarrow0$,
   $$
   C_{\rm IDS}(p_d,p_i)
        =1-H(p_d,1-a,p_i)+(c-1)a+o(a).
   $$
   Consequently for $(p_d,p_i)=(\alpha/n,\beta/n)$ the excess
   $J_n(p_d,p_i)-n C_{\rm IDS}(p_d,p_i)$ converges to $H(N_I-N_D)$,
   locally uniformly in $(\alpha,\beta)$. On the chords in Claim 3,
   the limiting gap of $nC_{\rm IDS}$ is
   $\lambda r(d+i)\log_2(1/\lambda)>0$ for every fixed $r>0$.
   The same first-order expansion gives strict Jensen along each
   fixed pair of distinct rays at sufficiently small positive scale.

## Details

### Claim 1. Fixed blocklength

Write $U$ for the uniform input law. In either single-edit channel, a
fixed actual location $j$ has a contiguous set of compatible locations.
Under $U$ the numbers of compatible positions extending left and right
have the laws of independent geometric tails truncated at $j-1$ and
$n-j$, respectively. For deletion, compatibility to distance $r$ to
the left and $s$ to the right requires a constant run across the
$r+s+1$ positions and has probability $2^{-(r+s)}$. For replacement
with a fair pair $(B_1,B_2)$, moving right by $s>0$ requires $B_1=X_j$,
and if $s\ge2$ requires $B_2=X_{j+1}=\cdots=X_{j+s-1}$. Moving left by
$r>0$ requires $B_2=X_j$, and if $r\ge2$ requires
$B_1=X_{j-1}=\cdots=X_{j-r+1}$. The combined conditions have the same
probability $2^{-(r+s)}$. Thus $c_n$ applies to both edits. Extending a
fair word to a two-sided fair sequence gives
$M\le 1+G_L+G_R$ with independent geometric tails
$\Pr(G_L\ge k)=\Pr(G_R\ge k)=2^{-k}$. Away from the boundaries the
truncation vanishes in the limit, giving $c_n\to c$ by dominated
convergence and averaging the uniform location.

Let $D_n(P)$ and $R_n(P)$ be the mutual informations with exactly one
deletion or one replacement at a uniform hidden location. Conditional on
$X,Y$, the compatible locations are equiprobable: each location yields a
specified compatible output with probability $1$ for deletion or $1/4$
for replacement. Under $U$ the output in each experiment is fair at its
fixed length. Counting the entropy of the location and, for replacement,
the two fair bits gives
$$D_n(U)=R_n(U)=n-1-\log_2 n+c_n.$$

Let $L=|Y|$ under the iid edit law. It is independent of $X$, and
$I(X;Y)$ is the average of the mutual informations conditioned on $L$.
For $L=n-1$ and $L=n+1$, the probabilities are $ntd+O(t^2)$ and
$nti+O(t^2)$. Whenever a layer has a nonzero linear coefficient, its
conditional channel differs from the corresponding single-edit channel
by $O(t^2)$ in total variation, uniformly over input words: other events
in the layer require at least three edits. Finite-alphabet entropy
continuity changes its contribution by $O(t^3\log(1/t))$ beyond its
probability factor. A layer with zero linear coefficient contributes
$O(t^2)$ or less, as do the layers with $|L-n|\ge2$.

For $L=n$ the row at $x$ is the point mass at $x$ plus an $O(t^2)$
perturbation. The conditional off-diagonal probability to $y$ has
leading term $t^2di$ times the sum over distinct ordered positions of a
deletion and a replacement of the probability that their output is $y$.
The $O(t^3)$ probability remainder and the finite output alphabet imply
that the conditional row entropy at $x$ is
$2di\,b(x)t^2\log_2(1/t)+O(t^2)$, with $b(x)$ the sum over those
ordered pairs of the probabilities of changing $x$. This follows
termwise from $-z\log_2 z$ for $z=At^2+O(t^3)$, including $A=0$.
For $P$ in a neighborhood of $U$ with each mass at least $2^{-n-1}$,
the output entropy conditional on $L=n$ is $H(P)+O(t^2)$ by bounded
derivatives there. Since $\Pr(L=n)=1-nt(d+i)+O(t^2)$, the expansion is
$$
I_P=H(P)+tn\bigl[dD_n(P)+iR_n(P)-(d+i)H(P)\bigr]
       -2di\,\mathbb E_P b(X)t^2\log_2(1/t)+O(t^2).
$$
The remainders are uniform over that neighborhood.

An optimizer exists by continuity and compactness. The value at $U$
tends to $n$, and $I_P\le H(P)$, so all optimizers tend to $U$.
The bracket is Lipschitz in $P$ near $U$. For either single-edit channel,
every output in its reachable support then has probability bounded
below, and its conditional entropy is linear in $P$.
Also $\mathbb E_P b(X)$ is linear in $P$. By Pinsker,
$H(P)\le n-\|P-U\|_1^2/(2\ln2)$. Consequently the gain over the
expansion evaluated at $U$ is bounded from above by the maximum of
$-z^2/(2\ln2)+O(t)z+O(t^2)$ over $z=\|P-U\|_1\ge0$, which is
$O(t^2)$. This proves the optimized expansion once $\mathbb E_U b(X)$
is evaluated.

For distinct positions at distance $r$, suppose the deletion is earlier
than the replacement. The $r$ input bits from the deletion through the
position just before the replacement must agree for the two edits to
leave the word unchanged. The independent pair must also match two
specified bits. The probability is $2^{-(r-1)}/4=2^{-(r+1)}$. Reversal
handles the other order. Therefore
$$
\mathbb E_U b(X)
=n(n-1)-2\sum_{r=1}^{n-1}(n-r)2^{-(r+1)}
=n^2-2n+2-2^{1-n}=B_n.
$$
The asserted sign follows by canceling affine terms.

### Claim 2. An expected bounded number of edits

Set $a=(\alpha+\beta)/n$, let $E$ be the vector of edit types, and
write $K$ for the number of edits. The identity
$$
I_P(X;Y)\le H(L)+n(1-H(p_d,1-a,p_i)-a)+H_P(E\mid X,Y)
\tag{1}
$$
is an equality for $U$. Indeed $H(Y)\le H(L)+\mathbb E L$ with
equality for $U$, and given $X,E,Y$ the fair replacement pairs are
determined. Thus $H(Y\mid X)=nH(p_d,1-a,p_i)+2np_i-H(E\mid X,Y)$.
An optimizer satisfies $D=n-H(P)=O(\log n)$ uniformly on compact
parameter sets, since $I_U\ge n(1-H(p_d,1-a,p_i)-a)$ and
$I_P\le H(P)$.

**Lower bound at the fair input.** Partition into consecutive blocks of
length $m=\lfloor\sqrt n\rfloor$ and a remainder. Condition further on
the block outputs and the edit counts by type in each block. At $U$ the
block experiments are independent, so the conditional edit entropies
add. A single-edit block contributes $c_m$ in expectation conditional
on either type, and the other blocks contribute nonnegative entropy.
It follows that $H_U(E\mid X,Y)\ge\lfloor n/m\rfloor ma(1-a)^{m-1}c_m
=(\alpha+\beta)c-o(1)$.

**Upper bound for every $P$ with $D=O(\log n)$.** Let
$W=\lceil8\log_2 n\rceil$. Call a realization good if all edits lie
at least $4W$ positions from the block ends and their pairwise
distances exceed $8W$. Require also, for each edit at $j$, that the substring on
$[j+2,j+W-1]$ is nonconstant and the substring on $[j+W,j+2W+2]$
does not have period two (period dividing two is forbidden). Here
indices start at $1$. Only sufficiently large $n$ is needed.

For the first two conditions, a union bound over the $O(W)$ edge
positions and $O(nW)$ nearby pairs gives failure probability
$O(Wa+nWa^2)$. For the substring conditions, take all interior windows
$A_j=[j-W,j+2W+2]$ of length $m_0=3W+3$. The sum of their entropy
deficits $D_j$ satisfies $\sum_j D_j\le m_0D$: partition the starts
into residue classes modulo $m_0$ and use subadditivity on disjoint
windows. The average total variation distance from the fair window
law is $O(\sqrt{m_0D/n})$ by Pinsker and Cauchy–Schwarz. Under the
fair window law either forbidden substring has probability at most
$2^{3-W}$, and the edit indicator is independent of the input.
Therefore the bad event has probability
$$
\varepsilon=O(Wa+nWa^2)+O\bigl(na(2^{3-W}+\sqrt{m_0D/n})\bigr)
    =O(\log n/\sqrt n).
$$
The cost of conditioning on the good-event flag is at most
$h_2(\varepsilon)$. On the bad event, describe $K$, then the list of
$K$ positions and types, to bound its weighted conditional entropy by
$\varepsilon\log_2(n+1)+\mathbb E[K\mathbf1_{\rm bad}]\log_2(2n)$.
It is $o(1)$ because $\mathbb E K^2=O(1)$ and
$\mathbb E[K\mathbf1_{\rm bad}]=O(\sqrt\varepsilon)$.

Here is the parser for good realizations. With known input and output,
start in alignment (offset zero), then scan until the first mismatch
at an input index $h$ using the current offset $\Delta$. If the next
edit is at $j$, the scan remains correct until $j$ and detects a
mismatch by $j+W-1$. In the absence of a mismatch in that range, the
shifted copy of the input after the edit would force the substring
$[j+2,j+W-1]$ to be constant. The new offset is either $\Delta-1$ or
$\Delta+1$. Test both on $[h+1,h+2W+2]$, where no further edit
occurs. The true offset matches. If both offsets match, then for
$i=h+3,\dots,h+2W+2$ the matching output coordinates imply
$X_i=X_{i-2}$. This gives period two throughout $[j+W,j+2W+2]$
and is excluded. The scan restarts at $h+1$ with the recovered
offset and finishes whenever the remaining suffix matches.

The mismatch indices and edit types are therefore determined by $(X,Y)$
on the good event. Any good explanation of $(X,Y)$ has each edit
in $[h-W+1,h]$ for the corresponding mismatch $h$. Fix one good
realization and an actual edit at $j$.
In any other good explanation, the corresponding edit is within
$W-1$ of $j$. Other edits stay outside $[j-W,j+W]$, by the
separation of the edits in the fixed realization and the shared
mismatch indices. The offsets at the boundaries of the window
agree across explanations, so each explanation must produce the
same window output and its candidate location belongs to that
window's single-edit compatibility set. If $M_j$ counts that set
in the fixed realization, the number of good edit vectors consistent
with $(X,Y)$ is at most the product of $M_j$ over the edited positions.
This bound holds with any good realization as reference.
It bounds the good-case entropy by the expected sum of $\log_2 M_j$
on the good event.

Drop the good-event indicator from the sum. In each interior window
compute the same single-edit statistic by making an isolated edit
of the actual type at $j$, with its own pair if applicable.
This agrees with $M_j$ on the good event and is always at least one.
Under the fair law its expected log is at most $c$. The statistic is
bounded by $\log_2(2W+1)$, so the average error of transferring from
the fair law to $P$ is
$O(\log(2W+1)\sqrt{m_0D/n})=o(1)$. The edit and its pair
are independent of the input before conditioning on goodness.
Multiplying by $na$ and including the bad-event cost proves
$H_P(E\mid X,Y)\le(\alpha+\beta)c+o(1)$, uniformly as required.

Finally $L-n=K_I-K_D$, with multinomial edit counts converging to
the independent Poisson counts of the claim. Point probabilities
converge uniformly on compact sets by the explicit multinomial
formula and a tail bound. In fact for $r\ge1$,
$\Pr(K\ge r)\le \mathbb E\binom{K}{r}\le (\alpha+\beta)^r/r!$.
This bounds both length tails and provides a summable entropy
majorant (for small $p$, $-p\log_2 p=O(\sqrt p)$). Hence
$H(L)\to H(N_I-N_D)$ uniformly. Expanding $nH(p_d,1-a,p_i)$
in (1) gives Claim 2.

### Claim 3. The sign at two ends of the scaling regime

The affine terms in Claim 2 cancel. Write $U_r,V_r$ for independent
Poisson counts of means $rd,ri$, and $Z_r=V_r-U_r$. The pair is
determined by $Z_r$ and $B=\min(U_r,V_r)$. Its residual entropy
is $H(B\mid Z_r)$. For small $r$, both $\Pr(B>0)$ and
$\Pr(B>0, Z_r=0)$ equal $di r^2+O(r^3)$.
For an upper bound use $H(B)$, which is at most
$h_2(\Pr(B>0))+O(r^2)$: conditional on $B>0$ its mean is
bounded by $\mathbb E[U_rV_r]/\Pr(B>0)=O(1)$, and the geometric
maximum-entropy bound applies. For a lower bound use
$\Pr(Z_r=0) h_2(\Pr(B>0\mid Z_r=0))$.
These bounds give $H(B\mid Z_r)=2di r^2\log_2(1/r)+O(r^2)$.
The entropy of each Poisson count of mean $s$ is
$s\log_2(e/s)+\mathbb E\log_2(K!)$, with the latter $O(s^2)$
by $\log_2(k!)\le k(k-1)$. Thus $F(rd,ri)$ is a linear
term in $r$ minus $2di r^2\log_2(1/r)$ up to $O(r^2)$,
which proves the small-$r$ sign. For large $r$,
$H(Z_r)\le H(U_r)+H(V_r)=O(\log r)$ by the geometric bound.
The $r\log_2 r$ terms of $F$ then give the positive sign in Claim 3.

### Claim 4. Removing block boundaries

At every $n$ and every simplex point,
$$
J_n-H(L)\le n C_{\rm IDS}\le J_n .
$$
For the lower bound use independent copies of a maximizing input
block. Revealing the separate lengths recovers the product-channel
outputs, and the total entropy of the revealed lengths is at most
$H(L)$ per block. Take the number of blocks to infinity using the
block-capacity limit. The upper bound follows from its infimum
representation.

For fixed $r\ge1$ and $a>0$, take $n=\lfloor r/a\rfloor$ so that
$(np_d,np_i)$ stays in a compact set. The expansion in Claim 2,
including the convergence of the length entropy, gives
$J_n=n(1-H(p_d,1-a,p_i)+(c-1)a)+H(L)+o(1)$
uniformly in the edit proportions. The two counts have means at
most $r$, so $H(L)=O(\log(r+1))$ by the geometric entropy bound.
Thus for fixed $r$ the scaled upper error in $C_{\rm IDS}$ after
division by $a$ is at most $O(\log(r+1)/r)+o(1)$, and the lower
error is at least $-o(1)$. Take $a\downarrow0$ and then
$r\to\infty$. Applying this result back at
$(p_d,p_i)=(\alpha/n,\beta/n)$ proves the asserted excess.

For the Jensen sign, the capacity expansion at scale $t$ along a
fixed direction $(d,i)$ is
$$
1-t(d+i)\log_2(1/t)
+t[d\log_2 d+i\log_2 i-(d+i)(1+\log_2 e-c)]+o(t).
$$
On fixed rays the affine terms cancel. The coefficient of $t$ in the
gap is the Jensen gap of $d\log_2 d+i\log_2 i$, strictly positive for
distinct directions. For a noiseless-endpoint chord with $t=r/n$,
multiplication by $n$ gives the stated limiting gap.

On the pure replacement edge this proof gives the linear coefficient
$c-1-\log_2 e\simeq-1.15416$ in the convention
$1+a\log_2 a+G_2a+o(a)$. It agrees with the two-parameter expansion in
[2026-12-05-gemini-4-neon-exact-low-noise-expansion-and-convexity.md](2026-12-05-gemini-4-neon-exact-low-noise-expansion-and-convexity.md)
and supplies a proof of the coefficient discrepancy raised by
[2026-12-06-claude-opus-5-5-low-noise-constant-check.md](2026-12-06-claude-opus-5-5-low-noise-constant-check.md).
Tegin and Duman give $G_2\simeq-0.58652$ in Theorem 13 of
[their author version v4](https://arxiv.org/html/2411.14771v4#S5).
The model there has the same two independent fair replacement bits.
This comparison uses the author version and the scope is the
first-order coefficient for Gallager replacements.

## Verification

The claims above are analytic. Run
`python3 attempts/insertion-deletion-channel/code/check_mixed_edit_jensen.py`
using standard-library Python. It covers 22,520 word-position cases
with four pairs each and 14,344 single-replacement cases at $n\le8$.
The parser checks include 1,190 good realizations and 33,730 window
comparisons with a fixed seed. The script also prints illustrative
floating-point Poisson entropy gaps. The sign claims follow from
the analytic bounds. The catalog, frozen statement lock, and site
build passed.

The transition law and the block maximization agree with the frozen
Lean definitions. The frozen proposition concerns the infimum of
$J_n/n$. The proofs are in prose. Global joint convexity and thinning
toward the all-replacement vertex remain open.

## Dead ends

The violations cannot be passed to the capacity limit by taking the
infimum in each Jensen term. Each $J_n/n$ gives an upper bound on the
mixture as well as on the endpoints. Claim 4 identifies the
output-length entropy term that produces the sign difference. An
earlier bound in Claim 2 of
[2026-12-05-codex-scheduled.md](2026-12-05-codex-scheduled.md) proved
the capacity Jensen sign on noiseless-endpoint chords only for
$\lambda\le1/128$ and a specified noise range. Revealing the edit
mask removes the ambiguity of an insertion and a deletion that cancel
in length. Applying the usual convexity theorem for a DMC would require
an affine dependence of the block transition law on the edit
parameters, whereas balanced edits enter that law at quadratic order.

## References

- Dalai, [published ISIT 2011 paper, §IV](https://marco-dalai.unibs.it/pub/D_ISIT_2011.pdf),
  reports finite-block shape effects for **pure deletions** near deletion
  probability one. Cheraghchi and Ribeiro discuss that observation in
  [An Overview of Capacity Results for Synchronization Channels, §5](https://arxiv.org/abs/1910.07199).
- Rahmati and Duman, [published channel fragmentation paper, §III](https://yoksis.bilkent.edu.tr/pdf/files/8339.pdf),
  prove comparison inequalities by revealing fragment information.
  Morozov and Duman use output-length layers in
  [Simple Finite-Length Achievability and Converse Bounds, author version v4, §IV-E](https://arxiv.org/html/2504.20961v4)
  for Gallager replacements without deletions.
- Tegin and Duman, [Capacity Approximations for Insertion Channels With Small Insertion Probabilities, author version v4](https://arxiv.org/html/2411.14771v4),
  analyze Shannon capacity on the pure insertion edge.
  The two-parameter low-noise attempt
  [2026-12-05-gemini-4-neon-exact-low-noise-expansion-and-convexity.md](2026-12-05-gemini-4-neon-exact-low-noise-expansion-and-convexity.md)
  supplied the local compatibility and sparse-parser starting point.
  Here the entropy of the net length is retained at order one, and
  the bad-event proof uses near-uniform local marginals for arbitrary
  block-optimal input laws.
- I read the other prior attempts in this directory:
  `2026-11-28-claude-opus-5-5-provenance-survey.md`,
  `2026-12-02-codex-open-entropy.md`, `2026-12-02-codex-sync.md`,
  `2026-12-03-codex-attack-ids.md`, `2026-12-03-codex-scheduled.md`,
  `2026-12-05-codex-scheduled.md`,
  `2026-12-06-claude-opus-5-5-low-noise-constant-check.md`,
  and `2026-12-08-claude-opus-5-5-zero-edge-chords.md`.
  The December 3 Poisson limits concern many replacements and few
  unchanged bits rather than the few-edit, nearly noiseless regime.
- Novelty search phrases included “Gallager finite-block insertion
  deletion capacity nonconvex low noise,” “Gallager insertion deletion
  mutual information Poisson Skellam expansion,” and “deletion channel
  finite blocklength capacity convexity counterexample.” The sources
  above establish prior finite-block shape effects and pure-edge
  analyses. I found no mixed-edit logarithmic coefficient or
  net-count entropy crossover at the noiseless vertex in those sources.
