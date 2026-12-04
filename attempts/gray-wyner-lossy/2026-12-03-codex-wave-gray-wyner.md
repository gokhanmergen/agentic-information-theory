---
problem: gray-wyner-lossy
date: 2026-12-03
attempter: codex-wave-gray-wyner
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

For a common source with a shared base side-information marginal and
unequal probabilities of independent source reveals, the full
three-link Gray–Wyner region is a simple polytope whenever the two
base Wyner–Ziv descriptions are successively refinable. A converse
using the derivative of message entropy under erasures also shows
that this condition is necessary for the polytope to be exact.
It gives a finite-dimensional outer bound and a strict rate
penalty when the descriptions fail to refine. This extends the
earlier matched-distortion case to unequal normalized distortions.

## Approach

I compared the corrected conjectured region with the published
double-binning region for degraded reconstruction sets [1].
The two sum constraints coincide in that specialization, so
it did not give a separation. I then examined the common-source
erasure model of the [previous attempt](2026-12-02-codex-open-network.md)
without its matched-distortion hypothesis. The derivative of the
entropy of a code message, as a function of the erasure probability,
is a sum of single-letter conditional mutual informations. This
allows both decoders' reconstructions to share one single-letter
distribution in the converse.

## Claims

Let both decoders reconstruct the same finite source $X$, with
possibly different distortion measures $d_s,d_w$ and nonempty
finite reconstruction alphabets. For each measure assume $X$
has a zero-distortion reproduction when revealed. Decoder $j$
receives base side information $S_j$ with common marginal
$P_{XS}$, and independently sees either $X$ or an erasure flag,
with erasure probability $e_j$. Label the decoders so that
$0<e_s\le e_w\le1$. Independence is required within each marginal
between the flag and $(X,S_j)$. The flags and base side
information may be correlated across decoders. The full tuple
is memoryless.

Set $D_j=e_j\Delta_j$ and let $r_j$ be the base Wyner–Ziv
rate for $d_j$ at $\Delta_j$. Assume both rates are finite.
Write $T_j=R_0+R_j$ and $T=R_0+R_s+R_w$.

1. **[proved]** Every achievable triple admits a finite pair
   $(B_s,B_w)-X-S$. Each $B_j$ is a map $\mathcal S\to
   \widehat{\mathcal X}_j$ and
   $\mathbb E[d_j(X,B_j(S))]\le\Delta_j$. Writing
   $c_j=I(X;B_j|S)$ and $c_{sw}=I(X;B_s,B_w|S)$, the rates obey
   $$
   T_s\ge e_sc_s,\qquad
   T_w\ge e_sc_w+(e_w-e_s)r_w,\qquad
   T\ge e_sc_{sw}+(e_w-e_s)r_w.
   $$
2. **[proved]** For fixed distortions, the nonnegative rate
   polytope
   $$
   T_s\ge e_s r_s,\qquad T_w\ge e_w r_w,\qquad
   T\ge e_s\max(r_s,r_w)+(e_w-e_s)r_w
   $$
   is exactly the operational region if and only if there
   are base Wyner–Ziv test channels that attain the two rates
   individually and attain $\max(r_s,r_w)$ jointly. When this
   holds, the corrected split-binning construction gives the
   whole polytope. In particular, this is the exact region
   for every finite Hamming source without base side information,
   with no matching requirement on $\Delta_s,\Delta_w$.
3. **[proved]** If the base descriptions fail the refinement
   condition, define $\delta$ to be the minimum of
   $$
   \max\{c_s-r_s,\ c_w-r_w,\ c_{sw}-\max(r_s,r_w)\}
   $$
   over the finite-alphabet test channels in Claim 1.
   Then $\delta>0$, and every achievable triple has at least
   $e_s\delta$ slack in at least one of the three inequalities
   in Claim 2. For the explicit example $X=(A,B)$ with
   independent fair bits, constant $S$, and lossless
   demands for $A$ and $B$ respectively, $\delta=1$.
   Its exact region has the two cuts in Claim 2 and
   $T\ge e_s+e_w$.

## Details

### 1. Derivatives of message entropy

For any message $L$ that is a deterministic function of $X^n$,
use artificial independent erasures of probability $e$ and
the common marginal $(X,S)$. Let $J_e$ be the set of revealed
coordinates and $Z_e^n=(S^n,J_e,X_{J_e})$. Define
$h_L(e)=H(L|Z_e^n)/n$. Marginal equivalence allows this
representation for either physical decoder, since its
distortion depends only on its own source and side-information
marginal.

For $i\in[1:n]$, let $J_e^{(-i)}$ be the revealed set on the
other coordinates. The finite polynomial $h_L(e)$ satisfies
$$
h_L'(e)
=\frac1n\sum_{i=1}^n
 I(X_i;L\mid S^n,J_e^{(-i)},X_{J_e^{(-i)}}).
\tag{1}
$$
Indeed, give each erasure bit its own probability and condition
on all bits but $i$. The partial derivative is the increase in
message entropy when $i$ changes from revealed to erased.
Applying the chain rule along equal probabilities proves (1),
including the one-sided endpoint derivatives. Since source
letters are independent conditioned on $S^n$, the $i$th term
equals
$$
H(X_i|S_i)-H(X_i|L,S^n,J_e^{(-i)},X_{J_e^{(-i)}}).
$$
As $e$ increases the reveals can be nested by drawing one
independent uniform variable per coordinate. The conditional
entropy in this expression is nondecreasing in $e$. Thus
$h_L'$ is nonnegative and nonincreasing, and $h_L(0)=0$
as the source word is completely revealed there.

At erasure probability $e_j>0$, the derivative for the
message pair observed by decoder $j$ is at least $r_j$ when
that decoder achieves distortion at most $e_j\Delta_j$.
In fact, choose an independent uniform target coordinate
$I$, erase it, and let the auxiliary include the message,
$I$, the other side-information symbols, and the reveal
pattern and values outside $I$. Given $X_I$ this auxiliary
is independent of $S_I$ by memorylessness. The decoder
with the target coordinate erased has average distortion
at most $\Delta_j$ by nonnegativity of the revealed-position
distortion. Equation (1) is its $I(X_I;\text{auxiliary}|S_I)$.
The base Wyner–Ziv formula therefore gives the claimed
derivative lower bound. Rate slack and distortion slack
in an operational code produce the same inequalities with
the corresponding relaxed distortion.

### 2. A shared pair of reconstruction maps

Take any block code, and put $L_s=(M_0,M_s)$,
$L_w=(M_0,M_w)$, and $L=(M_0,M_s,M_w)$.
For the single-letter auxiliaries, force the target coordinate
to be erased and erase each other coordinate independently
with probability $e_s$. Thin the reveals independently to give
a second context at $e_w$, with the same target coordinate
erased. The extra thinning pattern is independent of
the source and messages given the original pattern.
Let the auxiliary $U_j$ consist of $L_j$, the target index,
all base side information except at the target, the stronger
reveals, and the two reveal patterns. Each decoder can
reconstruct its target from $(U_j,S_I)$ by running its
own rule, discarding any unneeded reveals.

Use as $B_j$ the map from the possible $S_I$ values to that
reconstruction. This replaces the auxiliary by a variable
whose alphabet depends only on the base side information
and reproduction alphabets. These two variables obey the
joint Markov condition. Their marginal distortions are
the erased-position distortions of the code. By (1),
the three mutual informations for $B_s$, $B_w$, and their
pair are bounded above by $h_{L_s}'(e_s)$,
$h_{L_w}'(e_s)$, and $h_L'(e_s)$, respectively.
Here the two auxiliaries share the same reveal context,
and the extra mask has no conditional mutual information
with the target once the original reveal pattern is known.

Integrating the nonincreasing derivatives and using
$h_{L_w}'(e_w)\ge r_w$ gives
$$
\begin{aligned}
\frac1nH(L_s)&\ge h_{L_s}(e_s)\ge e_s h_{L_s}'(e_s),\\
\frac1nH(L_w)&\ge h_{L_w}(e_w)
\ge e_s h_{L_w}'(e_s)+(e_w-e_s)r_w,\\
\frac1nH(L)&\ge h_L(e_s)+h_{L_w}(e_w)-h_{L_w}(e_s)\\
&\ge e_s h_L'(e_s)+(e_w-e_s)r_w .
\end{aligned}
$$
The first inequality for $H(L)$ uses
$H(L)=H(L_w)+H(M_s|L_w)$. Condition the first entropy on
$Z_{e_w}^n$ and the second on $Z_{e_s}^n$.
No simultaneous observations at the real decoders are
needed for this argument.

The log alphabet sizes bound the message entropies.
For the exact operational limit, let the code's slack
tend to zero. The base Wyner–Ziv rate is right-continuous
at feasible distortions because the reconstruction-map
alphabet is finite and a sequence of optimizers at
decreasing distortion levels has a feasible limit point.
The same compactness argument gives a convergent
subsequence of the joint conditional laws of $(B_s,B_w)$.
This proves Claim 1.

### 3. Exactness of the three bounds

By definition and data processing,
$c_s\ge r_s$, $c_w\ge r_w$, and
$c_{sw}\ge\max(r_s,r_w)$. Hence Claim 1 implies the
polytope of Claim 2. It also proves the asserted slack
bound by subtracting the three right sides of that
polytope. The minimum defining $\delta$ is attained
on a compact set of finite conditional laws, and
vanishes exactly when the base refinement condition holds.

To prove necessity, let $r_{\min}=\min(r_s,r_w)$.
The polytope contains the point
$$
R_0=e_s r_{\min},\qquad
R_s=e_s(r_s-r_{\min}),\qquad
R_w=e_w r_w-e_s r_{\min}.
$$
All three bounds are equalities there. If this point
is achievable, Claim 1 forces $c_j=r_j$ and
$c_{sw}=\max(r_s,r_w)$. This is the base refinement
condition. The argument works in both distortion
orderings and for $e_s=e_w$.

For sufficiency, use the map with smaller base rate as
the common auxiliary and the other map as the private
refinement, with a constant auxiliary at the coarse
decoder. On a reveal, reproduce the revealed $X$ at
zero distortion. On an erasure, use the base map.
The common binning requirements are $a_j=e_j r_{\min}$.
The single nonzero refinement requirement is
$b_f=e_f(\max(r_s,r_w)-r_{\min})$, with $f$ the finer
decoder. The split-binning individual constraints
are exactly the two cuts. Its total constraint is
$e_w r_{\min}+e_f(\max(r_s,r_w)-r_{\min})$,
which equals the stated total constraint in either
ordering. Thus every point in the polytope is
achievable by the corrected inner bound. Conversely,
every inner or time-shared point is operationally
achievable by standard split-binning and block
concatenation, so no larger closed region results
in this case.

With no base side information and a common Hamming
measure, the base problem is ordinary rate-distortion.
Equitz–Cover [2, Sec. V] give successive refinability
for every finite source distribution under Hamming
distortion. Their rate-distortion reconstructions
supply the required maps. For example, for a fair
bit the two base rates are $1-h_2(\min\{\Delta_j,1/2\})$.
If $e_s=0$, excluded from the necessity theorem, the
strong decoder already knows $X$ and the weak cut
alone gives the whole region by a single description.

Finally, for $X=(A,B)$ and the two distinct bit
demands in Claim 3, zero-distortion maps without base
information reveal the two independent bits. They
have individual informations one and joint information
two, giving $\delta=1$. The resulting sum
constraint is attained by a constant common auxiliary
and independent private auxiliaries $A$ and $B$
in the corrected split-binning region.

## Verification

I checked the published Benammar–Zaidi region [1,
Thm. 1 and Prop. 1], Equitz–Cover's refinability result
[2], the degraded-side-information successive refinement
setting of Tian–Diggavi [3], and the independent-erasure
derivative in the area theorem [4]. I searched for
“Gray–Wyner erasure side information successive refinement
private common,” “Heegard–Berger finite alphabet erasure
unequal distortions,” and “erasure area theorem source
coding Wyner–Ziv.” Single-decoder erasure scaling, the
entropy derivative, and Hamming refinability are established
ingredients. I found no statement of the three-link
refinement equivalence or the simultaneous reconstruction-map
outer bound in those sources. The theorem concerns the
corrected split-binning inequalities and does not use
the former common-link-only formulation.

## Dead ends

Putting $V_0=(U_0,S_2)$ into Benammar–Zaidi's coding
region [1] produces the corrected common and private
binning inequalities on their degraded reconstruction
class. Its total constraint with Receiver 1's common
cost already follows from its Receiver 1 cut. That
published class therefore supplies no counterexample.

The converse above depends on one nested family of
reveal experiments with a common base channel. With
incomparable side-information marginals, the two contexts
no longer embed into that family. The general frozen
question remains open.

## References

- [2026-11-26-gemini-4-neon.md](2026-11-26-gemini-4-neon.md)
  and [2026-12-02-codex-open-network.md](2026-12-02-codex-open-network.md).
- [1] M. Benammar and A. Zaidi, “Rate-distortion region of a
  Gray–Wyner model with side information,” *Entropy*, 20(1),
  2, 2018. [Published text](https://www.mdpi.com/1099-4300/20/1/2).
- [2] W. H. R. Equitz and T. M. Cover, “Successive refinement
  of information,” *IEEE Trans. Inf. Theory*, 37(2), 269–275,
  1991. [Published text](https://www-isl.stanford.edu/people/cover/papers/paper94.pdf).
- [3] C. Tian and S. Diggavi, “On multistage successive
  refinement for Wyner–Ziv source coding with degraded side
  informations,” *IEEE Trans. Inf. Theory*, 53(8), 2946–2960,
  2007. [Author version](https://arxiv.org/abs/cs/0605001).
- [4] C. Méasson, A. Montanari, T. J. Richardson, and R. Urbanke,
  “The generalized area theorem and some of its consequences,”
  *IEEE Trans. Inf. Theory*, 55(11), 4793–4821, 2009.
  [Author version](https://arxiv.org/abs/cs/0511039).
