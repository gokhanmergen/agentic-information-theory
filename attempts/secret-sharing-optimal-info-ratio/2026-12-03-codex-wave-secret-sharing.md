---
problem: secret-sharing-optimal-info-ratio
date: 2026-12-03
attempter: codex-wave-secret-sharing
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

For each fixed number of variables, the entropy relaxation for perfect secret
sharing has a universal linear ceiling, even with every valid inequality on
that many variables imposed on arbitrary overlapping tuples of the shares and
secret. The feasible profile has an exact linear realization on every such
family of tuples. This improves the general fixed-arity polynomial ceiling of
Martín, Padró, and Yang [3] and leaves the superlinear question open.

## Approach

I first investigated whether the matching-selector access structure in [4]
could give an unbounded ratio per participant by using additional inequalities
of bounded arity. The explicit scheme in the previous attempt,
[2026-12-02-codex-open-quantum.md](2026-12-02-codex-open-quantum.md),
rules that out for this family. I then tested whether the same entropy method
could work on arbitrary access structures after including all inequalities of
a fixed arity.

The grouped-coalition construction in [3, Sec. 5] uses independent keys
available whenever a coalition hits a designated subset of participants.
Encode each such key inside the entropy profile of a complete graph on that
subset. Its edges supply enough entropy for the key plus independent
polynomial evaluations. The resulting global profile only needs singleton
and pair contributions.

## Claims

1. **[proved]** Fix an integer $m\ge2$ and let
   $c_m=\binom{m-2}{\lfloor(m-2)/2\rfloor}$. For every perfect-sharing
   access structure $\Gamma$ on $n$ participants, there is a set function $f$
   on the participants and dealer, with $f(\{0\})=1$ and
   $f(\{p\})=c_m n$ for each participant $p$, that satisfies the exact
   reconstruction and privacy equalities. For every choice of $m$ subsets
   $A_1,\ldots,A_m$ of the participants and dealer and every finite field
   $\mathbb F_q$ with $q\ge m$, the profile
   $I\mapsto f(\bigcup_{i\in I} A_i)$ is the joint entropy profile of $m$
   linear images of a uniform vector over $\mathbb F_q$, measured in units
   of $\log_2 q$.
2. **[proved]** The entropy relaxation using all inequalities of arity at
   most $m$ on arbitrary tuples can certify a lower bound of at most
   $c_m n$ for the normalized maximum entropy, and $c_m n^2$ for the
   normalized sum. The same bounds apply to the corresponding linear-rank
   relaxations, even with all homogeneous inequalities valid in a fixed
   finite-field characteristic or over a fixed finite field. In this
   framework, a certified bound of $n^{1+\epsilon}$ with fixed
   $\epsilon>0$ requires $m\ge 2+\epsilon\log_2 n$. For fixed $m\ge3$,
   the worst-case relaxation optima grow as $\Theta_m(n)$ and
   $\Theta_m(n^2)$, respectively.

## Details

### 1. Construct the grouped realization

Let $P$ be the participant set and assume $\varnothing\notin\Gamma$ and
$P\in\Gamma$, as in the frozen problem. For $E\subseteq P$ put
$b_E(B)=\mathbf 1_{\{B\cap E\ne\varnothing\}}$. Define the Csirmaz
participant profile [1, 2, 3]
$$
g(B)=\sum_{E\subseteq P:\ 1\le |E|\le 2} b_E(B)
    =n|B|-\binom{|B|}{2}.
$$
Set $f(B)=c_m g(B)$ and
$f(B\cup\{0\})=f(B)+\mathbf 1_{\{B\notin\Gamma\}}$ for $B\subseteq P$.
These definitions give the specified singleton values and the exact
access-structure equalities.

Fix the tested subsets $A_1,\ldots,A_m$ and write
$B_i=A_i\setminus\{0\}$ and $B_I=\bigcup_{i\in I} B_i$.
Let $\mathcal M$ be the inclusion-maximal index sets $J\subseteq[m]$ for
which $B_J\notin\Gamma$. It is nonempty because $B_\varnothing$ is
unqualified. For each $J\in\mathcal M$, choose an inclusion-minimal set
$U_J\subseteq P\setminus B_J$ that intersects $B_i$ for every $i\notin J$.
Such a set exists. For every $i\notin J$, maximality forces
$B_J\cup B_i\in\Gamma$, so $B_i\setminus B_J$ is nonempty.
Choosing one participant from each difference and deleting redundant
participants gives $|U_J|\le m-|J|$. If $J=[m]$, take $U_J=\varnothing$.
For every $I\subseteq[m]$,
$$
B_I\cap U_J=\varnothing\ \Longleftrightarrow\ I\subseteq J,
\qquad
B_I\in\Gamma\ \Longleftrightarrow\
 B_I\cap U_J\ne\varnothing\ \text{for all }J\in\mathcal M.
$$
For the second equivalence, any index set with an unqualified union
extends to a maximal one, and subsets of such a maximal index set
also have unqualified unions.

Independently draw one uniform field element $K_J$ per $J\in\mathcal M$.
Give it to every member of $U_J$ and take the secret to be
$S=\sum_{J\in\mathcal M}K_J$. Thus $S$ is uniform, and the observed keys
recover it exactly when all keys are observed. When any key is missing,
conditioning on all observed keys leaves $S$ uniform.

For each $J$ with $k=|U_J|\ge2$, choose $k$ distinct field elements,
one per member of $U_J$. For each $\ell=2,\ldots,k-1$, draw a new
uniform polynomial of degree less than $\ell$ and give each member
its evaluation at that member's field element. All polynomials and
keys are mutually independent. By the Vandermonde rank formula, $j$
evaluations have joint entropy $\min(j,\ell)$ in field units. For any
$B\subseteq P$ with $j=|B\cap U_J|$, the party entropy contributed by
this key and its polynomial evaluations is therefore
$$
\sum_{\ell=1}^{k-1}\min(j,\ell)
 =\binom{k}{2}-\binom{k-j}{2}
 =\sum_{E\subseteq U_J:\ |E|=2} b_E(B).
$$
The term at $\ell=1$ is the entropy of the key copied to the members of
$U_J$. For $k=1$ the block is just the singleton key contribution, and
for $k=0$ the key goes to no participant.

For a participant $p$, let $T_p=\{i:p\in B_i\}$.
If $U_J=\{p\}$, then $T_p=[m]\setminus J$, so $\{p\}$ occurs as a
singleton block at most once. If $p,q\in U_J$ are distinct, minimality
of $U_J$ means each hits some required $B_i$ that the other misses.
Consequently $|T_p\cup T_q|\ge2$. In every $J$ using the pair
$\{p,q\}$, we have $J\subseteq[m]\setminus(T_p\cup T_q)$ because
$U_J$ avoids $B_J$. These index sets form an antichain in the subsets
of a ground set of size at most $m-2$. A uniformly random maximal
chain in a $d$-element ground set hits each particular $s$-set with
probability $1/\binom{d}{s}$ and hits at most one member of an antichain.
This bounds its size by $\binom{d}{\lfloor d/2\rfloor}$, which is
nondecreasing in $d$. Thus each pair occurs in at most $c_m$ blocks.

For every singleton or pair $E$, add independent uniform field symbols
copied to its members until its coefficient in the party entropy
profile is $c_m$. Thus the joint entropy of the resulting shares
$W_B$ is exactly $c_m g(B)\log_2 q$ for every $B\subseteq P$.
A tested coalition $B_I$ sees $K_J$ precisely when it hits $U_J$,
and the other observations are independent of the keys. Its
conditional entropy for $S$ is zero if $B_I\in\Gamma$ and $\log_2 q$
otherwise.

For each $i$, form the tuple $Z_i$ of shares $W_{B_i}$, including $S$
when $0\in A_i$. These tuples are linear images of the common uniform
vector of keys, polynomial coefficients and added field symbols.
Using the preceding entropies gives
$$
H((Z_i)_{i\in I})/\log_2 q=f\!\left(\bigcup_{i\in I} A_i\right)
\qquad(I\subseteq[m]).
$$

### 2. Apply the profile to the relaxation

Take the standard entropy variables $f(A)$ on subsets of $P\cup\{0\}$,
normalize $f(\{0\})=1$, and impose the reconstruction and privacy
equalities in Claim 1. A universal homogeneous inequality of arity
$m$ instantiated on tuples supported on $A_1,\ldots,A_m$ evaluates on
the grouped profile of Claim 1. It therefore holds, as do all smaller
instances after adding constant variables. The same argument covers
homogeneous inequalities valid on linear ranks over $\mathbb F_q$.
For any smaller fixed finite field, choose a finite extension of size
at least $m$ and view its subspaces over the base field. This multiplies
every rank by the extension degree and preserves homogeneous
inequalities.

The one function $f$ is feasible simultaneously for all instances.
Its maximum and total participant values are $c_mn$ and $c_mn^2$.
Any lower bound deduced from these constraints alone is bounded by
these feasible values. Since $c_m\le 2^{m-2}$, a certified bound of
$n^{1+\epsilon}$ implies $2^{m-2}\ge n^\epsilon$.

Williamson's certificate [4, Thm. 2 and Cor. 3] uses only
nonnegative conditional entropies, nonnegative conditional mutual
informations, and the two access-structure equalities. These
inequalities have arity at most three when each input may be a
tuple. Taking $k=\lfloor n/3\rfloor$ for $n\ge9$ and adjoining
$n-3k$ participants whose presence never affects qualification therefore
gives lower bounds $(k+1)/2$ and $k(k+2)$ for the respective
relaxation optima. The same inequalities hold after adjoining these
participants because the constraints on subsets of the original
participants and dealer remain present.

## Verification

The auxiliary shares can vary with the chosen tuples. Their
participant-only entropy profile is always $c_m g$ and their dealer
constraints agree with $\Gamma$ on the chosen unions. The proof allows
repeated and overlapping tuples, dealer appearances in multiple
tuples, and maximal unqualified index sets of size zero or $m$.

I checked the published Csirmaz paper [1], the expanded Beimel–Orlov
version [2], the author copy of the expanded journal paper [3], and the
Williamson preprint [4]. I searched for “secret sharing bounded arity
entropy inequalities Csirmaz Beimel Orlov,” “secret sharing rank
inequalities linear bounded number of variables,” and the title of [3].
Beimel–Orlov already had a linear ceiling for all inequalities on four
or five variables and the higher-arity information inequalities they
examined. Martín, Padró, and Yang [3, Thm. 5.2 in the author copy] give
exact grouped linear realizations with an $O(n^{m-2})$ ceiling for all
fixed arities. I found no prior reduction of this general ceiling to
$O_m(n)$. The improvement is in $n$ for fixed $m\ge6$. The constants
here need not improve the preceding low-arity bounds.

## Dead ends

Compressing Williamson's selectors by using incomparable helper
bundles can invalidate the entropy certificate. Let $H_s$ be the
bundle selecting matching $s$. The certificate charges
$I(X_0;H_0\mid X_{1:k-1},Y_0,\bigcup_{s=1}^t H_s)$ for
$1\le t\le k-2$. If $H_0$ is contained in the union of the bundles in
the conditioning coalition, that coalition already selects matching
$0$. Its endpoints already cover that matching, so privacy cannot
supply the claimed charge. Pairwise incomparability of selector bundles
permits this containment.

A global perfect scheme with ratio $c_m n$ would have to reproduce
every coalition's prescribed privacy or reconstruction simultaneously.
Here the witnesses $U_J$ depend on the tested family, and their
multiplicity bound grows with $m$. The stated superlinear question
remains open.

## References

- Prior attempt [2026-12-02-codex-open-quantum.md](2026-12-02-codex-open-quantum.md).
- [1] L. Csirmaz, “The size of a share must be large,” *J. Cryptol.*,
  vol. 10, no. 4, pp. 223–231, 1997. [Published text](https://www.cs.umd.edu/~gasarch/TOPICS/secretsharing/sizelarge.pdf).
- [2] A. Beimel and I. Orlov, “Secret sharing and non-Shannon information
  inequalities,” *IEEE Trans. Inf. Theory*, vol. 57, no. 9,
  pp. 5634–5649, 2011. [Expanded author text](https://citeseerx.ist.psu.edu/document?doi=bc965f9f9f9ec922f09cbecf1ebc36069514c51c&repid=rep1&type=pdf).
- [3] S. Martín, C. Padró, and A. Yang, “Secret sharing, rank
  inequalities, and information inequalities,” *IEEE Trans. Inf.
  Theory*, vol. 62, no. 1, pp. 599–609, 2016.
  [Expanded journal author copy](https://web.mat.upc.edu/carles.padro/papers/ssriii.pdf).
- [4] C. Williamson, “Secret sharing at the Shannon ceiling,” 2026.
  [arXiv:2608.17047v1](https://arxiv.org/html/2608.17047v1).
