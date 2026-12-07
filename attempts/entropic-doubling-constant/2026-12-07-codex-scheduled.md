---
problem: entropic-doubling-constant
date: 2026-12-07
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

For permutation-invariant binary laws the nearest uniform subspace can
be found by checking four explicit subspaces. For block-permutation
invariance the search reduces to subspaces of a space of dimension
equal to the number of blocks. A separate entropy estimate gives the
sharp asymptotic ratio \(1.17075878\ldots\) for exchangeable laws whose
doubling grows faster than \(\log n\), including dependent laws on
single Hamming spheres. It also characterizes the weight profiles
that attain this limiting ratio.

## Approach

The frozen problem asks whether the nearest-subspace distance is
always at most twice the doubling. I tried to combine the
nearest-subspace optimization with the binary entropy-power bound.
The entropy of a linear projection is submodular on the lattice of
dual subspaces. This gives exact control of the choice of subspace
when the law has symmetry. For the doubling, I condition on the
empirical weights of the blocks and compare each conditional XOR
law to the product of its coordinate marginals. The resulting
estimate also applies to general latent variables.

All entropies are in bits. For \(X\) on \(G=\mathbb F_2^n\), and an
independent copy \(X'\), use
\[
m(X)=\min_{W\le G}d[X;U_W],\qquad D(X)=H(X+X')-H(X).
\]
Let \(h\) be binary entropy, \(p_a=h^{-1}(a)\) on \([0,1/2]\),
\(F(a,b)=h(p_a+p_b-2p_ap_b)\), \(g(a)=F(a,a)-a\), and
\(C_{\rm Bern}=1/(4g(1/2))\).

## Claims

1. **[proved]** The minimizing subspaces for \(m(X)\) have a smallest
   and a largest member under inclusion. Both are invariant under
   every linear automorphism that preserves the law of \(X\). In
   particular, for an exchangeable binary vector, \(0\), the
   repetition line, the even-weight hyperplane, and \(G\) suffice for
   the exact minimum. For block exchangeability with \(b\) blocks,
   the minimum can be found by checking at most \(2^b\) lattices
   isomorphic to the subspace lattice of \(\mathbb F_2^b\).
2. **[proved]** Let \(T\) be any finite random variable jointly
   distributed with \(X\). Write \(A_i=h(\Pr(X_i=1\mid T))\),
   \(s_i=\mathbb E A_i\), and let \(A'_i\) denote the corresponding
   quantity from an independent copy of \((X,T)\). Put
   \[
   \begin{split}
   \delta&=\textstyle\sum_i s_i-H(X\mid T),\quad
   L=I(T;X),\quad E=\delta+L,\\
   M_0&=\tfrac12\textstyle\sum_i\min(s_i,1-s_i),\qquad
   D_0=\textstyle\sum_i\big(\mathbb E F(A_i,A_i')-s_i\big).
   \end{split}
   \]
   Then \(|m(X)-M_0|\le E/2\), \(|D(X)-D_0|\le E\), and
   \[
   m(X)\le C_{\rm Bern}D(X)+(C_{\rm Bern}+\tfrac12)E. \tag{1}
   \]
3. **[proved]** For a law invariant under coordinate permutations
   within blocks of lengths \(n_1,\ldots,n_b\), choosing \(T\) to be
   the vector of block weights gives \(E\le 2\sum_j\log_2(n_j+1)\).
   Thus the frozen factor 2 holds on this class whenever
   \[
   D(X)\ \ge\
   \frac{2(C_{\rm Bern}+\tfrac12)}{2-C_{\rm Bern}}
   \sum_j\log_2(n_j+1).
   \]
   Along any sequence with \(\sum_j\log_2(n_j+1)=o(D(X))\),
   the limsup of \(m(X)/D(X)\) is at most \(C_{\rm Bern}\), which is
   sharp even with one block. With one block and \(K=|X|\), the ratio
   converges to \(C_{\rm Bern}\) in this regime exactly when
   \(h(K/n)\) converges to \(1/2\) in probability.

## Details

### 1. Exact minimizers under symmetry

For a subspace \(W\), let \(q_W\) denote the quotient map onto \(G/W\).
Adding \(U_W\) makes the law uniform on each coset with unchanged
coset probabilities. Thus
\[
d[X;U_W]=H(q_W X)+\tfrac12\dim W-\tfrac12 H(X). \tag{2}
\]
For \(V\le G^*\), let \(Z_V\) be the vector of evaluations of a
basis of \(V\) at \(X\). All basis choices give the same entropy.
The pair \((Z_V,Z_{V'})\) determines and is determined by
\(Z_{V+V'}\), and \(Z_{V\cap V'}\) is a function of either member.
Consequently
\[
H(Z_V)+H(Z_{V'})-H(Z_{V+V'})-H(Z_{V\cap V'})
=I(Z_V;Z_{V'}\mid Z_{V\cap V'})\ge0.
\]
Equation (2) with \(W=V^\perp\) gives the objective
\(H(Z_V)-\dim V/2\) up to an additive constant. Subtracting the
modular dimension term preserves submodularity. If \(V,V'\)
minimize, the sum and intersection must both minimize, since
each objective value is at least the minimum. The lattice is
finite, so the sum and intersection of all minimizers give its
unique largest and smallest minimizers. Passing to annihilators
gives the corresponding primal statement. Every automorphism
preserving \(X\) permutes the primal minimizers by (2), and hence
preserves their extrema.

Write \(G=\bigoplus_j G_j\), \(G_j=\mathbb F_2^{n_j}\), \(R_j\)
for the repetition line and \(P_j\) for the even-weight hyperplane
in block \(j\). Assume each block is nonempty. For an invariant
\(W\), let \(J\) be the set of blocks in which some vector of \(W\)
has a nonconstant component. For \(j\in J\), adding such a vector
to its image under a transposition of two differing entries puts
a vector \(e_a+e_b\), supported in that block, in \(W\). Permuting
within the block and taking the span puts \(P_j\) in \(W\).
For \(j\notin J\) the projection of \(W\) into the block lies in \(R_j\).
It follows that
\[
B_J:=\bigoplus_{j\in J}P_j\ \le W\le\
T_J:=\bigoplus_{j\in J}G_j\ \oplus\!\bigoplus_{j\notin J}R_j.
\]
Conversely every subspace in such an interval is invariant, since
the action on \(T_J/B_J\) is trivial. This quotient has dimension
\(b\). The union of the intervals therefore gives an exact search,
including when a block has length one or two and some candidates
coincide. When \(b=1\) this gives the four stated candidates.
For example, the exact formula for one block is
\[
\min\!\left\{
\tfrac12 H(X)-\big(H(X\mid q_R X)-\tfrac12\big)_+,\quad
\tfrac12(n-H(X))-\big(\tfrac12-H(|X|\bmod 2)\big)_+
\right\},
\]
where \(R\) is the repetition line and \(z_+=\max(z,0)\).
This follows by comparing \(0\) with \(R\), and \(G\) with the
even-weight hyperplane, in (2).

### 2. Bounds from conditional marginal entropies

Let \(S=X+X'\), and write \(T'\) for the label in the independent
copy. Given \(T,T'\), the entropy of coordinate \(S_i\) is exactly
\(F(A_i,A'_i)\). Changing a Bernoulli parameter to its complement
only translates its XOR law. The total correlation of a finite
random vector is its relative entropy from the product of its
marginals. For a given label pair, coordinatewise addition maps
the input product of marginal reference laws to the output
product of marginals. The relative entropy chain rule for the
two independent inputs and data processing under addition give
\[
0\le \delta_{\rm sum}:=\sum_i H(S_i\mid T,T')-H(S\mid T,T')
\le 2\delta.
\]
Also \(0\le I(T,T';S)\le I(T,T';X,X')=2L\) by data processing.
Expanding the two entropies in \(D(X)\) now gives
\[
D(X)-D_0=\delta-\delta_{\rm sum}+I(T,T';S)-L,
\]
which is between \(-E\) and \(E\). The argument includes
deterministic conditional coordinates, since their actual and
product reference laws agree on the support restriction.

For the lower bound on \(m(X)\), represent \(q_W\) by any
full-rank binary matrix with kernel \(W\), and choose pivot
columns indexed by a set \(J\), of size \(n-\dim W\).
Once the other coordinates are fixed, the map on \(X_J\) is a
bijection onto the quotient. Thus
\[
\begin{aligned}
H(q_W X)&\ge H(q_W X\mid T,X_{J^{\rm c}})\\
&=H(X_J\mid T,X_{J^{\rm c}})
\ge\sum_{i\in J}s_i-\delta.
\end{aligned}
\]
The last step subtracts \(H(X_{J^{\rm c}}\mid T)\le
\sum_{i\in J^{\rm c}}s_i\) from \(H(X\mid T)\).
Substitute into (2), using \(H(X)=\sum_i s_i-\delta+L\).
The result is at least \(M_0-E/2\), since each coordinate
contributes \(s_i/2\) if it is in \(J\) and \((1-s_i)/2\)
otherwise. For the upper bound choose the coordinate subspace
whose quotient retains exactly the coordinates \(i\) with
\(s_i\le 1/2\). For these coordinates \(J\), we have
\(H(X_J)\le\sum_{i\in J}s_i+L\), by conditional subadditivity
and \(I(T;X_J)\le L\). The same substitution yields
\(d[X;U_W]\le M_0+E/2\).

The one-bit sum-entropy function \(F\) is separately convex
and strictly concave on the diagonal by Jog–Anantharam
(Section II of the long author version, including Lemma 2.2
for ray concavity). In particular \(g\) is strictly concave,
vanishes at 0 and 1, and is positive on the interior. Applying
separate Jensen under the independent labels gives
\(\mathbb E F(A_i,A'_i)-s_i\ge g(s_i)\). The chords through
\(g(1/2)\) give \(g(s_i)\ge 2g(1/2)\min(s_i,1-s_i)\)
with strictness away from \(0,1/2,1\). This implies \(M_0\le
C_{\rm Bern}D_0\) and proves (1). The exact comparisons in
Verification show \(g(1/2)>1/8\), hence \(C_{\rm Bern}<2\).

### 3. Application to exchangeable laws and sharpness

For the vector of block weights \(K\), every positive-mass
conditional law is uniform on a product of Hamming spheres,
since this is a single orbit of the block permutation group.
Each bit of block \(j\) then has parameter \(K_j/n_j\). Here
\(L=H(K)\le\sum_j\log_2(n_j+1)\), and
\[
\delta=\sum_j\mathbb E\!\left[n_jh(K_j/n_j)
                         -\log_2\binom{n_j}{K_j}\right]
\le\sum_j\log_2(n_j+1).
\]
Indeed, the expression in brackets is minus the log probability
of the mode \(K_j\) under \(\mathrm{Bin}(n_j,K_j/n_j)\).
The mode is verified by the ratio of consecutive binomial masses,
with point masses at the two endpoint parameters. The largest of
\(n_j+1\) masses is at least \(1/(n_j+1)\). These estimates prove
the factor-2 range and the asymptotic upper bound.

To prove the one-block characterization, let \(A=h(K/n)\),
\(s=\mathbb E A\), and \(Q=\mathbb E F(A,A')-s\).
Thus \(M_0/n=\min(s,1-s)/2\) and \(D_0/n=Q\).
In the stated regime \(D_0/D\to 1\) and
\[
\frac{m(X)}{D(X)}=\frac{\min(s,1-s)}{2Q}+o(1).
\]
Since \(Q\ge g(s)\), strict concavity implies the ratio on the
right can approach \(C_{\rm Bern}\) only when \(s\to 1/2\).
To check the endpoints of this assertion, \(g(s)/s\to1\) as
\(s\downarrow0\) by \(h(p)=p\log_2(1/p)+O(p)\). Also
\(g(s)/(1-s)\to1\) as \(s\uparrow1\) because the XOR
squares the bias, and the entropy deficit near a fair bit
is quadratic in the bias. Thus the continuous extension of
\(\min(s,1-s)/(2g(s))\) takes value \(1/2\) at both endpoints.
Here \(C_{\rm Bern}>1/2\), since the entropy of the XOR of two
nondegenerate bits of entropy \(1/2\) is strictly less than
their joint entropy of one bit.

If the ratio tends to \(C_{\rm Bern}\), it follows that
\(Q\to g(1/2)\). In the separate Jensen bound, the
nonnegative gap \(\mathbb E F(A,s)-F(s,s)\) must then vanish.
For every \(s\) near \(1/2\), the map \(a\mapsto F(a,s)\) is
strictly convex. One way to see strictness is to put
\(r=1-2p_a\) and \(v=1-2p_s\). Its derivative in \(a\) is
\(v\,\operatorname{atanh}(vr)/\operatorname{atanh}(r)\).
For \(0<v<1\) this ratio of inverse hyperbolic tangents strictly
decreases in \(r\in(0,1)\), because its power-series representation
averages the strictly decreasing sequence \(v^{2j+1}\)
with weights proportional to \(r^{2j+1}/(2j+1)\).
Increasing \(r\) strictly shifts weight to higher indices.
As \(a\) increases, \(r\) decreases. The tangent gap
\(F(a,s)-F(s,s)-\partial_1F(s,s)(a-s)\) is therefore
positive away from \(a=s\) and continuous for
\(a\in[0,1]\) and \(s\in[1/4,3/4]\).
By compactness it is bounded away from zero on
\(|a-s|\ge\varepsilon\) for any fixed \(\varepsilon>0\).
Its expectation tending to zero proves \(A\to1/2\) in probability.
Conversely, if \(A\to1/2\) in probability, boundedness and
continuity give \(s\to1/2\) and \(Q\to g(1/2)>0\).
The error terms divided by \(n\) vanish, giving the limit
\(C_{\rm Bern}\). Uniform laws on the single Hamming spheres of
weights \(\lfloor n p_{1/2}\rfloor\) satisfy this condition and
have \(D(X)/n\to g(1/2)\). This proves sharpness with dependent
coordinates.

## Verification

The arguments above are mathematical proofs of partial claims.
The frozen Lean statement concerns arbitrary laws and these claims
have no Lean formalization. The standard-library Python below
checks the finite minimization and the invariant-subspace lists.
For integer word masses totaling \(N\), the code groups the masses
into coset counts \(c\). Minimizing (2) is equivalent to maximizing
\(2^{N\dim W}\prod_{c>0} c^{2c}\), so all comparisons, including
ties, are exact. The code also checks the scalar comparisons used
for \(C_{\rm Bern}<2\). The run passed 1,444 exact minimizations,
2,144 shell bounds, and two scalar comparisons. These finite checks
supplement the analytic proofs.

```python
from itertools import product
from math import comb, prod
from random import Random


def subspaces(n):
    level = {frozenset({0})}
    result = set(level)
    for _ in range(n):
        level = {
            space | frozenset(word ^ added for word in space)
            for space in level
            for added in range(1 << n)
            if added not in space
        }
        result.update(level)
    return result


def swap_bits(word, position):
    pair = (word >> position) & 3
    return word ^ (3 << position) if pair in (1, 2) else word


def fixed_space(space, swaps):
    return all(swap_bits(word, i) in space for i in swaps for word in space)


def in_interval(space, active, masks):
    for j, mask in enumerate(masks):
        if active[j]:
            if any((part & ~mask) == 0 and part.bit_count() % 2 == 0
                   and part not in space for part in range(mask + 1)):
                return False
        elif any((word & mask) not in (0, mask) for word in space):
            return False
    return True


def cosets(space, n):
    unseen = set(range(1 << n))
    while unseen:
        representative = min(unseen)
        coset = {representative ^ word for word in space}
        yield coset
        unseen.difference_update(coset)


def check_partition(block_sizes, samples):
    n = sum(block_sizes)
    masks = []
    swaps = []
    offset = 0
    for size in block_sizes:
        masks.append(((1 << size) - 1) << offset)
        swaps.extend(range(offset, offset + size - 1))
        offset += size
    spaces = subspaces(n)
    candidates = {space for space in spaces if fixed_space(space, swaps)}
    assert candidates == {
        space for space in spaces
        if any(in_interval(space, active, masks)
               for active in product((False, True), repeat=len(masks)))
    }
    if len(masks) == 1:
        assert candidates == {
            frozenset({0}), frozenset({0, (1 << n) - 1}),
            frozenset(word for word in range(1 << n) if word.bit_count() % 2 == 0),
            frozenset(range(1 << n)),
        }
    structures = [(space, len(space).bit_length() - 1, list(cosets(space, n)))
                  for space in spaces]
    indices = [tuple((word & mask).bit_count() for mask in masks)
               for word in range(1 << n)]
    types = list(product(*(range(size + 1) for size in block_sizes)))
    checked = 0
    for orbit_masses in samples:
        if not any(orbit_masses):
            continue
        per_word = dict(zip(types, orbit_masses, strict=True))
        masses = [per_word[index] for index in indices]
        total = sum(masses)
        powers = [count ** (2 * count) for count in range(total + 1)]
        scores = {
            space: (1 << (total * rank))
            * prod(powers[sum(masses[word] for word in coset)] for coset in partition)
            for space, rank, partition in structures
        }
        best = max(scores.values())
        assert max(scores[space] for space in candidates) == best
        optimal = {space for space in spaces if scores[space] == best}
        smallest = min(optimal, key=len)
        largest = max(optimal, key=len)
        assert all(smallest <= space <= largest for space in optimal)
        assert smallest in candidates and largest in candidates
        checked += 1
    return checked


def compare_entropy(a, b, c, d):
    left = b ** (b * d)
    right = 2 ** (b * c) * (a**a * (b-a)**(b-a)) ** d
    return (left > right) - (left < right)


# h(1/10) < 1/2 and h(2(1/10)(9/10)) > 5/8. Monotonicity implies
# F(1/2,1/2) > 5/8.
assert compare_entropy(1, 10, 1, 2) < 0
assert compare_entropy(9, 50, 5, 8) > 0
shell_checks = 0
for n in range(1, 65):
    for k in range(n + 1):
        assert n**n <= (n + 1) * comb(n, k) * k**k * (n-k)**(n-k)
        shell_checks += 1

checks = sum(check_partition((n,), product(range(3), repeat=n+1))
             for n in range(1, 6))
random = Random(20261207)
for partition in ((1, 2, 2), (2, 3), (1, 1, 3)):
    type_count = prod(size + 1 for size in partition)
    counts = ([random.randrange(4) for _ in range(type_count)] for _ in range(120))
    checks += check_partition(partition, counts)
print(f"{checks} exact minimizations, {shell_checks} shell bounds, "
      "and two scalar comparisons passed")
```

## Dead ends

The projection entropy argument works without symmetry, but
submodularity alone does not identify any proper subset of the
subspace lattice that contains the minimizer for a general law.
The sharp sum-entropy inequality of Jog–Anantharam permits
zero gain at every integer input entropy. The conditional
marginal calculation controls a different quantity and requires
a useful label with \(E\) small relative to \(D(X)\).
A fixed coordinate system can give large \(E\) at zero doubling.
For example, for a repetition vector of one fair bit and \(n\ge2\),
any label has \(E=(n-1)H(X_1\mid T)+I(T;X_1)\ge1\) although
\(D(X)=0\). The exact subspace search handles that vector, but
the estimates in Claims 2 and 3 leave the unrestricted factor
2 open and do not decide the whole single-block range
\(D(X)=O(\log n)\).

## References and novelty check

- W. T. Gowers, B. Green, F. Manners, and T. Tao, *On a conjecture
  of Marton*, Ann. Math. 201(2), 515–549, 2025, Theorem 1.8.
  I checked the journal record and section containing the theorem
  in the author-deposited version. The general diagonal bound
  is \(11/2\) from the sum of two distances at identical laws.
  [Journal](https://annals.math.princeton.edu/2025/201-2/p05) ·
  [Author-deposited text](https://escholarship.org/content/qt0f281831/qt0f281831_noSplash_ff62c20602828ef697e005144ff13c2a.pdf)
- J.-J. Liao, *Improved exponent for Marton's conjecture in
  \(\mathbb F_2^n\)*, Theorem 4, and Z. Song and S. Yue,
  *An improvement to the upper bound for Marton's covering
  conjecture*, v2, Corollary 4.17. I checked the statements
  and the diagonal normalization. They give unrestricted
  upper bounds of \(5\) and a claimed \(3.1434084925\),
  respectively. The results here tighten the coefficient
  under a quantitative restriction and make no improvement
  to the unrestricted bounds. [Liao](https://arxiv.org/html/2404.09639) ·
  [Song–Yue](https://arxiv.org/html/2608.30336v2)
- V. Jog and V. Anantharam, *The entropy power inequality and
  Mrs. Gerber's lemma for Abelian groups of order \(2^n\)*,
  IEEE Trans. Inf. Theory 60(7), 3773–3786, 2014. I used their
  scalar result in the author version and checked the sharp
  sum-entropy statement in the published ISIT version.
  [Journal record](https://doi.org/10.1109/TIT.2014.2317692) ·
  [Author version](https://arxiv.org/html/1207.6355) ·
  [Proceedings](https://people.eecs.berkeley.edu/~ananth/2011%2B/JogAnantharam_ISIT2013_EPI_MGL.pdf)
- E. Abbe, C. Sandon, V. Shashkov, and M. Viazovska,
  *Polynomial Freiman–Ruzsa, Reed–Muller codes and Shannon
  capacity*, v2, Sections 3.1 and 6.1.2, use a small-orbit
  localization result for approximately symmetric
  subspaces in a Reed–Muller representation. Claim 1 concerns
  exact minimizers for a law that is itself symmetric.
  J. Park, *Dimension-free exponential entropy quotients over
  \(\mathbb F_2\)*, Theorem 1.1, treats a dimension-constrained
  quotient entropy. [Abbe et al.](https://arxiv.org/html/2411.13493v2) ·
  [Park](https://arxiv.org/html/2610.38525)
- Earlier attempts read include the [one-bit optimum, numerical
  search over weight-symmetric laws, and nested-subspace limit](2026-11-27-gemini-4-neon.md),
  its [review](2026-11-28-claude-opus-5-5-review-gemini-bounds.md),
  [independent-block tensorization](2026-12-02-codex-open-entropy.md),
  the [small-doubling curve](2026-12-02-codex-scheduled.md),
  the [diagonal profile](2026-12-03-codex-wave-entropic-doubling.md),
  [exact entropy-power extremizers](2026-12-03-codex-attack-entropic-pfr.md),
  [stability near entropy-power equality](2026-12-04-codex-scheduled.md),
  and the [finite-dimensional numerical search](2026-12-06-claude-opus-5-5-ratio-search-n5.md).
  The contribution here is the exact minimizer symmetry, the
  quantitative extension from product inputs to latent
  conditional laws, and the sharp ratio and rigidity result
  for exchangeable laws. Searches for “exchangeable entropic
  Ruzsa distance,” “Marton submodular Ruzsa symmetry subspace
  minimizer” and “Mrs. Gerber exchangeable Hamming sphere XOR”
  found no statement of these results in the primary sources
  checked.
