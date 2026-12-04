---
problem: graph-entropy-subadditivity
date: 2026-12-03
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

A one-symbol delay converts any one-use independent code for a strong product into an asymptotic code for the corresponding OR product. For a graph and its complement this yields the exact independence numbers of all strong powers of their OR product when the graph is vertex-transitive. In particular, the Schläfli pair in `2026-12-03-codex-attack-graph-entropy.md` cannot separate the two product capacities.

The same code applied to stationary Markov paths proves the stronger co-entropy comparison from that attempt for **every equal-marginal coupling** of the alphabets of a graph and its complement. The full edge-union inequality remains open.

## Approach

Write \(A\vee D\) for the OR product and \(A\boxtimes D\) for the strong product, both in the confusability convention. Write \(B(G,P)\) for the typical-set complementary graph entropy in the frozen Lean statement and \(c(G,P)\) for the base-two logarithm of the Shannon capacity within law \(P\). Marton's identity is \(B(G,P)=H(P)-c(G,P)\) in this convention.

The preceding product reduction asks whether
\[
 B(A\vee D,Q)\le B(A\boxtimes D,Q_A\otimes Q_D)
\]
for all \(A,D,Q\). Kripner et al.'s finite delay solves the lexicographic comparison by hiding an inner distinguishing symbol behind an equal outer symbol. The argument below uses a different implication for OR products. If one component distinguishes the preceding pair, a confusable output forces adjacency in the other component at the next input. In a one-use strong-product code that adjacency forces a new distinction, and the implication continues until a boundary coordinate.

## Claims

1. **[proved]** For nonempty \(A,D\), every \(n\ge1\) satisfies
   \[
   \alpha((A\vee D)^{\boxtimes n})
   \ \ge\ \alpha(A)\alpha(D)\,\alpha(A\boxtimes D)^{n-1}.
   \]
   More generally, for every nonempty graph \(X\),
   \(\Theta((A\vee D)\boxtimes X)\ge\alpha(A\boxtimes D\boxtimes X)\).
2. **[proved]** If a vertex-transitive graph \(A\) has \(m\ge1\) vertices, then
   \[
   \alpha((A\vee\overline A)^{\boxtimes n})
      =\alpha(A)\omega(A)m^{n-1}\qquad(n\ge1).
   \]
   Its Shannon capacity is \(m\), the same as that of \(A\boxtimes\overline A\). The OR product attains capacity at a finite power exactly when \(\alpha(A)\omega(A)=m\).
3. **[proved]** Let \(S\subseteq V(A)\times V(D)\) be independent in \(A\boxtimes D\). Write \(a(s),d(s)\) for its projections. Let \((S_0,S_1)\) have a joint law \(R\) on \(S^2\) with equal state marginals. If \(Q\) is the law of \((a(S_1),d(S_0))\), then
   \[
      c(A\vee D,Q)\ge H_R(S_1\mid S_0).
   \]
   Thus for every \(A\) and every coupling \(Q\) on \(V(A)^2\) with both marginals \(P\),
   \[
      B(A\vee\overline A,Q)\le H(P)
          = B(A\boxtimes\overline A,P\otimes P).
   \]
   At \(Q=P\otimes P\) there is equality throughout. Consequently the frozen edge-union
   inequality holds for the two projection lifts of \(A,\overline A\) at every such coupling.

## Details

### 1. Delaying one component

Say a pair of letters distinguishes if the letters are distinct and nonadjacent. Take an independent set \(S\) in \(A\boxtimes D\), and independent boundary sets \(I_A\subseteq V(A)\) and \(I_D\subseteq V(D)\). For \(s_i=(a_i,d_i)\in S\), \(1\le i<n\), emit the word
\[
       ((a_i,d_{i-1}))_{i=1}^{n},
       \qquad d_0\in I_D,\quad a_n\in I_A .
\]
This map is injective since every input component appears. Compare two input lists and suppose the output words are confusable at every coordinate. If \(d_{i-1},d'_{i-1}\) distinguish, a confusable output at \(i\) must have \(a_i\) adjacent to \(a'_i\). Equality of output pairs is impossible at that coordinate and there can be no \(D\)-edge. At an interior position the one-use strong code then forces \(d_i,d'_i\) to distinguish. At \(i=n\) the required \(A\)-edge contradicts the boundary independence.

It follows that no \(d_j,d'_j\), \(0\le j<n\), can distinguish. In particular \(d_0=d'_0\) by its boundary independence. If the interior lists differ, at their first differing index \(i\) the preceding \(D\)-symbols agree. Independence in \(A\boxtimes D\) gives a distinction in \(A\) at \(i\), since there is none in \(D\) at \(i\). Together with the preceding equality this distinguishes the output at \(i\). Hence the interior lists agree. Equality of the last \(A\)-symbols follows by boundary independence and the common \(d_{n-1}\). Thus all confusable lists are identical. Taking largest sets gives the first bound, including \(n=1\).

For the companion \(X\), use \(S\) independent in \(A\boxtimes D\boxtimes X\). Emit the \(X\)-symbols with their own \(A\)-symbols and choose a common final \(X\)-symbol. In any overall confusable pair, the two \(X\)-symbols are equal or adjacent at every position, so none of the distinctions forced by the interior strong code can come from \(X\). The same argument gives a code of size \(|S|^{n-1}\). Take roots and let \(n\) tend to infinity.

### 2. Exact powers of the OR product with the complement

Put \(J=A\vee\overline A\). The diagonal is independent in \(A\boxtimes\overline A\) and is a clique of size \(m\) in \(J\). Also \(\alpha(J)=\alpha(A)\alpha(\overline A)=\alpha(A)\omega(A)\). An independent set in the OR product has independent coordinate projections, and the product of independent sets attains the bound.

For a clique \(K\) of \(J\) and an independent set \(U\) of \(J^{\boxtimes n}\) with \(n\ge2\), the slice \(U\cap(K\times V(J)^{n-1})\) injects into an independent set by dropping the first coordinate. Indeed, the first letters are all pairwise equal or adjacent. Apply this to the images of the diagonal under a uniform random automorphism of \(J\). The OR product of two vertex-transitive graphs is vertex-transitive, so each fixed first letter has probability \(m/|V(J)|=1/m\) of lying in the image. Averaging the slices gives
\[
                  \alpha(J^{\boxtimes n})\le m\,\alpha(J^{\boxtimes(n-1)}).
\]
Claim 1 using the diagonal attains the resulting bound. The capacity and nonattainment statements follow directly from the formula. The diagonal and Lovász's vertex-transitive identity
\(\vartheta(A)\vartheta(\overline A)=m\) also give \(\Theta(A\boxtimes\overline A)=m\).

For a self-complementary vertex-transitive \(A\), the finite formula reads \(\alpha(A)^2m^{n-1}\) for \(A\vee A\), recovering the pentagon formula of `2026-11-27-gemini-4-neon.md`. The diagonal construction extends that case to arbitrary vertex-transitive graphs, including graphs without a complementing isomorphism. In particular, for the Schläfli graph the OR and strong capacities are both \(27\), so no Shannon-capacity upper bound below \(27\) exists for this candidate.

### 3. Stationary sources, including couplings with zeros

Let \(\pi\) be the common marginal of \(R\). Restrict to states with \(\pi>0\), and first assume \(R(s,t)>0\) for all retained pairs. Use the finite stationary chain with transition \(R(s,t)/\pi(s)\). For \(k\) interior states, fix \(d_0\) and \(a_{k+1}\) in the delay construction. The states can start with law \(\pi\) because fixing the boundary symbol \(d_0\) imposes no constraint on the first state.

By the finite-state ergodic theorem, empirical transition frequencies tend to \(R\). Also \(k^{-1}\) times the negative log probability of a path tends to \(h=H_R(S_1\mid S_0)\), by writing the log probability as the contribution of the initial state plus the sum of the transition log probabilities. For any fixed tolerance \(\varepsilon>0\) and \(\delta>0\), paths giving output types within \(\varepsilon\) of \(Q\) and having probability at most \(2^{-k(h-\delta)}\) have total probability tending to one. The two boundary output letters change the empirical law by at most \(4/(k+1)\) in \(\ell^1\) compared to the normalized empirical law of the internal transitions. Hence these paths give at least \((1-o(1))2^{k(h-\delta)}\) distinct independent output words in the neighborhood of \(Q\). Let \(k\) grow and then take the tolerances to zero to obtain Claim 3.

For general \(R\), use \((1-\eta)R+\eta\,\pi\otimes\pi\), \(\eta>0\), after restricting to the same support of \(\pi\). The pushed-forward laws converge to \(Q\) and the conditional entropies converge to \(h\). Given an arbitrary target type neighborhood about \(Q\), choose \(\eta\) sufficiently small that a neighborhood of the perturbed law lies inside it, and the resulting rate is as close to \(h\) as desired. This proves the bound even for reducible or periodic stationary laws.

For the complement pair, take \(S=\{(v,v):v\in V(A)\}\) and \(R(s,t)=Q(t,s)\) in vertex labels. Then \(h=H(Q)-H(P)\). Marton's identity yields \(B(A\vee\overline A,Q)\le H(P)\). On the independent law the strong product has
\[
 c(A\boxtimes\overline A,P\otimes P)
 \le \log_2\vartheta(A\boxtimes\overline A,P\otimes P)
 = \log_2\vartheta(A,P)+\log_2\vartheta(\overline A,P)
 =H(P).
\]
The first inequality is the probabilistic Lovász bound, the first equality is Vrana's independent-product rule, and the last equality is Marton's theta splitting identity. Thus the co-entropy of the strong product is at least \(H(P)\). By edge monotonicity it is at most the OR co-entropy at \(P\otimes P\), which is at most \(H(P)\) by the preceding delay argument. This proves both equalities. For the original edge-union
inequality take the two projection lifts on the common alphabet \(V(A)^2\). Their union
is \(A\vee\overline A\). Each lift preserves the base co-entropy at the projected law
by the independent-set blowup argument in `2026-12-03-codex-attack-graph-entropy.md`.
The sum of the two base co-entropies is at least the co-entropy of their strong product
at \(P\otimes P\), by separate typical-set colorings. The product comparison just proved
therefore implies the frozen inequality for these lifts.

## Dead ends

A delay of an entire block can fail on a higher-power strong code. For \(A=D=C_5\) with adjacency differences \(\pm1\) modulo five, take the following three length-two strong-code words, each displayed as its pair of columns:
\[
      s_0=(00,00),\qquad s_1=(00,21),\qquad s_2=(12,00).
\]
They are pairwise distinguishable in \((C_5\boxtimes C_5)^{\boxtimes2}\). Apply the one-block delay with zero boundary words to the lists \((s_0,s_0)\) and \((s_1,s_2)\). The former gives all zeros while the latter gives three output blocks of two pairs
\[
      ((0,0),(0,0)),\qquad ((1,2),(2,1)),\qquad ((0,0),(0,0)).
\]
Each of the two nonzero pairs has an edge in one of its components and masks the other component's distinction. The output words are adjacent. This obstructs obtaining the full strong capacity by taking large input blocks in Claim 1. For \(C_5^{\vee3}\), grouping two pentagons as one factor gives a one-use strong independence number of \(10\). The fractional clique cover of \(C_5^{\vee2}\) by its five-cliques has weight \(5\), so the slice bound times \(\alpha(C_5)=2\) gives the upper bound. For the lower bound, vary \((u,v,2v)\) with \(u\in\{0,2\}\) and \(v\in\mathbb Z_5\), grouping the first two entries as the OR factor. Thus this substitution still gives the known lower bound \(10\) and leaves the OR-cube test open.

## Verification

The general arguments above are analytic. The following exact replay constructs and checks the delayed code for every pair of three-vertex graphs, checks larger powers for cyclic complement pairs, and checks the block-delay counterexample. It uses only the Python standard library and replayed 1,019,379 shifted word pairs.

~~~python
from itertools import combinations, product


def independent(vertices, adjacent):
    return all(not adjacent(x, y) for x, y in combinations(vertices, 2))


def largest_independent(vertices, adjacent):
    for size in range(len(vertices), 0, -1):
        for subset in combinations(vertices, size):
            if independent(subset, adjacent):
                return subset
    raise AssertionError("empty alphabet")


def shifted(left_boundary, right_boundary, code, length):
    for interior in product(code, repeat=length - 1):
        first = tuple(a for a, _ in interior)
        second = tuple(d for _, d in interior)
        for a, d in product(left_boundary, right_boundary):
            yield tuple(zip(first + (a,), (d,) + second))


def or_power_adjacent(left, right, a, d):
    return left != right and all(
        pair == other or a(pair[0], other[0]) or d(pair[1], other[1])
        for pair, other in zip(left, right)
    )


def strong_power_adjacent(left, right, a, d):
    return left != right and all(
        (x == u or a(x, u)) and (y == v or d(y, v))
        for (x, y), (u, v) in zip(left, right)
    )


def check(a, d, left_boundary, right_boundary, code, lengths):
    checks = 0
    for length in lengths:
        words = tuple(shifted(left_boundary, right_boundary, code, length))
        assert len(set(words)) == len(words)
        for x, y in combinations(words, 2):
            assert not or_power_adjacent(x, y, a, d)
            checks += 1
    return checks


vertices = tuple(range(3))
edges = tuple(combinations(vertices, 2))


def adjacency(mask):
    chosen = {edge for i, edge in enumerate(edges) if (mask >> i) & 1}
    return lambda x, y: (min(x, y), max(x, y)) in chosen


checks = 0
for first, second in product(range(8), repeat=2):
    a, d = adjacency(first), adjacency(second)
    left = largest_independent(vertices, a)
    right = largest_independent(vertices, d)
    code = largest_independent(
        tuple(product(vertices, repeat=2)),
        lambda x, y: strong_power_adjacent((x,), (y,), a, d),
    )
    checks += check(a, d, left, right, code, range(1, 4))

for m in (5, 7, 9):
    def cycle(x, y):
        return (x - y) % m in (1, m - 1)

    def complement(x, y):
        return x != y and not cycle(x, y)

    labels = tuple(range(m))
    left = largest_independent(labels, cycle)
    right = largest_independent(labels, complement)
    diagonal = tuple((x, x) for x in labels)
    lengths = range(1, 5 if m == 5 else 4)
    checks += check(cycle, complement, left, right, diagonal, lengths)
    print(f"C{m}: {[len(left) * len(right) * m**(n - 1) for n in lengths]}")


def pentagon(x, y):
    return (x - y) % 5 in (1, 4)


columns = (((0, 0), (0, 0)), ((0, 0), (2, 1)), ((1, 2), (0, 0)))
words = tuple(tuple(zip(a, d)) for a, d in columns)
assert independent(words, lambda x, y: strong_power_adjacent(x, y, pentagon, pentagon))
delayed = tuple(shifted(((0, 0),), ((0, 0),), columns, 3))
# The ordered pair (s1, s2) is entry 5 in the lexicographic product.
flattened = tuple(pair for a, d in delayed[5] for pair in zip(a, d))
assert or_power_adjacent(((0, 0),) * 6, flattened, pentagon, pentagon)
print(f"{checks} exact shifted word-pair checks and one block-delay obstruction")
~~~

## References and novelty check

- G. Simonyi, [Perfect graphs and graph entropy. An updated survey](https://www.renyi.hu/~simonyi/perfhgp.pdf), §7.4, for the edge-union question and its definitions.
- E. Tuncel, J. Nayak, P. Koulgi, and K. Rose, [On complementary graph entropy](https://scl.ece.ucsb.edu/sites/default/files/publications/d09_5_0.pdf), *IEEE Trans. Inf. Theory* 55(6), 2537–2546, 2009, Theorem 1. Its mixed ordinary/complementary inequality is exactly the one-sided bound attributed to the earlier forest attempt in the catalog. Together with the perfect-graph identity it already gives the one-perfect-side conclusion. The results here concern the stronger product comparison.
- K. Marton, [On the Shannon capacity of probabilistic graphs](https://doi.org/10.1006/jctb.1993.1015), *J. Combin. Theory Ser. B* 57, 183–195, 1993. The operational duality and theta splitting used here are stated in Simonyi §7.4 and in P. Vrana, [Probabilistic refinement of the asymptotic spectrum of graphs](https://arxiv.org/html/1903.01857), §4.6. Vrana's Theorem 1.1 (P2) supplies independent-product additivity of the logarithmic theta refinement.
- I. Sason, [Shannon capacity and related graph invariants for lexicographic products](https://pmc.ncbi.nlm.nih.gov/articles/PMC13605312/), *Entropy* 28(9), 994, 2026, Theorem 6 and §6. Kripner et al., [A finite-delay code for lexicographic graph products](https://hub.valency.io/works/W_ej6ja5wf), October 2026, Lemma 3.1, resolve that lexicographic question by a block delay. Their distinction rule is different from the OR rule in Claim 1.
- L. Lovász, [On the Shannon capacity of a graph](https://people.orie.cornell.edu/miketodd/cornellonly/or637/lovshannon.pdf), *IEEE Trans. Inf. Theory* 25(1), 1–7, 1979, for the strong-product diagonal and the vertex-transitive theta identity.
- Prior attempts in this directory, particularly `2026-12-03-codex-attack-graph-entropy.md` for the product reduction and Schläfli test, `2026-11-27-gemini-4-neon.md` for the staggered forest construction, `2026-12-01-claude-opus-5-5-c5-or-power.md` for the OR cube, and `2026-12-02-codex-scheduled.md` for the rank barrier.

I searched “complementary graph entropy subadditivity union,” “Shannon capacity disjunctive OR product versus strong product,” “Shannon capacity disjunctive product complement diagonal,” and “finite-delay disjunctive Shannon capacity Kripner.” In the primary sources located I found the lexicographic delay, the classical strong-product diagonal, and the earlier relaxed co-entropy bound. I did not find the one-use OR delay, the resulting all-powers formula for a vertex-transitive complement pair, or the stationary coupling bound. These are analytic partial results. The frozen Lean statement remains open.
