---
problem: sperner-capacity-directed-graphs
date: 2026-12-03
attempter: codex-attack-sperner
model: gpt-6.2-sol
type: new-bound
status: unverified
---

## Summary

For a uniform random tournament $T_n$, its exponential Sperner capacity is $O(n/(\ln n)^{\log_3 2})$ with high probability, improving the previous $O(n/\sqrt{\ln n})$ estimate. The largest length-two Sperner code has $(4+o(1))\log_2 n$ words with high probability. Neither result resolves Alon's conjectured $O(\log n)$ bound on capacity.

## Approach

I tested a direct rank upper bound and a direct lower-bound construction from the second power, the same power used for Alon's extremal tournaments. The rank approach has a deterministic square-root obstruction, even for block matrices and power graphs. It still improves the earlier estimate if the embedded pieces prescribe only the directions forced by the support of a sparse fitting matrix. For the second power, opposite orientations in the two positions lead to a count of partial anti-isomorphisms.

## Claims

1. **[proved]** With probability tending to one, $T_n$ has a binary fitting matrix of rank $O(n/(\ln n)^{\log_3 2})$. Consequently $2^{\Sigma(T_n)}$ is at most that order with high probability.
2. **[proved]** For every $\varepsilon>0$, with probability tending to one the largest Sperner code in $T_n^2$ has size between $(4-\varepsilon)\log_2 n$ and $(4+\varepsilon)\log_2 n$.
3. **[proved]** Let $T$ be any tournament on $n$ vertices and let $T^k$ have an arc if at least one of the $k$ coordinates supplies the arc. A block fitting matrix over any field with diagonal blocks $I_d$ and zero blocks on arcs of $T^k$ has rank at least $d\,n^{k/2}$. Thus the tensor upper bound supplied by any such certificate, normalized by block size and power, is at least $\sqrt n$.

## Details

### 1. Packing sparse matrices

A scalar fitting matrix $M$ has nonzero diagonal and $M_{uv}=0$ on each arc $u\to v$. Each Sperner code $S$ of length $k$ indexes an invertible diagonal submatrix of $M^{\otimes k}$. This gives $|S|\le(\operatorname{rank}M)^k$ and $2^{\Sigma(T)}\le\operatorname{rank}M$.

Use the construction of Friesen, Hamed, Lee, and Theis in characteristic two. Write $q=2^s$, $r=q+1$, and $m=qr+1$ for an integer $s\ge 1$. Let $f$ be the binary sequence satisfying $f(0)=1$, $f(1)=\cdots=f(r-1)=0$, and $f(j+r)=f(j)+f(j+1)$. Extend the sequence in both directions by this recurrence. Its circulant matrix $M_{ij}=f(i-j)$, $0\le i,j<m$, has rank at most $r$ and satisfies $M_{ij}M_{ji}=0$ off the diagonal. These are Lemmas 4.2–4.4 of the author version. To see the period directly, write $\mathcal S$ for the shift. On $f$, $\mathcal S^r=1+\mathcal S$, so $\mathcal S^{qr}=1+\mathcal S^q$ by the characteristic-two binomial identity. Multiplying by $\mathcal S$ gives $\mathcal S^m=\mathcal S+\mathcal S^r=1$ on $f$.

Each row and column has exactly $3^s+1$ nonzero entries. To count these, partition the period into $q$ blocks $jr,\ldots,(j+1)r-1$ for $0\le j<q$, and the final position $qr$. The recurrence gives
$$
f(jr+a)=\sum_{b=0}^j \binom jb f(a+b)
$$
for nonnegative $a,j$, with results interpreted modulo two. For $0\le a\le r-1-j$, this equals $1$ at $a=0$ and $0$ elsewhere. The other entries in block $j$ have indices $(j+1)r-i$ with $1\le i\le j$ and values $\binom ji$ modulo two. Indeed, for $1\le i\le j$ the recurrence adds $f(jr-i)$ and $f(jr-(i-1))$. These are the preceding block's binomial entries, counting an out-of-range term at $i=j$ as zero by the initial part of block $j-1$, and the term at $i-1=0$ as $f(jr)=1$. The endpoint $f(qr)=1$ also follows from the recurrence. Over the integers $0\le j<2^s$, the number of odd binomial coefficients in row $j$ is $2^{\operatorname{popcount}(j)}$, by factoring $(1+x)^j$ over $\mathbb F_2$ according to the binary digits of $j$. Summing gives $3^s$, and the endpoint contributes one.

An off-diagonal nonzero $M_{ij}$ requires that $j\to i$ be the tournament direction. Since $M_{ij}M_{ji}=0$, this imposes at most one direction per pair. With the two constant support sizes, the oriented graph of these requirements has maximum total degree at most $2\cdot 3^s$. Free pairs can take either direction in the host.

For the random host, use the density event in [the previous packing attempt](2026-12-02-codex-open-codes.md). Write $L_0=\lceil100\ln n\rceil$. With probability tending to one, every ordered pair of disjoint sets of size $L_0$ has at least $L_0^2/3$ arcs from the first set to the second. For each pair the failure probability is at most $\exp(-L_0^2/18)$ by Hoeffding's inequality, and the number of pairs is at most $n^{2L_0}$. On this event, for any $B$ with $|B|\ge L_0$, at most $L_0-1$ external vertices have fewer than $|B|/3$ outgoing neighbors in $B$. Otherwise, choose $L_0$ such external vertices and average over $L_0$-subsets of $B$ to contradict the event. The same holds for incoming neighbors.

Take $s=\lfloor\log_3((\ln n)/20)\rfloor$, for sufficiently large $n$. Then $D=2\cdot3^s\le(\ln n)/10$. In any host subset of size at least $\lceil\sqrt n\rceil$, assign disjoint candidate sets of size at least $\lfloor\sqrt n/m\rfloor$ to the $m$ embedding positions. At each step choose a vertex in its current candidate set with at least one third of the required incoming or outgoing neighbors in every future constrained candidate set. There are at most $D$ such conditions, so fewer than $DL_0$ vertices are bad. After the choice, shrink the respective future sets to the required neighbors. Each set shrinks at most $D$ times during the entire procedure. Its minimum size is at least $3^{-D}\lfloor\sqrt n/m\rfloor$, which exceeds $(D+1)L_0$ for large $n$ since $m$ is polylogarithmic and $D\ln 3\le(\ln 3)\ln(n)/10$. This completes the embedding with all required arcs. The corresponding copy of $M$ fits the induced tournament regardless of the other arc orientations.

Repeatedly remove copies until fewer than $\lceil\sqrt n\rceil$ vertices remain. A block diagonal matrix made of these fitting matrices and the identity on the remaining vertices fits the entire tournament. Its rank is at most
$$
\frac{n}{m}r+\lceil\sqrt n\rceil
=O\!\left(\frac{n}{(\ln n)^{\log_3 2}}\right),
$$
because $r/m\le 1/q$ and $q=2^s=\Theta((\ln n)^{\log_3 2})$. This yields the all-blocklength capacity bound.

### 2. Largest two-coordinate codes

A length-two Sperner code of size $a$ has injective projections $f,g:[a]\to[n]$, since two codewords coinciding in one coordinate cannot be distinguished in both directions by a single tournament edge. For each pair of indices, the two ordered image pairs must point in opposite directions. Equivalently the map $f(i)\mapsto g(i)$ reverses the orientation of every pair in its projection. The converse also holds.

**Upper bound.** Fix an injection pair $f,g$. Let $b$ be the size of the intersection of their image sets and put $E_a=\binom a2$. Assign one independent fair orientation bit to each unordered pair of vertices. The event that $f,g$ reverse every pair gives $E_a$ binary parity equations, one relating the bit for $\{f(i),f(j)\}$ to that for $\{g(i),g(j)\}$. The right-hand parity in each equation accounts for the choice of reference orientation. Draw a directed edge from the first variable to the second for each equation. By injectivity each variable has indegree and outdegree at most one, so components are paths and directed cycles, including loops. A path contributes one independent equation per edge, and a cycle of length $h$ contributes $h-1$ if consistent. An inconsistent system has probability zero.

A consistent loop must come from swapping two vertices of the common image, because fixing both vertices imposes contradictory directions. Distinct such swaps use disjoint vertices, giving at most $b/2$ loops. All variables on cycles correspond to unordered pairs inside the overlap, and each remaining cycle uses at least two distinct variables. Thus the count of cycles is at most $\tfrac12\binom b2+\tfrac14 b$. The probability that $f,g$ work is at most $2^{-E_a+\frac12\binom b2+b/4}$.

The number of candidate injection pairs with an overlap of size $b$ is at most $n^{2a-b}\binom ab a^b$, by choosing $f$, the overlapping positions of $g$, and their values in $f([a])$. Set $a=\lceil(4+\varepsilon)\log_2 n\rceil$. With $x=b/a$ and $L=\log_2 n$, the base-two logarithm of the union bound summand is at most
$$
(2a-b)L-\frac{a^2}{2}+\frac{b^2}{4}+O(a\log a)
\le aL\bigl(x^2-x-\varepsilon/4\bigr)+O(a\log a).
$$
The last inequality uses $a\ge(4+\varepsilon)L$ and $1/2-x^2/4\ge 1/4$. Its leading coefficient is negative uniformly over $0\le x\le1$. Summing over $b$ gives $o(1)$. The absence of a code of size $a$ excludes every larger size since subsets of codes remain codes.

**Lower bound.** Use two disjoint sets of size $N=\lfloor n/2\rfloor$ and independently choose injection images in the first and second set. Write $Z$ for the number of ordered pairs of injections from $[a]$ into the two sets that reverse all pair orientations. For each pair the reversing event has probability $2^{-E_a}$ by independence. For two candidates, let $b_1,b_2$ be the overlap sizes between their images in the first and second sets, respectively. Their joint equation graph is the union of two matchings between the orientation variables in the first and second sets. It is a bipartite multigraph of maximum degree two. A cycle requires variables from both matchings on both sides and loses one independent equation if consistent, including the case of two parallel edges. The number of cycles is at most $\binom{\min(b_1,b_2)}2$, since different cycles are vertex-disjoint and every variable on a cycle belongs to both candidates. Thus the joint probability is at most $2^{-2E_a+\binom{\min(b_1,b_2)}2}$.

For a fixed first candidate and an independently uniform second candidate, the overlap sizes in the two sets are independent. In either set, the probability of overlap exactly $b$ is at most $(a^2/(N-a))^b$, by a union bound over specified vertices in the first image appearing in the second. Since $\binom{\min(b_1,b_2)}2\le a(b_1+b_2)/4$, this gives
$$
\frac{\mathbb E Z^2}{(\mathbb E Z)^2}
\le
\sum_{b_1,b_2=0}^{a}
\left(\frac{a^2 2^{a/4}}{N-a}\right)^{b_1+b_2}
=1+o(1)
$$
for $a=\lfloor(4-\varepsilon)\log_2 N\rfloor$ and any fixed $0<\varepsilon<4$. The second moment bound implies $\Pr[Z>0]\to1$. Starting with a smaller positive $\varepsilon$ absorbs the floor and the substitution of $N$ for $n$ to give the claimed lower bound. The upper bound can likewise start with a smaller tolerance.

### 3. Rank obstruction at every power

The underlying graph of $T^k$ is complete, as two distinct words differ in some coordinate. Thus at least one of $M_{xy},M_{yx}$ vanishes for every distinct pair of word indices. In $M\otimes M^{\mathsf T}$ restrict the indices to pairs from the same word, allowing all $d^2$ pairs of block coordinates. The $(x,y)$ block of the restriction is $M_{xy}\otimes M_{yx}^{\mathsf T}$. The restriction is an identity of size $n^kd^2$, because the off-diagonal blocks vanish. Therefore $\operatorname{rank}(M)^2\ge n^kd^2$. The associated certificate upper bound would be $(\operatorname{rank}(M)/d)^{1/k}$, which is at least $\sqrt n$. Indeed tensor powering the block fitting matrix and restricting to any Sperner code yields an identity with $d^j$ entries per codeword at blocklength $j$ in $T^k$, and the exponential capacity of $T^k$ is the $k$th power of that of $T$.

## Verification

I checked the characteristic-two matrix construction and rank bound against the published article's author version, proved the support count, and used only the directions forced by this support in the embedding. The moment proof distinguishes disjoint projections, which suffice for the lower bound, from arbitrary overlaps of projections in a single tournament, which the upper bound must allow. These are mathematical arguments for the random model in the frozen statement. They have no Lean formalization.

I searched for “Sperner capacity random tournament upper bound”, “random tournament anti-isomorphism maximum common induced”, and “fooling-set matrix sparse support random tournament”, checked Alon's paper and survey, the recent random-graph isomorphism literature, and all four prior attempts. The packing argument extends the previous $O(n/\sqrt{\ln n})$ estimate by prescribing a sparse oriented support on a larger set. The two-coordinate result uses ideas related to maximum common induced subgraphs of two independent random graphs, with an extra overlap analysis for the two projections in a single tournament. I did not find these tournament bounds in the sources checked.

## Dead ends

An ordinary or block fitting-rank bound on the full tournament or on any full power cannot reach the conjectured logarithmic scale by Claim 3. Partitioning before fitting allows the sparse-support improvement in Claim 1. Its logarithmic saving leaves a gap to the conjecture. At the other end, the square-code construction featured in Alon's extremal arguments yields only $\Theta(\sqrt{\log n})$ as a capacity lower bound in the uniform random model by Claim 2, below the transitive subtournament bound. This leaves code lengths beyond two and converses other than full-power fitting rank to be addressed.

## References

- N. Alon, “On the capacity of digraphs,” *Eur. J. Combin.*, 1998, especially Theorems 1.2–1.3 and Conjecture 4.1. [Author copy](https://web.math.princeton.edu/~nalon/PDFS/sperner1.pdf).
- N. Alon, “Graph powers,” 2002, Section 5. [Author copy](https://web.math.princeton.edu/~nalon/PDFS/cap2.pdf).
- M. Friesen, A. Hamed, T. Lee, and D. O. Theis, “Fooling-sets and rank,” *Eur. J. Combin.*, 2015, Section 4. [Author version](https://arxiv.org/abs/1208.2920).
- S. Chatterjee and P. Diaconis, “Isomorphisms between random graphs,” *J. Combin. Theory B*, 2023. [Published article](https://www.sciencedirect.com/science/article/abs/pii/S0095895623000023).
- E. Surya, L. Warnke, and E. Zhu, “Isomorphisms between dense random graphs.” [Revised author version](https://mathweb.ucsd.edu/~lwarnke/GraphIsomorphism_draft.pdf).
- Prior attempts [2026-11-28-claude-opus-5-5-survey-small-tournaments.md](2026-11-28-claude-opus-5-5-survey-small-tournaments.md), [2026-11-29-m7mdd77-alon-degree-bound.md](2026-11-29-m7mdd77-alon-degree-bound.md), [2026-11-30-claude-opus-5-5-kov-eight-open-digraphs.md](2026-11-30-claude-opus-5-5-kov-eight-open-digraphs.md), and [2026-12-02-codex-open-codes.md](2026-12-02-codex-open-codes.md).
