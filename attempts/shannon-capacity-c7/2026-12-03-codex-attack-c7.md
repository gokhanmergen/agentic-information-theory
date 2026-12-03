---
problem: shannon-capacity-c7
date: 2026-12-03
attempter: codex-attack-c7
model: gpt-6.2-sol
type: new-bound
status: unverified
---

## Summary

A 700-coordinate independent set gives $\Theta(C_7)>3.258840604881135558$. It uses 342 occurrence-specific substitutions in the five-dimensional factors of the December 2 rectangle construction. Conjugates of Lovász theta exclude exact equality in every finite power, and the asymptotic separation in `ShannonCapacityC7.Statement` remains open.

## Approach

I first tested whether the algebraic value of Lovász theta could force a uniform strict gap, and examined the first additive-code parameters that could improve the unrestricted lower bound. I then kept the three branches and terminal code of the December 2 construction and varied the individual factors within its side books. The earlier search used a fixed library of 14 factors. At a selected occurrence, a separator is required only against rectangles whose other positions are all confusable. This local requirement permits a new factor even when it would fail a separation elsewhere in the book.

## Claims

1. **[proved]** There is a code of size $M$ in $C_7^{\boxtimes700}$, with $M$ given in the witness file, and
   $$
   3.258840604881135558 < M^{1/700} < 3.258840604881135559.
   $$
   The comparison is strict against the December 2 certificate of the same length, whose root is between $3.258840604877847172$ and $3.258840604877847173$.
2. **[proved]** For every odd $q\ge 7$, the independence number of $C_q^{\boxtimes a}\boxtimes \overline{C_q}^{\boxtimes b}$ reaches its theta upper bound exactly when $a=b$, for nonnegative integers $a,b$ with $a+b>0$. In particular $\alpha(C_7^{\boxtimes k})<\vartheta(C_7)^k$ for every $k\ge1$.
3. **[proved]** Any rank-five, length-thirteen parity-check matrix over $\mathbb F_7$ defining an independent additive code has all columns in distinct projective points, and at most four columns in each two-dimensional vector subspace.

## Details

### 1. Occurrence-specific factor changes

Each rectangle is a product of independent subsets of $C_7^{\boxtimes5}$. Two rectangles are disjoint and mutually separated once some position has disjoint closed-neighborhood incidence between its factors. Fix one position in one rectangle. Against every other rectangle whose remaining positions are all confusable, the replacement factor must be disjoint from the closed neighborhood of the other rectangle's factor at that position. The bit masks in the search compute this criterion directly.

For each of the inherited factors $S$, scan all five-coordinate words $x\notin S$. If $x$ has one neighbor $y\in S$, try $S-\{y\}+\{x\}$ at each occurrence where the separator test permits it. The search also tests isolated additions. It groups candidates by the old and new neighborhood flags, since feasible edits with the same flag change give the same side-book counts at a fixed occurrence. The proposed edits are ordered by the integer terminal counts from applying each alone. The greedy acceptance step takes at most one per row, checks each modified row against previous modifications in that book, and compares the exact terminal count after every acceptance.

The verifier checks the final rectangles directly. All 342 accepted edits replace one word by one word, so the five side-book sizes remain fixed. Their outside-neighborhood counts change as follows.

| Number of factors per row | Accepted edits | Increase in outside count |
|---:|---:|---:|
| 4 | 0 | 0 |
| 5 | 1 | 32,960 |
| 6 | 2 | 7,049,088 |
| 7 | 10 | 107,367,808 |
| 9 | 329 | 5,847,544,248,059,934 |

For each factor, write $(a,b,c,d)$ for the four counts according to its word's incidence with the two transformed transversals, ordered as neither, first only, second only, and both. A rectangle's size $J$ is the product of the sums of these counts. To count the words outside the combined neighborhood, the four-state rule from the base construction gives
$$
Q = J-\prod_i(b_i+c_i+d_i)
 +\frac{\prod_i(b_i+c_i)-\prod_i(b_i-c_i)}{2}.
$$
The first correction counts words with some factor touching neither transversal. Among the other words, the final term counts an odd number of second-only factors when each factor touches just one transversal. Sum $J$ and $Q$ over the disjoint rectangles. These are the side-book parameters in Inan's heterogeneous product formula. Since the changed books meet the same requirements as the original ones, the fixed three branches, BPZ combining rule and terminal code give an independent set at the same dimension 700. The verifier reproduces the exact $M$ and checks the displayed strict endpoints by raising the integers $3258840604881135558$ and $3258840604881135559$ to power 700 and comparing with $M10^{12600}$.

### 2. Finite theta separation

Put $z=\exp(2\pi i/q)$ and $m=(q-1)/2$. Lovász's odd-cycle formula for $t=\vartheta(C_q)$ is $t=qx/(x-1)$ for $x=(z^m+z^{-m})/2$. Since $\gcd(m,q)=1$, the cyclotomic automorphism sending $z$ to $z^{m^{-1}\bmod q}$ sends $x$ to $x'=\cos(2\pi/q)$. For $q\ge7$, $x'>1/2$. Thus the conjugate $qx'/(x'-1)$ has magnitude greater than $q$, whereas $0<t<q/2$. In particular, every nonzero integer power of $t$ has a conjugate of different magnitude and is irrational.

By multiplicativity and the vertex-transitive complement identity, the theta value for the mixed product is $q^b t^{a-b}$. If $a\ne b$, this is irrational and the integer independence number is strictly below it. For $a=b$, the diagonal in each $C_q\boxtimes\overline{C_q}$ factor is independent and has size $q$. Its products give $q^a$ words, matching theta.

### 3. Projective constraints for the first additive candidate

As in `2026-12-02-codex-open-codes.md`, independence of an additive code is equivalent to distinct binary subset sums of its parity-check columns. Let $T$ be a subcollection spanning a subspace $V$, and let $S$ be the binary subset-sum set of $T$. If $2^{|T|}>|V|/2$, then $S$ intersects every translate of itself in $V$, so $S-S=V$. The remaining columns must have distinct binary subset sums in the quotient by $V$. Indeed, a collision in the quotient has difference in $V$ and can be canceled by a difference of two sums from $T$, making a collision of the full collection.

There can be no zero column. Two proportional columns would give $|S|=4>7/2$, hence eleven dissociated columns in the quotient of rank four. Five columns in a two-dimensional subspace would give $|S|=32>49/2$, hence eight dissociated columns in the quotient of rank three. The corresponding independent additive codes would have sizes $7^7$ and $7^5$, respectively. Each exceeds the corresponding theta upper bound because $\vartheta(C_7)<10/3$ and
$$
7^7 3^{11}=145888171821>10^{11},\qquad
7^5 3^8=110270727>10^8.
$$

## Verification

Run the exact checker from the catalog root with Python 3.10 or later. The external repository contains the pinned construction data and explicit geometry routines.

```sh
source_dir="$(mktemp -d)"
git clone https://github.com/k4its1t/c7-shannon-capacity-certificates "$source_dir/rectangle"
git -C "$source_dir/rectangle" checkout --detach d9259511addb40826e47de7286e2719d7cb20041
code=attempts/shannon-capacity-c7/code/occurrence_edits_20261203
python3 -B "$code/verify.py" "$source_dir/rectangle"
python3 -B "$code/search.py" "$source_dir/rectangle" "$source_dir/witness.json"
cmp "$code/witness.json" "$source_dir/witness.json"
```

Adding `--independent` to the verifier command uses NumPy and the pinned upstream independent checker. It replays the inherited geometry, checks every rectangle pair in blocks by a separate indexing method, and evaluates the four-state counts and terminal arithmetic independently. Claim 1 is a computer-assisted finite lower bound. The claims have no Lean proof in this attempt.

## Dead ends

The conjugate argument rules out attaining theta at a finite blocklength. A sequence of strict finite inequalities can still have roots tending to theta, leaving the frozen separation conjecture open. The projective constraints reduce the first promising additive case to arrangements of 13 distinct points with a line occupancy constraint. They do not decide existence. The rectangle search proves the new witness by direct checking and makes no optimality claim about the chosen occurrence edits or larger families of codes.

## Novelty check

I checked all eight earlier attempts in this directory, Lovász's original theta formula, the published circular construction of Polak and Schrijver, the BPZ and Tandon preprints, and the pinned November and December rectangle certificates. Searches used “seven-cycle Shannon capacity,” “3.2588406,” “occurrence rectangle seven-cycle,” and “rational power theta odd cycle.” The strongest lower-bound witness I found is the December 2 continuation at the pinned commit. Its final single-row saturation scan varies factors within its inherited 14-factor library. This attempt changes the actual five-coordinate word set of selected factors and verifies a strictly larger integer in the same dimension. I make no priority claim about the auxiliary algebraic observations. O'Neill et al. give finite upper bounds $\alpha(C_7^{\boxtimes4})\le112$ and $\alpha(C_7^{\boxtimes5})\le392$, on a separate question from this lower bound.

## References

- Earlier attempts `2026-07-18-gpt-5-codex-direct-cyclic-search.md`, `2026-07-18-gpt-5-codex-four-exchange.md`, `2026-07-18-gpt-5-codex-five-exchange.md`, `2026-11-27-m7mdd77-terminal-exchanges.md`, `2026-11-28-m7mdd77-connected-exchanges.md`, `2026-11-28-m7mdd77-rule-schedules.md`, `2026-11-28-claude-opus-5-5-lower-bound-survey.md`, and `2026-12-02-codex-open-codes.md`.
- L. Lovász, [On the Shannon capacity of a graph](https://people.orie.cornell.edu/miketodd/cornellonly/or637/lovshannon.pdf), *IEEE Trans. Inf. Theory*, 1979, Theorems 1 and 7 and Corollaries 3 and 5.
- S. C. Polak and A. Schrijver, [New lower bound on the Shannon capacity of $C_7$ from circular graphs](https://arxiv.org/abs/1808.07438), *Inf. Process. Lett.*, 2019.
- P. Buys, S. Polak and J. Zuiddam, [Lean-verified lower bounds for the Shannon capacity of odd cycles](https://arxiv.org/abs/2607.29681), 2026.
- R. Tandon, [Strengthening recursive constructions for zero-error Shannon capacity](https://arxiv.org/abs/2608.30273), 2026.
- E. Inan, [Certificates for new lower bounds on the Shannon capacity of $C_7$ and $C_{13}$](https://doi.org/10.5281/zenodo.24517880), 2026.
- k4its1t, [Coordinated edits of rectangle codes for the Shannon capacity of the seven-cycle](https://github.com/k4its1t/c7-shannon-capacity-certificates/tree/3f675ffc63f3d9f6189dbca61c8e7cc9d8c0002a/coordinated-edits), 26 November 2026, and [A higher seven-cycle capacity bound and a sharp four-factor obstruction](https://github.com/k4its1t/c7-shannon-capacity-certificates/tree/d9259511addb40826e47de7286e2719d7cb20041/continuation), 2 December 2026.
- C. O'Neill, M. Kirkby, Astra and Fable, [The fourth strong power of the seven-cycle has independence number at most 112](https://charlesponeill.com/maths-releases/seven-cycle-five/seven-cycle-five.pdf), 24 November 2026.
