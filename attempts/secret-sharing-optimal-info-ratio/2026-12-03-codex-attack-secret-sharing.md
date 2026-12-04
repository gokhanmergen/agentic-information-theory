---
problem: secret-sharing-optimal-info-ratio
date: 2026-12-03
attempter: codex-attack-secret-sharing
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

Simultaneous reverse substitution admits a contribution-factor bound governed by the largest inner information ratio, independently of the number of substituted participants. The recursive Csirmaz argument still cannot cross its critical threshold using grouped entropy or rank inequalities of fixed arity. The matching-selector lower bound also survives statistical leakage and imperfect reconstruction, while a counting bound limits how far its published certificate can compress the helpers.

## Approach

The frozen statement asks whether the normalized maximum share entropy divided by the number of participants is unbounded for finite, perfectly secure schemes. I tried the recursive Csirmaz route of Khazaei [1], which asks for a uniform reverse-factor improvement over the product of single-substitution bounds. Simultaneous conditioning gives a factor that avoids dependence on the number of blocks, but it deteriorates with the complexity of the inner structures. I also tested the matching-selector approach, including weakening its secrecy assumptions and encoding its selectors with overlapping helper bundles.

## Claims

1. **[proved]** Let \(\Omega=\Gamma[I\leftarrow (\Delta_i)_{i\in I}]\) substitute disjoint nontrivial structures \(\Delta_i\) for an arbitrary set \(I\) of important outer participants. For a normalized contribution vector \(c\) of \(\Omega\), write \(c^{(i)}\) for its \(i\)-th inner block, \(m_i=\min_{q\text{ important in }\Delta_i}c^{(i)}_q\), and \(\kappa_i=\sup\{\lambda:\lambda y\le c^{(i)}\text{ for some inner contribution vector }y\}\). As in [1], use the closures of the contribution regions. The simultaneous reverse factor \(\rho_I(c)\) then satisfies
   \[
   \rho_I(c)\ \ge\
     \max_{J\subseteq I}\left[
       2^{-|J|}\min\left\{1,\min_{i\in I\setminus J}\frac{\kappa_i}{m_i}\right\}\right]
   \ \ge\ \frac{1}{\max_{i\in I}\sigma(\Delta_i)}
   \quad(I\ne\varnothing).
   \]
   The first bound takes the inner minimum over an empty index set to be \(+\infty\). In particular, arbitrarily many copies of a fixed inner structure admit the same positive reverse-factor guarantee.

2. **[proved]** Fix a grouped inequality arity \(m\ge3\). Let \(r_j\) denote the \(k\)-th root of the infimal simultaneous reverse factor, in the relaxation using all homogeneous \(m\)-variable entropy inequalities on arbitrary tuples, from Csirmaz depth \(j+1\) to \(j\) as in [1, Eq. (25)]. Let \(N_L\) be the number of participants at depth \(L\) and \(t_k=2^k-1\). For \(L\ge2\),
   \[
     t_k^L\prod_{j=1}^{L-1}r_j^k
      \ \le\ \binom{m-2}{\lfloor(m-2)/2\rfloor}\, k^L N_L.
   \]
   The same result holds for the corresponding relaxation using all homogeneous linear-rank inequalities over any fixed finite field. Hence the depth-uniform factor cannot exceed \(r_k^*=(k^2/t_k)^{1/k}\) in these relaxations. Certifying \(r_j\ge r>r_k^*\) for every \(1\le j<L\) requires \(m\ge k(L-1)\log_2(r/r_k^*)-O_k(1)\).

3. **[proved]** Let the \(3k\)-participant matching-selector structure of Williamson [2] have normalized forbidden-set leakage at most \(\epsilon\) and normalized authorized-set equivocation at most \(\delta\), meaning \(I(S;Z_A)\le\epsilon H(S)\) for all forbidden \(A\) and \(H(S\mid Z_B)\le\delta H(S)\) for all authorized \(B\). For \(k\ge3\),
   \[
   \sum_i(H(X_i)+H(Y_i)) \ge k\big[(k+1)(1-\epsilon)-2k\delta\big]_+ H(S).
   \]
   Here \([u]_+=\max(u,0)\). The helper sum is at least \(k[1-\epsilon-\delta]_+H(S)\). The result applies with \(\epsilon\) equal to a uniform upper bound on the pairwise total variation distance of forbidden share laws over secret values, even for a nonuniform finite secret. A worst-case decoding error probability \(\eta\le1/2\) allows \(\delta=\eta+h_2(\eta)/H(S)\).

4. **[proved]** Replace the \(k\) virtual selectors in the matching-selector structure by nonempty bundles on \(h\) real helpers. In Williamson's cyclic interval certificate, the averaged number of interior charges that can still invoke forbidden-coalition privacy is at most \(h-1\). Thus this certificate, using only its original charged terms and their symmetry average, cannot retain linearly many charges after reducing the real helper count to \(o(k)\).

## Details

### 1. Simultaneous contraction and reversal

For each \(i\), choose an important participant \(q_i\) of \(\Delta_i\) obtaining \(m_i\), and a forbidden coalition \(B_i\) of that block for which \(B_i\cup\{q_i\}\) is qualified. If simultaneously collapsing a set of blocks, the union of these \(B_i\) is forbidden in the composite, since none of the chosen inner coalitions qualifies and no untouched participants or other blocks have been added. Condition on its observed shares. Keep all untouched participants, keep all shares in the blocks that are not collapsed, and keep just \(q_i\) in each collapsed block. For each positive-probability value of the conditioning shares, the conditional scheme realizes the partially substituted outer structure, with \(q_i\) acting as the original \(i\). In fact qualification after adjoining the conditioning coalition holds exactly when that partially substituted outer structure qualifies. Correctness and privacy are inherited from the corresponding original coalition, and the conditional secret has the same law since the conditioning coalition is forbidden.

The average of the resulting conditional contribution vectors is in the closed contribution region. To realize a rational convex combination, take independent copies of the corresponding conditional schemes in those proportions and concatenate their secrets and shares. Their secrets all have entropy \(H(S)\), so the contributions average exactly. Approximate the probabilities of the conditioning values by rational proportions and pass to the limit. Each averaged coordinate is no larger than its original one by conditioning. Thus the partially substituted structure has a single vector with each collapsed share at most \(m_i\) and the other shares at most their original sizes. The statement extends to closed-region vectors by compactness of these bounded coordinates and continuity of \(m_i\).

Keep just the blocks indexed by \(J\) uncollapsed in this argument. Apply [1, Theorem 3.1] successively to reverse them at factor \(2^{-|J|}\). This gives one compatible outer vector and inner vectors for those blocks. At every other block \(i\), the scaled outer coordinate is at most \(m_i\); hence it can be replaced by an inner vector after an additional common factor \(\min(1,\min_{i\notin J}\kappa_i/m_i)\). Downward closure in the scaling parameter and closure of the regions permit taking the supremal values. Finally \(\kappa_i\ge m_i/\sigma(\Delta_i)\): choose an inner scheme with largest important coordinate arbitrarily close to \(\sigma(\Delta_i)\) and set dummy coordinates to zero. Choosing \(J=\varnothing\) proves the second lower bound. The single-block contraction is [1, Proposition 6.2]; conditioning on the union makes the outer vectors compatible across all blocks at once.

### 2. Arity and depth in the recursive bound

The recursive family of [1] substitutes the preceding depth into each of the \(k\) distinguished positions of \(\mathcal C_k\). Csirmaz's Shannon inequality certifies distinguished contribution sum at least \(t_k\) for \(\mathcal C_k\), and the number of deepest distinguished descendants at depth \(L\) is \(k^L\). Under either relaxation in Claim 2 let \(\tau_L\) be the infimum of the contribution sum on these descendants. The definition of \(r_j\) and the reverse dominance argument of [1, Theorem 3.4] give
   \[
     \tau_1\ge t_k,\qquad \tau_{j+1}\ge t_k r_j^k \tau_j.
   \]
This implication uses the simultaneous reverse witnesses in the specified relaxations. It does not assume that conditioning leaves fixed-arity feasibility closed.

The grouped-representation theorem of [the preceding attempt](2026-12-03-codex-wave-secret-sharing.md) provides a single feasible profile with every coordinate \(c_m N_L\), where \(c_m=\binom{m-2}{\lfloor(m-2)/2\rfloor}\), even for all fixed-field homogeneous rank inequalities. Hence \(\tau_L\le c_m k^L N_L\). Combine the two inequalities. From the participant recurrence in [1], \(N_L\le 2n_k k^{L-1}\) where \(n_k=|\mathcal C_k|\) is fixed at a given \(k\). If \(r_j\ge r\) throughout, the displayed bound in Claim 2 yields
   \[
      (r/r_k^*)^{k(L-1)}
      \le (2n_k k/t_k)\, c_m.
   \]
Taking \(L\to\infty\) at fixed \(m\) proves the depth-uniform limit. Using \(c_m\le2^{m-2}\) yields the arity requirement for finite depth. In [1, Section 7.4] the same consequence was known at the critical value for Shannon and older special bounded-arity relaxations, and a larger critical value was obtained for general bounded arity using a polynomial-in-\(N_L\) feasible profile. The grouped linear ceiling gives the sharper critical value and quantitative finite-depth bound.

### 3. Robust entropy charges

Use Williamson's nonnegative sum \(\mathcal B\) from [2, Section 4] and average over its formal symmetry group. The identity that its average equals \(k^{-1}\sum_i(H(X_i)+H(Y_i))\) is purely entropic, by the telescoping calculations of [2, Section 6]. It does not use perfectness. There are two charged conditional entropies: for a forbidden \(A\) and authorized \(Aa\), each is at least \(I(S;Z_a\mid Z_A)\ge(1-\epsilon-\delta)H(S)\). The remaining \(k-1\) charged terms have forbidden \(A\) and authorized \(Aa,Ab\). The four-term identity of [2, Lemma 1] gives
   \[
   I(Z_a;Z_b\mid Z_A)\ge
     H(S\mid Z_A)-H(S\mid Z_{Aa})-H(S\mid Z_{Ab})+H(S\mid Z_{Aab})
     \ge (1-\epsilon-2\delta)H(S).
   \]
Adding these charges proves the endpoint bound. For each helper \(h_s\), all \(X\)-participants together are forbidden and become authorized with \(h_s\), giving the helper bound by the same conditional entropy argument.

For the statistical interpretation, let \(P_s\) be a forbidden coalition's observation law given secret value \(s\), let \(\pi_s=P(S=s)>0\), and let \(Q_s\) be its observation law given \(S\ne s\) when \(\pi_s<1\). If all pairwise total variation distances of the \(P_s\) are at most \(\epsilon\), convexity gives \(\|P_s-Q_s\|_{\rm TV}\le\epsilon\). On entries where \(Q_s/P_s<1\), the chord bound for the convex function \(x\mapsto-\log_2(\pi_s+(1-\pi_s)x)\) gives
   \[
   D(P_s\|\pi_s P_s+(1-\pi_s)Q_s)
     \le \|P_s-Q_s\|_{\rm TV}\log_2(1/\pi_s).
   \]
Entries where \(Q_s/P_s\ge1\) have nonpositive contribution. Averaging over \(s\) proves \(I(S;Z_A)\le\epsilon H(S)\).

For reconstruction with worst-case error \(\eta\), let \(F\) be the error event, \(e_s=P(F\mid S=s)\le\eta\), and \(\widehat S\) the decoder output. We have
   \[
   H(S\mid Z_B)\le H(S\mid\widehat S)\le h_2(\eta)+P(F)H(S\mid F).
   \]
If \(P(F)>0\), then \(P(F)H(S\mid F)=\sum_s\pi_s e_s\log_2(1/\pi_s)-P(F)D(P_{S\mid F}\|P_S)\le\eta H(S)\); otherwise the second term vanishes. This gives the claimed \(\delta\).

### 4. Counting the lost charges after compression

Let \(B_s\) be the helper bundle for virtual selector \(s\in\mathbb Z_k\); the compressed access structure authorizes a coalition iff it covers some matching and includes that matching's whole bundle. Interpret each virtual helper variable in [2] as the tuple of its physical bundle's shares. The algebraic averaging identity still holds because it averages expressions on formal indices and does not require compressed access-structure symmetries. Its translated and reflected interior terms require a forbidden conditioning coalition consisting of all but one \(X\)-endpoint, its target partner in \(Y\), and the union of bundles for the next \(t\) selectors in a cyclic direction. The target matching's endpoints are already covered. If its bundle is also contained in that union, the conditioning coalition is authorized and this term cannot use the original privacy charge.

Fix a cyclic direction and an actual helper \(u\). Let \(r_u\) be its number of occurrences among the \(B_s\), and for each occurrence at \(s\) let \(g(s,u)\) be the positive cyclic distance to its next occurrence, taking \(k\) when it occurs only once. Then \(\sum_{s:u\in B_s}g(s,u)=k\). At index \(s\), the number of prefix lengths \(1\le t\le k-2\) for which \(u\) is still missing is at most \(g(s,u)-1\). The number of potentially chargeable terms for the whole bundle \(B_s\) is at most the sum of these counts over \(u\in B_s\). Summing over \(s\) gives at most \(\sum_{u:r_u>0}(k-r_u)\le hk-k\), since every bundle is nonempty. Divide by \(k\) and apply the same argument in the reverse direction. The other charged terms of the original certificate number only three. This obstruction concerns this certificate with interval conditioning and no other entropy inequalities.

## Verification

These are analytic results on the model of the frozen statement and its explicit variants. For Claim 1 the simultaneous forbidden conditioning works for every value of the contracted shares having positive probability. Dummy inner coordinates can be removed before computing \(m_i\). Claim 2 uses the exact all-field local profile from the earlier attempt and does not assume closure under projection of arbitrary auxiliary constraints. For Claims 3 and 4 I checked the charged terms and the algebraic orbit cancellations in [2, Section 6].

The following finite check exhausts nonempty two-helper bundle assignments on a four-matching cycle, in both cyclic directions. It checks the disappearance test against the gap count and its aggregate bound.

~~~python
from itertools import product

k, h, checked = 4, 2, 0
for bundles in product(range(1, 1 << h), repeat=k):
    for direction in (-1, 1):
        waiting = 0
        for s, bundle in enumerate(bundles):
            live = 0
            for t in range(1, k-1):
                live |= bundles[(s + direction*t) % k]
                waiting += bool(bundle & ~live)
                assert bool(bundle & ~live) == any(
                    (bundle >> u) & 1 and all(
                        not ((bundles[(s + direction*j) % k] >> u) & 1)
                        for j in range(1, t+1))
                    for u in range(h)
                )
        budget = sum(k - sum((bundle >> u) & 1 for bundle in bundles)
                     for u in range(h) if any((bundle >> u) & 1 for bundle in bundles))
        assert waiting <= budget <= k*(h-1)
        checked += 1
print(checked, "exact selector assignment and direction checks")
~~~

## Dead ends

The new simultaneous bound still depends on the inner capacities. In the Csirmaz recursion the inner structure changes with depth, so the information-ratio guarantee can deteriorate; it gives no depth-uniform lower factor exceeding \(r_k^*\). The fixed-arity obstruction supplies a concrete reason the grouped-inequality approach cannot by itself prove that improvement. A separate attempt to encode the helpers with few real participants failed because the conditioning prefixes eventually reveal the target bundle. Claim 4 quantifies that loss for the published interval certificate. None of these results decides superlinear growth for unrestricted perfect sharing.

## References and novelty check

- Earlier attempts read: [uniform secret and direct matching scheme](2026-12-02-codex-open-quantum.md) and [linear ceiling for grouped inequalities](2026-12-03-codex-wave-secret-sharing.md).
- [1] S. Khazaei, “Reverse Substitution in Secret Sharing: The Critical One-Half Threshold and a Route to Superpolynomial Lower Bounds,” October 2026 preprint, Sections 3–7 and Appendix D. [Full text](https://opencryptology.org/2026/2652.pdf)
- [2] C. Williamson, “Secret Sharing at the Shannon Ceiling,” August 2026 preprint, Sections 4–6. [Full text](https://arxiv.org/html/2608.17047v1)
- L. Csirmaz, “The Size of a Share Must Be Large,” *J. Cryptol.*, 1997. [Published paper](https://www.cs.umd.edu/~gasarch/TOPICS/secretsharing/sizelarge.pdf)
- S. Martín, C. Padró, and A. Yang, “Secret sharing, rank inequalities, and information inequalities,” *IEEE Trans. Inf. Theory*, 2016. [Author version](https://web.mat.upc.edu/carles.padro/papers/ssriii.pdf)
- O. Nir, “Resolving the Worst-Case Complexity of Linear Secret Sharing,” ECCC TR26-146, revision 1, September 18, 2026. Theorem 1.5 gives a \(2^{0.494n+o(n)}\) worst-case upper bound for perfectly secure, one-bit-secret schemes, hence also for the normalized maximum entropy in the frozen model. The scalar-linear worst-case exponent is \(1/2\). [Full text](https://eccc.weizmann.ac.il/report/2026/146/revision/1/download/)
- I also checked the scopes of Khazaei's [multilinear exponential lower bound](https://opencryptology.org/2026/1769) and [statistical nonlinear-versus-linear separation](https://opencryptology.org/2026/1646). Neither proves an unrestricted perfect lower bound. Searches included “simultaneous reverse substitution exact information ratio,” “matching-selector secret sharing statistical leakage,” and “secret sharing compact matching selectors overlapping helpers.” I found no block-count-independent simultaneous factor as in Claim 1, or the robust and interval-gap versions of the matching certificate in Claims 3 and 4. Claim 2 explicitly combines the earlier grouped profile with [1]'s published lifting argument.
