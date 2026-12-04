---
problem: avc-deterministic-maximal-error
date: 2026-12-03
attempter: codex-attack-avc-maximal
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

For any finite AVC, a single perturbation can remove every row-hull intersection that is unstable on the original input, output, and state alphabets. This gives an exact, computable upper semicontinuous envelope of deterministic maximal-error capacity when the stable intersections form a disjoint union of cliques. At zero capacity this yields an exact continuity criterion for every stable graph. An explicit fully supported rational example has capacity zero, a one-bit envelope on its original alphabets, and a strictly larger envelope after an independent receiver bit is appended.

## Approach

The frozen statement asks for a terminating capacity approximation algorithm on exact rational weights. The graph reduction in [1] transfers the general Shannon-capacity obstacle, and the finite-code certificates in [2] give one side of the required approximation. The pointwise envelope in [4] uses an enlarged output alphabet. To address the fixed-dimensional case, determine which row-hull intersections persist through every small transition perturbation and use that graph in the constant-composition theorem of [5].

## Claims

Use base-2 logs. Let $K_x=\operatorname{conv}\{W(\cdot|x,s):s\in\mathcal S\}$ and let $G$ join distinct inputs with intersecting row hulls. Set $E=\{v\in\mathbb R^{\mathcal Y}:\sum_y v(y)=0\}$. Write $H$ for the graph with edge $xx'$ exactly when $0\in\operatorname{int}_E(K_x-K_{x'})$, where the interior is in the full zero-sum space. Define $C_W(P)=\min_{V(\cdot|x)\in K_x} I(P,V)$ and write $C(W)$ for deterministic maximal-error capacity.

1. **[proved]** The graph $H$ is the least row-hull intersection graph realized arbitrarily close to $W$ on its original alphabets. All sufficiently close channels have every edge of $H$. There are arbitrarily close fully supported channels whose row-hull intersection graph equals $H$. For rational $W$, the new channels can be rational, and the graph $H$ can be found by finitely many rational linear programs.
2. **[proved]** If $H$ is a disjoint union of cliques, with $\pi(x)$ the clique of $x$, the upper semicontinuous envelope on the original alphabets is
   $$
   C^+(W):=\lim_{r\downarrow0}\sup_{\|W'-W\|_\infty<r} C(W')
   =\max_P\min\{C_W(P),H_P(\pi(X))\}.
   $$
   The formula gives a computable real for exact rational $W$. Capacity is continuous at such a $W$ precisely when $C(W)=C^+(W)$. More generally, each partition $\pi$ into cliques of $H$ gives the displayed expression as an upper bound on $C^+(W)$.
3. **[proved]** Every pair of simple graphs $H\subseteq G$ on the same finite nonempty vertex set occurs as the stable and actual row-hull graphs of a fully supported rational AVC. Its rows, up to state repetitions, can be made arbitrarily close to those of the edge-label AVC of [4]. There is such a channel with six inputs and 21 outputs for which $C(W)=0$, $C^+(W)=1$, and $\max_P C_W(P)>1$. Appending an independent fair bit leaves capacity zero at the base point and strictly increases its upper envelope.

4. **[proved]** At any point of zero capacity, capacity is continuous on the original alphabets exactly when $H$ is complete or $\bigcap_x K_x\ne\varnothing$. On exact rational inputs in the zero-capacity class this criterion is decidable by linear programming.

## Details

### 1. Least graph on the original alphabets

For a fixed pair let $D=K_x-K_{x'}$. If $D$ contains an $E$-ball of radius $a>0$ about zero, its support function on the unit sphere of $E$ is at least $a$. Under a uniformly small perturbation of all rows, the hulls are close in Hausdorff distance: taking the same convex coefficients moves each hull point by at most the largest row displacement. The difference sets are then close in Hausdorff distance by the triangle inequality. Their support functions are uniformly close on that sphere. A support function at least $a/2$ everywhere guarantees containment of the centered $E$-ball of radius $a/2$, by separation. Stable edges therefore persist. Likewise, every originally disjoint pair remains disjoint in a sufficiently small neighborhood. When $E=\{0\}$ every hull is the same singleton and every pair is stable.

For $\dim E\ge1$ first replace every row $p$ by $(1-\rho)p+\rho u$, where $u$ is uniform, with $0<\rho<1$ arbitrarily small. All difference sets are multiplied by $1-\rho$, so both graphs stay the same, and every row now has strictly positive entries. Work with these smeared hulls. Choose a relative interior point $b_x$ of each $K_x$, for example the mean of its state rows. Contract each hull to $(1-t)K_x+t b_x$ for sufficiently small $t>0$.

For an intersecting unstable pair whose difference set spans $E$, the supporting hyperplane theorem gives a nonzero linear functional $f$ on $E$ with $f(D)\ge0$. Apply $f$ to probabilities after subtracting $u$. All points in $K_x$ lie on one side of some level $c$, and all in $K_{x'}$ on the other. At least one hull has a point strictly on its side, since otherwise $f$ vanishes on $D$, which spans $E$. Its relative interior point is therefore strictly on its side. The contraction opens a strict separating gap for this pair. Originally disjoint pairs also stay disjoint because the contraction only shrinks hulls.

For the remaining unstable intersecting pairs the linear span $E_{xx'}=\operatorname{span}D$ is a proper subspace of $E$. After contraction their differences stay in $E_{xx'}$. Choose translations $v_x\in E$ with $v_x-v_{x'}\notin E_{xx'}$ for all such pairs. This excludes a finite union of proper linear subspaces in $E^{\mathcal X}$. The translations can be arbitrarily small, so they preserve all gaps opened by contraction and preserve positivity. They remove the remaining unstable intersections because the new difference sets lie in affine cosets that omit zero. Choose $\rho,t$ and the translations small enough to stay within the neighborhood preserving every stable edge. For rational $W$ use rational $\rho,t,b_x,v_x$. The rational points in each small open set avoiding a finite union of proper subspaces are dense. This constructs rational perturbations with exactly the same numbers of states, inputs and outputs.

For the effective test, choose a rational basis $e_1,\ldots,e_d$ of $E$. Maximize a common $a\ge0$ subject to $\pm a e_i\in K_x-K_{x'}$ for every $i$. Use independent simplex coefficients for each sign and basis vector to express its membership. This is a rational linear program, with infeasibility counted as a negative test. An interior zero permits some $a>0$. Conversely the convex hull of these signed basis multiples contains a neighborhood of zero for any $a>0$.

### 2. Capacity from a clique partition

First suppose a partition $\pi$ of the input alphabet has each part a clique of a given channel's actual graph. Two different messages with the same $\pi$-word can be made to induce a common output distribution by separate product mixtures of states [2, Claim 2]. Codes with maximal error below $1/2$ thus have distinct $\pi$-words. Extract a constant-composition subcode at polynomial cost. If its input type is $P$, its $\pi$-words all have the induced type, giving at most $2^{nH_P(\pi(X))}$ messages. For the same type $P$, select a minimizing row channel $V$ in $C_W(P)$. Separate state mixtures for each word bound its DMC error by the maximal AVC error. Fano's inequality and concavity of mutual information give $(1-\varepsilon)\log M\le 1+nI(P,V)$ for the subcode, using that its time-averaged symbol law is $P$. Taking vanishing error and allowing the polynomial loss yields
$$C(W)\le F_\pi(W):=\max_P\min\{C_W(P),H_P(\pi(X))\}.$$

When the graph consists exactly of those cliques, the bound is attained by Csiszár and Körner [5, Eqs. (1.3) and (1.5), Theorem 1]. In their joint-type minimization $D(P)$, both input variables have law $P$ and are confusable almost surely. In this graph confusability requires their clique labels to agree, so their mutual information is at least $H_P(\pi(X))$. Equality follows by making the symbols conditionally independent given the common clique label. Thus their achievable rate is the same minimum for each $P$. Their all-large-blocklength definition gives the capacity with the frozen floor convention by discarding messages at any strictly smaller rate.

On fixed alphabets $F_\pi$ is continuous. Parametrize the row choices by the product of state simplices, uniform in $W$, and use uniform continuity of finite-alphabet mutual information jointly in $P$ and $W$. The same representation gives an effective approximation by rational grids, using the effective uniform modulus of finite-alphabet entropy. Claim 1 preserves all clique edges in a neighborhood of $W$, so the bound $F_\pi$ is valid there. If $H$ consists exactly of those cliques, the rational perturbations from Claim 1 attain the matching equality in the limit. Lower semicontinuity of $C$ follows from [2, Claim 1]: each finite code that certifies a strictly positive lower bound keeps that bound up to arbitrary slack under a small perturbation of finitely many entries. At capacity zero, lower semicontinuity follows from nonnegativity. This proves the continuity criterion.

### 3. Prescribed nested graphs and a rational example

For each vertex $x$, let its incident labels be its singleton and the edges of $G$ incident to it. Use these labels for the output alphabet. Start with the edge-label AVC from [4], in which $x$ may produce the point mass at any incident label. Set $p_\ell=(1-\rho)\delta_\ell+\rho u$ for each label $\ell$. Include $p_\ell$ in the row set for every incident pair $(x,\ell)$. Whenever $e\in E(H)$, include also $p_e\pm\eta(e_j-e_{j_0})$ at each endpoint for all $j\ne j_0$, where $j_0$ is a fixed label and $e_j$ are standard basis vectors. Each endpoint then contains a full-dimensional neighborhood about the common law $p_e$. Choose rational $0<\eta<\rho/|\mathcal Y|$ small. Use the product of the finite row-choice sets over vertices as the common state alphabet. Every row is strictly positive.

For a pair $x,x'$ with a shared edge label $e$ outside $H$, take the linear statistic on outputs that is $+1$ on labels incident to $x$ other than $e$, $-1$ on labels incident to $x'$ other than $e$, and zero elsewhere. The means of the smeared point masses are separated from the mean under $p_e$ by $1-\rho$, except at the common row $p_e$ itself. Each added basis perturbation changes the mean by at most $2\eta$. Taking $2\eta<1-\rho$ preserves the weak separation through $p_e$ and its strictness at all other rows. Thus this intersection is unstable. For nonadjacent vertices use the same statistic with no shared label, giving strict separation. This realizes both graphs for arbitrarily small $\rho,\eta$.

For the explicit example set $G=K_6$, with $H$ consisting of the cliques $\{1,2,3\}$ and $\{4,5,6\}$. Use $\rho=1/128$ and $\eta=1/(256|\mathcal Y|)$ in the preceding construction. The actual graph is complete, so the maximal-error capacity is zero. For uniform $P$ on the six inputs the clique label is fair. For every row mixture, the probability that the observed label omits the transmitted vertex is less than $1/64$, since the total variation change from the incident point mass underlying each row is at most $\rho+\eta$. The conditional entropy of the input given the label is bounded by $1+h_2(1/64)+(\log_2 6)/64 < 1+11/64$. Indeed, first reveal the failure indicator, then use the list of size at most two on success and the six-symbol alphabet on failure. The elementary bound $h_2(p)\le p\log_2(1/p)+p/\ln 2$ gives $h_2(1/64)<8/64$. Therefore $C_W(P)>1$ and Claim 2 gives the original-alphabet envelope of exactly one bit. The enlarged-alphabet envelope at the independent fair bit equals $\max_P C_W(P)$ by [4, Claim 1], and the capacity at the augmented base point is still zero.

### 4. Continuity at zero capacity

A complete $H$ gives capacity zero throughout a neighborhood by the common-output converse for every pair of messages. If the intersection of all the hulls is nonempty, then $C_W(P)=0$ for every $P$ by choosing the same output law for every input. The continuous upper bound $\max_P C_W(P)$ then gives continuity at $W$.

Suppose instead that $H$ misses an edge and the intersection of all hulls is empty. Take a full-support $P$. The compact row-selection set attains $C_W(P)$, and a zero minimum would require every selected row to be equal to the output marginal, contrary to the empty intersection. Also the Csiszár–Körner quantity $D_H(P)$, which minimizes mutual information over couplings of $P$ supported on the edges and diagonal of $H$, is strictly positive. The minimizing compact set excludes the independent coupling because the omitted edge has positive independent mass. The only zero-mutual-information coupling is the independent one. For a perturbation with exact graph $H$, their fixed-composition theorem gives $C(W')\ge\min\{C_{W'}(P),D_H(P)\}$. Taking the perturbations from Claim 1 gives $C^+(W)>0$. The assumption $C(W)=0$ makes this a discontinuity. For rational row entries the remaining test for a joint common row is a rational linear feasibility problem, with one convex representation per input.

## Verification

Checked that the support-function interior and the rational test both use the full zero-sum output space, including the case of one output. The perturbations change individual rows while keeping the state set fixed. Audited the fixed-type converse and achievability against the frozen criterion, including use of independent state mixtures per message and the requirement of codes at all sufficiently large lengths. The fully supported six-input bound uses rational channel parameters and explicit entropy inequalities.

## Dead ends and novelty check

The full graph-capacity reduction survives exact rational input. The envelope computes the nearby supremum on the clique-graph class and may exceed the value at the exact rational channel. Thus the envelope and finite-code lower certificates generally leave a gap. For arbitrary stable graphs the published constant-composition bounds [5, Eqs. (3.2)–(3.3)] involve a type-constrained graph capacity. Even the identity between that upper bound and operational capacity is posed as a question in [5].

I checked the published [1], [5, Sections 1–4] and [6], the weak auxiliary-bit approach of [4], and searches for “arbitrarily varying channel maximal error row-convex interior continuity,” “maximum error AVC stable row hull intersection fixed output alphabet,” and “arbitrarily varying channels computability superactivation maximal error.” The disjoint-clique capacity formula at a given channel is a direct consequence of [5]. The simultaneous removal of every unstable hull intersection, the resulting fixed-alphabet envelope, the nested-graph realization, and the zero-capacity continuity criterion are the additions here.

## References

- [1] R. Ahlswede, “A note on the existence of the weak capacity for channels with arbitrarily varying channel probability functions and its relation to Shannon’s zero error capacity,” *Ann. Math. Statist.*, vol. 41, pp. 1027–1033, 1970. [Author archive](https://noah.nrw/ubbihs/download/pdf/5110944).
- [2] `2026-12-02-codex-cat-finite.md`, finite-code certificates and row-hull graph converse.
- [3] `2026-12-02-codex-open-entropy.md`, a least-favorable-channel criterion.
- [4] `2026-12-03-codex-scheduled.md`, augmented-alphabet envelope and edge-label construction.
- [5] I. Csiszár and J. Körner, “On the capacity of the arbitrarily varying channel for maximum probability of error,” *Z. Wahrscheinlichkeitstheorie verw. Gebiete*, vol. 57, pp. 87–101, 1981. [Published article](https://doi.org/10.1007/BF00533715).
- [6] H. Boche and C. Deppe, “Computability of the zero-error capacity of noisy channels,” *Information*, vol. 16, no. 7, art. 571, 2025. [Published article](https://doi.org/10.3390/info16070571).
