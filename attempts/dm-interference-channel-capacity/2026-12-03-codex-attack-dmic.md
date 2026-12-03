---
problem: dm-interference-channel-capacity
date: 2026-12-03
attempter: codex-attack-dmic
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

For every finite clean-Z interference channel, the capacity slice at the interfered user's full input rate is a single-letter Han–Kobayashi slice. Its endpoint equals the maximum of the clean user's input entropy minus a conditional graph entropy. The result applies to arbitrary labeled overlaps between output supports and rules out a graph-based nonstabilization witness on this entire slice. A quantitative bound also controls how much the clean user can gain when the interfered user backs off from full rate.

## Approach

I tried to extend the zero-error graph construction discussed in [the December 2 attempt](2026-12-02-codex-solve-wave2.md) to confusable overlaps that preserve the first user's labels. The relevant corner functional is a conditional graph entropy, which permits a single-letter converse. To pass from exact full-rate block laws to operational capacity, I replace a nearly full-entropy first-user codeword by independent uniform inputs in a small Hamming coupling, and use a chain-rule auxiliary that includes the past first-user symbols.

## Claims

1. **[proved]** Consider a finite clean-Z channel with input pair $(T,S)$ and outputs $(Y,S)$, where $W(y\mid t,s)$ is the interfered receiver's transition law. Set $L=\log_2|\mathcal T|$. If no fixed $s$ yields disjoint output supports for distinct $t$, $R_1=L$ is outside the capacity region. Otherwise, the largest $R_2$ with $(L,R_2)$ in the closed capacity region equals
   $$
   B=\max_{P_{U,S}:H(T\mid Y,U)=0}\bigl[I(U;Y)+H(S\mid U)\bigr],
   \tag{1}
   $$
   with $T$ uniform and independent of $(U,S)$. Every such rate pair belongs to the one-letter Han–Kobayashi region in the frozen statement.
2. **[proved]** Let $\mathcal S_0$ be the symbols $s$ with disjoint output supports for distinct $t$. Make a graph $G$ on $\mathcal S_0$ by joining distinct $s,s'$ when a common possible output $y$ gives different $T$ labels at $s$ and $s'$. With side-information kernel $V(y\mid s)=|\mathcal T|^{-1}\sum_t W(y\mid t,s)$, the endpoint is
   $$
   B=\max_{P_S\ {\rm on}\ \mathcal S_0}\{H(S)-H_G(S\mid Y)\},
   $$
   where $H_G(S\mid Y)=\min I(U;S\mid Y)$ over $U-S-Y$ valued in independent sets of $G$ containing $S$ almost surely.
3. **[proved]** For each fixed channel with $\mathcal S_0\ne\varnothing$ and $L>0$, the maximum $R_2$ at $R_1=L-\delta$ is at most
   $$
   B+O_W\!\left(\sqrt{\delta}\,[1+\log_2(1/\delta)]^2\right)
   $$
   as $\delta\downarrow0$.

## Details

### Finite variational problem and achievability

Use bits throughout. Take $T$ uniform and independent of $(U,S)$, and generate $Y$ through $W$. For $e\ge0$, put
$$
\Phi(e)=\max_{H(T\mid Y,U)\le e}\left[I(S;Y)+H(S\mid Y,U)\right].
$$
The marginal channel from $S$ to $Y$ is $V$, and $U-S-Y$, so the objective is $I(U;Y)+H(S\mid U)$. A finite auxiliary of size at most $|\mathcal S|+2$ suffices: apply Carathéodory to the vector consisting of $|\mathcal S|-1$ coordinates of $P_{S\mid U}$ and the two scalars $H(S\mid Y,U=u)$ and $H(T\mid Y,U=u)$. The two scalar functions are continuous on the whole simplex. The resulting parameter space is compact, the constraint is closed, and $\Phi(e)$ is attained whenever feasible. If $\Phi(0)$ is feasible, maximizing along any $e_j\to0$ and taking a convergent subsequence shows $\lim_{e\downarrow0}\Phi(e)=\Phi(0)$.

For any law attaining $\Phi(0)$, take constant time sharing and first-user auxiliary, and use $U$ as the second-user auxiliary in the frozen seven Han–Kobayashi inequalities. Equivalently, by Nair–Xia–Yazdanpanah Proposition 1 for CZI channels, the three remaining upper bounds are $I(T;Y\mid U)=L$, $H(S)$, and $I(T,U;Y)+H(S\mid U)=L+\Phi(0)$. Indeed the Markov chain $U-S-Y$ gives $\Phi(0)=H(S)-I(U;S\mid Y)\le H(S)$. The closed rate pair $(L,\Phi(0))$ is therefore achieved in the one-letter region and capacity. If $\mathcal S_0$ is empty, each of the finitely many fixed-$s$ channels has capacity strictly less than $L$. Equality would require uniform $T$ and $H(T\mid Y,S=s)=0$, which is exactly disjointness of its supports. Giving $S^n$ to receiver 1 bounds its rate by the maximum of these fixed-$s$ capacities, by memorylessness, independence of the input blocks and Fano.

### Converse with a uniform replacement

For a code of blocklength $n$ write $T^n,S^n$ for the independent encoder outputs and $Y^n$ for the first receiver's output. With vanishing average error, Fano gives
$$
H(T^n)\ge nR_1-o(n),\qquad
H(T^n\mid Y^n)\le n(L-R_1)+o(n),\qquad H(S^n)\ge nR_2-o(n).
$$
These bounds follow from $I(T^n;Y^n)=I(M_1;Y^n)$ for the deterministic encoder and independent interfering message, $H(T^n)\le nL$, and the noiseless second link. They also apply to sequences of rates approaching a point in the closed capacity region.

Couple $T^n$ to an independent-coordinate uniform vector $\widetilde T^n$ by sequential maximal couplings of $P(T_i\mid T_{<i})$ and the uniform law on $\mathcal T$. At each step the uniform marginal is the same given the joint past, so the new vector has product law. Take the coupling independent of $S^n$. Pinsker and Cauchy–Schwarz give mean disagreement fraction
$$
\tau_n=\frac1n\sum_i\Pr[T_i\ne\widetilde T_i]
 \le \sqrt{\tfrac{\ln2}{2}\,(L-H(T^n)/n)}.
$$
Generate the coupled receiver outputs, using common channel draws where $T_i=\widetilde T_i$ and independent channel draws elsewhere. Then the mean output disagreement fraction is at most $\tau_n$. Put $\widetilde e_n=H(\widetilde T^n\mid\widetilde Y^n)/n$. The chain rule yields
$$
H(\widetilde T^n\mid\widetilde Y^n)\le H(T^n\mid Y^n)
      + H(\widetilde T^n\mid T^n)+H(Y^n\mid\widetilde Y^n).
$$
Bounding each of the last two terms by a sum of symbol error-flag entropies gives, for $\tau_n\le 1/2$,
$$
\widetilde e_n\le L-R_1+o(1)+2h_2(\tau_n)+
       \tau_n\log_2(|\mathcal T|\,|\mathcal Y|).
\tag{2}
$$
Here $h_2$ is the binary entropy function, and concavity is used to sum the per-symbol bounds.

In the replaced experiment the channel $S^n\to\widetilde Y^n$ is the product of $V$. For $U_i=(S_{<i},\widetilde T_{<i},\widetilde Y_{-i})$ one has $\widetilde T_i$ uniform independent of $(S_i,U_i)$ and $\widetilde Y_i$ generated by $W$ given $(\widetilde T_i,S_i)$, independently of $U_i$. By the entropy chain rule and by conditioning,
$$
\begin{aligned}
H(S^n)&\le I(S^n;\widetilde Y^n)+H(\widetilde T^n\mid\widetilde Y^n)
                   +H(S^n\mid\widetilde T^n,\widetilde Y^n)\\
&\le n\widetilde e_n+
    \sum_i\bigl[I(S_i;\widetilde Y_i)+H(S_i\mid U_i,\widetilde Y_i)\bigr],\\
\sum_i H(\widetilde T_i\mid U_i,\widetilde Y_i)&\le
       \sum_i H(\widetilde T_i\mid \widetilde T_{<i},\widetilde Y^n)=n\widetilde e_n.
\end{aligned}
$$
For the mutual information inequality, $H(\widetilde Y^n\mid S^n)$ adds across coordinates and $H(\widetilde Y^n)$ is subadditive. Put a uniform coordinate index into the single-letter auxiliary and use $U_i$ on coordinate $i$. The averaged conditional entropies are preserved and the marginal $I(S;Y)$ can only increase by concavity in the input law of $V$. Therefore
$$
H(S^n)/n\le\widetilde e_n+\Phi(\widetilde e_n).
\tag{3}
$$
As $R_1\to L$, (2) makes the error parameter tend to zero, and compactness of the single-letter problem proves the upper bound in Claim 1.

### Graph formula and quantitative rounding

When $H(T\mid Y,U=u)=0$, any $s$ in the conditional support has disjoint $T$-indexed supports, and any two such $s,s'$ give the same label on their overlap. These are necessary and sufficient: for each possible $y$ all supported symbols giving that $y$ must agree on $T$. Hence the supports are independent sets in the graph in Claim 2. Taking $U$ to be the support set of $P_{S\mid U}$ preserves feasibility and by data processing can only decrease $I(U;S\mid Y)$. Conversely an independent-set-valued $U$ containing $S$ yields a feasible conditional law. Equation (1) now gives Claim 2.

Let $m=|\mathcal S|$ and let $\gamma$ be the smallest positive entry of $W$ divided by $|\mathcal T|$. For any conditional prior $p$ on $S$, denote its conditional entropy $H(T\mid Y)$ under this prior by $b$. If it gives mass $p_s$ to an individually invalid symbol, some output $y$ has joint mass at least $\gamma p_s$ at each of two distinct $T$ values. This implies $b\ge2\gamma p_s$. For a conflict between individually valid $s,s'$, the same argument gives $b\ge 2\gamma\min(p_s,p_{s'})$. In both cases the entropy bound follows by conditioning on the two distinct values, since binary entropy is at least twice the smaller of its two masses. Discard symbols with mass at most $b/(2\gamma)$ and renormalize. The resulting conditional law is feasible at zero and has variation distance at most $\min(1,mb/(2\gamma))$ from $p$. If all symbols are discarded, substitute a point mass at a valid symbol, which obeys the same bound.

Apply this operation separately at every $u$ in an optimizer for $\Phi(e)$. The mean variation distance between the original and modified conditional laws is at most $me/(2\gamma)$, which also bounds the marginal variation. Finite-alphabet entropy continuity, and concavity of the entropy modulus to average over $u$, give
$$
\Phi(e)\le \Phi(0)+O_W(e[1+\log_2(1/e)]).
$$
For example, use $I(S;Y)=H(Y)-\sum_s p_s H(V(\cdot\mid s))$ for the marginal term, and $H(S\mid Y,U=u)=H(S,Y\mid U=u)-H(Y\mid U=u)$ for each conditional term. Variation distances can only decrease under the common kernel $V$. Finally, (2) gives $\widetilde e_n=O_W(\sqrt{\delta}[1+\log_2(1/\delta)])+o(1)$ for fixed small $\delta>0$ along a vanishing-error code sequence. Applying (3) and then taking the rate limit gives Claim 3.

## Verification

I checked the frozen Han–Kobayashi inequalities and operational capacity definition, and Nair–Xia–Yazdanpanah’s published Proposition 1 and Proposition 2. Proposition 1 supplies single-letter achievability. The exact capacity directions in Proposition 2 put at least as much weight on the clean user's rate, whereas (1) concerns the interfered user's full input rate. I searched “clean Z interference channel corner maximum first user,” “clean Z interference channel full rate Han Kobayashi,” and “conditional graph entropy interference channel clean Z.” I found the one-letter inner bound, examples with special conditional supports, and uses of graph entropy for function computation. I found no operational converse for (1) for general CZI channels in these sources. The graph-entropy definition is Orlitsky–Roche’s, and the proof above derives the rate formula directly from it. This attempt is analytical and has no Lean certificate.

## Dead Ends

The [earlier graph attempt](2026-12-02-codex-solve-wave2.md) excluded the construction in which every output overlap changes the inferred label. Keeping some overlaps that preserve the label gives a more general characteristic graph, but (1) still gives an attained one-letter corner. A graph-based nonstabilization example would need a different operating point or a different interference model. In the converse, conditioning each first-user symbol on the remaining first-user symbols would overuse a small entropy deficit. A parity constraint makes every bit determined by the rest while costing only one bit per block. The sequential coupling and past-variable auxiliary avoid this conditioning. Neither endpoint result settles finite stabilization of the whole region.

## References

- C. Nair, L. Xia and M. Yazdanpanah, “Sub-optimality of the Han–Kobayashi achievable region for interference channels,” ISIT 2015, Propositions 1–2. [Published author copy](https://chandra.ie.cuhk.edu.hk/pub/papers/IC/HK-sub.pdf).
- A. Orlitsky and J. R. Roche, “Coding for computing,” *IEEE Trans. Inf. Theory*, 47(3):903–917, 2001. [DOI](https://doi.org/10.1109/18.915643).
- [Clean-user full-rate corner](2026-12-02-codex-open-network.md) and [prior zero-error construction and obstruction](2026-12-02-codex-solve-wave2.md).
