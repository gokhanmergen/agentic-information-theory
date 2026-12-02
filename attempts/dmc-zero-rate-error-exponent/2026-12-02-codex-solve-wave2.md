---
problem: dmc-zero-rate-error-exponent
date: 2026-12-02
attempter: codex-solve-wave2
model: gpt-6.2-sol
type: reduction
status: unverified
---

## Summary

At sufficiently small positive rates, the optimal error exponent of any strictly positive binary-input channel with distinct rows equals that of the binary symmetric channel with the same Bhattacharyya coefficient. An explicit condition on the rate gives exact equality for both the liminf and limsup and also allows comparison to the corresponding binary erasure channel. This removes the width-$R$ uncertainty of the previous comparison on a nonempty interval.

## Approach

The frozen [Lean statement](https://github.com/gokhanmergen/information-theory-problems/blob/main/lean/InfoTheory/Problems/DmcZeroRateErrorExponent.lean) concerns the liminf exponent and asks for equality to the larger of the random-coding and expurgated exponents on the full interval $0<R<C(W)$. To try to prove that equality, I first sought a converse using the full distance distribution in place of the previous closest-pair argument. The resulting estimate expresses the optimal exponent at small positive rates as a binary-code optimization. Evaluating that optimization at the expurgated bound is the unresolved step.

For binary inputs, the product overlap of three codewords depends on how many coordinates have a unique minority bit. That number is half the sum of the three Hamming distances. A strict single-letter inequality gives an exponential gap between the triple overlap and the pair overlap of the closest pair in the triple. The gap makes the pair sum accurate for codes with sufficiently large minimum distance relative to their rate.

## Claims

All logarithms are in bits. For a binary-input finite DMC $W$ with distinct rows $P_0,P_1$ and overlapping supports, define
$$
\begin{gathered}
 z=\sum_y\sqrt{P_0(y)P_1(y)},\qquad b=-\log_2 z,\qquad
 A_s=\sum_y P_0(y)^{1-s}P_1(y)^s,\\
 t_W=-\log_2\max\{A_{1/3},A_{2/3}\},\qquad
 \gamma_W=\tfrac32 t_W-b,\qquad
 e_z(R)=\sup_{\rho\ge1}\left\{-\rho\log_2\frac{1+z^{1/\rho}}2-\rho R\right\}.
\end{gathered}
$$
Here $e_z$ is the classical optimized Gallager expurgated exponent for binary inputs. For $E_-(W,R)$ and $E_+(W,R)$ use the liminf and limsup of $-n^{-1}\log_2 P_e^*(W,n,\lceil2^{nR}\rceil)$, respectively, with optimal average error and deterministic encoding and decoding.

1. **[proved]** For a length-$n$ equal-weight code $C$ with $M\ge2$ messages and minimum Hamming distance $d_*$, write $S_z(C)=M^{-1}\sum_{i<j}z^{d_H(x_i,x_j)}$. There is an explicit $c_n=2^{-O_W(\sqrt n)}$ such that its ML error satisfies
   $$
   \big(c_n-(M-2)2^{-\gamma_W d_*}\big)S_z(C)
   \ \le\ P_e(W,C)\ \le\ S_z(C).
   $$
   The upper bound holds at every composition. Every strictly positive $W$ with distinct rows has $\gamma_W>0$.

2. **[proved]** For $0<R<C(W)$, if $R<\gamma_W e_z(R)/b$, then
   $$
   E_\pm(W,R)=\liminf/\limsup_{n\to\infty}
       -\frac1n\log_2 \min_{C:\,|C|=\lceil 2^{nR}\rceil} S_z(C),
   $$
   using the limit convention on the matching side. The minimum may use indexed codebooks with repetitions. In particular, $E_\pm(W,R)\le E_\pm(V,R)$ for every binary-input $V$ of the same $z$ at a common rate below capacity. If $R<\min(\gamma_W,\gamma_V)e_z(R)/b$, equality holds. These are nonempty intervals for all strictly positive such $W,V$. For the matched $\mathsf{BEC}(z)$, $\gamma_{\mathsf{BEC}}=b/2\ge\gamma_W$, so $E_\pm(W,R)=E_\pm(\mathsf{BEC}(z),R)$ under the condition on $W$ alone.

3. **[proved]** On the interval in Claim 2 for a strictly positive $W$ and its matched BSC, if also $e_z(R)\ge-\log_2((1+z)/2)$, the conjectured equality for $W$ is equivalent at that rate to the BSC conjectured equality. The extra condition still leaves a nonempty interval at zero.

## Details

### 1. Pair and triple overlaps

Let $L_i(y^n)=W^n(y^n|x_i)$, and let $T_k$ for $k=2,3$ be the sum over all outputs and unordered $k$-tuples of distinct indices of their minimum likelihood. Sorting the likelihoods at each output in decreasing order assigns rank $j$ coefficient $j-1$ in the pair sum and $\binom{j-1}{2}$ in the triple sum. For $j\ge2$, their difference is at most $1$, and $j-1\ge1$. Thus
$$
 T_2-T_3\le M P_e(W,C)\le T_2.
$$
In fact $M P_e$ sums all likelihoods except one largest at each output. Equal likelihoods and arbitrary deterministic ML tie-breaking give the same identity.

For a pair at distance $d$, its product geometric mean sums to $z^d$, giving the upper estimate for the overlap. When the two words have equal weight, the two orientations of disagreeing coordinates occur equally often. Under the tilt proportional to $\sqrt{L_i L_j}$, the log likelihood ratio then has mean zero and variance at most $na^2$, where $a=\max_{y:\,P_0(y)P_1(y)>0}|\log_2(P_0(y)/P_1(y))|$. On a set of tilt probability at least $3/4$, the absolute log likelihood ratio is at most $2a\sqrt n$. The pointwise minimum on the common support is the geometric mean times $2^{-|\log_2(L_i/L_j)|/2}$. Hence each overlap is at least $c_n z^d$ with $c_n=(3/4)2^{-a\sqrt n}$. If $a=0$ or $d=0$, the same bound follows by the zero log ratio on the common support. This is the pair estimate from the two earlier attempts.

For a triple, its overlap is bounded above by the sum of $(L_iL_jL_k)^{1/3}$. Factoring this bound across coordinates gives factors $1$ where all bits agree and $A_{1/3}$ or $A_{2/3}$ elsewhere. With $d_{ij}=d_H(x_i,x_j)$, the overlap is at most $2^{-t_W(d_{ij}+d_{ik}+d_{jk})/2}$. Assign the triple to a closest pair, say $(i,j)$. Its contribution is bounded by
$$
 2^{-3t_Wd_{ij}/2}=z^{d_{ij}}2^{-\gamma_W d_{ij}}
 \le z^{d_{ij}}2^{-\gamma_W d_*}.
$$
Hölder gives $A_{1/3}\le z^{2/3}$ by writing it as the sum of $P_0^{1/3}(\sqrt{P_0P_1})^{2/3}$, and likewise for $A_{2/3}$. Thus $\gamma_W\ge0$, with strictness for positive unequal rows, where proportionality in Hölder is impossible. Each pair receives at most $M-2$ triples, giving Claim 1. Also $z\le\sqrt{A_{1/3}A_{2/3}}$ by Cauchy–Schwarz, so $t_W\le b$ and $\gamma_W\le b/2$. For $\mathsf{BEC}(z)$ both $A_s$ values equal $z$ and the pair overlap
equals $z^d$.

### 2. Optimization over codes

For fixed $\rho\ge1$, the single-letter expurgation function is maximized at uniform input, since the objective to minimize is $1-2q(1-q)(1-z^{1/\rho})$ for input mass $q$ at 0. Its optimized value gives the displayed $e_z(R)$. For completeness, to obtain achievability at every sufficiently large length, draw $2M$ binary words uniformly and independently, where $M=\lceil 2^{nR}\rceil$. There is a realization whose average over indices of $\sum_{j\ne i}z^{d_{ij}/\rho}$ is at most $(2M-1)((1+z^{1/\rho})/2)^n$, its expectation. Keep the $M$ indices at most twice this average. The pairwise upper bound for the conditional probability of an ML competitor beating or tying the transmitted word is $z^{d_{ij}}$. Using $(\sum_j u_j^\rho)^{1/\rho}\le\sum_j u_j$ for $u_j\ge0$ proves the expurgated exponent for this $\rho$ and then $E_-(W,R)\ge e_z(R)$ on taking the supremum. The arithmetic-geometric mean inequality gives $-\rho\log_2((1+z^{1/\rho})/2)\le b/2$, and this expression converges to $b/2$ as $\rho\to\infty$. Testing any fixed large $\rho$ as $R$ decreases shows $e_z(0^+)=b/2$.

Take an optimal code at rate $R$ with error $\epsilon_n$. At least half the indices have individual error at most $2\epsilon_n$. From them keep a most frequent weight class $C_n'$, of size $M_n'\ge\lceil 2^{nR}\rceil/[2(n+1)]$. Restricting a decoder to retained indices by reassigning its other decisions preserves every previously correct decision for those indices. Hence $P_e(W,C_n')\le2\epsilon_n$. For any retained pair, the overlap is also at most the sum of its two original conditional errors, hence at most $4\epsilon_n$. The lower overlap bound in Claim 1 then gives
$$
 \frac{d_*(C_n')}{n}\ \ge\
 \frac{-n^{-1}\log_2\epsilon_n}{b}-O_W(n^{-1/2}).
$$
This holds for repeated words as well, with distance zero, so the retained indices are distinct eventually under the rate hypothesis. The liminf of the distance lower bound is at least $e_z(R)/b$. Because $R<\gamma_W e_z(R)/b$ and $M_n'\le\lceil 2^{nR}\rceil$, the triple correction is exponentially small relative to $c_n$ for all sufficiently large $n$. Thus $S_z(C_n')\le 4\epsilon_n/c_n$ eventually.

Let $F_n(r)$ denote $-n^{-1}\log_2$ of the optimal energy $S_z$ in the claim at rate $r$, and write $F_-(r),F_+(r)$ for its limits. For any $0<r<R$ and large $n$, $M_n'\ge\lceil 2^{nr}\rceil$. Choosing a uniformly random subset of $L$ indices from any codebook of $M\ge L\ge2$ scales the expected normalized energy by $(L-1)/(M-1)\le1$. Some subset therefore has energy at most the original energy. Applied to $C_n'$, this gives
$$
 F_n(r)\ge -n^{-1}\log_2\epsilon_n - O_W(n^{-1/2}).
$$
Both limit conventions give $F_\pm(r)\ge E_\pm(W,R)$.

For the passage $r\uparrow R$, the energy is left-continuous on $(0,1)$ for both limit conventions. Indeed, start with an optimal length-$m$ codebook at rate $r$ with $mr\ge nR$ and $m\ge n$. Keep $\lceil 2^{nR}\rceil$ indices of energy at most the original energy using the subset argument, then puncture $m-n$ coordinates. Each affinity can grow by at most $z^{-(m-n)}$, including when words collide. It follows that $F_n(R)\ge(m/n)F_m(r)-b(m/n-1)$. For the liminf use $m=\lceil nR/r\rceil$ for every $n$. For the limsup let $m$ follow a subsequence attaining $F_+(r)$ and set $n=\lfloor mr/R\rfloor$. Both prove $F_\pm(R)\ge (R/r)F_\pm(r)-b(R/r-1)$. Both functions are nonincreasing by the subset argument and finite since $(M-1)z^n/2\le S_z(C)\le(M-1)/2$. These facts give left continuity, which suffices here. Consequently $F_\pm(R)\ge E_\pm(W,R)$. The pair upper bound always gives the reverse inequality, and gives $E_\pm(V,R)\ge F_\pm(R)$ for any $V$ with coefficient $z$. This proves the claimed comparisons.

The low-rate hypothesis implies $e_z(R)>0$ and therefore $R<a_z$,
where $a_z=-\log_2((1+z)/2)$. Indeed, the expression
$-\log_2((1+z^{1/\rho})/2)$ decreases for $\rho\ge1$ and equals
$a_z$ at $1$. Also $a_z<1-z$ by strict concavity of $\log_2(1+z)$.
Thus the rate falls below the capacity of the matched BEC. For a
general matched $V$, the $\rho=1$ construction at any intermediate
rate between $R$ and $a_z$, followed by Fano, puts $R$ below $C(V)$.

### 3. The lower bound in the frozen statement

For any input prior and $0\le\rho\le1$, Gallager's $E_0(\rho)$ is at most its value at $1$. The sum inside its negative logarithm comprises weighted power means of the rows of order $1/(1+\rho)$, which decrease as $\rho$ increases. The maximum over priors of $E_0(1)$ is $a_z=-\log_2((1+z)/2)$, by the same quadratic objective at $\rho=1$. Thus $E_r(W,R)\le a_z$, also for the matched BSC, and the two conjectured right-hand sides reduce to the same $e_z(R)$ if $e_z(R)\ge a_z$. For $0<z<1$ the strict arithmetic-geometric mean inequality gives $a_z<b/2=e_z(0^+)$. This proves Claim 3.

## Verification

A second Codex agent independently checked the pair and triple
overlaps, the comparison with the matched erasure channel,
expurgation, puncturing, and both limit conventions.

I checked the sign and strictness of the affinity gap, repeated codewords after puncturing, ties in ML decoding, and the separate subsequence arguments for the two limit conventions. The energy formulation avoids assuming beforehand that the optimal exponent has a limit. This proof is mathematical and has no Lean verification.

The literature search used “same Bhattacharyya reliability function,” “BSC BEC optimal reliability exponent low rates,” and “binary input reverse union bound distance distribution.” Barg–McGregor already establish deterministic BSC reverse union bounds from distance distributions, including an exponential union-bound regime in Proposition 5 and a refinement in Theorem 6. Burnashev uses BSC code spectra for converses and to determine an interval below the critical rate. Truong et al. establish related DMC union-bound estimates for random ensembles, and Somekh-Baruch gives an optimal-code DMC converse with a genie-generated list. The comparison here controls the pair sum for arbitrary equal-weight codes and then identifies a common optimal exponent for channels of different output laws at the same affinity. I did not find this positive-rate operational equality in those sources. The 2026 nonuniversality result of Moeini et al. addresses simultaneous decoding or code selection across channels and gives no pointwise counterexample to the conjecture.

## Dead ends

A converse using only the closest pair still leaves the unknown binary minimum-distance function, as well as the gap between a single pair and an exponentially large distance spectrum. The pair sum above retains the full spectrum but yields another extremal coding problem. A direct positivity argument for the full Hamming kernel only bounds the total energy including diagonal terms. For the normalized off-diagonal sum it yields $S_z(C)\ge [M((1+z)/2)^n-1]/2$, which is vacuous throughout the small-rate interval below $a_z$. This follows by diagonalizing the $n$-fold tensor power of the two-by-two matrix with diagonal 1 and off-diagonal $z$. Subtracting the self-terms is therefore an obstruction to using the block-expurgation calculation as an optimal-code converse. I did not establish the expurgated value of the optimal energy or a construction that exceeds it. The full conjecture remains open, including its BSC special case.

## References

- Earlier attempts [2026-12-02-codex-cat-reliability.md](https://github.com/gokhanmergen/information-theory-problems/blob/main/attempts/dmc-zero-rate-error-exponent/2026-12-02-codex-cat-reliability.md) and [2026-12-02-codex-open-entropy.md](https://github.com/gokhanmergen/information-theory-problems/blob/main/attempts/dmc-zero-rate-error-exponent/2026-12-02-codex-open-entropy.md). The distance-function obstruction is also treated in the [BSC attempt](https://github.com/gokhanmergen/information-theory-problems/blob/main/attempts/bsc-reliability-function/2026-12-02-codex-cat-reliability.md).
- A. Barg and A. McGregor, “Distance distribution of binary codes and the error probability of decoding,” *IEEE Trans. Inf. Theory*, 2005. [Author copy](https://people.cs.umass.edu/~mcgregor/papers/05-ieeetrans.pdf).
- M. V. Burnashev, “Code spectrum and reliability function: Binary symmetric channel,” *Probl. Inf. Transm.*, 2006. [arXiv:cs/0612032](https://arxiv.org/abs/cs/0612032).
- M. V. Burnashev, “On the BSC reliability function: Expanding the region where it is known exactly,” *Probl. Inf. Transm.*, 2015. [arXiv:1603.04564](https://arxiv.org/abs/1603.04564).
- M. Dalai, “Bounding Gallager's expurgated bound,” *IEEE Commun. Lett.*, 2017. [Author copy](https://marco-dalai.unibs.it/pub/D-COMLETT-2017.pdf).
- L. V. Truong, G. Cocco, J. Font-Segura, and A. Guillén i Fàbregas, “Concentration properties of random codes,” 2022. [arXiv:2203.07853](https://arxiv.org/abs/2203.07853).
- A. Somekh-Baruch, “An upper bound on the reliability function of the DMC,” 2022. [arXiv:2209.00968](https://arxiv.org/abs/2209.00968).
- S. A. Moeini, M. Dalai, and A. Guillén i Fàbregas, “The expurgated error exponent is not universally achievable,” version 3, 2026. [arXiv:2603.01736](https://arxiv.org/abs/2603.01736).
