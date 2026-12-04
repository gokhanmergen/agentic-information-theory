---
problem: pir-coded-collusion-capacity
date: 2026-12-03
attempter: codex-wave-pir
model: gpt-6
type: new-bound
status: unverified
---

## Summary

The storage-conditioned converse extends to independently encoded $X$-secure files, with arbitrary nonlinear answers, unresponsive servers, and Byzantine servers. It establishes the asymptotic capacity conjectured by Jia and Jafar for MDS-XSTPIR and the robust Byzantine capacity conjectured by Tajeddine et al. when $X=0$. With $U$ unresponsive servers and $B$ Byzantine servers, the capacity as the number of files tends to infinity is
\[
\frac{[N-U-2B-K-X-T+1]_+}{N-U}.
\]
Here $K$ is the file length divided by the size of one stored share, and any $K+X$ servers reconstruct the files. The argument also gives an explicit finite-file bound and extends to vanishing error with expected download against an adversary with access to all queries and stored shares. At effective server count $n=N-U-2B\ge K+X$, the exact finite-file capacity is $(n-X)/(M(N-U))$ if $n=K+X$ or $T\ge n-X$. General finite-file capacity remains open.

## Approach

The exact frozen proposition concerns $X=U=B=0$, zero-error decoding, and fixed answer alphabets. The repository's existing Lean proof resolves it. I checked the finite-file gap at $(N,K,T,M)=(4,2,2,2)$ against Sun–Jafar's unrestricted converse and the newer linear capacity argument. Following the earlier attempts' storage-conditioning method, I then looked for the most general storage and retrieval conditions under which the same entropy comparison proves an exact asymptotic result.

For $X$-secure storage the $K+X$ shares contain random keys in addition to the file. Conditioning on $K+X-1$ shares leaves at least one share's worth of file entropy, and the extra key entropy in the opposite inequality cancels exactly. For Byzantine correctness, compare two databases and put the disagreements into two disjoint sets of corrupted coordinates. This yields a punctured decoding condition without requiring a linear answer code.

## Model

The database $\mathbf W=(W_1,\ldots,W_M)$ consists of independent uniform files with entropy $F>0$ bits each. Write $J=K+X$, where $1\le K$, $0\le X$, and $J\le N$. Server $j$ stores $S_{j,[M]}=(S_{j,1},\ldots,S_{j,M})$. Any $J$ shares of file $m$ determine $W_m$. Any $X$ servers' aggregate storage is independent of $\mathbf W$. The share budget is $\sum_m H(S_{j,m})\le MF/K$ for each server. This includes the separate MDS secure storage of Jia and Jafar, which stores $F/K$ bits' worth of symbols per file at each server. It also permits different share entropies across files under the same total budget.

All queries are generated before receiving any answers. For demand $\theta$, all queries are determined by $\theta$ and a seed $Z$ independent of the files and the storage randomness. Truthful answers are deterministic functions of local storage and local queries. The joint query law of any set of at most $T$ servers is demand-independent. At most $U$ servers can be unresponsive, and any $B$ responsive servers can replace their answers. Take $T\ge1$ and $N-U>0$. Write
\[
n=[N-U-2B]_+,\qquad \tau=\min(T,n-J+1)\quad\text{when }n\ge J.
\]
If $H$ is a fixed set of $N-U$ responsive servers, put $D_H=\sum_{j\in H}d_j$ for any common per-server cost bounds $d_j\ge H(A_j^{[\theta]}\mid Z)$ for every demand. This holds for fixed answer alphabets, for the truthful answer entropy metric of Sun–Zhang, and for expected answer lengths when allotted lengths depend on the query or the answer codes are prefix-free conditional on the query. The equality of local query laws and independence of the seed from storage make these costs demand-independent. Rates below also hold when the cost is the maximum over responsive sets. Capacity optimizes over admissible storage schemes and file striping, allowing a sufficiently large finite field for achievability.

## Claims

1. [proved] In the model above, when $n\ge J$, every zero-error scheme and every $H$ satisfies
   \[
   \frac{F}{D_H}\le \frac{n-J-\tau+1+J\tau/M}{N-U}.
   \]
   If $n<J$, zero-error recovery of a positive size file is impossible. The bound permits arbitrary query distributions, nonlinear answers, and asymmetric download costs.
2. [proved] Suppose that with uniform files the decoding error is at most $\varepsilon\le 1/4$ for every demand, every fixed choice of erased and corrupted server sets, and every possibly randomized corruption strategy with access to all stored shares and the full query tuple. If $n\ge J$, the same bound holds with $F$ on the left replaced by $F-h_2(2\varepsilon)-2\varepsilon F$. When $n<J$, the error cannot vanish as the file size grows. The zero-error and vanishing-error asymptotic capacities are both $[n-J-T+1]_+/(N-U)$ under their respective reliability assumptions.
3. [proved] For $X=0$, any zero-error fixed-alphabet robust scheme with $n\ge K$ also satisfies the finite-file bound
   \[
   \frac{F}{D_H}\le \frac{n}{N-U}\, C(n,K,T,M),
   \]
   where $C$ is the frozen problem's finite-file capacity and $d_j$ is the log of server $j$'s alphabet size. Thus any upper bound on the ordinary finite-file capacity transfers with this factor.
4. [proved] In the region $J\le n\le J+T-1$, put $b=\max(X,n-T)$. Then zero-error schemes satisfy the sharper finite-file bound
   \[
   \frac{F}{D_H}\le \frac{K(n-b)}{(J-b)(N-U)M}.
   \]
   If $n=J$ or $T\ge n-X$, this is exact and equals $(n-X)/(M(N-U))$. The same exact values hold in the large-file vanishing-error limit of Claim 2. In this claim, achievability uses filewise linear MDS array storage within the stated model.

## Details

### Recovering from punctured truthful answers

Fix a responsive set $H$ and an $n$-subset $P$ of $H$. Partition $H\setminus P$ into $B_1$ and $B_2$ of at most $B$ servers each. Write $A_D^{[\theta]}$ for the tuple of prescribed truthful answers on a server set $D$. For a fixed demand and seed, consider two possible file and storage realizations giving identical $A_P^{[\theta]}$. An identical received tuple on $H$ is consistent with both realizations. Use the second realization's truthful answers on $B_1$ and the first's truthful answers on $B_2$. This takes at most $B$ substitutions in each realization. Zero-error decoding implies that the realizations agree on $W_\theta$. Hence $H(W_\theta\mid Z,A_P^{[\theta]})=0$.

For the error bound, fix the demand and let $Q$ denote the full query tuple. Draw two independent realizations of the files and stored shares conditional on the same $(Q,A_P^{[\theta]})$ sampled from the protocol. Use the same seed in both worlds, drawn conditional on $Q$. The marginal law of each realization together with the seed is the truthful protocol law, since the query depends only on the seed and the demand. Deliver the same received tuple just described. Each world is an admissible randomized attack on its fixed set $B_1$ or $B_2$. The attacker can compute the truthful answers on $P$ and sample the other realization from the indicated conditional law using the full query tuple and all stored shares. The user sees identical seed and answers, so the two files can disagree with probability at most $2\varepsilon$.

Given the punctured transcript, if the conditional probabilities of the possible desired files are $p_w$, the best decoding error is $1-\max_w p_w\le1-\sum_w p_w^2$. The right side is the probability that the coupled files disagree. The punctured transcript consequently has a decoder of average error at most $2\varepsilon$. Fano's inequality gives $H(W_\theta\mid Z,A_P^{[\theta]})\le \Delta$ with $\Delta=h_2(2\varepsilon)+2\varepsilon F$. The zero-error case uses $\Delta=0$.

If $n<J$, the punctured answers are functions of $(Z,S_{P,[M]})$. Summing the bounds on the $M$ files and then using the independence of the seed gives $H(\mathbf W\mid S_{P,[M]})\le M\Delta$. On the other hand, by secrecy of $\min(X,n)$ shares and the share budget, $I(\mathbf W;S_{P,[M]})\le[n-X]_+ MF/K$. These give $\Delta/F\ge1-[n-X]_+/K>0$. This argument includes $n=0$.

### Entropy inequality on one puncture

Let $n\ge J$ and work on $P$. Use $h(V\mid C)=H(V\mid C,Z)$. Choose $C\subseteq E\subseteq P$ with $|C|=J$ and $|E|=J+\tau-1$. For $i\in C$ write $B_i=C\setminus\{i\}$ and $T_i=E\setminus B_i$. Write $d(D)=\sum_{j\in D}d_j$.

For every $\theta$, condition on all files' shares on $B_i$ instead of only their shares of $W_\theta$. This can only decrease the residual file entropy, and it makes the answers from $B_i$ determined once $Z$ is given. Thus
\[
h(W_\theta\mid A_E^{[\theta]},S_{B_i,\theta})
\ \ge\ h(W_\theta\mid A_{T_i}^{[\theta]},S_{B_i,[M]}).
\]
The latter conditional entropy depends on the seed through the local query tuple on $T_i$. For fixed local queries, the files and stored shares have their unconditional law. Since $|T_i|=\tau\le T$, privacy lets us replace the answers on the right by answers to one reference demand $\theta_0$, while keeping the file $W_\theta$ in the entropy.

After this replacement, sum over $\theta$. Subadditivity of conditional entropy and then $I(\mathbf W;A_{T_i}^{[\theta_0]}\mid S_{B_i,[M]},Z)\le d(T_i)$ give
\[
\sum_\theta h(W_\theta\mid A_E^{[\theta]},S_{B_i,\theta})
\ \ge\ H(\mathbf W\mid S_{B_i,[M]})-d(T_i)
\ \ge\ MF/K-d(T_i).
\]
For the last inequality, $X$ of the $J-1$ conditioned servers reveal no information about the database. The other $K-1$ servers together store at most $(K-1)MF/K$ bits of entropy.

For the upper bound fix $\theta$ and note that $W_\theta$ is determined by $S_{C,\theta}$. Hence
\[
\begin{aligned}
\sum_{i\in C} h(W_\theta\mid A_E^{[\theta]},S_{B_i,\theta})
&\le\sum_{i\in C} h(S_{i,\theta}\mid A_E^{[\theta]},S_{B_i,\theta}) \\
&\le h(S_{C,\theta}\mid A_E^{[\theta]}) \\
&\le h(W_\theta\mid A_E^{[\theta]})+H(S_{C,\theta}\mid W_\theta) \\
&\le d(P\setminus E)+\Delta+H(S_{C,\theta}\mid W_\theta).
\end{aligned}
\]
The second line is the ordered chain rule with extra conditioning removed. The last uses punctured decoding only once per desired file. Summed over demands, the storage randomness term is at most
\[
\sum_\theta H(S_{C,\theta}\mid W_\theta)
=\sum_\theta H(S_{C,\theta})-MF
\le JMF/K-MF=XMF/K.
\]

Summing the lower bound over $i$ and comparing gives
\[
M(F-\Delta)\le M d(P\setminus E)+d(C)+Jd(E\setminus C).
\]
The factor $J$ arises because $T_i=(E\setminus C)\cup\{i\}$. The lower bound before comparison contains $JMF/K$, so deducting $XMF/K$ leaves exactly $MF$. Average over all choices of $C\subseteq E\subseteq P$ to obtain
\[
F-\Delta\le \frac{n-J-\tau+1+J\tau/M}{n}\,d(P).
\]
Finally average over $n$-subsets $P\subseteq H$. The average $d(P)$ is $nD_H/(N-U)$, which proves Claims 1 and 2's converse. If arbitrary finite strings have neither prefix-free codes nor a query-determined length, the proof still bounds $H(A_j^{[\theta]}\mid Z)$ by $\mu_j+\log_2(e(1+\mu_j))$ for expected length $\mu_j$. Indeed one may first send the length as an information variable, whose entropy is at most that of the geometric distribution of the same mean. This gives the same large-file limit whenever the rate stays positive.

For Claim 3, restrict the generator matrix and queries to $P$. The restricted generator is MDS and the query marginals retain $T$-privacy. The puncturing argument gives a zero-error decoder using the existing seed. This is an instance of the frozen finite-file model, so $F\le C(n,K,T,M)d(P)$. Average as above.

### Finite-file capacity when storage conditioning covers the puncture

Suppose $J\le n\le J+T-1$ and choose $b=\max(X,n-T)\le J-1$. Fix any $b$-subset $B_0\subset P$ and put $S=P\setminus B_0$. Given the storage on $B_0$ and the seed, the user's remaining truthful answers on $S$ give the same decoding error as the full punctured transcript. Write this as $h(W_\theta\mid A_S^{[\theta]}, S_{B_0,[M]})\le \Delta$. Since $|S|=n-b\le T$, replace the answer tuple by one reference demand and sum over files. Subadditivity gives $H(\mathbf W\mid A_S^{[\theta_0]}, S_{B_0,[M]},Z)\le M\Delta$. Secrecy of $X$ shares and the budget on the other $b-X$ shares therefore imply
\[
d(S)\ge H(\mathbf W\mid S_{B_0,[M]})-M\Delta
\ge M\left(\frac{J-b}{K}F-\Delta\right).
\]
Average over $B_0$ inside $P$ and $P$ inside $H$. This proves Claim 4's converse, with the same bound in the large-file vanishing-error limit. Taking $b=J-1$ would already replace the factor $J$ in Claim 1's bound by $K$ in this region. The stated choice minimizes the converse coefficient $(n-b)/(J-b)$ among $b\ge X$ with $n-b\le T$.

For a matching scheme when $n=J$ or $T\ge n-X$, use a fixed-download form of Bitar–El Rouayheb's staircase storage. Over a sufficiently large field, let one file be $K(n-X)$ symbols. Encode it as $K$ main polynomials of degree below $n$, each with $X$ independent uniform low coefficients and $n-X$ file symbols as its higher coefficients. For each degree $i=J,\ldots,n-1$, create one additional polynomial of degree below $J$. Its highest $K$ coefficients store the $K$ coefficients at degree $i$ from the main polynomials, and its lowest $X$ coefficients are independently uniform. Each server stores the evaluations of all $n-X$ polynomials at its own field point. Conditioned on the file, the low coefficients give independent uniform evaluations on any $X$ servers by Vandermonde interpolation. Any $J$ full shares determine the additional polynomials, allowing subtraction of the high terms of the main polynomials and interpolation of their remaining $J$ coefficients. This meets the storage budget and reconstruction threshold.

For retrieval, use a constant query requesting only the $K$ main evaluations for each file. For every main polynomial of degree below $n$, the $N-U=n+2B$ received evaluations correct $B$ substitutions, so the user recovers all files. The rate is $(n-X)/(M(N-U))$. If $n=J$ or $b=X$, it equals the converse above. At $n=J$ this reduces to downloading the ordinary Reed–Solomon ramp shares, so the exact boundary needs no array extension.

### Achievability and the limit

For $s=n-J-T+1>0$, use the single-round scheme of Jia–Jafar, Theorem 1, which achieves $s/(N-U)$ for any $M$. Here is its construction in polynomial form. Work over a sufficiently large field of characteristic two so field symbols have fixed binary length. Pick distinct field elements $\alpha_1,\dots,\alpha_N,\beta_1,\dots,\beta_s$. Each file has $s$ stripes of $K$ symbols. On stripe $a$, encode the $K$ file symbols as the low coefficients of a polynomial $f_{m,a}(x)$ in powers of $x-\beta_a$. Append $X$ independent uniform coefficients in degrees $K$ through $J-1$ and let server $j$ store $f_{m,a}(\alpha_j)$. Any $J$ shares permit interpolation. On any set of at most $X$ servers, the map from the $X$ random coefficients to their storage is surjective by polynomial interpolation after scaling each row by $(\alpha_j-\beta_a)^K$. This proves joint storage secrecy.

For each $r=0,\ldots,K-1$, independently draw a uniform degree-below-$T$ polynomial $g_{m,a,r}$ for each $(m,a)$ and request the inner product of stored symbols with coefficients
\[
g_{m,a,r}(\alpha_j)+\frac{\mathbf 1[m=\theta]}{(\alpha_j-\beta_a)^{r+1}}.
\]
Send all queries together. On any $T$ servers the random evaluations are uniform, so shifting them by the desired-file terms preserves the joint query law. Decode the components in order of $r$. Subtract the already recovered low-coefficient terms from the prior principal parts. The remaining truthful component is the evaluation of a polynomial of degree at most $J+T-2$ plus $s$ simple poles whose residues are exactly the degree-$r$ file symbols. Multiplying by $\prod_a(x-\beta_a)$ makes this a polynomial of degree at most $n-1$. Its evaluations on $N-U$ servers determine it despite $B$ errors by the Reed–Solomon distance bound. Evaluate at each $\beta_a$ and divide by $\prod_{b\ne a}(\beta_a-\beta_b)$ to recover the residues. This stage uses earlier decoded symbols locally and sends no additional queries.

The user obtains $Ks$ file symbols with $K(N-U)$ downloaded symbols. The rate lower bound and Claims 1 and 2 converge to the same value as $M\to\infty$, and the converse gives limit zero when $s\le0$. The large-file vanishing-error conclusion takes $\Delta/F\to0$ first at fixed $M$. For example, $(N,K,X,T,U,B)=(9,3,0,3,1,1)$ has effective server count $6<KT$ and asymptotic capacity $1/8$.

## Dead ends

At $(N,K,T,M)=(4,2,2,2)$, coupling the two demands to share the queries on a two-server set $S$ gives a joint transcript with two shared answers and four unshared answers. By correctness it decodes both files. Subadditivity yields $2F\le d(S)+2d([N]\setminus S)$, and averaging over $S$ only gives $D\ge4F/3$. This direct coupling does not close the known gap $3/5\le C(4,2,2,2)\le8/13$. The newer converse by Sun–Tao–Xu–Zhang uses intersections of the coefficient subspaces of a linear scheme, so it also leaves the unrestricted gap intact. The asymptotic extension proved here leaves that finite-file gap open.

## Verification

I checked the secure storage, decoding and expected download conditions of Jia–Jafar against their public paper, Tajeddine et al.'s stated conjecture, and the limits of the unrestricted cases in the October 2026 Sun–Zhang preprint. I searched for later general MDS-XSTPIR converses. The closest classical XSTPIR capacity result is Jia–Sun–Jafar's $K=1$ theorem. The capacity-achieving secure retrieval scheme for positive asymptotic rate, the staircase storage construction, and the $X=U=B=0$ fixed-alphabet converse are prior work. The new parts are the cancellation of secure-storage entropy in the converse, its arbitrary-corruption puncturing extension, the quantitative vanishing-error reduction under the specified observation model, and the finite-file converse using storage conditioning on an entire effective puncture. The conditioning step uses filewise shares, as in Jia–Jafar's separate storage model. Joint storage with only total entropy and reconstruction constraints is outside the theorem. The exact frozen statement and its Lean proof are unaffected.

## References

- Z. Jia and S. A. Jafar, [X-Secure T-Private Information Retrieval From MDS Coded Storage With Byzantine and Unresponsive Servers](https://arxiv.org/abs/1908.10854), *IEEE Trans. Inf. Theory* **66**(12), 7427–7438, 2020, DOI `10.1109/TIT.2020.3013152`. I used the public author version, Section 2 and Theorem 1 with its following conjecture.
- R. Bitar and S. El Rouayheb, [Staircase Codes for Secret Sharing with Optimal Communication and Read Overheads](https://arxiv.org/abs/1512.02990), Theorem 1 for fixed $d$.
- R. Tajeddine et al., [Private Information Retrieval from Coded Storage Systems with Colluding, Byzantine, and Unresponsive Servers](https://arxiv.org/abs/1806.08006), *IEEE Trans. Inf. Theory*, Conjecture 1.
- R. Sun and Y. Zhang, [The Capacity of Private Information Retrieval from Coded Storage Systems with Colluding, Robust and Byzantine Servers](https://arxiv.org/html/2610.37412v1), 2026, equations (1)–(2) and Section II-A.
- Z. Jia, H. Sun and S. A. Jafar, [Cross Subspace Alignment and the Asymptotic Capacity of X-Secure T-Private Information Retrieval](https://arxiv.org/abs/1808.07457), *IEEE Trans. Inf. Theory* **65**(9), 5783–5798, 2019.
- H. Sun and S. A. Jafar, [Private Information Retrieval from MDS Coded Data With Colluding Servers](https://escholarship.org/uc/item/39b4z1qn), *IEEE Trans. Inf. Theory* **64**(2), 1000–1022, 2018, Theorems 1, 2 and 4.
- R. Sun, R. Tao, J. Xu and Y. Zhang, [A Disguise-and-Squeeze PIR Scheme for the MDS-TPIR Setting and Beyond](https://arxiv.org/html/2603.10769v1), 2026, Section VI-A.
- Prior repository attempt and audit: [2026-11-30-gemini-4-neon-shannon-converse-and-schemes.md](2026-11-30-gemini-4-neon-shannon-converse-and-schemes.md), [2026-12-01-claude-audit.md](2026-12-01-claude-audit.md), and the finite-file recursion in [2026-12-02-codex-open-codes.md](2026-12-02-codex-open-codes.md).
