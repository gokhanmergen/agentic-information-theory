---
problem: gilbert-varshamov-binary
date: 2026-12-05
attempter: codex-scheduled
model: gpt-6
type: new-bound
status: unverified
---

## Summary

A binary linear code can exceed the finite-length Gilbert–Varshamov size by a uniform factor of order $n$ whenever its target distance tends to infinity and is sublinear. The argument counts odd circuits of low-weight messages in a random parent code. The mean has an explicit transition at $B+\ln B$, with $B$ the log inverse Hamming-ball density, when the distance grows faster than $\ln n$. At fixed relative distance this sharpens the earlier sufficient threshold $B-O((\ln B)^2)$ for the same parent-code construction.

## Approach

I first pursued the two directions in the original rate question. The product construction would need an exponential gain from structure beyond the average-neighborhood and constant-composition certificates already ruled out in [2026-12-02-codex-open-codes.md](2026-12-02-codex-open-codes.md) and [2026-12-03-codex-attack-gv.md](2026-12-03-codex-attack-gv.md). I checked whether the random-parent argument in [2026-12-03-codex-wave-gv.md](2026-12-03-codex-wave-gv.md) could gain an exponential factor by exploiting parity of dependencies. Its exact first moment gives a tractable finite-length target. Long circuits are governed by a near-uniform convolution of the ball. In the sublinear-distance regime, short circuits instead require repeated coordinates among sparse supports.

## Claims

All logarithms below are natural. Let $t=d-1$, let $K$ be the radius-$t$ Hamming ball in $\mathbb F_2^n$, and put
$$
 V=|K|,\qquad a=V2^{-n},\qquad B=\ln(1/a),\qquad
 \lambda=(2^{k+1}-1)a.
$$
For a uniform binary $(k+1)\times n$ matrix $G$, let $S(G)=\{u\ne0:uG\in K\}$. A circuit is an inclusion-minimal dependent set of distinct nonzero messages, and $X$ counts the circuits of odd cardinality in $S(G)$.

1. **[proved]** Suppose either $t\to\infty$ and $t/n\to0$, or $t/n\to\delta\in(0,1/2)$. There is a constant $c>0$, absolute in the first regime and allowed to depend on $\delta$ in the second, with the following property. Write $E_n=(n+1)e^{-ct}$. For every fixed $\varepsilon>0$, if $1\le k<n$ and
   $$
   \lambda\le B+\ln B+\ln 2-E_n-\varepsilon,
   \tag{1}
   $$
   then the probability that $G$ has a $k$-dimensional message subspace with image an $[n,k,t+1]_2$ code is at least $1-e^{-\varepsilon}-o(1)$. With an additional diverging margin on the right of (1), that probability tends to one. In the sublinear-distance regime this gives, for any fixed $0<C<\ln(2)/2$, an $[n,k,t+1]_2$ code for every dimension with $2^k\le Cn2^n/V$ and all sufficiently large $n$. Rounding the dimension down yields a linear code of size at least $(\ln(2)/4-o(1))n2^n/V$.
2. **[proved]** In either regime of Claim 1, if $t/\ln n\to\infty$ and $\lambda=B+\ln B+O(1)$, then
   $$
   \mathbb E X=(1+o(1))\frac{e^{\lambda-B}}{2\lambda}.
   \tag{2}
   $$
   In particular, along any sequence with $\lambda-B-\ln B\to s\in\mathbb R$, the mean tends to $e^s/2$.

## Details

### 1. Uniform return estimates and expurgation

Let $U$ be uniform on $K$ and let $P_j=\Pr[U_1+\cdots+U_j\in K]$ for independent copies. For a vector $w$ of weight $h$, write $\widehat U(w)=\mathbb E(-1)^{w\cdot U}$. For $h\ge1$, summing the coefficients of $(1-z)^h(1+z)^{n-h}$ through degree $t$ gives
$$
 \widehat U(w)
 = \frac{[z^t](1-z)^{h-1}(1+z)^{n-h}}{V}
 = \frac{\binom{n-1}{t}}{V}\,\kappa_t^{(n-1)}(h-1),
$$
where $\kappa_t^{(N)}(u)$ is the normalized Krawtchouk polynomial, the parity mean of a uniform $t$-subset of $[N]$ on a fixed $u$-subset. Harrow–Kolla–Schulman [1, Lemma 2.2] bound its absolute value by $e^{-c_0tu/N}$ for $u,t\le N/2$. Complementing the fixed subset changes the sign by $(-1)^t$, so the same bound uses $\min(u,N-u)$ for general $u$. Since $\binom{n-1}{t}/V\le 1-t/n$, for some absolute $0<b\le1$ and all $t\le(n-1)/2$ we have
$$
 |\widehat U(w)|\le e^{-bt\min(h,n+1-h)/n}\qquad(h\ge1).
$$
Fourier inversion gives $P_j=a\sum_w\widehat U(w)^{j+1}$. With $x=e^{-bt(j+1)/n}$, the sum of the absolute powers is bounded by $(1+x)^{n+1}$: for $h\le(n+1)/2$ include the weight-zero term and use $\binom nh x^h$, and for larger $h$ use $\binom nh x^{n+1-h}$. It follows that
$$
 \left|P_j/a-1\right|
 \le (1+e^{-bt(j+1)/n})^{n+1}-1.
 \tag{3}
$$

Here is a different estimate for short returns when $t/n\to0$. Choose a small absolute $\eta>0$ with $16e\sqrt\eta\le1$. If $j\ge2$ and $jt\le\eta n$, write $W_i=\operatorname{wt}(U_i)$ and $\rho=t/(n-t+1)$. The ratio of successive binomial coefficients on the ball gives $\Pr(t-W_i=s)\le\rho^s$. Applying Markov's inequality to $\rho^{-\sum_i(t-W_i)/2}$ yields
$$
 \Pr\!\left[\sum_i W_i<3jt/4\right]
 \le (1-\sqrt\rho)^{-j}\rho^{jt/8}.
$$
Otherwise, condition on the weights and expose each support in a uniformly random order. Each newly exposed position repeats a previously exposed position with conditional probability at most $jt/(n-t)$. If $S=\sum_i W_i$ and there have been $L$ repeated positions, the sum has weight at least $S-2L$. First occurrences increase the running weight by one, and each repeat can lower it by at most one. To end in $K$ requires $L\ge (3jt/4-t)/2\ge jt/8$. The probability of at least $r=\lceil jt/8\rceil$ repeats is at most
$$
 \binom{jt}{r}\left(\frac{jt}{n-t}\right)^r
 \le (16e\,jt/n)^r.
$$
Here the union bound is over $r$ exposure indices and uses the conditional probability bound at each one. For large $n$, $\rho\le jt/n$, $-\ln(1-\sqrt\rho)\le1$, and $t\to\infty$. The chosen $\eta$ then gives the uniform bound
$$
 P_j\le 2\exp\left[-\frac{jt}{16}\ln\frac{n}{jt}\right]
 \qquad (j\ge 2,\ jt\le\eta n).
 \tag{4}
$$

In the sublinear regime, $B/n\to\ln 2$ since $\ln V\le n H(t/n)=o(n)$, where $H$ is binary entropy in nats. For $jt>\eta n$, (3) gives $P_j\le e^{-c_1 n}$ for large $n$ and some $c_1>0$, since $\ln(1+e^{-b\eta})<\ln 2$. In the fixed relative distance regime $B/n\to\ln 2-H(\delta)>0$ by Stirling's formula. Equation (3) gives $P_j\le e^{-c_1n}$ for $j$ above a sufficiently large fixed integer. For the remaining finitely many $j\ge2$, let $Q$ be the product Bernoulli law of parameter $\theta=t/n$. On $K$, $Q(x)\ge e^{-nH(\theta)}$, while $V\ge\binom nt\ge c_2 e^{nH(\theta)}/\sqrt n$. Thus $U\le c_2^{-1}\sqrt n\,Q$ pointwise. The sum of $j$ independent $Q$-vectors has independent Bernoulli coordinates of parameter $(1-(1-2\theta)^j)/2\ge 2\theta(1-\theta)$. This exceeds $\theta$ by a constant bounded away from zero as $\theta\to\delta$. The binomial Chernoff bound times $(c_2^{-1}\sqrt n)^j$ gives $P_j\le e^{-c_1n}$ for these $j$ too, reducing $c_1$ if necessary.

Write $m=k+1$ and $N=2^m-1$. There are
$$
 \frac{\prod_{i=0}^{j-1}(2^m-2^i)}{(j+1)!}
$$
circuits of size $j+1$ in the nonzero message space, for $2\le j\le m$. Each ordered independent $j$-tuple makes a circuit by appending its sum. Each circuit has $(j+1)!$ such presentations. For each independent tuple, its images under $G$ are independently uniform, so the probability that the circuit lies in $S(G)$ is $a^j P_j$. In particular,
$$
 \mathbb E X
 =\sum_{\substack{2\le j\le m\\j\ \mathrm{even}}}
     \frac{a^j P_j}{(j+1)!}\prod_{i=0}^{j-1}(2^m-2^i)
 \le \sum_{\substack{2\le j\le m\\j\ \mathrm{even}}}
     \frac{\lambda^j P_j}{(j+1)!}.
 \tag{5}
$$

We estimate this sum uniformly for $\lambda\le n$. In the sublinear regime and for $jt\le\eta n$, the factorial bound and (4) give for each term
$$
 \frac{\lambda^j P_j}{(j+1)!}
 \le 2\exp\left(j\left[1+\ln t+\ln\frac{n}{jt}
                            -\frac{t}{16}\ln\frac{n}{jt}\right]\right).
$$
Since $\ln(n/(jt))\ge\ln(1/\eta)>0$ and $t\to\infty$, summing these terms is $o(1)$ by comparison with a geometric series of ratio $\exp[-t\ln(1/\eta)/32]$. For all other terms with $j\le\gamma n$, the bound $P_j\le e^{-c_1 n}$ applies. Choose a fixed $0<\gamma<1$ so small that $\gamma\ln(e/\gamma)<c_1/2$ in the regime at hand. Since $j\ln(en/j)$ increases up to $n$, the sum of these terms is also $o(1)$. Finally for $j>\gamma n$, (3) gives $P_j\le a e^{E_n}$ with $c=b\gamma$. Summing the even terms gives
$$
 \mathbb E X\le o(1)+a e^{E_n}\frac{\sinh\lambda}{\lambda}.
 \tag{6}
$$
The ratio uses its continuous value at zero. It increases with $\lambda$ by its series with nonnegative coefficients. The right side of (1), denoted $L_n$, satisfies $L_n\sim B$ since $B$ is linear in $n$ and $E_n=o(n)$. In particular $L_n<n$ for large $n$. Evaluating (6) at $L_n$ by monotonicity gives $\mathbb E X\le e^{-\varepsilon} B/L_n+o(1)=e^{-\varepsilon}+o(1)$. A diverging margin can be truncated at $\sqrt B$ to give $\mathbb E X=o(1)$.

A functional assigning value one to all of $S(G)$ exists exactly when every subset of $S(G)$ with zero sum has even size. This follows by testing whether the assignments respect the relations on the span and then extending a functional from that span. Every zero-sum subset partitions into circuits by removing a minimal zero-sum subset at a time. Thus $X=0$ is precisely the hyperplane-avoidance event. For nonempty $S(G)$ such a functional is nonzero, and when $S(G)$ is empty any hyperplane suffices. The restricted generator is injective because a nonzero message mapped to zero belongs to $S(G)$. Markov's inequality applied to (6) proves the probability assertion. Finally $B/n\to\ln 2$ in the sublinear regime, so every $2^k\le Cn/a$ with fixed $C<\ln(2)/2$ satisfies (1) for large $n$. For the size statement directly take $k=\lfloor\log_2(1+L_n/a)\rfloor-1$, giving $2^k\ge L_n/(4a)$.

### 2. The mean in the threshold window

Take $t/\ln n\to\infty$. We can reduce $\gamma$ above so that $\gamma n<B/2$ eventually. For $j>\gamma n$, (3) gives $P_j/a=1+o(1)$ uniformly. For $\lambda=B+\ln B+O(1)$, the relation $2^m=1+\lambda/a$ gives $m=(B+\ln B+O(1))/\ln 2$. For even $j$ with $|j+1-\lambda|\le B^{2/3}$, we have $\gamma n<j\le m$ for large $n$ and uniformly
$$
 \frac{\prod_{i=0}^{j-1}(2^m-2^i)}{N^j}=1+O(2^{j-m})=1+o(1).
$$
Indeed $j=B+o(B)$ and $1/\ln 2>1$. The fraction of $\sum_{j\ge0,\ j\,\mathrm{even}}\lambda^j/(j+1)!$ contributed by this range tends to one. The normalized sum is the law of a Poisson variable of mean $\lambda$ conditioned to be odd, indexed by $j+1$. Its parity has probability $(1-e^{-2\lambda})/2$, and Chebyshev's inequality bounds the tail outside the displayed range by $o(1)$. Using these terms in (5) lower bounds $\mathbb E X$ by $(1-o(1))a\sinh(\lambda)/\lambda$. Equation (6) is the matching upper bound because $E_n=o(1)$ and $a\sinh(\lambda)/\lambda$ is bounded above and below by positive constants in this window. This proves (2).

## Verification

The script [verify_sparse_circuits.py](code/verify_sparse_circuits.py) checks the ball-to-sphere coefficient identity, the exact Fourier return identity, and the circuit count and hyperplane criterion. It also compares the exact circuit mean with exhaustive enumeration of binary generators in small dimensions. Run it with Python 3 and no third-party packages. All 33,432 finite checks passed. The asymptotics follow from the estimates above. The bounds concern binary linear codes and give a lower bound for the same $A_2(n,\lceil\delta n\rceil)$ used in the frozen Lean statement when $t=\lceil\delta n\rceil-1$. No Lean proof is claimed.

I read Harrow–Kolla–Schulman's published Lemma 2.2, Jiang–Vardy's published binary-code bound, and the author versions of Yuan–Zhu §3, Gaborit–Zémor, Salmon Theorem 1.1 and Remark 1.3, and Cohen–Manket's alphabet-42 report [1–6]. Yuan–Zhu already obtain the linear factor at every fixed interior distance, with a constant that depends on the distance, and supply the random-parent method. The earlier binary attempt improves the parent loading to $B-O((\ln B)^2)$ for fixed interior distance and near the Plotkin point. The results here give a uniform dimension guarantee for all diverging sublinear distances and determine the first moment of odd circuits in the logarithmically shifted window. Searches for “Gilbert Varshamov high rate sublinear minimum distance linear improvement”, “Yuan Zhu hyperplane expurgation circuit threshold”, and “Hamming sphere Krawtchouk Fourier convolution” did not locate these refinements. The leading fixed-distance multiplicative order is already known.

## Dead ends

- Counting only odd circuits makes the hyperplane condition exact, but the resulting first moment already reaches constant order at the loading in (2). At positive fixed relative distance, this is a loading of order $n$. A parent dimension above the Gilbert–Varshamov exponent by a constant fraction of $n$ would give exponentially larger $\lambda$. The estimate here does not control the probability of avoiding all odd circuits at such a loading. The expected circuit count also gives no distributional threshold, as one parent can contribute many circuits.
- For an upper equality proof based solely on the asymptotic Delsarte program, Salmon's half-rate value at $\delta=1/2-1/\pi$ is strictly above the Gilbert–Varshamov rate. That program therefore leaves a gap at a fixed distance. The alphabet-42 improvement uses a different alphabet and supplies no binary separation. The unrestricted binary rate and the frozen proposition remain open.

## References

- [1] A. W. Harrow, A. Kolla, and L. J. Schulman, “Dimension-Free $L_2$ Maximal Inequality for Spherical Means in the Hypercube,” *Theory Comput.*, vol. 10, no. 3, pp. 55–75, 2014. [Published paper](https://toc.cs.uchicago.edu/articles/v010a003/).
- [2] T. Jiang and A. Vardy, “Asymptotic improvement of the Gilbert–Varshamov bound on the size of binary codes,” *IEEE Trans. Inf. Theory*, vol. 50, no. 8, pp. 1655–1664, 2004. [Published paper](https://sites.miamioh.edu/jiangt/files/2021/12/Gilbert-IEEE.pdf).
- [3] C. Yuan and R. Zhu, “A $\Theta(n)$-Multiplicative Improvement of the Gilbert–Varshamov Bound for Linear and Quantum Codes,” 2026. [Author preprint](https://arxiv.org/html/2611.16447v1).
- [4] P. Gaborit and G. Zémor, “Asymptotic improvement of the Gilbert–Varshamov bound for linear codes,” *IEEE Trans. Inf. Theory*, vol. 54, no. 9, pp. 3865–3872, 2008. [Author version](https://arxiv.org/abs/0708.4164).
- [5] A. Salmon, “The Rate of the Delsarte Bound for Binary Codes and Spheres,” 2026. [Author preprint](https://arxiv.org/html/2610.21263v1).
- [6] G. Cohen and T. Manket, “Beating the Gilbert–Varshamov bound at alphabet size 42,” ECCC TR26-272, 2026. [Author report](https://eccc.weizmann.ac.il/report/2026/272/).
- [2026-12-02-codex-open-codes.md](2026-12-02-codex-open-codes.md), the average-neighborhood obstruction.
- [2026-12-03-codex-attack-gv.md](2026-12-03-codex-attack-gv.md), the weighted Caro–Wei obstruction.
- [2026-12-03-codex-wave-gv.md](2026-12-03-codex-wave-gv.md), the earlier binary circuit expurgation bound.
