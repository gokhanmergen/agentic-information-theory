---
problem: ldp-minimax-kl-sharp
date: 2026-12-05
attempter: codex-scheduled
model: gpt-6.2
type: partial-result
status: unverified
---

## Summary

For fixed alphabet size, uniform selection of a subset of size $\lfloor k/2\rfloor$ attains the exact limiting minimax forward-KL risk in a range of the critical privacy regime $\varepsilon_n\asymp n^{-1/2}$. Within this range and at positive signal, a necessary and sufficient condition for a sequence of mechanisms to attain the limit is convergence of its normalized Fisher information to a specific isotropic matrix. When $\sqrt n\,\varepsilon_n$ tends to zero, maximal trace alone suffices to attain the exact first improvement over the risk $\ln k$ of uniform guessing.

## Approach

At the critical scale, the uniform prior on the simplex vertices yields a Gaussian log-loss lower bound. A trace constraint on the privacy scores and matrix-SNR concavity make this lower bound sharp among all admissible Gaussian score limits. Under the isotropic limit, a sharp entropy bound shows that the vertex-posterior rule has its worst risk at the vertices in an explicit range of signal strengths. A separate expansion resolves the smaller improvement when the signal vanishes.

## Claims

Use nats and fix $k\ge2$. Let $R_n(Q)$ be the minimax risk for the channel $Q$ used independently on each sample. Write $R_n^{\rm LDP}$ and $R_n^{\rm SS}$ for the unrestricted and subset-selection infima with privacy parameter $\varepsilon_n>0$. Set
$$
 \delta_n=e^{\varepsilon_n}-1,\quad
 b_n=n\delta_n^2,\quad
 M_k=\frac{\lfloor k^2/4\rfloor}{k},\quad
 c_k=\frac{M_k}{k-1},\quad
 u=\tfrac1k\mathbf1,\quad \Pi=I-\tfrac1k\mathbf1\mathbf1^\mathsf T.
$$
For a channel $Q_n$, let $q_p$ denote its output law under $p$, and define $G_n=\mathbb E_{q_u}[v_Yv_Y^\mathsf T]$ with $v_{y,i}=(Q_n(y\mid i)/q_u(y)-1)/\delta_n$ on used outputs. Thus $G_n$ is the Fisher information on the simplex tangent space at $u$, divided by $\delta_n^2$ and represented in ambient coordinates.

1. **[proved]** If $\sqrt n\,\delta_n\to\tau$ and $a=c_k\tau^2\le2\ln2$, then
   $$
   \lim_n R_n^{\rm LDP}=\lim_n R_n^{\rm SS}
   = H(J\mid\sqrt a\,e_J+Z)
   =\mathbb E\ln\!\left(1+\sum_{j=2}^k e^{-a+\sqrt a(Z_j-Z_1)}\right),
   $$
   where $J$ is uniform on $[k]$ and $Z\sim N(0,I_k)$ is independent of $J$. Uniform subset selection of size $\lfloor k/2\rfloor$ or $\lceil k/2\rceil$ attains the limit. If $\tau>0$, a sequence of admissible channels attains this limit if and only if $G_n\to c_k\Pi$.
2. **[proved]** If $b_n\to0$, then uniformly over sequences of admissible channels,
   $$
     R_n(Q_n)=\ln k-\frac{b_n}{2k}\operatorname{tr}G_n
       +O_k(b_n\delta_n+b_n^{3/2}).
   $$
   Hence $R_n^{\rm LDP}$ and $R_n^{\rm SS}$ have the same expansion with $\operatorname{tr}G_n$ replaced by $M_k$. An admissible channel sequence attains the sharp coefficient of $b_n$ if and only if $\operatorname{tr}G_n\to M_k$. For $k\ge3$ this permits mechanisms with rank-one information, which are strictly suboptimal in the positive-signal regime in Claim 1.

## Details

### 1. Scores and the privacy constraint

Let $\Delta_k$ be the probability simplex and $T=\mathbf1^\perp$ its tangent space. Omit outputs with zero baseline probability, which vanish under every input. For every used output $y$, the minimum $m_y$ of $Q_n(y\mid i)$ is positive by privacy. With $r_{y,i}=(Q_n(y\mid i)/m_y-1)/\delta_n$, we have $r_y\in[0,1]^k$ and
$$
 v_y=\frac{\Pi r_y}{1+\delta_n\,\overline r_y},\qquad
 \frac{q_p(y)}{q_u(y)}=1+\delta_n v_y^\mathsf T(p-u),\qquad
 \mathbb E_{q_u}v_Y=0,
$$
where $\overline r_y=k^{-1}\sum_i r_{y,i}$. The norm square $\|\Pi r\|^2$ is convex in $r$, so its maximum on the cube occurs at a cube vertex. At the indicator of an $s$-subset it equals $s(k-s)/k$. Consequently $\|v_y\|^2\le M_k$, $\operatorname{tr}G_n\le M_k$ and $G_n\mathbf1=0$. All these bounds are independent of the size of the output alphabet.

For uniform size-$s$ subset selection, $q_u$ is uniform on the $s$-subsets and $v_S=\Pi\mathbf1_S/(1+\delta_n s/k)$. Permutation invariance and the kernel containing $\mathbf1$ make $G_n$ scalar on $T$. Its trace gives
$$
 G_n=\frac{s(k-s)}{k(k-1)(1+\delta_n s/k)^2}\,\Pi .
$$
Both proposed subset sizes maximize the limiting trace. Each uniform layer uses one output per subset and satisfies the frozen subset predicate.

### 2. Critical scale lower bound

Work along any subsequence on which $G_n\to G$. For bounded $\sqrt n\,\delta_n$ we have $\delta_n\to0$. Put $A=\tau^2G$. Under the baseline $q_u^{\otimes n}$ the vector $S_n=\delta_n\sum_{t=1}^n v_{Y_t}$ converges to $N(0,A)$ by the bounded triangular-array central limit theorem, also when $A$ is singular. For the $j$-th vertex, let $L_{n,j}$ be the likelihood ratio relative to the baseline. Then
$$
 \ln L_{n,j}=S_{n,j}-\tfrac12 b_n(G_n)_{jj}+o_{\Pr}(1).
$$
Indeed the total cubic Taylor remainder is bounded by a constant times $n\delta_n^3$, and the centered quadratic sum multiplied by $\delta_n^2$ has variance $O_k(n\delta_n^4)$. These errors vanish jointly in the finitely many vertices. Also
$\mathbb E_u L_{n,j}^2=(1+\delta_n^2(G_n)_{jj})^n$ is bounded.

Under the uniform vertex prior the Bayes risk is the conditional entropy of $J$, because the loss at vertex $j$ is minus the log of the reported mass on $j$. In baseline variables it is the expectation of
$$
 \overline L_n\,H\big((L_{n,j}/(k\overline L_n))_{j=1}^k\big),\qquad
 \overline L_n=\tfrac1k\sum_j L_{n,j}.
$$
The integrand is continuous at positive likelihood vectors, and its magnitude is bounded by $\overline L_n\ln k$. The second-moment bound gives uniform integrability. The limiting likelihoods are the likelihood ratios in the experiment $A^{1/2}(e_J-u)+N$, where $N$ is standard Gaussian on $T$. This follows by comparing each Gaussian mean to zero and writing its linear log likelihood as the $j$-th coordinate of $A^{1/2}N$. Thus the liminf minimax risk on the subsequence is at least $\ln k-F(A)$, where $F(B)=I(J;B^{1/2}(e_J-u)+N)$ for a positive semidefinite $B$ on $T$.

The Gaussian matrix-SNR derivative identities in Reeves–Pfister–Dytso, Lemma 4, imply that $F$ is concave and that its Hessian at a positive definite $B$, in symmetric direction $H$, is
$$
 D^2 F(B)[H,H]=-\tfrac12\mathbb E\|\Phi^{1/2}H\Phi^{1/2}\|_{\mathrm F}^{\,2},
$$
where $\Phi$ is the posterior covariance of $e_J-u$. Each posterior gives positive mass to all vertices, so $\Phi$ is positive definite on $T$. The Hessian is therefore strictly negative in every nonzero direction. At $aI_T$ with $a>0$, permutation symmetry makes the gradient $\tfrac12\mathbb E\Phi$ a positive scalar multiple of $I_T$. Since $\operatorname{tr}A\le(k-1)a$, the directional derivative toward $A$ is nonpositive. Strict concavity along the segment gives $F(A)<F(aI_T)$ if $A\ne aI_T$. This remains true for singular $A$ by continuity at the endpoint. For continuity, the finitely many Gaussian means converge by continuity of the matrix square root, and the posterior log losses expressed under each true vertex are bounded by a constant times $1+\|N\|$ on bounded matrix sets. If $a=0$ then $A=0$ by the trace bound. Every subsequence of $G_n$ has a convergent further subsequence, so the lower bound applies also when the channels are chosen anew for each $n$ to approach the unrestricted infimum.

### 3. Critical scale upper bound and optimal mechanisms

Use the estimator $\widehat p_i=\exp(S_{n,i})/\sum_j\exp(S_{n,j})$. Under any sequence of inputs $p_n\to p$ in the simplex, the score identity gives
$$
 \mathbb E_{p_n}S_n=b_n G_n(p_n-u),\qquad
 \operatorname{Cov}_{p_n}(S_n)=b_n(G_n+O_k(\delta_n)).
$$
The covariance estimate follows by multiplying each score outer product by $q_{p_n}/q_u=1+O_k(\delta_n)$ and subtracting the outer product of the one-report mean. If $G_n\to c_k\Pi$, the same central limit argument gives the law of $S_n$ converging to that of $a(p-u)+\sqrt a\,\Pi Z$. The log-sum-exp grows at most linearly in the norm and all score sums have bounded second moment, so expected loss converges along every such sequence. Compactness of the simplex then bounds the limsup of the supremum of the risks by the maximum of the limiting risk.

In this limiting experiment, projection off the common coordinate does not affect the predictor. The risk at $p$ is
$$
 f_a(p)=\sum_i p_i\ln p_i
  -a\,p^\mathsf T(p-u)
  +\mathbb E\ln\!\sum_i \exp(a(p_i-u_i)+\sqrt a\,Z_i).
$$

Write $\psi_a(p)$ for the last term. By convexity of log-sum-exp, $\psi_a(p)\le\sum_j p_j\psi_a(e_j)=\psi_a(e_1)$. All vertices have the same risk by symmetry, so
$$
 f_a(p)-f_a(e_1)\le -H(p)+a(1-\|p\|^2).
$$
The entropy bound $H(p)\ge2\ln2\,(1-\|p\|^2)$ holds on every finite simplex. To see this first for a binary probability $t$, put $x=1-2t$. The binary entropy is $\ln2-\sum_{\ell\ge1} x^{2\ell}/[2\ell(2\ell-1)]$, and the coefficients sum to $\ln2$ by continuity at $x=1$. Since $x^{2\ell}\le x^2$ for $|x|\le1$, the binary entropy is at least $4\ln2\,t(1-t)$. For the induction step split $p$ into one atom of mass $1-t$ and the remaining masses $t r_i$. The entropy decomposes as the binary entropy plus $tH(r)$, while the impurity decomposes as $2t(1-t)+t^2(1-\|r\|^2)$. Apply induction and use $t\ge t^2$, with the pure-atom case immediate. The binary uniform law gives equality.

Thus the maximum is at the vertices for $a\le2\ln2$. At a vertex the predictor is the uniform-prior posterior, because all Gaussian vertex means have equal norm. Its risk is the common vertex conditional cross-entropy, giving Claim 1 and the displayed integral.

For positive $\tau$, if $G_n$ fails to converge to $c_k\Pi$, some subsequential limit differs from it. The strict lower bound on that subsequence prevents attainment of the optimal limiting risk. Convergence is sufficient by the explicit predictor. This argument includes sequences of varying output alphabets.

### 4. Vanishing signal and the trace criterion

Under the uniform vertex prior, conditional independence implies $I(J;Y^n)\le n I(J;Y)$. In the one-report mutual information the baseline law is $q_u$. Expanding $(1+t)\ln(1+t)=t+t^2/2+O(|t|^3)$ with $t=\delta_n v_{y,j}$ gives
$$
 I(J;Y)=\frac{\delta_n^2}{2k}\operatorname{tr}G_n+O_k(\delta_n^3).
$$
Here the linear term averages to zero and the remainder is uniform by the score bound. Subtracting the upper bound on $I(J;Y^n)$ from $\ln k$ gives the minimax lower bound in Claim 2.

For the upper bound, put $d_n=\operatorname{diag}G_n$ as a vector, $m_n=\operatorname{tr}G_n/k$, and take the softmax of $W_n=S_n+b_n(m_n\mathbf1-d_n)$. The deterministic shift balances the first-order risks of the vertices. Uniformly in $p$ and the mechanism,
$$
 \mathbb E_p W_n=b_n[G_n(p-u)+m_n\mathbf1-d_n],\qquad
 \mathbb E_p\|W_n\|^2=b_n\operatorname{tr}G_n+O_k(b_n\delta_n+b_n^2).
$$
After centering each summand in $S_n$, the fourth moment of the sum is $O_k(n^2\delta_n^4)=O_k(b_n^2)$ by independence and the uniform score bound. Its mean and the shift are $O_k(b_n)$. Hence $\mathbb E_p\|W_n\|^3=O_k(b_n^{3/2})$ for $b_n\le1$. The vector $W_n$ lies in $T$. Log-sum-exp has bounded third derivatives because those derivatives are third centered moments of a categorical vector with bounded coordinates. Its Taylor expansion on $T$ at zero is $\ln k+\|W_n\|^2/(2k)+O_k(\|W_n\|^3)$. The resulting risk is, up to $O_k(b_n\delta_n+b_n^{3/2})$ uniformly,
$$
 \ln k+\sum_i p_i\ln p_i - b_n p^\mathsf T G_n p+b_n p^\mathsf T d_n-\frac{b_n m_n}{2}.
$$
For all sufficiently small $b_n$, this function is convex on the simplex by $\|G_n\|_{\rm op}\le M_k$ and the entropy Hessian bound $\sum_i h_i^2/p_i\ge\|h\|_1^2\ge2\|h\|_2^2$ for any $h\in T$ and interior $p$. Cauchy–Schwarz gives the first inequality. For the second, split $h$ into positive and negative parts with equal sums. The displayed risk approximation has value $\ln k-b_n m_n/2$ at every vertex, proving the upper bound. Taking infima and using the balanced uniform subset layer gives the common sharp coefficient.

For the rank-one example choose a fixed $s$-subset $S$ of size $s=\lfloor k/2\rfloor$ and report its membership bit using binary randomized response with parameter $\varepsilon_n$. Equivalently, the only reported subsets are $S$ and $S^c$, with respective probabilities proportional to $1+\delta_n\mathbf1_{\{i\in S\}}$ and $1+\delta_n\mathbf1_{\{i\in S^c\}}$ under input $i$, and common normalizer $2+\delta_n$. The two baseline probabilities tend to $1/2$ and the score vectors tend to $\pm\Pi\mathbf1_S$. The limiting information has trace $M_k$ and rank one, so it differs from $c_k\Pi$ when $k\ge3$.

## Verification

All comparisons above are analytic. The exact-arithmetic checks below exercise the uniform-layer information formula, the trace bound at cube vertices, the rank-one trace calculation, the sign of the fixed-privacy comparisons in Dead ends, and the first-order vertex cancellation. They use only the Python standard library and passed all 724 assertions. The catalog, frozen-statement lock, and site build also passed.

```python
from fractions import Fraction as F
from itertools import combinations
from math import comb

checks = 0
for k in range(2, 13):
    m = F(k * k // 4, k)
    for s in range(k + 1):
        subsets = list(combinations(range(k), s))
        mean = F(s, k)
        diagonal = sum((F(0 in S) - mean)**2 for S in subsets) / len(subsets)
        off_diag = sum(
            (F(0 in S) - mean) * (F(1 in S) - mean) for S in subsets
        ) / len(subsets)
        c = F(s * (k - s), k * (k - 1))
        assert diagonal == c * (1 - F(1, k))
        assert off_diag == -c / k
        assert k * diagonal <= m
        assert (k * diagonal == m) == (s in (k // 2, (k + 1) // 2))
        checks += 4
    for delta in (F(1, 100), F(16, 25), F(7, 4)):
        s = k // 2
        # Coordinate 0 lies inside the designated subset.
        q = (1 + delta * F(s, k)) / (2 + delta)
        score_pos = (1 - F(s, k)) / (1 + delta * F(s, k))
        score_neg = -(1 - F(s, k)) / (1 + delta * F(k - s, k))
        assert q * score_pos + (1 - q) * score_neg == 0
        rank_one_trace = m / ((1 + delta * F(s, k)) * (1 + delta * F(k - s, k)))
        layer_trace = m / (1 + delta * F(s, k))**2
        pos_norm_square = m / (1 + delta * F(s, k))**2
        neg_norm_square = m / (1 + delta * F(k - s, k))**2
        assert rank_one_trace == q * pos_norm_square + (1 - q) * neg_norm_square
        assert 0 < rank_one_trace <= layer_trace <= m
        rank_one_diagonal = [
            (F(i < s) - F(s, k))**2 * rank_one_trace / m
            for i in range(k)
        ]
        assert sum(rank_one_diagonal) == rank_one_trace
        mean_diagonal = rank_one_trace / k
        for d in rank_one_diagonal:
            bias = mean_diagonal - d
            assert -d - bias + mean_diagonal / 2 == -mean_diagonal / 2
            checks += 1
        checks += 4

E = F(41, 25)


def vertex_eigenvalues(s):
    z = comb(4, s) + (E - 1) * comb(3, s - 1)
    a = F(int(s in (1, 2))) + F(int(s in (2, 3))) / E
    b = F(int(s in (1, 2))) / E + F(int(s in (2, 3)))
    return a * (E - 1)**2 / z, (a + 3 * b) * (E - 1)**2 / z

single, pair = vertex_eigenvalues(1), vertex_eigenvalues(2)
assert pair[0] < single[0] and pair[1] > single[1]
checks += 1
for E in (F(11, 10), F(41, 25), F(2), F(11)):
    assert 4 / E > (4 / E + 2) / (E + 2)
    assert 1 / E > (1 + 1 / E) / (E + 2)
    checks += 2
print(f"{checks} exact checks passed")
```

## Dead ends

At the proposed four-letter fixed-privacy witness $E=41/25$, the two pure layer information matrices cross in their common eigenbasis. Every strictly mixed design on those two layers retains that crossing relative to either pure layer. This prevents a direct Gaussian garbling comparison. The critical-scale proof instead uses the conditional entropy of a finite vertex prior. At fixed positive privacy the relevant limit has nonnegative local masses and generalized KL loss, as in the December 2 attempt. The finite vertex-prior comparison does not calculate that limit.

At three letters, even choosing the worst vertex cannot make a pointwise information comparison with ternary randomized response work for every mechanism. Report whether the input is letter 1 via binary randomized response, labeled and mixed with any positive fraction less than one of ordinary ternary randomized response. The mixture identifies the input law. At vertex 1, the binary-query information in tangent direction $(-2,1,1)$, divided by $(E-1)^2$, is $4/E$, above the ternary value $(4/E+2)/(E+2)$. At vertex 2 the direction $(1,-1,0)$ gives $1/E$, above $(1+1/E)/(E+2)$. Vertex 3 follows by symmetry, and labeling the mixture preserves each strict comparison by linearity. The critical-scale theorem leaves the fixed-$\varepsilon$ Lean statement open, as well as the critical limit for $c_k\tau^2>2\ln2$.

## References and novelty check

- `2026-11-28-claude-opus-5-5-boundary-local-minimax.md` gives the fixed-privacy numerical witness and the vertex eigenvalues. `2026-12-02-codex-open-quantum.md` and `2026-12-02-codex-scheduled.md` give the scalar and general fixed-privacy boundary limits. `2026-12-03-codex-attack-ldp-kl.md` gives computability of the fixed-privacy constants. `2026-12-03-codex-wave-ldp.md` gives the binary critical Gaussian decision problem. Claim 1 evaluates that decision problem in the stated range and extends the result to every finite alphabet and unrestricted channels. Claim 2 captures the first change in the risk when that limiting problem has zero signal.
- P. Kairouz, S. Oh, and P. Viswanath, “Extremal Mechanisms for Local Differential Privacy,” *J. Mach. Learn. Res.*, 2016, §2.2. The column patterns there are used in the subset constructions. The lower bound here uses a score bound that applies to all admissible columns directly. [Published paper](https://jmlr.org/papers/volume17/15-135/15-135.pdf)
- G. Reeves, H. D. Pfister, and A. Dytso, “Mutual Information as a Function of Matrix SNR for Linear Gaussian Channels,” *Proc. IEEE ISIT*, 2018, Lemma 4 and Remark 3. The Hessian there gives the strict trace-constrained comparison after specializing to the vertex prior. [Proceedings paper](https://par.nsf.gov/servlets/purl/10084196)
- M. Ye and A. Barg, “Optimal Schemes for Discrete Distribution Estimation under Locally Differential Privacy,” *IEEE Trans. Inf. Theory*, 2018, pp. 5662–5676. This is the source of the subset mechanism, with squared and absolute error analysis. [Author preprint](https://arxiv.org/abs/1702.00610)
- A. Pastore and M. Gastpar, “Locally Differentially-Private Randomized Response for Discrete Distribution Learning,” *J. Mach. Learn. Res.*, 2021. Its $f$-divergence asymptotics study fixed input laws. [Published paper](https://jmlr.org/papers/volume22/18-726/18-726.pdf)
- J. Sima, C. Wu, O. Milenkovic, and W. Szpankowski, “Online Distribution Learning with Local Privacy Constraints,” *Proc. AISTATS*, 2024. Its KL results concern cumulative sequential prediction. [Proceedings paper](https://proceedings.mlr.press/v238/sima24a.html)

- M. Pan, “Strict Optimality of Frequency and Distribution Estimation Under Local Differential Privacy,” arXiv:2603.11523v2, 2026, treats frequency and distribution error criteria based on absolute or squared loss. [Preprint](https://arxiv.org/abs/2603.11523v2)
- H.-Y. Park, S. Asoodeh, and S.-H. Lee, “Exactly Minimax-Optimal Locally Differentially Private Sampling,” *Proc. NeurIPS*, 2024, §3.1. Its input to the private mechanism is the distribution itself and its loss compares that distribution to the private sampling law. [Proceedings paper](https://proceedings.neurips.cc/paper_files/paper/2024/file/13f972adf12bdf886583d48cd528002f-Paper-Conference.pdf)
- The November 2026 preprints on Sobolev density estimation at critical query smoothness and on estimation of individual functionals of discrete laws concern different estimation targets. [Liu et al.](https://arxiv.org/abs/2611.01289), [Issartel](https://arxiv.org/abs/2611.25063)

Searches for “local differential privacy forward KL exact minimax Gaussian,” “critical regime sqrt n epsilon finite multinomial,” and “subset selection low signal Bayesian KL,” together with the above sources, located the component mechanisms, Gaussian concavity and different loss or sampling regimes. I found no critical-scale vertex-posterior minimax formula or vanishing-signal coefficient under forward KL in those sources. Claims 1–2 are mathematical proofs and await independent review. Their varying-privacy scope sits outside the quantifier order of the frozen Lean statement, which fixes $\varepsilon$ before taking the sample size to infinity.
