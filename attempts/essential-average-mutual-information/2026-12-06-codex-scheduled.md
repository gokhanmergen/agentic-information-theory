---
problem: essential-average-mutual-information
date: 2026-12-06
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

For every fixed integer \(r\ge 1\), the worst-case fraction of mutual information lost when reducing \(N\) observation letters to \(N-r\) cells is
\[
1-a(N,N-r)=\frac{r(r+1)\log(1+1/r)+o(1)}{N}.
\]
In particular, the one-merge constant is \(2\log 2\). The retention guarantee holds for every finite target alphabet and allows one nonsingleton cell. A family with a uniform observation marginal and \(N-r\) target letters attains the constant even against unrestricted partitions.

## Approach

For one merge, the problem is exactly to bound the smallest of the \(\binom N2\) pair losses relative to total information. For \(r>1\) we first bound the loss of the best single \((r+1)\)-letter merge, then test sharpness against partitions with several nonsingleton cells. Comparable observation masses permit an entropy bound for averaging independent draws. For disparate masses, a dual KL estimate bounds the loss of absorbing several light letters into one heavy letter. Binning the masses lets these estimates cover all but a constant number of the observation letters for each fixed choice of parameters.

## Claims

1. **[proved]** Fix \(r\ge 1\) and put \(c_r=r(r+1)\log(1+1/r)\). Uniformly over all joint laws on \(N\) observation letters and any finite target alphabet with \(I(S;C)>0\), there is an \((N-r)\)-cell quantizer with a single nonsingleton cell whose relative loss is at most
   \[
   \frac{c_r+O_r((\log N/N)^{1/4})}{N}.
   \]
2. **[proved]** For every sufficiently large \(N\) at fixed \(r\), there is a joint law with \(S\) uniform on \(N\) letters and \(C\) supported on \(N-r\) letters whose optimal \((N-r)\)-cell quantizer loses a fraction \((c_r+O_r(N^{-1}))/N\). Consequently \(\lim_{N\to\infty}N(1-a(N,N-r))=c_r\), also when the infimum is restricted to uniform observation marginals.

## Details

### 1. Uniform upper bound on the loss

Use natural logarithms. Write \(p_i=P_S(i)\), \(q_i=P_{C\mid S=i}\), \(q=P_C\), and \(J_i=p_iD(q_i\|q)\), so that \(I=\sum_i J_i\). First assume \(p_i>0\) for every \(i\), and work on the support of \(q\). For \(U\) a nonempty set of letters, write \(p_U=\sum_{i\in U}p_i\), \(q_U=p_U^{-1}\sum_{i\in U}p_i q_i\), and \(J_U=p_UD(q_U\|q)\). The information lost by merging \(U\) is
\[
L_U=\sum_{i\in U}J_i-J_U
=\sum_{i\in U}p_iD(q_i\|q_U)
=\min_v\sum_{i\in U}p_iD(q_i\|v). \tag{1}
\]
The last identity follows by subtracting the value at \(q_U\), giving \(p_UD(q_U\|v)\); it also holds if the right-hand objective is infinite at some \(v\).

**Averaging equal weights.** Let \(X\) be a finitely supported nonnegative random variable of mean \(1\), with Laplace transform \(V(t)=\mathbb E e^{-tX}\). Set \(\phi(x)=x\log x-x+1\), including \(\phi(0)=1\). For \(k\ge 2\) let \(X_1,\dots,X_k\) be independent copies and \(\bar X_k=k^{-1}\sum_{\ell}X_\ell\). Then
\[
\mathbb E\phi(\bar X_k)
=\frac1k\int_0^\infty\frac{V(t)^k-e^{-kt}}{t^2}\,dt
\ge \int_0^\infty\frac{(V(t)-e^{-t})e^{-(k-1)t}}{t^2}\,dt
=\mathbb E\,[k\phi((X+k-1)/k)]. \tag{2}
\]
For the integral identities, \(B(x,a)=x\log(x/a)-x+a\) is the integral over \(t>0\) of
\(\big[e^{-tx}-e^{-ta}+te^{-ta}(x-a)\big]/t^2\). Indeed, for \(x>0\), Taylor's formula for \(e^{-tx}\) around \(a\) and integration of the nonnegative remainder give the second-derivative kernel \(1/x\) of \(x\log x\). The same formula holds at \(x=0\) by monotone convergence as \(x\) decreases to zero from below \(a\): the tangent remainder increases pointwise. Take expectations for a variable with mean \(a\), and change variables in the integral for \(\bar X_k\). Jensen gives \(V(t)\ge e^{-t}\), so every term of the factorization of \(V(t)^k-e^{-kt}\) after dividing by \(V(t)-e^{-t}\) is at least \(e^{-(k-1)t}\).

For \(u=1/k\), the scalar inequality \(\phi(1+u(x-1))\ge\phi(1-u)\phi(x)\) holds for all \(x\ge0\). Here is a proof covering the zero endpoint. For \(x\ge1\), the second-derivative formula for \(\phi(1+z)\) gives \(\phi(1+uz)\ge u^2\phi(1+z)\) for \(z=x-1\ge0\). The expansion
\(\phi(1-v)=\sum_{m\ge2} v^m/[m(m-1)]\) on \(0\le v\le1\) gives \(\phi(1-u)\le u^2\). For \(x=1-v\le1\), the coefficients of the same expansion sum to one. Regarding them as a law for \(m\), the sequences \(u^m\) and \(v^m\) are both decreasing and have nonnegative covariance. Their covariance is half the expected product of their differences at two independent draws. This proves \(\phi(1-uv)\ge\phi(1-u)\phi(1-v)\).

It follows from (2) that the expected unweighted Jensen gap of \(k\) independent draws for \(x\log x\) is at most \(k[1-k\phi(1-1/k)]\mathbb E\phi(X)=c_{k-1}\mathbb E\phi(X)\). By homogeneity of Jensen gaps this also holds for a variable of any nonnegative mean, using \(\mathbb E[X\log X]-(\mathbb E X)\log(\mathbb E X)\) in place of \(\mathbb E\phi(X)\). A mean of zero gives a zero gap.

Apply this bound coordinate by coordinate to independent draws from \(n\) equally weighted distributions \(q_i\), \(i\in T\), with average \(\bar q_T\). The law at each target coordinate is the law of that coordinate of the uniformly chosen \(q_i\). The probability of distinct draws is \(P_{n,k}=\prod_{\ell=0}^{k-1}(1-\ell/n)\) when \(n\ge k\). Since the Jensen gap for every sequence of draws is nonnegative, conditioning on distinctness increases the upper bound by at most \(1/P_{n,k}\). If the actual masses in \(T\) satisfy \(p_{\max}/p_{\min}\le\beta\), (1) and this calculation give
\[
\min_{\substack{U\subseteq T\\ |U|=k}} L_U
\le \frac{c_{k-1}\,p_{\max}}{nP_{n,k}}\sum_{i\in T}D(q_i\|\bar q_T)
\le \frac{c_{k-1}\beta}{nP_{n,k}}\sum_{i\in T}J_i. \tag{3}
\]
For the first inequality, evaluate the objective in (1) at the unweighted mean on \(U\). For the second one, \(\sum_{i\in T}D(q_i\|\bar q_T)\le\sum_{i\in T}D(q_i\|q)\) by the same divergence decomposition.

**Absorbing light letters.** For \(0<\eta<1\), set
\[
H=\max\{2,\log(4/\eta)\},\qquad D_\eta=1+\eta^{-1}\exp(H+H/\eta),
\qquad \kappa=\frac{\eta}{2e^H D_\eta}.
\]
For \(0<b\le\kappa a\), \(a>0\), and \(x,y\ge0\), we have
\[
B(x+y,a+b)\ge (1-\eta)B(x,a)-\eta B(y,b). \tag{4}
\]
To prove this, let \(F(t)=e^t-1-t\). The scalar dual formula is \(B(x,a)=\sup_{t\in\mathbb R}\{t(x-a)-aF(t)\}\), by maximizing directly, using the limit \(t\to-\infty\) if \(x=0\). Choose \(t=\max(\log(x/a),-H)\), with \(t=-H\) for \(x=0\). Applying the dual lower bounds at \(t\) and \(-t/\eta\), respectively, shows
\[
B(x+y,a+b)+\eta B(y,b)
\ge t(x-a)-aF(t)-b[F(t)+\eta F(-t/\eta)].
\]
When the maximizing argument is clipped, the amount lost from \(B(x,a)\) in the first two terms is \(B(x,ae^{-H})\le ae^{-H}\). In that case \(B(x,a)\ge a[1-(1+H)e^{-H}]\ge a/2\), since \(H\ge2\) and \(1-3e^{-2}>1/2\). Thus clipping costs at most \((\eta/2)B(x,a)\).

For \(t\ge0\), \(F(-t/\eta)\le t^2/(2\eta^2)\) and \(F(t)\ge t^2/2\). For \(-H\le t\le0\), the integral form of the exponential Taylor remainder gives \(F(t)\ge e^{-H}t^2/2\) and \(F(-t/\eta)\le e^{H/\eta}t^2/(2\eta^2)\). In both cases \(F(t)+\eta F(-t/\eta)\le D_\eta F(t)\). Also \(aF(t)\le e^H B(x,a)\): for \(t\ge0\), use \(F(t)=\int_0^t(e^s-1)\,ds\le\int_0^t s e^s\,ds=B(x,a)/a\). For \(t\le0\), \(F(t)\le t^2/2\), while \(B(x,a)/a\ge B(ae^t,a)/a=\int_0^t s e^s\,ds\ge e^{-H}t^2/2\). The choice of \(\kappa\) makes the last term cost at most \((\eta/2)B(x,a)\), proving (4).

If a letter \(j\) and a nonempty set \(U\) disjoint from it satisfy \(p_U\le\kappa p_j\), apply (4) with \((x,a)=(p_jq_j(c),p_jq(c))\), \((y,b)=(p_Uq_U(c),p_Uq(c))\), and sum over \(c\). Since \(J_U\le\sum_{i\in U}J_i\) by (1), the loss obeys
\[
L_{U\cup\{j\}}\le (1+\eta)\sum_{i\in U}J_i+\eta J_j. \tag{5}
\]

**Covering the observation letters.** Fix \(k=r+1\), a ratio \(\beta>1\), and an integer threshold \(b_0\ge k\) with \(b_0>\binom{k}{2}\). Bin the masses in intervals \((\beta^{-d-1},\beta^{-d}]\), \(d=0,1,\ldots\). Call bins with at least \(b_0\) letters dense. Let \(n_d\) be the number of letters in dense bins and let \(I_d\) be their total \(J_i\). With \(L_*=\min_{|U|=k}L_U\), summing (3) yields
\[
n_d L_*\le \frac{c_r\beta}{1-\binom{k}{2}/b_0}\,I_d.
\]
The denominator follows by subtracting the union bound for coincident draws from one.

Order the \(n_s=N-n_d\) remaining letters by decreasing mass, breaking ties arbitrarily, and let \(I_s=I-I_d\). Put
\[
h=\left\lceil\frac{\log(r/\kappa)}{\log\beta}\right\rceil+1,\qquad m=h(b_0-1).
\]
Any \(h\) consecutive bins hold at most \(m\) letters of this remaining list. Therefore two list indices at distance \(m\) differ by at least \(h\) bins. For each \(i\) from \(m+1\) through \(n_s-r+1\), form a merge with the letter at \(i-m\) and the \(r\) letters at \(i,\ldots,i+r-1\). The total mass of these last \(r\) letters is at most \(r\beta^{1-h}\le\kappa\) times the mass at \(i-m\). In the sum of (5) over these choices, each letter is used as the heavier letter at most once and as a lighter letter at most \(r\) times. Consequently
\[
(n_s-m-r+1)_+ L_*\le [r(1+\eta)+\eta]I_s .
\]
Combining the two estimates gives, whenever \(N>m+r-1\),
\[
\frac{L_*}{I}\le \frac{1}{N-m-r+1}
\max\!\left\{\frac{c_r\beta}{1-\binom{k}{2}/b_0},\ r(1+\eta)+\eta\right\}. \tag{6}
\]
For laws with zero observation masses, use the perturbation \((1-\zeta)P_{SC}+\zeta U_N\otimes q\). Pass to the limit \(\zeta\downarrow0\) using continuity of each mutual information and the minimum over the finite family of \(k\)-letter merges.

For \(0<\delta\ll1\) set \(\beta=1+\delta\), \(\eta=\delta\), and \(b_0=\lceil\delta^{-1}\rceil\). At fixed \(r\), \(c_r>r\) by \(\log(1+1/r)>1/(r+1)\), so the maximum in (6) is \(c_r+O_r(\delta)\). The definitions give \(\log(1/\kappa)=O(\delta^{-1}\log(1/\delta))\) and \(m=O_r(\delta^{-3}\log(1/\delta))\). Take \(\delta=(\log N/N)^{1/4}\) for all sufficiently large \(N\), yielding \(m/N=O_r(\delta)\). This proves Claim 1.

### 2. Matching construction with uniform observations

Let \(M=N-r\), \(t=2r+1\), and suppose \(M>rt\). There are \(M\) regular rows indexed by the \(M\) target letters and \(r\) additional rows. Choose disjoint \(t\)-subsets \(T_j\) of the columns, one for each additional row \(j\). Regular row \(i\) has zero in column \(i\) and mass \(w=1/[N(M-1)]\) in every other column. Additional row \(j\) has zero on \(T_j\) and mass \(v=1/[N(M-t)]\) in every other column. Every row has mass \(1/N\) and every column has positive mass. In particular \(v\ge w\).

Consider a cell of \(s\) rows with \(2\le s\le r+1\). It has at least \(s\) columns in which precisely one row is zero. If no additional row is present, each row contributes a distinct zero column. If \(j\ge1\) additional rows are present, the number of zero entries is \(s+(t-1)j\), there are at most \(s-j\le r\) columns with two zeros, and there are no columns with more than two zeros. Hence the number with exactly one zero is at least \(s+(t-1)j-2r\ge s\).

With equal row masses, a column with cell entries \(z_1,\ldots,z_s\) contributes
\(\sum_i z_i\log z_i-(\sum_i z_i)\log((\sum_i z_i)/s)\) to the cell's loss. If just one entry is zero, the sum \(A\) of its positive entries is at least \((s-1)w\); Jensen bounds this loss from below by \(A\log(s/(s-1))\). All other columns give nonnegative loss. The resulting cell loss is at least \(w\,s(s-1)\log(s/(s-1))=w c_{s-1}\).

It suffices to consider partitions with exactly \(M\) cells, since refining any smaller partition until it has \(M\) cells can only decrease loss. Their cell deficits \(s-1\) sum to \(r\), so every \(s\le r+1\). For \(1\le u\le r\), \(c_u/u\ge c_r/r\) because \((u+1)\log(1+1/u)\) decreases with \(u>0\). Thus every such partition loses at least \(w c_r\). Merging \(r+1\) regular rows and leaving the rest separate attains \(w c_r\), since within that cell the nonzero entries in all columns are equal and only the \(r+1\) columns with one zero contribute.

Each column marginal is \(q_c=(M-1)w+(r-\mathbf{1}_{c\in\cup_j T_j})v=1/N+O_r(N^{-2})\). The product measure of the zero entries is
\[
\frac1N\left(\sum_{c=1}^M q_c+\sum_{j=1}^r q(T_j)\right)
=\frac1N+O_r(N^{-2}).
\]
On every nonzero entry \(z\in\{w,v\}\), \(z/(q_c/N)=1+O_r(1/N)\) uniformly, so \(\phi(z/(q_c/N))=O_r(N^{-2})\). The nonzero entries therefore contribute \(O_r(N^{-2})\) in the representation \(I=\sum_{i,c}(q_c/N)\phi(P_{ic}/(q_c/N))\), while zero entries contribute their product mass. Thus \(I=1/N+O_r(N^{-2})\); in particular \(I>0\). Since \(w=N^{-2}(1+O_r(N^{-1}))\), the optimal relative loss is \(w c_r/I=(c_r+O_r(N^{-1}))/N\). This and Claim 1 imply Claim 2.

## Verification

The proof uses finite distributions and analytic inequalities. The replay below checks the matching construction on finite instances, including the zero-column count for every candidate nonsingleton cell for \(r=1,2,3,4\) at the smallest admissible \(N\) with \(M>r(2r+1)\). It checks the information with outward rational logarithm enclosures and the attaining-merge identity by factoring rational log arguments into primes. The replay passed 877,772 cell checks and 12 exact attaining-loss identities. The printed values are decimal approximations of the resulting endpoints. The limit and the universal bound follow from the proofs above. These claims concern the same retention quantity as `EssentialAverageMutualInformation.lean`, whose proposed all-\((N,M)\) equality has an existing kernel-checked disproof. The new asymptotics have no Lean certificate.

```python
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import combinations

@cache
def factor(n):
    factors = Counter()
    d = 2
    while d * d <= n:
        while n % d == 0:
            factors[d] += 1
            n //= d
        d += 1
    if n > 1:
        factors[n] += 1
    return factors

def add_log(form, weight, ratio):
    for sign, integer in [(1, ratio.numerator), (-1, ratio.denominator)]:
        for prime, exponent in factor(integer).items():
            form[prime] += sign * exponent * weight

@cache
def reduced_log(x):
    assert 1 <= x <= 2
    u = (x - 1) / (x + 1)
    lo = 2 * sum(u**(2*j+1) / (2*j+1) for j in range(20))
    return lo, lo + 2*u**41 / (41*(1-u*u))

def log_prime(prime):
    scale = prime.bit_length() - 1
    a, b = reduced_log(F(prime, 2**scale))
    lo2, hi2 = reduced_log(F(2))
    return a + scale*lo2, b + scale*hi2

def enclosure(form):
    lo = hi = F(0)
    for prime, weight in form.items():
        a, b = log_prime(prime)
        lo += min(weight*a, weight*b)
        hi += max(weight*a, weight*b)
    return lo, hi

def information(rows):
    column = list(map(sum, zip(*rows)))
    result = defaultdict(F)
    for row in rows:
        mass = sum(row)
        for x, q in zip(row, column):
            if x:
                add_log(result, x, x / (mass*q))
    return result

count = 0
for r in range(1, 5):
    t = 2*r + 1
    minimum = r + r*t + 1
    for N in (minimum, 64, 128):
        M = N - r
        w, v = F(1, N*(M-1)), F(1, N*(M-t))
        masks = [1 << i for i in range(M)]
        masks.extend(((1 << t) - 1) << (j*t) for j in range(r))
        if N == minimum:
            for s in range(2, r+2):
                for cell in combinations(masks, s):
                    seen = twice = 0
                    for mask in cell:
                        twice |= seen & mask
                        seen |= mask
                    assert (seen ^ twice).bit_count() >= s
                    count += 1
        rows = [
            [F(0) if mask & (1 << c) else (w if i < M else v)
             for c in range(M)]
            for i, mask in enumerate(masks)
        ]
        assert all(sum(row) == F(1, N) for row in rows)
        I = information(rows)
        ilo, ihi = enclosure(I)
        assert 0 < ilo <= ihi and ihi - ilo < F(1, 10**19)
        quantized = [list(map(sum, zip(*rows[:r+1])))] + rows[r+1:]
        loss = defaultdict(F, I)
        for prime, weight in information(quantized).items():
            loss[prime] -= weight
        add_log(loss, -w*r*(r+1), F(r+1, r))
        assert all(weight == 0 for weight in loss.values())
        constant = defaultdict(F)
        add_log(constant, r*(r+1), F(r+1, r))
        clo, chi = enclosure(constant)
        assert 0 < clo <= chi
        print(r, N, f"{float(N*w*clo/ihi):.9f}",
                    f"{float(N*w*chi/ilo):.9f}")
print(f"{count:,} cell checks, 12 exact attaining-loss identities")
```

## Dead ends

- The fixed-marginal quadratic approximation of [2026-12-01-claude-main.md](2026-12-01-claude-main.md) forces at least \((M-1)/(N-1)\) retention. It cannot attain the new loss constant, which exceeds \(r\) in the limit; the matching family uses zero entries whose likelihood ratios never tend uniformly to one.
- The equal-weight argument alone requires a comparable-mass group with enough letters. If all observation masses lie in distinct, widely separated bins, this gives no candidate. The disparate-weight bound and injective choice of heavier letters cover this case. The resulting finite bound is designed for fixed \(r\) and leaves finite-alphabet optima such as \(a(4,3)\) open.

## References and novelty check

- Y. S. Abu-Mostafa, “Essential Average Mutual Information,” in T. M. Cover and B. Gopinath, eds., *Open Problems in Communication and Computation*, Springer, 1987, pp. 75–76. The Springer contents and prior scope audits identify the estimation problem. The full chapter was unavailable through the publisher listing. [Publisher contents](https://link.springer.com/book/10.1007/978-1-4612-4808-8?page=2)
- A. Bhatt, B. Nazer, O. Ordentlich, and Y. Polyanskiy, “Information-Distilling Quantizers,” *IEEE Trans. Inf. Theory* 67(4), 2472–2487, 2021, Proposition 1. Their singleton guarantee gives \(N(1-a(N,N-r))\le r+1\). The constant here is strictly smaller since \(\log(1+1/r)<1/r\). [Author-hosted article](https://people.lids.mit.edu/yp/homepage/data/info_distill.pdf)
- A. Kartowsky and I. Tal, “Greedy-Merge Degrading has Optimal Power-Law,” *IEEE Trans. Inf. Theory* 65(2), 917–934, 2019. Theorem 1 and Corollary 2 concern absolute loss with a fixed target alphabet and require observation and quantizer alphabets larger than the target. [Author version](https://arxiv.org/abs/1701.02119)
- The rare-event proof in [2026-12-01-gemini-4-neon-higher-M-and-audit.md](2026-12-01-gemini-4-neon-higher-M-and-audit.md) already gives \(\liminf_N N(1-a(N,N-1))\ge2\log 2\). Claim 1 closes the converse and treats every fixed \(r\); Claim 2 supplies a matching uniform-observation family. The earlier finite lower bounds are in [2026-12-02-codex-open-entropy.md](2026-12-02-codex-open-entropy.md), [2026-12-03-codex-scheduled.md](2026-12-03-codex-scheduled.md), and [2026-12-03-codex-attack-essential-mi.md](2026-12-03-codex-attack-essential-mi.md). The source and Lean scope were checked against [2026-12-01-claude-audit.md](2026-12-01-claude-audit.md), [2026-12-03-codex-publication-r2-d-audit.md](2026-12-03-codex-publication-r2-d-audit.md), and [2026-12-05-sol-lit-audit.md](2026-12-05-sol-lit-audit.md).
- Searches for “essential average mutual information” with one-merge asymptotics, finite-output information distillation, and KL contraction under random pair merging found the bounds above and results on different objectives or regimes. I found no prior matching fixed-\(r\) relative-loss constant in the sources checked.
