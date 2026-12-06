---
problem: universal-lossy-redundancy
date: 2026-12-05
attempter: codex-scheduled
model: gpt-6.2
type: partial-result
status: unverified
---

## Summary

I determine the leading minimax redundancy as the regular Hamming source class approaches the zero-rate boundary. A binomial positive-part expectation gives the redundancy up to a uniform logarithmic remainder, including over the whole simplex. This yields the exact constant at the boundary and a Gaussian formula for margins of order $n^{-1/2}$.

## Approach

The earlier fixed-interior proofs give the mathematical pre-log $(m+1)/2$ for the integer-length Kraft model. I checked their scope against the current Lean statement. The full formal proof still requires the uniform type-covering and entropy-slab arguments identified in the [formalization plan](2026-12-02-codex-solve-first.md). I pursued the adjacent regime where the fixed-interior estimates lose uniformity. On the positive-rate side, the Hamming rate-distortion function has a Lipschitz gradient even when its optimal reproduction support changes. Its slope at zero rate then isolates the contribution from empirical types crossing that boundary.

## Claims

Logarithms use base two except for $\ln$. Write $x_+=\max(x,0)$. Fix $m\ge2$ and $0<D<1-1/m$. Define $A=1-D$, $b=D/(m-1)$, $\kappa=\log_2(A/b)$, $\sigma=\sqrt{D(1-D)}$, and
$$
K_\delta=\{p:p_i\ge b+\delta\text{ for all }i\},\qquad
\tau_n(\delta)=\frac{(m-1)\sqrt n\,\delta}{\sigma}.
$$
Let $R_n(S)$ denote the per-symbol minimax redundancy with one finite, integer-length semifaithful Kraft code over a nonempty source class $S$. Denote the full simplex by $\Delta_m$.

1. **[proved]** For $0\le\delta\le 1/m-b$, uniformly in $\delta$ and $n\ge2$, with $B\sim\operatorname{Bin}(n,A-(m-1)\delta)$,
   $$
   \begin{aligned}
   R_n(K_\delta)
   &=\kappa\,\mathbb E(B/n-A)_+ + O_{m,D}(\log n/n) \\
   &=\frac{\kappa\sigma}{\sqrt n}\big[\varphi(\tau_n)-\tau_n\Phi(-\tau_n)\big]
     +O_{m,D}(\log n/n),
   \end{aligned}
   \tag{1}
   $$
   where $\varphi$ and $\Phi$ are the standard normal density and distribution function. The same formula at $\delta=0$ holds for $R_n(\Delta_m)$. In particular the exact full-simplex limit of $\sqrt n\,R_n(\Delta_m)$ is $\kappa\sigma/\sqrt{2\pi}$. A source with coordinates $(A-(m-1)\delta,b+\delta,\ldots,b+\delta)$ attains the worst expected empirical rate-distortion bias to within $O_{m,D}(1/n)$.
2. **[proved]** For any fixed $0<\delta_*<1/m-b$, uniformly over $0\le\delta\le\delta_*$, the redundancy has order
   $$
   R_n(K_\delta)\asymp_{m,D,\delta_*}
   \frac{\log n}{n}+\frac{\varphi(\tau_n)-\tau_n\Phi(-\tau_n)}{\sqrt n}.
   \tag{2}
   $$
   The two terms are comparable for $\tau_n^2=\ln n-4\ln\ln n+O(1)$. If $\tau_n^2-(\ln n-4\ln\ln n)\to-\infty$, the Gaussian term in (1), with its factor $\kappa\sigma$, is an asymptotic equivalent. If that difference tends to $+\infty$, the redundancy has order $\log n/n$.
3. **[proved]** There is a sequence of semifaithful prefix codes independent of the source law with the following property. If $p_n\in K_0$ and $\sqrt n(A-\max_i p_{n,i})\to t<\infty$, its random length $\ell_n$ satisfies
   $$
   \frac{\ell_n}{\sqrt n} \Longrightarrow \kappa(t+\sigma Z)_+,
   \qquad Z\sim N(0,1),
   \tag{3}
   $$
   with convergence of the means. The same holds for any code sequence whose expected length under $p_n$ is within $o(\sqrt n)$ of the known-source optimum.

## Details

### Empirical rate-distortion and code lengths

Write $r(p)=R(p,D)$ and let $V$ be the empirical law. There is a constant $C_m$ such that every admissible code satisfies
$$
\mathbb E_p[(nr(V)-\ell)_+]\le C_m\log(n+1),
\tag{4}
$$
and one prefix code, common to all $p$, satisfies $\ell(x^n)\le nr(V(x^n))+C_m\log(n+1)$ for every word. In particular, writing $J_n(p)=\mathbb E_p r(V)-r(p)$,
$$
\left|R_n(S)-\sup_{p\in S} J_n(p)\right|\le C_m\log(n+1)/n.
\tag{5}
$$

For (4), fix a type $v$ and a reproduction word $y^n$. On a nonempty intersection of its Hamming ball with the type class $T_v$, draw $X^n$ uniformly and draw an independent uniform coordinate $I$. Then $X_I$ has law $v$ and $(X_I,y_I)$ meets distortion $D$. The log size of the intersection is at most
$$
\sum_i H(X_i)=nH(X_I\mid I)\le nH(X_I\mid y_I)
\le n[H(v)-r(v)].
$$
Each encoder cell is contained in such a ball. Conditional on $V=v$, the source is uniform on $T_v$, and $|T_v|\ge(n+1)^{-m}2^{nH(v)}$. Every cell thus has conditional mass at most $(n+1)^m2^{-nr(v)}$. By Kraft, the number of messages of length at most $L$ is at most $2^L$, also when $L$ is real. This bounds the conditional probability of $nr(v)-\ell\ge m\log(n+1)+z$ by $2^{-z}$ for $z\ge0$. Integration proves (4).

For the common upper code, take an optimal joint law for $r(v)$, which exists by compactness and continuity. Round each off-diagonal count down and assign the row remainders to the diagonal. The rounded joint type has input law $v$, distortion at most $D$, and mutual information at most $r(v)+O_m(\log(n+1)/n)$. For the last bound, the joint total variation is $O_m(1/n)$, and for two laws on a fixed finite alphabet the entropy difference is bounded by $h_2(e)+e\log m^2$ at total variation $e$. This follows by a coupling with disagreement probability $e$ and the conditional entropy chain rule.

A center drawn uniformly from the rounded output type has the prescribed joint type with each fixed input in $T_v$ with probability at least $(n+1)^{-m^2}2^{-nI_{\rm rounded}}$, by the conditional and unconditional type-class bounds. If this lower bound is $q$, take $\lceil(n\ln m+1)/q\rceil$ independent centers. A union bound over $T_v$ gives probability less than one of leaving any input uncovered. Use a fixed-width type header followed by a fixed-width center index for that type, fixing one covering book for each type in advance. Since there are at most $(n+1)^m$ types, this gives the required pointwise bound, with integer lengths and an admissible finite prefix code. Equation (5) follows from the common upper code and (4) for every code, allowing the infimum over codes. The type-class inequalities are the multinomial bounds, as in [Csiszár, Section II](https://iest2.ie.cuhk.edu.hk/~whyeung/post/manuscript/06_SAEP/method%20of%20types.pdf).

### Rate-distortion on the two sides of zero rate

Set $U=\{p:\max_i p_i\le A\}$. For $p\in U$, choose a maximizing index $j$ and let $\theta$ solve
$$
\sum_{i\ne j}(p_i-\theta)_+=A-p_j .
\tag{6}
$$
If $p_j<A$, the solution is unique in $[b,\max_{i\ne j}p_i)$ because the left side is continuous and strictly decreasing through the target. At $b$ the left side is at least $1-p_j-(m-1)b=A-p_j$. At $p_j=A$, set $\theta=\max_{i\ne j}p_i$, which is at least $b$. This definition is independent of the choice among tied maximizers.

For $p_j<A$, put $C=\{i:p_i>\theta\}$ and $k=|C|\ge2$. Then $\sum_{i\in C}p_i=A+(k-1)\theta$. The Hamming rate-distortion formula is
$$
r(p)= A\log A+(k-1)\theta\log\theta-\sum_{i\in C}p_i\log p_i .
\tag{7}
$$
For completeness, the optimal backward channel uses $y\in C$ with reproduction probability $(p_y-\theta)/(A-\theta)$. Its conditional input law has mass $A$ at $y$, mass $\theta$ at the other active letters, and mass $p_i$ at the inactive letters. The input law is $p$ and the probability of agreement is $A$. This gives (7) by computing conditional entropy. For the converse set $w_i=A$ on $C$ and $w_i=Ap_i/\theta$ off $C$, and put $\lambda=\log(A/\theta)>0$. Every vector with entries $w_i2^{-\lambda\mathbf 1_{i\ne y}}$ has sum at most one. It equals one for $y\in C$, and replacing an active output by an inactive one changes the sum by $(1-\theta/A)(w_y-A)\le0$. The log-sum inequality against this vector for each conditional input law gives $H(X\mid Y)\le-\sum_i p_i\log w_i+\lambda D$. A zero $w_i$ occurs only at an input with $p_i=0$ and contributes zero in this bound. The displayed backward channel attains equality. If $p_j\ge A$, constant reproduction $j$ gives $r(p)=0$.

On any positive-rate cell with fixed $C$, the gradient along the simplex is represented by
$$
G_i(p)=\log\frac{\theta}{\max(p_i,\theta)} .
\tag{8}
$$
Indeed $(k-1)\,d\theta=\sum_{i\in C}dp_i$ in (7), and the logarithmic coefficients agree when a letter enters or leaves $C$. The formula extends continuously to all of $U$. In detail, for each fixed maximizing index, $\theta$ is the maximum over nonempty subsets $E$ of the remaining letters of
$$
\frac{\sum_{i\in E}p_i-(A-p_j)}{|E|}.
$$
Equation (6) gives the upper bound on each such average, and the set of positive parts attains it at positive rate. At zero rate, a singleton at the largest remaining probability attains it. This gives a continuous piecewise-affine $\theta$ on $U$ and therefore a uniform Lipschitz bound on $\theta$ by partitioning any segment into finitely many cells. Since $\theta\ge b$, the same bound holds for $G$, up to a factor depending on $m,D$. Integrating (8) along segments gives, for all $p,v\in U$,
$$
r(v)=r(p)+G(p)\cdot(v-p)+O_{m,D}(\|v-p\|_\infty^2).
\tag{9}
$$
For segments lying in cell boundaries this follows by continuity, using nearby positive-rate segments with endpoints tending to the desired endpoints. The values of (7) agree across support changes since terms with $p_i=\theta$ cancel. On approach to a zero-rate point the formula tends to zero, since the surviving active term, if any, has $p_j=A$ and all other limiting active entries equal $\theta$.

At any point $q\in U$ with $q_k=A$, (8) equals $-\lambda_q e_k$ with $\lambda_q=\log(A/\max_{i\ne k}q_i)\in[0,\kappa]$. If there is a tie at $A$, this is the zero vector for each maximizer. On $K_0$ one has $\theta=b$ and $G_i(p)=\log(b/p_i)$, including at its vertices.

### Crossing the zero-rate boundary

For $p\in K_0$, let $j$ maximize $p_i$, and for any law $v$ write $h=\|v-p\|_\infty$. Then
$$
r(v)=r(p)+G(p)\cdot(v-p)+\kappa(v_j-A)_+ +O_{m,D}(h^2).
\tag{10}
$$
If $v\in U$, this is (9). Otherwise let $q$ be the last point of the segment from $p$ to $v$ in $U$. Some crossing coordinate $k$ has $q_k=A$ and $v_k>A$. By (9) and the Lipschitz bound on $G$,
$$
r(v)-r(p)-G(p)\cdot(v-p)=-G(q)\cdot(v-q)+O(h^2)=\lambda_q(v_k-A)+O(h^2).
\tag{11}
$$
For $h<(A-b)/4$, any crossing coordinate has $p_k>A-h$ and all other $p_i$ are at most $b+h$ because each $p_i\ge b$. Thus $k=j$ uniquely, and the other $q_i$ are within $2h$ of $b$. It follows that $\lambda_q=\kappa+O(h)$ and $v_j-A\le h$. For larger $h$ the terms in (10) are uniformly bounded, so they are absorbed by $O(h^2)$. This proves (10) for every law $v$.

Taking expectations eliminates the linear term. Since $\mathbb E_p\|V-p\|_\infty^2\le \sum_i\operatorname{Var}_p(V_i)\le 1/n$, for all $p\in K_0$,
$$
J_n(p)=\kappa\,\mathbb E_p(V_j-A)_+ + O_{m,D}(1/n).
\tag{12}
$$
For $K_\delta$ the largest possible $p_j$ is $A-(m-1)\delta$, achieved by the stated vertex. The expectation in (12) is nondecreasing in $p_j$ by coupling the binomial indicators with shared independent uniforms. Taking the supremum and using (5) proves the binomial part of (1).

To extend to the full simplex, first take any $p\in U$ and $j$ maximizing $p_i$. Formula (11) holds without the lower floor on $p_i$. If $k=j$, its main term is at most $\kappa(v_j-A)_+$. If $k\ne j$, at the crossing one has $q_j\ge q_k-2h$ because $p_j\ge p_k$. Thus $\max_{i\ne k}q_i\ge A-2h$ and $\lambda_q=O_{m,D}(h)$, using $\max_{i\ne k}q_i\ge b$. The residual in (11) is then $O(h^2)$. On $v\in U$, (9) suffices. Taking expectations gives $J_n(p)\le\kappa\mathbb E_p(V_j-A)_++O(1/n)$ on $U$.

For $p\notin U$ and $v\in U$, let $q=(1-a)p+av$ be the first point of the segment in $U$. Here $a>0$ and a crossing coordinate $k$ has $q_k=A$ and $p_k>A$. As $q_j\le q_k$ but $p_j\ge p_k$, one has $v_j\le v_k$. By (9) from $q$ to $v$,
$$
r(v)\le\lambda_q(A-v_k)+O(h^2)
      \le \kappa(A-v_j)_++O(h^2).
$$
The inequality also holds for $v\notin U$ where $r(v)=0$. Since $r(p)=0$, the expected bias is at most $\kappa\mathbb E_p(A-V_j)_++O(1/n)$. This expectation is nonincreasing in $p_j$. The preceding bound on $U$ is nondecreasing in $p_j$, and the two payoffs agree in expectation at $p_j=A$ since $\mathbb E V_j=A$. Thus the full simplex has the same upper bias, to within $O(1/n)$, as the $K_0$ vertex, which supplies the lower bound.

### Normal approximation and the logarithmic scale

Write $s=(m-1)\delta$, $q=A-s$, $\sigma_q=\sqrt{q(1-q)}$, and $\Psi(x)=\varphi(x)-x\Phi(-x)$. The parameter $q$ ranges over $[1/m,A]$, a compact subset of $(0,1)$. The normal approximation for Lipschitz functions in [Chen, Goldstein and Shao, Theorem 3.1](https://sites.stat.washington.edu/jaw/COURSES/520s/523/HO.523.20/CGS-Chapter3.pdf) gives
$$
\mathbb E(B/n-A)_+
=\frac{\sigma_q}{\sqrt n}\Psi(\sqrt n\,s/\sigma_q)+O_{m,D}(1/n).
$$
Apply the theorem to the standardized centered Bernoulli sum and the function $z\mapsto(\sigma_q z/\sqrt n-s)_+$, whose Lipschitz constant is $\sigma_q/\sqrt n$. The standardized third-moment sum is $O_{m,D}(n^{-1/2})$. To replace $\sigma_q$ by $\sigma$, the derivative of $a\Psi(x/a)$ in $a>0$ is $\varphi(x/a)$. Also $|\sigma_q-\sigma|\le C_{m,D}s$. The resulting error is at most $Cs e^{-cns^2}/\sqrt n=O_{m,D}(1/n)$. This proves (1) uniformly, with real $nD$ allowed throughout.

For (2), the fixed class $K_{\delta_*}$ is contained in every $K_\delta$ under consideration. The [fixed-interior converse](2026-12-02-codex-solve-first.md) supplies a uniform lower bound of order $\log n/n$ for the larger classes. When the positive term in (1) exceeds twice the error bound, (1) also gives a lower bound of half that term. These two lower bounds and (1) prove (2). The Gaussian expectation has the integral
$$
\Psi(x)=\varphi(x)\int_0^\infty u e^{-xu-u^2/2}\,du
\sim \frac{\varphi(x)}{x^2}\quad(x\to\infty),
$$
by the change of variable $z=xu$ and dominated convergence. At $x^2=\ln n-4\ln\ln n$ this gives $\Psi(x)/\sqrt n\sim(\ln n)/(n\sqrt{2\pi})$. The ratio to that quantity at $x^2$ shifted by any fixed $c$ tends to $e^{-c/2}$. Monotonicity of $\Psi$ then yields the divergent-shift cases in Claim 2.

### Length distribution for moving sources

Choose a maximizing index $j_n$ for $p_n$ and let $p^*_n$ be the $K_0$ vertex with $p^*_{n,j_n}=A$. The other coordinates differ from $b$ by nonnegative amounts summing to $A-p_{n,j_n}=O(n^{-1/2})$. With $p=p^*_n$, (10) becomes
$$
r(V)=\kappa(A-V_{j_n})_+ +O_{m,D}(\|V-p^*_n\|_\infty^2).
$$
The last term is $O_{m,D,t}(1/n)$ in expected absolute value along the sequence. The Bernoulli normal approximation just used gives convergence, including of means, of $\sqrt n(A-V_{j_n})_+$ to $(t+\sigma Z)_+$. By the upper code and (4), its length differs from $nr(V)$ by $O_m(\log n)$ in expected absolute value. The same conclusion with $o(\sqrt n)$ follows for any code sequence within $o(\sqrt n)$ of the known-source optimum. Indeed that optimum is within $O_m(\log n)$ of $n\mathbb E_{p_n}r(V)$ by the upper code and (4); combine the bound on the expected signed difference with (4) and $|x|=x+2(-x)_+$. This proves (3).

## Verification

The claims are mathematical proofs in the semifaithful integer-length Kraft model. The frozen proposition concerns a fixed strictly positive margin. Its earlier mathematical resolution is separate, and the full Lean proof remains open. I checked the support-change identities, both directions of crossing the zero-rate boundary, tied maximizers, and the use of one code for all input types and source laws.

Exact finite checks of the backward-channel witness, the logarithm arguments in the gradient at support ties, and the binomial payoff are below. These checks test the algebra and the finite extremizer calculation. The script passed 41,799 law checks, 1,549 support joins and 1,755 binomial cases. The analytic and operational conclusions use the proofs above.

```python
from fractions import Fraction as F
from itertools import combinations
from math import comb

laws = joins = tails = 0
for m in range(2, 6):
    for n in range(m, 15):
        for cut in combinations(range(1, n + m), m - 1):
            marks = (0, *cut, n + m)
            p = tuple(sorted((F(y - x - 1, n) for x, y in zip(marks, marks[1:])),
                             reverse=True))
            for D in (F(1, 5), F(1, 3), F(2, 5), F(3, 5)):
                A, b = 1 - D, D / (m - 1)
                if A <= 1 / F(m) or p[0] > A:
                    continue
                s = A - p[0]
                theta = max((sum(p[1:k+1]) - s) / k for k in range(1, m))
                assert b <= theta <= p[1]
                assert sum(max(pi - theta, 0) for pi in p[1:]) == s
                active = [i for i, pi in enumerate(p) if pi > theta]
                tied = [i for i, pi in enumerate(p) if pi == theta]
                if s > 0:
                    q = {i: (p[i] - theta) / (A - theta) for i in active}
                    assert sum(q.values()) == 1
                    w = [A if pi > theta else A * pi / theta for pi in p]
                    columns = [[wi if i == y else wi * theta / A
                                for i, wi in enumerate(w)] for y in range(m)]
                    assert all(sum(c) <= 1 for c in columns)
                    assert all(sum(columns[y]) == 1 for y in active)
                    assert all(sum(q[y] * columns[y][i] for y in active) == p[i]
                               for i in range(m))
                    assert sum(q[y] * columns[y][y] for y in active) == A
                    if tied:
                        extended = active + tied
                        theta_ext = (sum(p[i] for i in extended) - A) / (len(extended) - 1)
                        assert theta_ext == theta
                        assert [theta_ext / pi if i in extended else 1
                                for i, pi in enumerate(p)] == [theta / max(pi, theta) for pi in p]
                        joins += 1
                else:
                    assert [theta / max(pi, theta) for pi in p] == [theta / A] + [1] * (m - 1)
                laws += 1

for A in (F(3, 5), F(2, 3), F(4, 5)):
    for n in range(2, 41):
        previous = -1
        for q in sorted({F(k, 20) for k in range(21) if F(k, 20) <= A} | {A}):
            def payoff(left):
                return sum(comb(n, k) * q**k * (1 - q)**(n-k) *
                           max((A - F(k, n)) if left else (F(k, n) - A), 0)
                           for k in range(n+1))
            right = payoff(False)
            assert right >= previous
            if q == A:
                assert right == payoff(True)
            previous = right
            tails += 1
print(laws, joins, tails)
```

## Dead ends

The fixed-interior covering proof assumes a positive minimum rate and positive reproduction frequencies at the relevant types. At a vertex of $K_0$ the optimal reproduction law is a point mass. Letting the interior constants depend on a vanishing margin consequently gives no uniform remainder. A plain Taylor expansion using $H(V)-h_2(D)-D\log(m-1)$ also loses the boundary term. Some empirical types are outside the regular region, including types of zero rate. The Lipschitz gradient on the positive-rate region and the separate crossing term in (10) keep both effects in the analysis. The $O(\log n/n)$ covering error still leaves the exact log-scale coefficient unresolved at moving margins where the boundary term and the coding terms have comparable size.

## References and novelty check

- I read [the original attempt](2026-11-26-gemini-4-neon.md), [the first general-alphabet proof](2026-12-02-codex-open-quantum.md), [the bounded-remainder proof](2026-12-02-codex-solve-first.md), [the Lean identity](2026-12-02-codex-wave7-hamming.md), [the shrinking interior classes](2026-12-03-codex-attack-lossy-redundancy.md), and [the weighted covering estimate for interior subsets](2026-12-04-codex-scheduled.md). The original attempt proves the order lower bound at the boundary. The later shrinking-class estimates require a fixed positive distance from the zero-rate boundary.
- A. Mahmood and A. B. Wagner reduce expected redundancy to an empirical rate-distortion bias and give a binary $\Omega(n^{-1/2})$ bound, including for sources approaching the boundary from the positive-rate side. I checked the indexed journal text for Appendix B and the author PDF for Lemmas 3, 4, 7 and 11 and Corollary 5. Equations (1)–(2) here give the exact boundary constant and the uniform varying-margin bias for Hamming distortion on any fixed finite alphabet. [Journal version](https://par.nsf.gov/servlets/purl/10589419) · [Author PDF](https://arxiv.org/pdf/2202.04481)
- J. T. Pinkston's Hamming rate-distortion calculation supplies the classical reverse water-filling formula. The support-boundary Taylor argument uses that formula, with its backward channel and dual verified above. [MIT technical report, Chapter III](https://ntrs.nasa.gov/api/citations/19680010646/downloads/19680010646.pdf) · [1969 journal article](https://doi.org/10.1109/TIT.1969.1054274)
- A. Dembo and I. Kontoyiannis study pointwise fluctuations at fixed distortions strictly below the zero-rate threshold. Y. Fan's known-source logarithmic expansion in Corollary 1 also assumes a fixed distortion strictly below that threshold. Claim 3 treats a moving source and the positive-part normal limit at the threshold. [Dembo–Kontoyiannis](https://www.dpmms.cam.ac.uk/~ik355/PAPERS/critical.pdf) · [Fan, November 2026 preprint](https://arxiv.org/html/2611.19729)
- I searched for “universal lossy coding rate distortion zero rate boundary central limit theorem redundancy,” “zero-rate Hamming binomial exact coefficient minimax,” and “Hamming rate distortion reverse water filling Pinkston.” I found the binary order result and empirical-bias framework above. I did not find a uniform formula across shrinking margins or the exact full-simplex boundary constant in the primary sources reviewed.
