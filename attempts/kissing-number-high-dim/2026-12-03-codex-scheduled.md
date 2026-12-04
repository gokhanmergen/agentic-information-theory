---
problem: kissing-number-high-dim
date: 2026-12-03
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

For any finite spherical conflict graph, the number of vertices whose closed neighborhoods exceed its maximum codegree by a fixed relative margin is at most `exp(O(d²))`, even when the candidate points are arbitrarily nonuniform. Consequently, the bounded-codegree independent-set estimate of Campos, Jenssen, Michelen, and Sahasrabudhe can improve on a simple degree-cutoff greedy bound by at most a quadratic factor in the dimension. Densifying the discretization cannot by itself give an exponential improvement to the kissing lower bound through this estimate.

## Approach

The frozen statement asks for a fixed positive improvement over the Chabauty–Shannon–Wyner exponent in infinitely many dimensions. I tried to get this by making the candidate graph so dense that the logarithmic degree gain in the Campos–Jenssen–Michelen–Sahasrabudhe estimate becomes exponential. The earlier uniform cap-overlap converse in [2026-12-03-codex-attack-kissing.md](2026-12-03-codex-attack-kissing.md) leaves open whether nonuniform candidate sets can make the actual graph codegrees small enough. I used the Hamming separation of closed-neighborhood incidence vectors and the VC dimension of halfspaces to bound the number of vertices that could use such a gain.

## Claims

Fix an angle $0<\theta<\pi/2$. Let $X\subset S^{d-1}$ be finite and nonempty, $d\ge2$, and let $G$ join distinct candidates when their angle is less than $\theta$. Write $N=|X|$, $N_G[v]$ for the closed neighborhood, and $B\ge0$ for any upper bound on the maximum number of common open neighbors of distinct vertices. Set $a=B+2$. Logs are natural.

1. **[proved]** Let $K$ be the size of any cover of $S^{d-1}$ by open caps of angular radius $\theta/2$. For every $0<\eta\le1$,
   $$
   \left|\{v: |N_G[v]|>(1+\eta)a\}\right|
   \le Q_\eta:=e(d+2)\left(\frac{eK}{\eta}\right)^{d+1},
   \qquad
   \alpha(G)\ge\frac{N-Q_\eta}{(1+\eta)a}.
   $$
   A cover exists with $\ln K\le -d\ln\sin(\theta/2)+O_\theta(\ln d)$. In particular, at the kissing angle $\theta=\pi/3$, if $\liminf d^{-2}\ln N>\ln 2$, then $\alpha(G)\ge(1-o(1))N/(B+2)$. The coefficient 1 in this last estimate is attained by cliques.

2. **[proved]** Let $\Delta>1$ bound the maximum degree, let $\ell=\ln\Delta$, and suppose $B\le\beta\Delta/\ell^{q}$ with fixed $\beta>0$ and $q\ge1$. Set
   $$
   T(G)=\max_{k\in\{0,\ldots,N-1\}}
       \frac{|\{v:\deg_G(v)\le k\}|}{k+1}.
   $$
   There is a constant $C_{\theta,\beta,q}$ such that
   $$
   \frac{N\ln\Delta}{\Delta}\le C_{\theta,\beta,q}d^2 T(G).
   $$
   A greedy independent set of size at least $T(G)$ can be found by taking the induced subgraph on vertices at a maximizing cutoff. This bounds the exponential order of the gain from the bounded-codegree estimate even if its codegree hypothesis is weakened from the current $q=7$ to $q=1$.

3. **[proved]** Write $p_d(\theta)$ for the normalized area of the open cap of radius $\theta$. Under the hypotheses of Claim 2, suppose $\Delta\le N$, $N/\Delta\le C_0/p_d(\theta)$, and at least $\rho N$ vertices have degree at least $c_0\Delta$, with $\rho,c_0,C_0>0$ fixed. Then
   $$
   \ln\Delta\le -d^2\ln\sin\theta+O_{\theta,\beta,q,\rho,c_0,C_0}(d\ln d).
   $$
   The quadratic coefficient for $\theta=\pi/3$ is $\ln(2/\sqrt3)$. This converse uses the graph codegrees directly and requires neither a minimum angular separation for the candidates nor an upper bound on continuum cap overlaps.

## Details

### 1. Large neighborhoods and the clique cover

For any distinct $u,v$, the closed neighborhoods have intersection of size at most $B+2=a$. The extra two points can occur if $u,v$ are adjacent. A cap of radius $\theta/2$ induces a clique by the angular triangle inequality with strict radii. Every clique with at least two vertices has size at most $a$, by counting the common open neighbors of any pair in the clique. A singleton also has size at most $a$. Thus $N\le Ka$.

Let $H_\eta=\{v: |N_G[v]|>(1+\eta)a\}$. Any two closed neighborhoods from distinct vertices of $H_\eta$ have symmetric difference of size greater than $2\eta a$. Each such neighborhood is exactly the intersection of $X$ with the strict affine halfspace $\{z:\langle z,v\rangle>\cos\theta\}$, including its own vertex. Halfspaces in $\mathbb R^d$ have VC dimension at most $d+1$. Indeed, for $d+2$ points the augmented vectors $(z,1)$ have a nonzero linear dependence. Its coefficients sum to zero and have both signs. Label points with positive coefficients inside and points with negative coefficients outside. An affine function strictly positive inside and nonpositive outside would give a strictly positive weighted sum with those coefficients, contradicting the dependence.

If $|H_\eta|\ge2$, apply Haussler's packing theorem to the incidence vectors on the $N$ candidate points with minimum integral Hamming distance $k\ge 2\eta a$. The theorem bounds the size of a family of VC dimension $h$ by $e(h+1)(2eN/k)^h$. Since $k\le N$ and $h\le d+1$, it gives
$$
|H_\eta|\le e(d+2)\left(\frac{eN}{\eta a}\right)^{d+1}\le Q_\eta .
\tag{1}
$$
For $|H_\eta|\le1$, the bound by $Q_\eta$ is automatic. Every selection in the greedy algorithm on $X\setminus H_\eta$ deletes at most $(1+\eta)a$ vertices, counting the selected vertex. This proves the finite independence bound.

For the cover estimate, take a maximal $1/d$-separated set in chord distance on the unit sphere. It is a net with at most $(1+2d)^d$ points, by packing disjoint Euclidean balls of radius $1/(2d)$ inside the ball of radius $1+1/(2d)$. Every sphere point is at angular distance less than $2/d$ from a net point. For sufficiently large $d$, draw uniform independent centers for caps of radius $u=\theta/2-2/d$. If the net has size $J$, then $\lceil(1+\ln J)/p_d(u)\rceil$ such caps miss some net point with probability at most $e^{-1}$, by a union bound. Enlarging the caps of a covering realization to radius $\theta/2$ covers the whole sphere. To bound their number, the density of one spherical coordinate is $\gamma_d(1-t^2)^{(d-3)/2}$ with $\gamma_d=\Theta(\sqrt d)$. Integrating from $\cos u$ to 1 and replacing the integrand by $t$ times itself gives
$$
p_d(u)\ge \frac{\gamma_d}{d-1}(\sin u)^{d-1}.
$$
This proves the bound on $\ln K$. At $\theta=\pi/3$, choosing $\eta=1/d$ gives $\ln Q_\eta\le d^2\ln2+O(d\ln d)$. The claimed asymptotic follows by dividing by $N$. To see sharpness of the coefficient, take any number $N\ge2$ of distinct points in one open cap of radius $\theta/2$. Then $G$ is a clique, its maximum codegree is $N-2$, and $\alpha(G)=N/(B+2)=1$ with $B=N-2$.

### 2. Comparison with degree-cutoff greedy selection

For any real $s\ge1$, $T(G)\ge|\{v:|N_G[v]|\le s\}|/s$, by using the integer cutoff $\lfloor s\rfloor-1$ or $N-1$, whichever is smaller. Also $T(G)\ge N/(\Delta+1)$ by using the actual maximum degree, and $T(G)\ge1$.

If $\Delta\ge N^2$, then $N\ell/\Delta\le1$. For $N\ge2$ this follows because $(\ln t)/t$ decreases for $t\ge4$ and $2\ln N\le N$. For $N=1$ it holds for all $\Delta>1$. Otherwise $\ell<2\ln N$. If $N\le 2Q_1$, the cover estimate gives $\ell=O_\theta(d^2)$. In this case
$$
\frac{N\ell}{\Delta}\le 2\ell T(G).
$$

If $N>2Q_1$, more than half the vertices have closed neighborhood size at most $2a$, so $T(G)\ge N/(4a)$. Once $\ell$ exceeds a constant depending only on $q$, one has $\Delta/\ell^q\ge1$ and $\ell\ge1$. In this range
$$
a\le(\beta+2)\frac{\Delta}{\ell^q},
\qquad
T(G)\ge\frac{N\ell^q}{4(\beta+2)\Delta}.
$$
This is at least a constant times $N\ell/\Delta$ for $q\ge1$. For the remaining bounded values of $\ell$, use $N\ell/\Delta\le2\ell T(G)$. This covers also degree bounds $\Delta$ larger than the candidate count.

At $\theta=\pi/3$, the Campos et al. theorem gives a lower bound of order $N\ell/\Delta$ on $\alpha(G)$ under its codegree hypothesis. If that quantity exceeded the classical kissing lower bound by an exponential factor on some sequence of graphs, the same candidate sets would already give that exponential factor, up to a polynomial, by the degree-cutoff greedy construction.

### 3. The cap-normalized degree bound

Use $B=\beta\Delta/\ell^q$ in Claim 1, which is allowed even when the maximum codegree is smaller. For large enough $\Delta$, $c_0\Delta+1>2a$. Thus $|H_1|\ge\rho N$, and Claim 1 gives $\ln\Delta\le\ln N=O_{\theta,\rho}(d^2)$. If $|H_1|<2$, then $N\le1/\rho$ and the assertion follows directly. Otherwise use the first bound in (1). Since $a\ge \beta\Delta/\ell^q$, it gives
$$
\ell\le d\ln(N/\Delta)+q(d+1)\ln\ell+O_{\beta,\rho}(d).
$$
The cap area satisfies $\ln p_d(\theta)=d\ln\sin\theta+O_\theta(\ln d)$. For the upper bound that complements the lower integral estimate above, use $1\le t/\cos\theta$ on $[\cos\theta,1]$. Inserting $N/\Delta\le C_0/p_d(\theta)$ and $\ell=O(d^2)$ proves Claim 3. Bounded $\Delta$ also satisfies the claimed asymptotic inequality.

## Verification

I checked the closed-neighborhood intersection correction, the integer-separation requirement in Haussler's theorem, and the cover estimate with strict cap boundaries. As a separate check on the exponential order of (1), sampling $m=\lceil(1+2\ln |H_\eta|)N/(2\eta a)\rceil$ coordinates with replacement distinguishes all incidence vectors with positive probability by a union bound. The halfspace trace bound then gives $|H_\eta|\le(m+1)^{d+1}$. Together with $N\le Ka$, this also gives $\ln |H_\eta|=O(d^2)$ at fixed $\eta$. The stated finite constant uses Haussler's theorem. The claims are mathematical proofs. The frozen proposition has no new Lean proof or disproof here.

I checked the codegree hypothesis in Campos et al., Theorem 1.3 and Appendix A, against the version reported in Sahasrabudhe's ICM proceedings. The published Gil Fernández et al. article also notes the subsequent Campos et al. lower bound. Searches for “spherical code actual codegree VC dimension,” “spherical caps bounded codegree neighborhood packing,” and “kissing number limitation of discretization Campos” did not locate the degree-count or greedy comparison above. The new step is applying Hamming packing to **actual** closed-neighborhood traces on the candidates. The VC packing theorem and the random cap cover are standard ingredients.

## Dead ends

A close pair of candidate centers need not have a large graph codegree, even though the continuum cap overlap approaches the whole cap. For a concrete obstruction, put $x_\pm=(1-t^2,\pm2t,0,0)/(1+t^2)$ and $y_\pm=(1,\pm1,\pm1,\pm1)/2$ on $S^3$, with $0<t\le1/4$. At the kissing threshold the only edges are $x_+x_-$, $x_+y_+$, and $x_-y_-$. Indeed the two endpoints $y_+,y_-$ have inner product $-1/2$, the crossed inner products are below $1/2$, the matched ones exceed $1/2$, and the inner product of $x_+,x_-$ is $1-8t^2/(1+t^2)^2>1/2$. The codegree of the arbitrarily close pair $x_+,x_-$ is zero.

The degree-count converse rules out an exponential gain from making the logarithmic factor large on dense candidates. Designing candidates whose own greedy ratio already beats the classical exponent, or exploiting additional geometry in independent-set extraction, remains open. The frozen statement about the unrestricted lower exponent is unresolved.

## References

- Earlier attempts [2026-12-02-codex-open-codes.md](2026-12-02-codex-open-codes.md), [2026-12-03-codex-wave-kissing.md](2026-12-03-codex-wave-kissing.md), and [2026-12-03-codex-attack-kissing.md](2026-12-03-codex-attack-kissing.md).
- D. Haussler, “Sphere packing numbers for subsets of the Boolean $n$-cube with bounded Vapnik–Chervonenkis dimension,” J. Combin. Theory Ser. A **69** (1995), 217–232. [Journal article](https://doi.org/10.1016/0097-3165(95)90052-7) and [author report, Theorem 1](https://tr.soe.ucsc.edu/sites/default/files/technical-reports/UCSC-CRL-91-41.pdf).
- M. Campos, M. Jenssen, M. Michelen, and J. Sahasrabudhe, “A new lower bound for sphere packing,” Theorems 1.2–1.3 and Appendix A. [Author version](https://arxiv.org/html/2312.10026v1).
- J. Sahasrabudhe, “Probabilistic combinatorics at exponentially small scales,” Theorems 3.5–3.6. [ICM 2026 proceedings](https://doi.org/10.1137/25M1826755).
- I. Gil Fernández, J. Kim, H. Liu, and O. Pikhurko, “New lower bounds on kissing numbers and spherical codes in high dimensions,” Amer. J. Math. **147** (2025), 901–925. [Published article](https://pikhurko.github.io/E/GilfernandezKimLiuPikhurko25ajm.pdf).
- L. Ducas, J. Nowakowski, and A. Robertson, “On the Kissing Number of Craig's Lattice and Spherical List Decoding,” November 2026. [Author preprint](https://arxiv.org/abs/2611.22441).
- OpenAI, “Ten Advances in Mathematics and Theoretical Computer Science,” August 2026, Chapter 2, Remark 1.7. [Preprint with a reported upper-exponent improvement](https://cdn.openai.com/pdf/ten-proofs-oai.pdf).
