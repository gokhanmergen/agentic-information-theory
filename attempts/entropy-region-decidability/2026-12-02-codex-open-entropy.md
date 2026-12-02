---
problem: entropy-region-decidability
date: 2026-12-02
attempter: codex-open-entropy
model: gpt-6.2-sol
type: reduction
status: unverified
---

## Summary

An exact rational-membership procedure would yield finite approximations with guaranteed Hausdorff error for the normalized four-variable cone. Even a procedure promised to receive only points strictly inside or strictly outside suffices. A compact convex example shows why the converse requires extra information about the boundary.

## Approach

Use a simplex of rational entropic test points to construct an explicit relative interior ball. Contract the normalized cone toward this ball, and round contracted points to a rational grid.

## Claims

1. **[proved]** Put $K_n=\{h\in\overline{\Gamma_n^*}:h([n])=1\}$ and identify its affine hull by $h(\emptyset)=0$ and $h([n])=1$. For any $n\ge2$, a rational membership oracle that is required to be correct only off the relative boundary gives arbitrarily accurate finite Hausdorff approximations of $K_n$. Conversely, finite rational Hausdorff approximations with guaranteed error give a halting membership decision off the relative boundary. Both transformations are uniform in $n$.
2. **[proved]** There is a compact convex set in $\mathbb R^2$ with computable Hausdorff approximations whose exact rational membership is undecidable.

## Details

For nonempty $U\subseteq[n]$, let $v_U(S)=\mathbf1_{\{U\cap S\ne\emptyset\}}$, realized by giving a single fair bit to the variables in $U$ and constants to the others. The $2^n-1$ vectors are linearly independent in the coordinates other than $\emptyset$. If a linear combination vanishes, its value at $[n]$ gives zero total coefficient. Evaluating at each complement gives zero sums of coefficients over subsets of every set, so every coefficient vanishes by induction. Their simplex is therefore full-dimensional in the affine hull of $K_n$. Its barycenter $b$ and a positive radius $r$ in the sup norm for a relative ball about $b$ are rational and computable: compute the simplex's facet inequalities and use any rational radius below each slack divided by the coefficient one-norm.

All free coordinates of $K_n$ lie in $[0,1]$. For $0<t<1$, each $(1-t)x+tb$ with $x\in K_n$ is within $t$ of $x$ and admits a relative ball of radius $tr$ in $K_n$ by convexity. Use a rational grid in the box of mesh below $tr/4$. To test a grid point $z\ne b$, choose a positive rational $\delta<tr/4$ and run the oracle concurrently on $z_-=(1-\delta)z+\delta b$ and $z_+=(1+\delta)z-\delta b$, using the first response. Negative coordinates can be rejected directly. At most one point is on the boundary: on each ray out of $b$ the relative interior extends strictly to the unique boundary point, beyond which all points are exterior. Thus one of the tests halts even if the oracle need not halt on boundary inputs. Accept $b$ directly. Every accepted grid point is within $\delta$ of $K_n$, since an endpoint farther than zero from the set cannot give a positive answer. Conversely, the grid point nearest each $(1-t)x+tb$ is within $tr/4$, and both its tests are inside the radius-$tr$ ball. Thus every $x$ is within $t+tr/4$ of an accepted grid point. Use any sufficiently small rational $t$.

Conversely, an exterior point has positive distance, which can be certified by finite approximations with error less than half that distance. To certify an interior point $x$, approximate the support function $s_{K_n}(u)=\max_{y\in K_n}u\cdot y$ uniformly over a finite net of unit one-norm directions. Approximating the finite maximum over a Hausdorff net incurs at most the Hausdorff error, and both $s_{K_n}(u)$ and $u\cdot x$ have computable Lipschitz bounds in $u$ from the coordinate box and the rational $x$. An interior point has a positive uniform lower bound on $s_{K_n}(u)-u\cdot x$ in all such directions, obtained from a ball about $x$. Bounds at sufficiently fine net directions certify this strict lower bound. Positive lower bound implies membership by separation. Dovetailing the exterior and interior tests halts exactly away from the boundary.

For Claim 2 take $x_j=2^{-j}$ for $j\ge1$ and define $a_j=2^{-2j-4-s}$ if machine $j$ halts at step $s$ on its indexed input, with $a_j=0$ otherwise. On $[0,1/2]$ use the convex function
$$
g(x)=\max\big\{x^2,\ \sup_j(2x_jx-x_j^2+a_j)\big\}.
$$
It is uniformly computable: retain finitely many $j$ for which $2^{-2j-4}$ exceeds the tolerance, simulate each for sufficiently many steps, and replace the remaining $a_j$ by zero. The uniform error is at most the tolerance. The set $\{(x,y):0\le x\le1/2,\ g(x)\le y\le1\}$ is compact and convex. Its Hausdorff approximations follow from the uniform approximations to $g$, since the common upper level 1 exceeds all approximate lower boundaries. One can discretize these boundaries on rational grids using the uniform Lipschitz bound on $g$ from the slopes, all of which are at most 1. For $i\ne j$, $(x_i-x_j)^2\ge x_i^2/4>a_i$, so no other line affects membership at $(x_j,x_j^2)$. This rational point belongs exactly when machine $j$ does not halt.

## Verification

Normalization is legitimate for nonzero cone points because monotonicity gives $h([n])>0$. I checked Yashfe's undecidability result allowing unbounded $n$ and searched “almost entropic cone Hausdorff computability rational membership” and “weak membership well bounded convex body oracle.” The geometric oracle conversion is standard in spirit. The explicit interior simplex and the separation of the rational boundary issue are the contributions of this reduction. It does not decide the fixed-four question.

## References

- G. Yashfe, “On the recognition problem for limits of entropy functions,” 2025. [arXiv](https://arxiv.org/abs/2509.06302).
- M. Grötschel, L. Lovász, and A. Schrijver, *Geometric Algorithms and Combinatorial Optimization*, 1988, chapter 4. [Springer](https://doi.org/10.1007/978-3-642-97881-4).
