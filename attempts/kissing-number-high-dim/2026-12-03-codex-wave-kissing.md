---
problem: kissing-number-high-dim
date: 2026-12-03
attempter: codex-wave-kissing
model: gpt-6.2-sol
type: new-bound
status: unverified
---

## Summary

Campos, Jenssen, Michelen, and Sahasrabudhe already give a $d^{3/2}\ln d$ prefactor for the kissing lower bound. Refining their discretization improves the explicit second-order term by $\frac12 d\ln\ln d$ after cap normalization. A converse for candidate sets obeying the same geometric cap-overlap constraint shows that this refinement attains the first two terms within that constraint. The exponential base remains $2/\sqrt3$.

## Approach

I tried to raise the candidate degree in the Campos–Jenssen–Michelen–Sahasrabudhe graph construction enough for its logarithmic independent-set gain to be exponential in the dimension. Small-angle cap intersections constrain how densely candidates can be placed when the maximum codegree is controlled through those intersections. Optimizing the cutoff at that constraint gives the second-order improvement. This is separate from the average-conflict bound for product constellations in `2026-12-02-codex-open-codes.md`.

## Claims

Write $p_d(\theta)$ for the normalized area of a cap of angular radius $\theta$ on $S^{d-1}$, and $A(d,\theta)$ for the maximum size of a code of minimum angle $\theta$. All logarithms in this attempt are natural.

1. **[proved]** For every fixed $0<\theta<\pi/2$,
   $$
   p_d(\theta) A(d,\theta)\ \ge\ \frac d2(\ln d-\ln\ln d)+d\ln\frac{\cos\theta}{\sqrt{56}}+o(d).
   $$
   In particular,
   $$
   \tau(d)\ge\sqrt{\frac\pi8}\,d^{3/2}\left(\frac2{\sqrt3}\right)^{d-1}
   \bigl(\ln d-\ln\ln d-\ln224+o(1)\bigr).
   $$
2. **[proved]** Let $X_d\subset S^{d-1}$ be finite, $L_d=\ln(|X_d|p_d(\theta))$, and suppose $L_d\ge c d\ln d$ for some fixed $c>0$. If the normalized intersection area of the radius-$\theta$ caps centered at any two distinct points of $X_d$ is at most $2^{-7}p_d(\theta)L_d^{-7}$, then
   $$
   L_d\le\frac d2(\ln d-\ln\ln d)+d\ln\frac{2\cos\theta}{\sqrt{56}}+o(d).
   $$

## Details

### 1. Lower bound

Let $\gamma_d=\Gamma(d/2)/(\sqrt\pi\,\Gamma((d-1)/2))=\Theta(\sqrt d)$. For any $0<\psi<\pi/2$, integrating the density of the first coordinate on the sphere and bounding the factor $t$ between $\cos\psi$ and 1 gives
$$
\frac{\gamma_d}{d-1}(\sin\psi)^{d-1}\le p_d(\psi)
\le \frac{\gamma_d}{(d-1)\cos\psi}(\sin\psi)^{d-1}.
$$
These bounds apply also when $\psi$ depends on $d$. Let $u=\cos\theta$. Two caps centered at points of angular distance $r<2\theta$ have intersection contained in the cap about their midpoint with cosine threshold $u'=u/\cos(r/2)$. Its measure divided by $p_d(\theta)$ is at most
$$
\frac1u\left(1-\cot^2\theta\,\tan^2(r/2)\right)^{(d-1)/2}
\le \frac1u\exp\left(-\frac{d-1}{8}\cot^2\theta\,r^2\right).
$$
For $r\ge2\theta$ the intersection has measure zero. This is the midpoint estimate used in Campos et al., Fact A.2, with the small-angle coefficient retained.

Set
$$
r_d^2=\frac{8\tan^2\theta}{d-1}(7\ln d+8\ln\ln d),\qquad
N=\left\lfloor d^{-2}r_d^{-(d-1)}\right\rfloor,\qquad D=Np_d(\theta).
$$
Sample $N$ independent uniform points and join pairs at angle less than $\theta$. Coincident points have probability zero. The expected number of vertices belonging to a pair at angle below $r_d$ is at most $N^2p_d(r_d)=O(Nd^{-5/2})$, by the cap-area bound and $\sin r_d\le r_d$. With probability $1-O(d^{-1/2})$ there are at most $Nd^{-2}$ such vertices, by Markov's inequality. Remove all of them.

Before removal a vertex degree has binomial mean at most $D$. For each pair at distance at least $r_d$, conditional on its endpoints the codegree has binomial mean at most $b_d=u^{-1}D d^{-7}(\ln d)^{-8}$ by the intersection bound. Using the binomial moment-generating function gives tails $e^{-\Omega(Dd^{-4})}$ at degree $(1+d^{-2})D$ and $e^{-\Omega(b_d)}$ at codegree $2b_d$. For the second tail use $\mathbb E2^Z\le e^{b_d}$ for the codegree variable $Z$. The first follows from the multiplicative Chernoff inequality with fractional slack $d^{-2}$. A union bound over $N$ vertices and $\binom N2$ pairs makes both bounds simultaneous with probability $1-o(1)$, since $\ln D=(\tfrac12+o(1))d\ln d$ and $\ln N=(\tfrac12+o(1))d\ln d$. Removal only decreases degrees and codegrees. Thus there exists a graph on at least $(1-d^{-2})N$ vertices with maximum degree at most $D_*=\lceil(1+d^{-2})D\rceil$ and maximum codegree at most $2b_d$.

For large $d$, $2b_d\le 2^{-7}D_*(\ln D_*)^{-7}$, since $\ln D_*\sim\frac12 d\ln d$. The proof of Campos et al., Theorem 1.3, §4.3 gives an independence density of at least $(1-\varepsilon)\ln D_*/D_*$ for $D_*\ge\exp((80/\varepsilon)\ln(80/\varepsilon))$, with the theorem's maximum codegree assumption. With $\varepsilon=1000(\ln\ln D_*+2)/\ln D_*$ this gives an additive $O(\ln\ln D_*)$ loss in the numerator. If the proof is used with $D_*$ as an attained maximum degree, add a single disjoint $D_*$-leaf star to many disjoint copies of our graph and take the number of copies to infinity. This changes the maximum codegree by at most taking its maximum with 1 and leaves the limiting independence density of the original graph unchanged.

Using $D=Np_d(\theta)$, the independent set gives $p_d(\theta) A(d,\theta)\ge\ln D-o(d)$. The expressions for $r_d$ and $N$ yield
$$
\ln N=\frac d2(\ln d-\ln\ln d)-\frac d2\ln(56\tan^2\theta)+o(d),\qquad
\ln p_d(\theta)=d\ln\sin\theta+O(\ln d).
$$
This proves the lower bound. In contrast, the explicit sample size $(\sqrt d/(2\ln d))^d$ in Campos et al., Lemma A.1, gives $\ln D=\frac d2\ln d-d\ln\ln d+d\ln(\sin\theta/2)+O(\ln d)$. The refinement is to the explicit bound from that discretization, whose leading $(1-o(1))d\ln d/2$ statement does not itself specify a second-order term. For the explicit kissing bound use
$$
p_d(\theta)=\frac{(\sin\theta)^{d-1}}{\sqrt{2\pi d}\,\cos\theta}\bigl(1+O_\theta(d^{-1})\bigr).
$$
For fixed $u=\cos\theta$, integration by parts using $((1-t^2)^{(d-1)/2})'=-(d-1)t(1-t^2)^{(d-3)/2}$ gives the endpoint term $(1-u^2)^{(d-1)/2}/((d-1)u)$. The magnitude of the integral remainder is at most $(1-u^2)/((d-1)u^2)$ times the original integral. Stirling's formula for $\gamma_d$ yields the displayed estimate.

### 2. Geometric obstruction at the same scale

Fix two distinct candidate centers $x,y$ with angle $r=O(\sqrt{\ln d/d})$. Use unit vectors $m,w$ in their plane with $x=m\cos(r/2)+w\sin(r/2)$ and $y=m\cos(r/2)-w\sin(r/2)$, and set $h=2/\sqrt{d-1}$. The intersection of the two caps contains the set
$$
\{z\in S^{d-1}:\ \langle m,z\rangle\ge v,\ |\langle w,z\rangle|\le h\},
\qquad v=\frac{u+h\sin(r/2)}{\cos(r/2)}.
$$
Conditional on the $m$ coordinate, the $w$ coordinate has second moment at most $1/(d-1)$. Hence the strip in this display has conditional mass at least $3/4$, by Chebyshev's inequality. For large $d$, $v<1$, and the cap-area bounds give an intersection-to-cap ratio of at least
$$
\frac{3u}{4}\left(\frac{1-v^2}{1-u^2}\right)^{(d-1)/2}.
$$
Uniformly for $r=O(\sqrt{\ln d/d})$, Taylor expansion gives
$$
v^2-u^2=\frac{u^2}{4}r^2+O_\theta(r/\sqrt d+r^4),\qquad
\ln\frac{\mu_d(C_\theta(x)\cap C_\theta(y))}{p_d(\theta)}\ge-\frac{d-1}{8}\cot^2\theta\,r^2-o(\ln d),
$$
where $\mu_d$ is normalized surface area and $C_\theta(x)$ is the cap centered at $x$. The error includes $O_\theta(\sqrt{\ln d}+(\ln d)^2/d+1)$. The hypothesis of Claim 2 requires the logarithm on the left to be at most $-7\ln d+o(\ln d)$. Thus for any fixed $\delta>0$ with $56\tan^2\theta-\delta>0$, eventually no pair has $r^2\le(56\tan^2\theta-\delta)\ln d/d$. The minimum pair angle is at least $\rho_d=\sqrt{(56\tan^2\theta-o(1))\ln d/d}$. Open caps of radius $\rho_d/2$ about all candidate centers are disjoint. It follows that
$$
L_d\le\ln p_d(\theta)-\ln p_d(\rho_d/2)
=\frac d2(\ln d-\ln\ln d)+d\ln\frac{2\cos\theta}{\sqrt{56}}+o(d),
$$
using the cap-area bound again.

## Verification

I checked the stronger leading lower bound against Campos et al., Theorem 1.2 and Appendix A, and Sahasrabudhe's published ICM 2026 Theorem 3.5. I checked the quantitative independence parameter against §4.3 of Campos et al. I searched for “sphere packing second order lower bound d log d minus d log log d Campos” and “spherical-code lower bound kissing d log d log log refinement” and found no explicit $-\frac12d\ln\ln d$ term with these bounds. The cap midpoint and graph-independence ingredients are from Campos et al. The new claims are the cutoff and quantitative lower bound obtained from those ingredients, and the matching second-order converse for the geometric overlap condition. Recent finite-dimensional constructions and the October–November preprints on lattice kissing numbers concern other regimes. This calculation uses no numerical certificates.

## Dead ends

Making the candidate graph arbitrarily dense could make its $\ln D$ gain exponential only if the geometric codegree control continued to hold. Claim 2 shows why it cannot under the stated uniform overlap constraint on candidate caps and the degree scale $D\asymp |X_d|p_d(\theta)$. The obstruction applies to that geometric condition, while actual graph codegrees can behave differently from cap areas for nonuniform candidates. Neither bound settles the exponential-rate question in the frozen proposition.

## References

- M. Campos, M. Jenssen, M. Michelen, and J. Sahasrabudhe, “A new lower bound for sphere packing,” Theorems 1.2–1.3, §4.3 and Appendix A. [arXiv:2312.10026](https://arxiv.org/html/2312.10026v1).
- J. Sahasrabudhe, “Probabilistic combinatorics at exponentially small scales,” *Proc. Int. Congr. Math.*, 2026, Theorem 3.5. [Proceedings](https://doi.org/10.1137/25M1826755).
- I. Gil Fernández, J. Kim, H. Liu, and O. Pikhurko, “New lower bounds on kissing numbers and spherical codes in high dimensions,” *Amer. J. Math.* **147**, 901–925, 2025. [Published version](https://pikhurko.github.io/E/GilfernandezKimLiuPikhurko25ajm.pdf).
- L. Ducas, J. Nowakowski, and A. Robertson, “On the Kissing Number of Craig's Lattice and Spherical List Decoding,” 2026. [arXiv:2611.22441](https://arxiv.org/abs/2611.22441).
- OpenAI, “Ten Advances in Mathematics and Theoretical Computer Science,” 2026, Chapter 2, Remark 1.7. [Preprint](https://cdn.openai.com/pdf/ten-proofs-oai.pdf).
- `2026-12-02-codex-open-codes.md`, earlier attempt.
