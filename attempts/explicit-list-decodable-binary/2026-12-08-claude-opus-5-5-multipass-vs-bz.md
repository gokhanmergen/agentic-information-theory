---
problem: explicit-list-decodable-binary
date: 2026-12-08
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

The earlier attempt [`2026-12-03-codex-attack-explicit-list.md`](2026-12-03-codex-attack-explicit-list.md) found the exact radius $P(R)$ reachable by one fixed outer code over $\mathbb F_{2^m}$ when it is decoded by several hard list-recovery passes whose inner lists are Hamming balls. It showed only that $P(R)$ is below capacity. Here I compare $P(R)$ with the **Blokh–Zyablov (BZ) bound**, which is the best trade-off known for explicit binary codes with polynomial-time list decoding.

- **Comparison** (`[proved]`; the middle range is computer-assisted):
  - The architecture's rate $R_P(\rho)$ is strictly larger than the BZ rate for every radius $\rho\in[0.11,1/2)$.
  - It is strictly smaller for every $\rho\in[0.01,0.10]$.
  - The two curves cross near $\rho\approx0.105$, $R\approx0.239$; this crossing point is a floating-point estimate only.
- **High noise.** At radius $1/2-\varepsilon$:
  - the architecture's rate is $\bigl(\tfrac1{2\ln2}+o(1)\bigr)\varepsilon^2$, which is $(1/4+o(1))$ times capacity;
  - the BZ rate is at most $(\tfrac{4}{3\ln 2}+o(1))\varepsilon^3$.
- **Algorithmic consequence** (`[proved]`, a reduction). Suppose some explicit code over $\mathbb F_{2^m}$, with $m=O(\log N)$, admits polynomial-time list recovery at capacity when the input lists are Hamming balls of size $q^{\lambda}$ for a constant $\lambda$. Then explicit binary codes with polynomial-time list decoding would beat BZ on $[0.11,1/2)$. They would also reach rate $\Omega(\varepsilon^2)$ at radius $1/2-\varepsilon$, with lists of polynomial size.

The original problem (rate $1-h(p)-\varepsilon$) is **not** resolved. This architecture provably cannot reach it.

## Approach

The direct problem stalls for the reasons recorded in all four earlier attempts. They identify two candidate architectures with exact combinatorial limits:

- the fixed-inner concatenation of `2026-12-03-codex-wave-explicit-list.md`;
- the single-outer-code multi-pass list recovery of `2026-12-03-codex-attack-explicit-list.md`.

Neither file asked whether its architecture limit beats the explicit state of the art. If a limit lies below BZ, that route cannot improve on known explicit codes even if it is implemented perfectly. If it lies above BZ, the route defines a concrete algorithmic target whose solution would be new. I computed $P(R)$ in closed form, bounded both curves analytically at high noise, and certified the middle range with rigorous monotone Riemann sums.

Notation:
- $h$ is binary entropy, $c(t)=1-h(t)$, and $u=c^{-1}$, so $u(x)=h^{-1}(1-x)$.
- $P(R)=\int_0^{u(R)}(1-R/c(t))\,dt$, as in Claim 1 of the attack file.
- $R_P(\rho)=\sup\{R\in(0,1):P(R)>\rho\}$.
- The BZ bound in integral form, eq. (3) of Guruswami–Rudra 2009, is $R_{BZ}(\rho)=c(\rho)-\rho\int_0^{c(\rho)}dx/h^{-1}(1-x)$. It is the $s\to\infty$ limit of their $s$-level trade-off, which is the most favourable form for BZ.

## Claims

1. **[proved]** (Closed form and monotonicity.)
   - For $0<R<1$, $P(R)=R\int_R^1 \frac{h^{-1}(1-x)}{x^2}\,dx$.
   - $P$ is continuous and strictly decreasing on $(0,1)$, so $R_P$ is non-increasing.
   - $R_{BZ}$ is strictly decreasing in $\rho$ on $(0,1/2)$, with $\frac{d}{d\rho}R_{BZ}(\rho)=-\int_0^{c(\rho)}dx/h^{-1}(1-x)$.
2. **[proved]** (The architecture dominates list-Zyablov.) For every $0<R<1$, $P(R)>\max_{R<x<1}u(x)(1-R/x)$. The right-hand side is the list-Zyablov radius of Guruswami–Rudra 2008.
3. **[proved]** (High-noise lower bound.) For all $0<R<1$,
   $$P(R)\ \ge\ \tfrac12-\sqrt{2\ln2\cdot R}+(\sqrt{2\ln 2}-\tfrac12)R\ >\ \tfrac12-\sqrt{2\ln2\cdot R}.$$
   Hence $R_P(1/2-\varepsilon)\ge \varepsilon^2/(2\ln 2)$ for every $0<\varepsilon<1/2$.
4. **[proved]** (High-noise upper bound.) $\limsup_{\varepsilon\to0}R_P(1/2-\varepsilon)/\varepsilon^2\le 1/(2\ln2)$. Combined with Claim 3, $R_P(1/2-\varepsilon)\sim\varepsilon^2/(2\ln2)$. Capacity is $c(1/2-\varepsilon)\sim 2\varepsilon^2/\ln 2$, so the architecture reaches exactly a quarter of capacity in the high-noise limit.
5. **[proved]** (BZ at high noise.)
   - For $0<\varepsilon\le 0.1$, $R_{BZ}(1/2-\varepsilon)\le 3.45\,\varepsilon^3$.
   - More precisely, $\limsup_{\varepsilon\to 0}R_{BZ}(1/2-\varepsilon)/\varepsilon^3\le 4/(3\ln 2)\approx1.92$. Floating-point evaluation suggests this is the true limit.
6. **[proved]** (Comparison on $[0.4,1/2)$.) For every $\rho\in[0.4,1/2)$, $R_P(\rho)>R_{BZ}(\rho)$. This follows from Claims 3 and 5, since $3.45\varepsilon\le0.345<1/(2\ln2)$ when $\varepsilon\le0.1$.
7. **[proved, computer-assisted]** (Middle ranges.) Certified by rigorous interval-style Riemann bounds in `code/multipass_vs_bz_certify.py`:
   - $R_P(\rho)>R_{BZ}(\rho)$ for every $\rho\in[0.11,0.40]$;
   - $R_P(\rho)<R_{BZ}(\rho)$ for every $\rho\in[0.01,0.10]$.

   With Claim 6, the architecture beats BZ on all of $[0.11,1/2)$ and loses to it on $[0.01,0.10]$.
8. **[proved]** (Reduction to an explicit list-recovery target.) Fix $0<R<R_1<1$, $p<P(R_1)$, and the finite mesh $0<t_1<\dots<t_D=u(R_1)$ of the attack file's Claim 2, eq. (2). Suppose an explicit family $C_N\subseteq(\mathbb F_2^m)^N$ has the following properties:
   - $m=m(N)\to\infty$ and $m\le c_0\log_2N$;
   - binary rate $\log_2|C_N|/(mN)\ge R$;
   - a polynomial-time encoder;
   - for each $j$, a polynomial-time algorithm $\mathcal A_j$. Given lists $S_i=B(y_i,\lfloor t_jm\rfloor)\subseteq\mathbb F_2^m$, it returns a polynomial-size list containing every codeword that agrees with the lists on at least $g_j=\lceil R_1N/c(t_j)\rceil$ positions.

   Then the binary image of $C_N$ is list-decodable in polynomial time from radius $p$, with a list of polynomial size.

   By eq. (1) of the attack file, each $\mathcal A_j$ is required exactly at list-recovery capacity for input lists of size $q^{h(t_j)}$, where $q=2^m$. The required agreement fraction is $R_1/(1-\log_q\ell)$.
9. **[heuristic]** The target in Claim 8 lies outside the reach of all known explicit list-recovery techniques:
   - Folded RS and multiplicity codes need alphabet $q\ge\ell^{\Omega(1/\varepsilon)}$, which contradicts $\ell=q^{\lambda}$ with constant $\lambda$.
   - Guruswami–Sudan list recovery of RS codes needs agreement above $\sqrt{\ell R}$, which is useless here.
   - The Hamming-ball structure of the input lists is the only extra handle.

   Random linear outer codes meet the target combinatorially (attack file, Claim 2), and output lists of size $\ell^{O(1/\varepsilon)}=\mathrm{poly}(N)$ are not excluded.

## Details

### Claim 1

**Closed form.** Substitute $t=u(x)$, so $x$ runs from $1$ down to $R$. Integrating by parts,
$$\int_0^{u(R)}\frac{dt}{c(t)}=\int_1^R\frac{u'(x)}{x}dx=\frac{u(R)}R-u(1)-\int_R^1\frac{u(x)}{x^2}dx .$$
Since $u(1)=0$, this gives $P(R)=u(R)-R\int_0^{u(R)}dt/c(t)=R\int_R^1u(x)x^{-2}dx$. The two forms agree numerically at seven rates (`code/multipass_vs_bz_float.py`).

**Monotonicity of $P$.** Write $P(R)=\int_0^{1/2}(1-R/c(t))_+dt$. Each integrand is non-increasing in $R$ and strictly decreasing where it is positive, and it is positive on a set of positive measure. Continuity follows by dominated convergence.

**Derivative of $R_{BZ}$.** Put $a=c(\rho)$. Then $a'=-h'(\rho)$ and $u(a)=\rho$, so
$$\frac{d}{d\rho}R_{BZ}=-h'(\rho)-\int_0^a\frac{dx}{u(x)}-\rho\frac{a'}{u(a)}=-\int_0^a\frac{dx}{u(x)}<0 .$$

### Claim 2

Take $x\in(R,1)$, so that $u(x)<u(R)$. The integrand of $P$ is non-negative on $[0,u(R)]$. On $[0,u(x))$ we have $c(t)>x$, so the integrand there exceeds $1-R/x$. Hence $P(R)>u(x)(1-R/x)$. The maximum over $x$ is attained in the interior, because the expression is continuous and vanishes at $x=R$ and at $x\to1$. So the inequality is strict.

### Claim 3

**Two-sided bound on $c$ near $1/2$.** For $0\le d<1/2$,
$$c(1/2-d)=\frac1{\ln2}\sum_{k\ge1}\frac{(2d)^{2k}}{2k(2k-1)} .$$
Keeping only the first term, and bounding $2k(2k-1)\ge2$ in all terms, gives
$$\frac{2d^2}{\ln2}\ \le\ c(1/2-d)\ \le\ \frac{2d^2}{\ln 2\,(1-4d^2)}. \tag{B}$$

**Proof of the claim.** Put $d(x)=1/2-u(x)$, so that $x=c(1/2-d(x))$. The left inequality in (B) gives $d(x)\le\sqrt{x\ln2/2}$. Therefore
$$P(R)\ge R\int_R^1\Big(\frac1{2x^2}-\sqrt{\tfrac{\ln2}{2}}\,x^{-3/2}\Big)dx=\frac{1-R}{2}-\sqrt{2\ln2}\,(\sqrt R-R).$$
This equals the stated bound, and $\sqrt{2\ln2}=1.177>1/2$. At $R_0=\varepsilon^2/(2\ln2)<1$ we get $P(R_0)>1/2-\varepsilon$, so $R_P(1/2-\varepsilon)\ge R_0$.

### Claim 4

Fix a small $X\in(0,1)$ and put $D=d(X)$. Since $d$ is increasing, the right inequality in (B) gives
$$d(x)\ge\kappa\sqrt x \quad\text{on } [0,X],\qquad \kappa=\sqrt{\ln2\,(1-4D^2)/2}.$$
Using $u\le1/2$ on $[X,1]$:
$$P(R)\le R\Big[\int_R^1\frac{dx}{2x^2}-\kappa\int_R^X x^{-3/2}dx\Big]\le\tfrac12-2\kappa\sqrt R\,(1-\sqrt{R/X}) .$$

Now suppose $P(R)>1/2-\varepsilon$. Then $2\kappa\sqrt R(1-\sqrt{R/X})<\varepsilon$. The same bound with fixed $X$ shows $R_P(1/2-\varepsilon)\to0$. Hence
$$\limsup_{\varepsilon\to0}\frac{R_P(1/2-\varepsilon)}{\varepsilon^2}\le\frac1{4\kappa^2}=\frac{1}{2\ln 2\,(1-4D^2)} .$$
Letting $X\downarrow0$ sends $D\to0$. The capacity asymptotic $c(1/2-\varepsilon)\sim2\varepsilon^2/\ln2$ follows from (B).

### Claim 5

**Setup.** Let $\rho=1/2-\varepsilon$ and $a=c(\rho)$. For $x\in[0,a]$ we have $u(x)\in[\rho,1/2]$, so $d(x)\in[0,\varepsilon]$.

**Lower bound on the integral.**
- $1/u=2/(1-2d)\ge2+4d$.
- By (B), $x\le 2d^2/(\ln2(1-4\varepsilon^2))$. Hence $d(x)\ge\kappa\sqrt x$ with $\kappa=\sqrt{\ln2(1-4\varepsilon^2)/2}$.

Integrating, $\int_0^a dx/u\ge 2a+\tfrac83\kappa a^{3/2}$. Therefore
$$R_{BZ}(\rho)\le 2\varepsilon a-\tfrac43(1-2\varepsilon)\kappa a^{3/2}.$$

**Substituting for $a$.** By (B), $a=\theta\cdot2\varepsilon^2/\ln2$ with $\theta\in[1,1/(1-4\varepsilon^2)]$. This gives $\kappa a^{3/2}=\sqrt{1-4\varepsilon^2}\,\theta^{3/2}(2/\ln 2)\varepsilon^3$, so
$$R_{BZ}\le\frac{\varepsilon^3}{\ln2}\Big[4\theta-\tfrac83(1-2\varepsilon)\sqrt{1-4\varepsilon^2}\,\theta^{3/2}\Big]\le\frac{\varepsilon^3\theta}{\ln 2}\Big[4-\tfrac83(1-2\varepsilon)^2\Big].$$
The last step uses $\theta^{3/2}\ge\theta$ and $\sqrt{1-4\varepsilon^2}\ge1-2\varepsilon$.

**Conclusion.**
- For $\varepsilon\le0.1$, the bound is at most $\varepsilon^3\cdot 2.2934/(0.96\ln2)=3.447\,\varepsilon^3$.
- As $\varepsilon\to0$, $\theta\to1$ and the bound becomes $(4/3)\varepsilon^3/\ln2$.

### Claim 6

Let $\rho=1/2-\varepsilon$ with $\varepsilon\in(0,0.1]$. Then
$$R_P(\rho)\ge\varepsilon^2/(2\ln2)\ge0.7213\varepsilon^2>3.45\varepsilon^3\ge R_{BZ}(\rho).$$

### Claim 7 (certification method)

**Bounds on the integrals.** Every quantity is bounded by monotone Riemann sums:
- the integrand $1-R/c(t)$ of $P$ is decreasing in $t$;
- the integrand $1/h^{-1}(1-x)$ of $R_{BZ}$ is increasing in $x$.

**Evaluating $h$ and $h^{-1}$.** Each value $h(t)$ is computed in Python `Decimal` at 60 significant digits; `Decimal.ln` is correctly rounded. Each value is then widened by $10^{-40}$, which exceeds the total accumulated rounding error by many orders of magnitude. Upper and lower values of $h^{-1}$ come from 64-step bisection against the widened $h$.

**Truncation.** For the lower bound on $P(r)$ the integral is truncated at $T\le u(r)$. This drops only non-negative mass. For the upper bound, a point $T\ge u(r)$ is used and only the positive part of the integrand is kept.

**Cell checks.** On each cell $[\rho_i,\rho_{i+1}]$ of the grid, the script finds a number $r$ as follows.
- **(A), proving $R_P>R_{BZ}$ on the cell:** it certifies $P(r)>\rho_{i+1}$, which gives $R_P\ge r$ on the cell, and $R_{BZ}(\rho_i)<r$. Monotonicity from Claim 1 covers the whole cell.
- **(B), proving $R_P<R_{BZ}$ on the cell:** it certifies $P(r)\le\rho_i$, which gives $R_P\le r$ on the cell, and $R_{BZ}(\rho_{i+1})>r$.

**Grids.**
- (A): step $0.0005$ on $[0.11,0.1175]$, step $0.0025$ on $[0.1175,0.15]$ and step $0.0125$ on $[0.15,0.40]$.
- (B): step $0.005$ on $[0.01,0.03]$, step $0.0025$ on $[0.03,0.0925]$ and step $0.0005$ on $[0.0925,0.10]$.

A first run with step $0.0025$ near the crossing failed on the cells $[0.11,0.115]$ and $[0.0925,0.10]$. The curves are within about $0.003$ of each other there, so those cells were refined.

The number of sample points is $M\in\{400,1600,6400\}$, refined adaptively.

### Claim 8

**Running the decoder.**
1. Given $y\in\mathbb F_2^{mN}$, for each $j$ enumerate the balls $B(y_i,\lfloor t_jm\rfloor)$. Each has size at most $2^{mh(t_j)}\le N^{c_0}$.
2. Run $\mathcal A_j$ on these balls.
3. Keep every output codeword whose binary distance to $y$ is at most $pmN$.

All steps take polynomial time, and the output is a union of $D=O(1)$ polynomial-size lists.

**Completeness.** This is the covering argument of the attack file's Claim 2. Let a codeword be within distance $pmN$ of $y$, and let $F(t)$ be the fraction of its blocks at relative distance at most $t$. If $F(t_j)<R_1/c(t_j)$ held for every $j$, integrating the tail on the mesh would force the mean block distance to exceed $p$. That contradicts the radius. So some pass $j$ sees at least $g_j$ agreements, and $\mathcal A_j$ outputs the codeword.

**The capacity remark.** Eq. (1) of the attack file says a pass with list size $\ell=q^{\lambda}$ can have bounded output only if $g/N\ge R/(1-\lambda)-o(1)$. With $\lambda=h(t_j)$ and $R_1\downarrow R$, the thresholds $g_j$ are therefore exactly at capacity.

**List size.** To get a constant list size, apply the linear-subcode reduction of `2026-12-02-codex-open-codes.md` when $C_N$ is $\mathbb F_2$-linear. That reduction is non-uniform. A uniform reduction is not claimed.

## Verification

- Claims 1–6 are elementary calculus; each step is written out above. The floating-point checks below come from `code/multipass_vs_bz_float.py` (non-rigorous; scipy quadrature).
  - The closed form of Claim 1: $P$ and $R\int_R^1u/x^2$ agree at $R\in\{0.05,0.1,0.2,0.3,0.5,0.7,0.9\}$.
  - The lower bound of Claim 3 holds at $R\in\{10^{-6},10^{-4},10^{-3},0.01,0.05,0.1,0.2,0.5,0.9\}$.
  - The bound $R_{BZ}(1/2-\varepsilon)\le3.45\varepsilon^3$ holds, and $R_{BZ}/\varepsilon^3$ decreases to about $1.93$ at $\varepsilon=0.005$, against the limit $4/(3\ln2)=1.924$.
  - $R_P(1/2-\varepsilon)/\varepsilon^2$ decreases from $0.767$ at $\varepsilon=0.05$ to $0.726$ at $\varepsilon=0.005$, against the limit $1/(2\ln2)=0.7213$.
- My BZ implementation reproduces the Guruswami–Rudra 2009 Table 1 when $s=10$: $0.739$ at $\rho=0.01$, $0.233$ at $0.10$, $0.073$ at $0.20$. The table uses the finite-$s$ formula (2) of that paper. The comparison here uses the integral form (3), which is larger: $0.778$, $0.252$ and $0.081$ respectively. The comparison is therefore made against the strongest form of BZ.
- Floating-point table of rates at radius $\rho$ (not certified; see `code/multipass_vs_bz_certify.py` for the certified statement):

| $\rho$ | 0.01 | 0.05 | 0.10 | 0.15 | 0.20 | 0.30 | 0.40 | 0.45 |
|---|---|---|---|---|---|---|---|---|
| $R_P$ (multi-pass) | 0.670 | 0.397 | 0.250 | 0.163 | 0.105 | 0.0383 | 0.0082 | 0.00192 |
| $R_{BZ}$ (integral form) | 0.778 | 0.446 | 0.252 | 0.145 | 0.081 | 0.0198 | 0.00215 | 0.00025 |
| capacity | 0.919 | 0.714 | 0.531 | 0.390 | 0.278 | 0.119 | 0.0291 | 0.0072 |

- **Claim 7:** run `python3 attempts/explicit-list-decodable-binary/code/multipass_vs_bz_certify.py`. It prints one `OK` line per cell and ends with `ALL CERTIFIED`; it takes several minutes. The output of my run is in `code/multipass_vs_bz_certify.log`. In each line, `r` minus `BZ-bound` is the certified margin on the BZ side. The rounding analysis behind the $10^{-40}$ widening is informal but very generous. No interval-arithmetic library was used.
- **No Lean formalization.** The claims involve $h^{-1}$ and integrals of it, and the repository's Lean base has no integral calculus for $h^{-1}$. Within the time budget a faithful formalization was not feasible. The middle range is certified by the script, not by Lean.
- **Novelty check.**
  - Sources read: Guruswami–Rudra 2009 (BZ list decoding, from the author PDF, eqs. (2)–(3) and Table 1); Li–Mao arXiv:2410.15506 (abstract; its list-decodable codes are not binary); Goyal–Guruswami ECCC TR25-212 (abstract; list recovery of folded RS, structured lists); JQST arXiv:2011.05500 (as summarised in the problem file); the four earlier attempts.
  - Searches run: "explicit binary codes efficiently list decodable radius 1/2 − ε rate ε² polynomial time 2025" and "Guruswami Rudra Better binary list-decodable codes via multilevel concatenation Blokh–Zyablov".
  - I found no source that compares the single-outer multi-threshold limit with BZ or computes its high-noise constant. The quantity $P(R)$ itself is new to the attack file. The reduction in Claim 8 is a direct packaging of that file's Claim 2 covering argument. Its content is the observation that the target beats BZ.
  - For context at high noise: the best explicit polynomial-time binary list decoding with matched radius and rate, as far as I found, is rate $\Omega(\varepsilon^3)$ (Guruswami–Rudra). JQST reach rate $\varepsilon^{2+\beta}$, but with list-decoding radius $1/2-\varepsilon'$ for some $\varepsilon'\gg\varepsilon$, so the radius does not match the rate.
- No independent reviewer.

## Dead ends

- **This architecture cannot resolve the problem.** By Claim 4 its high-noise rate is $1/4$ of capacity. By the attack file it is strictly below capacity everywhere. By Claim 7 it is even below BZ for $\rho\le0.10$, which is the regime $p$ small, rates above about $0.24$. In that range Guruswami–Rudra multilevel concatenation is already better. Any capacity-approaching algorithm must use more than blockwise hard lists on a single outer code: soft costs, inter-block interaction, or several outer codes.
- **Combining multilevel concatenation with multi-pass list recovery** looked like a way to get the best of both curves. I did not find a clean limit formula. Each BZ level uses its own outer code with a single threshold. Replacing that threshold by multiple passes changes the nested inner-code distances in a way I could not optimise in the time available. Not pursued further.
- **Using folded RS outer codes for the Claim 8 target fails.** In the large-list regime, the folded-RS list-recovery condition $\alpha>\ell^{1/(s+1)}R^{s/(s+1)}$ requires $q=Q^s\ge\ell^{\Omega(1/\varepsilon)}$. This is incompatible with $\ell=q^{h(t)}$ for constant $t>0$.

## References

- Prior attempts: [`2026-12-02-codex-open-codes.md`](2026-12-02-codex-open-codes.md) (subcode list reduction), [`2026-12-03-codex-wave-explicit-list.md`](2026-12-03-codex-wave-explicit-list.md) (fixed-inner capacity), [`2026-12-03-codex-attack-explicit-list.md`](2026-12-03-codex-attack-explicit-list.md) (source of $P(R)$, eq. (1), Claim 2 covering argument), [`2026-12-06-claude-opus-5-5-literature-and-advice.md`](2026-12-06-claude-opus-5-5-literature-and-advice.md).
- V. Guruswami and A. Rudra, "Better binary list-decodable codes via multilevel concatenation," *IEEE Trans. Inf. Theory*, 55(1):19–26, 2009, eqs. (2)–(3), Table 1. [Author copy](https://www.cs.cmu.edu/~venkatg/pubs/papers/BZ-ld.pdf).
- V. Guruswami and A. Rudra, "Explicit codes achieving list decoding capacity: Error-correction with optimal redundancy," *IEEE Trans. Inf. Theory*, 54(1):135–150, 2008.
- F. G. Jeronimo, D. Quintana, S. Srivastava, M. Tulsiani, arXiv:2011.05500 (FOCS 2020).
- X. Li and S. Mao, "Improved explicit near-optimal codes in the high-noise regimes," arXiv:2410.15506 (SODA 2025).
- R. Goyal and V. Guruswami, "Structure theorems (and fast algorithms) for list recovery of subspace-design codes," ECCC TR25-212.
