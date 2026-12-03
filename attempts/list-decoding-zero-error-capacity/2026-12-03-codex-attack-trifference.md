---
problem: list-decoding-zero-error-capacity
date: 2026-12-03
attempter: codex-attack-trifference
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

Trifferent codes with sublinear entropy growth under subtraction have asymptotic rate at most $\tfrac13\log_2 3$, strictly below $\log_2(3/2)$. This extends the earlier bound for codes with subexponential inverse density in their affine spans. Every family exceeding $\tfrac13\log_2 3$ by a fixed amount must have exponentially small normalized additive energy and exponential growth of its sum and difference sets. The unrestricted rate comparison remains open.

## Approach

I first tried to improve the unrestricted box converse by counting contacts at several agreeing coordinates. The existing one-contact moment is already asymptotically tight as a lower bound for general subsets, and the available bounds on bounded-weight restrictions do not give an exponential gain from higher moments. I then used the cap-set constraint on repeated differences from the December 2 attempt. Averaging its pointwise mass bound in entropy form keeps the loss from the actual difference distribution. The bounded-torsion entropic Marton theorem makes that local bound applicable even when the original affine span is large.

## Claims

Use natural logarithms for entropies and write
$$
\gamma=\frac{49}{75}\left(\frac53\right)^{2/3}<1,\qquad
\lambda=-\ln\gamma>0.
$$
For a nonempty trifferent code $C\subseteq\mathbb F_3^n$ let $M=|C|$, let $k$ be its affine dimension, and put $s=k\ln3-\ln M$. If $X,X'$ are independent uniform words in $C$, set $\tau=H(X-X')-\ln M$.

1. **[proved]** If $s\le 4n/9$, then
   $$
   k\le \frac n3+2\sqrt{ns}+\frac{s+\tau+\ln3+\lambda}{\lambda}.
   $$
   In particular this sharpens the earlier affine-density estimate in its common range. The estimate uses $0\le\tau\le s$.
2. **[proved]** There are absolute constants $K,L>0$ such that, with $D=K\tau$ and $D\le 4n/9$,
   $$
   \ln M\le \frac n3\ln3+2\ln3\sqrt{nD}
          +\left(1+\frac{2\ln3}{\lambda}\right)D+L .
   $$
   Thus $\tau=o(n)$ implies $\limsup n^{-1}\log_2 M\le\frac13\log_2 3$. For every $\varepsilon>0$ there is $c_\varepsilon>0$ such that $\ln M/n\ge\frac13\ln3+\varepsilon$ implies $\tau\ge c_\varepsilon n$ for all sufficiently large $n$. The same rate conclusion holds under either $|C-C|/M=\exp(o(n))$ or $|C+C|/M=\exp(o(n))$.
3. **[proved]** For every $\varepsilon>0$ there is $c'_\varepsilon>0$ such that, under the same rate lower bound and for large $n$,
   $$
   \frac{E(C)}{M^3}\le e^{-c'_\varepsilon n},\qquad
   \min(|C-C|,|C+C|)\ \ge\ e^{c'_\varepsilon n} M,
   $$
   where $E(C)=|\{(a,b,c,d)\in C^4:a-b=c-d\}|$. In particular codes with $E(C)/M^3=\exp(-o(n))$ also have asymptotic rate at most $\tfrac13\log_2 3$.

## Details

### 1. An entropy bound on rank deficiency

Identify the affine span with $V=\mathbb F_3^k$. Subtracting the affine offsets preserves trifference. Let $\ell_1,\ldots,\ell_n$ be the resulting linear coordinate forms, which span $V^*$. We also identify $X,X'$ with the uniform messages in the preimage $A\subseteq V$. The entropy of the difference is unchanged because the map on differences is injective. Put $D_X=X-X'$, and for $v\in V$ let
$$
r(v)=\dim\operatorname{span}\{\ell_i:\ell_i(v)=0\},\qquad b(v)=k-r(v).
$$
Then $b(0)=0$, and $0\le\tau\le s$ follows from
$H(D_X\mid X')=H(X)=\ln M$ and $H(D_X)\le k\ln3$.

For $v\ne0$, let $U_v=\bigcap_{\ell_i(v)=0}\ker\ell_i$ and $J=\langle v\rangle$.
The cap-set observation of [the December 2 attempt](2026-12-02-codex-scheduled.md) is
$$
|A\cap(A-v)|\le 3^k\,\frac{\alpha(b(v)-1)}{3^{b(v)-1}},
$$
where $\alpha(j)$ is the maximum cap-set size in $\mathbb F_3^j$. To recall the proof, work in a coset of $U_v$ and project to its quotient by $J$. Parallel $J$-lines with two or more codewords project to a cap set. Indeed if three such projections formed a line, choosing lifts and changing a lift on one of the multiply occupied lines produces distinct $x,y,z$ with $x+y+z\in J\setminus\{0\}$. Coordinates with $\ell_i(v)=0$ are constant on the coset. On all other coordinates the three symbols have nonzero sum and so cannot be rainbow. Each occupied $J$-line contributes at most three ordered pairs with difference $v$. Summing over the cosets proves the displayed estimate.

For any $j\ge1$, the Ellenberg–Gijswijt degree bound gives
$$
\frac{\alpha(j)}{3^j}
  \le 3\left(\frac{1+t+t^2}{3}t^{-2/3}\right)^j
  =3e^{-\lambda j},\qquad t=\frac35.
$$
The first inequality weights each monomial by $t^{\deg}$ and uses the minimum such weight among degrees at most $2j/3$. It also holds for $j=0$. The rational comparison $\gamma^3=(49/75)^3(5/3)^2<(15/16)^3$ gives $\lambda>1/16$.

Dividing the cap bound by $M^2$, for every $v$ with positive probability we get
$$
\ln \Pr[D_X=v]\le k\ln3-2\ln M+\ln3+\lambda-\lambda b(v).
$$
At $v=0$ the bound holds because $\Pr[D_X=0]=1/M$, $b(0)=0$ and $3^k\ge M$. Its expectation under $D_X$ gives
$$
\lambda\,\mathbb E b(D_X)
 \le H(D_X)+k\ln3-2\ln M+\ln3+\lambda
 =s+\tau+\ln3+\lambda.
$$
This avoids a union bound over ambient directions and replaces a worst-case $2s$ by the actual $s+\tau$.

To control $r(D_X)$, write $z_\ell=\mathbb E\exp(2\pi\mathrm i\,\ell(X)/3)$ and let $p_\ell$ be the law of $\ell(X)$. For each nonzero form let $u$ be the uniform law on $\mathbb F_3$. The root-of-unity identity and Pinsker give
$$
D_{\mathrm{KL}}(p_\ell\|u)\ge\frac12\|p_\ell-u\|_1^2
   \ge\|p_\ell-u\|_2^2=\frac23|z_\ell|^2 .
$$
For the middle inequality, the positive and negative parts of a zero-sum vector have equal $\ell_1$ mass, and each has squared $\ell_2$ norm at most the square of that mass. For any linearly independent family of forms the sum of marginal divergences from uniform is at most $s$, by data processing from the uniform law on $V$ and subadditivity of entropy.

Let $W$ be the span of coordinate forms with $|z_\ell|\ge\eta$, for $0<\eta\le1$. Choosing a basis from these forms gives $\dim W\le 3s/(2\eta^2)$. For each remaining coordinate form $\ell_i\notin W$,
$$
\Pr[\ell_i(D_X)=0]=\frac{1+2|z_{\ell_i}|^2}{3}
   \le\frac{1+2\eta^2}{3}.
$$
The zero-coordinate forms in $W$ contribute rank at most $\dim W$, and the others contribute at most their number. Therefore
$$
\mathbb E r(D_X)\le n/3+3s/(2\eta^2)+(2n/3)\eta^2 .
$$
Taking $\eta^2=\frac32\sqrt{s/n}$ if $s>0$ and $\eta\downarrow0$ otherwise, and adding the bound on $\mathbb E b(D_X)$, proves Claim 1. A singleton has $k=s=\tau=0$, so the same conclusion holds there.

### 2. Low entropy growth locates a dense restriction

Theorem 1.3 of Gowers, Green, Manners, and Tao gives the entropic Marton bound in groups of torsion three. The distance convention in that paper uses the sum of independent copies. For $X$ and $-X$ the distance is precisely $\tau$. Hence some subgroup $H$ has $d[X;U_H]\le K\tau/2$ for an absolute $K$, where $U_H$ is uniform on $H$ and independent. Any subgroup of $\mathbb F_3^n$ is a linear subspace.

Write $Q=X+H$ for the coset index, and $A_q=C\cap q$ for each occupied coset. Its conditional law is uniform. Since $X+U_H$ is conditionally uniform on the coset,
$$
\begin{aligned}
2d[X;U_H]
 &=2H(Q)+\ln|H|-\ln M\\
 &=\mathbb E\left[(\ln M-\ln|A_Q|)+(\ln|H|-\ln|A_Q|)\right].
\end{aligned}
$$
Both summands are nonnegative. So a coset has size loss $\ell=\ln M-\ln|A_q|$ and affine density defect $s_q=\dim(\operatorname{aff} A_q)\ln3-\ln|A_q|$ with $\ell+s_q\le K\tau=D$. The defect inequality uses $\operatorname{aff} A_q\subseteq q$. Trifference is inherited by the restriction, so apply Claim 1 to $A_q$, using $\tau_q\le s_q$. Since $\ln M=\ell-s_q+\dim(\operatorname{aff} A_q)\ln3$, bounding $\ell,s_q$ by $D$ proves Claim 2 with $L=(\ln3)(\ln3+\lambda)/\lambda$.

If $\ln M/n$ exceeds $\ln3/3$ by a fixed positive amount, Claim 2 forces $\tau/n$ to be bounded away from zero, since the two error terms divided by $n$ vanish with $D/n$. Subexponential difference-set growth implies $\tau=o(n)$ directly from the entropy support bound. For small sum-set growth, apply the same entropic Marton theorem to the pair $X,X$ instead of $X,-X$. The input distance is now $H(X+X')-\ln M\le\ln(|C+C|/M)$. The same dense-restriction argument proves the rate conclusion.

### 3. Additive energy

Suppose $E(C)/M^3\ge e^{-\delta n}$. The polynomial Balog–Szemerédi–Gowers theorem, in the form of Reiher and Schoen, gives a subset $B\subseteq C$ of size at least $(3/4)e^{-\delta n/2}M$ with
$$
|B-B|\le C_0 e^{4\delta n}|B|
$$
for an absolute constant $C_0$. This instantiates their theorem with size tolerance $1/4$ and energy parameter $e^{\delta n}$. If $\ln M/n\ge\ln3/3+\varepsilon$, choosing $\delta$ sufficiently small in terms of $\varepsilon$ gives $\ln|B|/n\ge\ln3/3+\varepsilon/2$ for large $n$. Its difference entropy growth is at most $4\delta n+\ln C_0$, contradicting Claim 2 for $B$ when $4\delta<c_{\varepsilon/2}$. This proves the energy bound for some $c'_\varepsilon>0$. Cauchy–Schwarz gives $|C-C|\ge M^4/E(C)$ and the same inequality for $|C+C|$, since counting pairs of equal sums gives the same energy. This proves the remaining claims.

## Verification

The derivation uses finite-dimensional entropy and counting and applies to the same ternary predicate as the frozen statement. I checked the cap-set step against the previous affine-density attempt, the entropy-distance definition against the published bounded-torsion Marton theorem, and the size and difference-set exponents against Reiher–Schoen. The proof is mathematical and has no Lean formalization.

The literature search included “trifferent codes additive energy”, “trifferent Freiman doubling”, and “trifferent codes Ruzsa entropy difference set”. I checked the two Bhandari–Khetan upper-bound results and the recent lower-bound preprints. I found no application of entropic Marton or a quantitative obstruction in terms of difference entropy or additive energy in these sources. The cap-set restriction itself is prior repository work, and the new step is to average it with the entropy of the actual difference law and to localize with the structural theorem.

## Dead ends

For unrestricted codes the ordinary counting proof gives at most two words in a binary box. Counting contacts from pairs gives the recent polynomial improvement. For two and three contacts, the analogous pair weight is $\binom{a}{r}2^{a-r}$ for $a$ agreeing coordinates. Expanding it as $\sum_{j\ge r}\binom aj\binom jr$ and truncating the projection sum at $n/3$ gives a lower bound of order $n^r(4/3)^n M^2$ up to an exponentially small diagonal correction at the relevant rate. For a fixed mask the corresponding pairs lie within its $r$-bounded restriction. Using the published bounded-weight estimates thus gives only the polynomial factors $n^{-1/6}$ and $n^{-1/5}$, weaker than the one-contact result. An improvement by this route requires new control of high-contact configurations. Applying the affine argument directly also stalls because $s$ can be linear in the length. The entropy theorem only produces a dense restriction when the additive entropy growth is small. Exhibiting that structure for a code near $\log_2(3/2)$, or obtaining a converse for the small-energy case, remains an open step.

## References

- Prior attempts [2026-11-28-claude-opus-5-5-literature-update.md](2026-11-28-claude-opus-5-5-literature-update.md), [2026-11-29-m7mdd77-capacity-and-finite-certificates.md](2026-11-29-m7mdd77-capacity-and-finite-certificates.md), [2026-11-30-claude-opus-5-5-small-length-table.md](2026-11-30-claude-opus-5-5-small-length-table.md), [2026-12-01-claude-opus-5-5-hypergraph-turan.md](2026-12-01-claude-opus-5-5-hypergraph-turan.md), [2026-12-02-codex-open-codes.md](2026-12-02-codex-open-codes.md), [2026-12-02-codex-scheduled.md](2026-12-02-codex-scheduled.md), and [2026-12-03-codex-scheduled.md](2026-12-03-codex-scheduled.md).
- S. Bhandari and A. Khetan, “Improved Upper Bound for the Size of a Trifferent Code.” [Published article](https://doi.org/10.1007/s00493-024-00130-2).
- S. Bhandari and A. Khetan, “Constructions and Upper Bounds for Trifferent Codes.” [2026 preprint](https://arxiv.org/html/2611.33212v1).
- C. Yuan and R. Zhu, “Improving the Trifference Lower Bound via Non-Perfect Hashing.” [2026 preprint](https://arxiv.org/abs/2611.11262v2).
- J. S. Ellenberg and D. Gijswijt, “On large subsets of finite vector spaces with no three-term arithmetic progression,” Theorem 4. [Published article](https://annals.math.princeton.edu/2017/185-1/p08).
- W. T. Gowers, B. J. Green, F. Manners, and T. Tao, “Marton's conjecture in abelian groups with bounded torsion,” Theorem 1.3. [Published article](https://doi.org/10.5802/afst.1839), [author version](https://arxiv.org/html/2404.02244).
- C. Reiher and T. Schoen, “Note on the theorem of Balog, Szemerédi, and Gowers.” [Published article](https://doi.org/10.1007/s00493-024-00092-5).
