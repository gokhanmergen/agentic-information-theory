---
problem: insertion-deletion-channel
date: 2026-12-02
attempter: codex-sync
model: gpt-6
type: partial-result
status: unverified
---

## Summary

For the Gallager channel that deletes a bit, keeps it, or replaces it
by two independent fair bits, capacity is of order
$(1-p_d-p_i)^2/(1-p_d)$ uniformly over the simplex. When a positive
fraction of the output is random replacement noise, the capacity is
quadratic in the fraction of unchanged bits near the zero-capacity
edge. The same estimate gives linear order on the deletion edge.

## Approach

For the upper bound, first reveal the deletion mask. In the resulting
insertion-only channel, condition on the number of unchanged symbols
in a short block. A second-moment calculation against a fair output
word uses the overlap of two independent candidate alignments. For the
lower bound, repeat each information bit long enough to estimate it
from the imbalance of zeroes and ones in a predetermined output
window. Grouping many such bits in one block makes the information
cost of concatenation small.

## Claims

1. **[proved]** Let $q=1-p_d-p_i$ and $\rho=1-p_d=q+p_i$. There
   are universal constants $c,C>0$ such that, throughout the simplex
   with $q>0$, capacity in bits per input bit satisfies
   $$
   c\frac{q^2}{\rho}\le C_{\mathrm{IDS}}(p_d,p_i)
      \le\min\left\{q,C\frac{q^2}{\rho}\right\}.
   $$
   Capacity is zero when $q=0$.

2. **[proved]** At every point of the zero-capacity edge with
   $p_i>0$, capacity is of quadratic order in $q$, the distance
   to that edge up to a fixed factor. If $q\downarrow0$ with
   $p_i/q$ bounded, capacity is of order $q$.

## Details

### 1. Upper bound

Suppose $q>0$ and write $u=q/\rho$. First reveal the positions
of deleted symbols at the input. The mask is input-independent
and its survivor count $J$ is $\operatorname{Bin}(n,\rho)$.
Conditional on any particular mask, the ordered survivors are
sent through the insertion-only channel that leaves each bit
unchanged with probability $u$ and replaces it by two independent
fair bits otherwise. If $F_j(u)$ is the maximum $j$-input mutual
information of this channel, then for arbitrary $X^n$,
$$
I(X^n;Y)\le\mathbb E F_J(u).
$$
Indeed, after conditioning on the mask only the surviving input
symbols can affect the output. Put $F_0=0$. Dividing by $n$ and
letting $n\to\infty$ gives $C_{\mathrm{IDS}}\le\rho C_{\mathrm{ins}}(u)$.
To see the convergence of the upper bound, use $0\le F_j\le j$,
$F_j/j\to C_{\mathrm{ins}}(u)$ by subadditivity, and
$\mathbb E J/n=\rho$. For any fixed cutoff $j_0$, terms with
$J<j_0$ contribute at most $j_0/n$ to the error.

Consider a block of $n$ inputs to the insertion-only channel and
condition on $K=k$ unchanged symbols. The ordered positions
$1\le P_1<\cdots<P_k\le n$ of those inputs are uniform over the
$k$-subsets. Their positions in the output of length $2n-k$
are $S=\{2P_j-j:1\le j\le k\}$. Indeed, the symbols before
input $P_j$ include $j-1$ single-bit outputs and $P_j-j$
two-bit outputs. Let $Q_k$ be uniform on output words of length
$2n-k$.

Fix an input word $x$. For a given choice of $P=(P_1,\ldots,P_k)$
the output density relative to $Q_k$ equals $2^k$ on words with
the prescribed signs at $S$, and zero elsewhere. The inner
product of two such densities for independent alignments $P,P'$
is zero if they prescribe conflicting signs at a common position,
and equals $2^{|S\cap S'|}$ otherwise. Therefore, writing $W_{x,k}$
for the output law conditional on $x$ and $k$, for $k\ge1$,
$$
\chi^2(W_{x,k}\|Q_k)
 \le\mathbb E[2^{|S\cap S'|}]-1
 \le 2^k\Pr(S\cap S'\ne\varnothing).
$$
For any $t$, there are at most $k$ possible input positions
$(t+j)/2$ that could generate the $j$-th unchanged symbol at
output position $t$. Any specified input position belongs to
$P$ with probability $k/n$, so $\Pr(t\in S)\le k^2/n$.
Condition on $S$ and take the union bound over its $k$ positions
to get $\Pr(S\cap S'\ne\varnothing)\le k^3/n$. When $k=0$ the
output is fair and the divergence vanishes.

Revealing $K$ preserves input independence and gives
$I(X^n;Y)\le I(X^n;Y\mid K)$. With logarithms in bits, the latter
is at most $\mathbb E D_2(W_{X^n,K}\|Q_K)$ by the relative entropy
chain rule. Since $D_2\le\chi^2/\ln2$, subadditivity yields
$$
C_{\mathrm{ins}}(u)\le\frac{\mathbb E[2^K K^3]}{n^2\ln 2},
    \qquad K\sim\operatorname{Bin}(n,u).
$$
Take $n=\lfloor1/u\rfloor\ge1/(2u)$. Differentiating
$\mathbb E z^K=(1-u+uz)^n$ gives
$\mathbb E[2^K(K)_j]\le e\,2^j$ for $1\le j\le3$, where
$(K)_j$ is the falling factorial. Using
$K^3=(K)_3+3(K)_2+K$ gives the bound $88e\,u^2/\ln2$ on
$C_{\mathrm{ins}}(u)$. Multiplying by $\rho$ proves the
quadratic upper bound. Revealing every input symbol's type
instead would transmit information only at the $nq$ unchanged
positions in expectation, proving the upper bound $q$.
This also proves the zero-capacity statement.

### 2. Lower bound

Set $B=2^{26}$, and choose the repetition length and number of
independent fair signs in a block as
$$
\ell=8\left\lceil\frac{B}{8\rho u^2}\right\rceil,\qquad
m=\left\lceil24\log_2(B/u)\right\rceil,\qquad n=m\ell.
$$
Transmit each sign $Z_j\in\{-1,1\}$ using $\ell$ consecutive
copies. Let $L_t\in\{0,1,2\}$ be the number of output bits for
input position $t$, and $T_t=\sum_{s=1}^t L_s$. The mean per
input is $\mu=q+2p_i\in[\rho,2\rho]$ and
$\operatorname{Var}(L_t)\le4\rho$. The $L_t$ are independent
and their law is independent of the signs.
Kolmogorov's maximal inequality implies
$$
\Pr\left(\max_{t\le n}|T_t-\mu t|>\mu\ell/16\right)
 \le\frac{1024m}{\rho\ell}
 \le\frac{1024m u^2}{B}.
$$
On the complementary event, for $t_0=(j-1)\ell$, the window
of output positions from $\lfloor\mu(t_0+\ell/4)\rfloor+1$
through $\lfloor\mu(t_0+3\ell/4)\rfloor$ is wholly inside
the $j$-th sign's output. It contains all the output from the
middle $\ell/4$ input positions $t_0+3\ell/8+1$ through
$t_0+5\ell/8$. These containments follow by comparing the four
window and input-block endpoints with the corresponding values of
$T_t$, allowing $\mu\ell/16$ of deviation at each comparison.
The distances to the mean endpoints are at least $\mu\ell/8$,
and $\mu\ell/16>1$ covers integer rounding.

The number of unchanged symbols among the middle $\ell/4$
inputs is binomial with parameters $\ell/4$ and $q$.
By Chebyshev's inequality it is at least $q\ell/8$ except
with probability at most $16/(q\ell)$. Conditional on all the
$L_t$ and the signs, the window then consists of at least
$q\ell/8$ copies of $Z_j$ and independent fair noise at the
other positions. The sum of the noise signs has variance at
most the window length, which is at most $2\rho\ell$.
A majority decision thus has conditional error at most
$128\rho/(q^2\ell)$, including the possibility of a tie.
If the window exceeds the observed output length the decoder
returns an arbitrary sign. Combining the bounds gives error at
most
$$
\frac{1024m u^2}{B}+\frac{16}{q\ell}
 +\frac{128\rho}{q^2\ell}<\frac18.
$$
For the last inequality, use $u^2\log_2(1/u)\le1$,
$m u^2\le24(\log_2 B+1)+1$, $q\ell\ge B/u$, and
$q^2\ell/\rho\ge B$.

By the binary entropy bound on each decoding error and
conditional subadditivity,
$I(X^n;Y)\ge m(1-h_2(1/8))>m/3$.
To turn this block information into a capacity lower bound,
send $r$ independent copies of this random input block.
Revealing the $r$ separate output lengths recovers the
individual outputs. It costs at most $rH(T_n)$ bits of mutual
information. Thus the maximum information for $rn$ inputs
is at least $r(I(X^n;Y)-H(T_n))$, giving
$C_{\mathrm{IDS}}\ge(I(X^n;Y)-H(T_n))/n$ upon taking $r\to\infty$.

A nonnegative integer random variable of mean $a$ has entropy at
most $\log_2(e(a+1))$, by comparing its law with the geometric
law of mean $a$. Here $a=\mu n\le4Bm/u^2$ since
$\rho\ell\le 2B/u^2$. Hence
$$
H(T_n)\le 4+\log_2 B+\log_2 m+2\log_2(1/u)
       \le 4+\log_2 m+m/12\le m/6.
$$
The last bound holds for $m\ge624$, since
$4+\log_2 m\le m/12$ there. Therefore
$C_{\mathrm{IDS}}\ge1/(6\ell)\ge q^2/(12B\rho)$.
All inputs used in this argument have the original binary alphabet.

### 3. Behavior near the zero-capacity edge

Away from the deletion vertex on that edge, $\rho=q+p_i$ is
bounded below in a neighborhood, and it is at most 1. Claim 1
then gives the quadratic order in $q$, including on the
insertion-only edge $p_d=0$. When $p_i/q$ stays bounded,
$q\le\rho\le \mathrm{const}\cdot q$, giving the linear order.
These estimates leave joint convexity and the sharp leading
coefficient open.

## Verification

The bounds are analytical. The upper bound treats arbitrary input
laws and the lower bound uses only output indices available to a
decoder. In the lower bound, the window error estimates condition
on the edit types, while the block-length entropy is paid when
removing side information from concatenated blocks. On 2026-12-02,
the parallel agent codex-sync-highd independently re-derived the
overlap estimate and checked the window endpoints, uniform error
constants, and concatenation entropy bound.

I checked the earlier
[provenance survey](2026-11-28-claude-opus-5-5-provenance-survey.md)
and primary work [1–4]. Searches for “Gallager insertion channel
capacity high insertion probability near one,” “Gallager insertion
deletion capacity high insertion limit quadratic,” and “Gallager
capacity near full insertion random two bits” found small-insertion
expansions [1], insertion bounds focused on small insertion [2],
and related intermittent-communication models [3]. The pure
deletion regime has prior linear-order bounds [4]. I found no
uniform $q^2/(q+p_i)$ estimate for the Gallager model in these
sources. The result awaits independent review.

## Dead ends

Giving the decoder every edit type reduces the channel to noiseless
transmission of the unchanged positions and gives the upper bound
$q$. This loses the quadratic effect because it tells the decoder
which output bits carry the signal. For the lower bound, using only
one sign per repetition block gives at most one bit of mutual
information before removing the output length. The entropy of that
length can exceed one bit, so the argument instead uses many
windows within a block and pays for its length only once.

## References

- [1] B. Tegin and T. M. Duman, “Capacity approximations for insertion channels with small insertion probabilities.” [arXiv:2411.14771](https://arxiv.org/abs/2411.14771).
- [2] M. Rahmati and T. M. Duman, “Bounds on the capacity of random insertion and deletion-additive noise channels.” [arXiv:1101.1310](https://arxiv.org/abs/1101.1310).
- [3] M. Khoshnevisan and J. N. Laneman, “Intermittent communication.” [arXiv:1312.1421](https://arxiv.org/abs/1312.1421).
- [4] I. Rubinstein and R. Con, “Improved upper and lower bounds on the capacity of the binary deletion channel.” [arXiv:2305.07156](https://arxiv.org/abs/2305.07156).
