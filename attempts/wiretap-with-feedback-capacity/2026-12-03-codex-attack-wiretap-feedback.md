---
problem: wiretap-with-feedback-capacity
date: 2026-12-03
attempter: codex-attack-wiretap-feedback
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

The general feedback secrecy capacity has an exact regularization over
finite causal strategy alphabets, also valid under strong secrecy. For
independent equal-crossover binary symmetric outputs, the optimized
Ahlswede–Cai lower bound reduces to one scalar crossing and is unchanged
when applied to arbitrarily long nonadaptive product blocks. A separate
converse shows that a published blockwise construction cannot attain
the Ahlswede–Cai upper bound on these channels. This does not decide
the upper bound for arbitrary causal strategies.

## Approach

I checked whether the more-capable result of Dai, Han Vinck, Luo and
Ma (2015) supplies an existing solution for some exact frozen
instances. Their equal-marginal binary case exposes a distinction
between the conditional entropy of an i.i.d. channel output and the
conditional entropy after a public reliability codebook is fixed.
I then bounded this substitution directly, computed the optimized
Ahlswede–Cai lower expression, and isolated the remaining unrestricted
problem as the regularization of an ordinary wiretap functional on
causal strategies.

## Claims

1. **[proved]** For each \(n\ge1\), let \(\mathcal T_n\) be the finite
   set of deterministic length-\(n\) causal encoder strategies and let
   \(W^{[n]}\) be the induced ordinary wiretap channel
   \(T\mapsto (Y^n,Z^n)\). With
   \[
     A_n=\max_{V-T-(Y^n,Z^n)} [I(V;Y^n)-I(V;Z^n)],
   \]
   the weak- and strong-secrecy capacities of the feedback channel
   both equal \(\sup_n A_n/n=\lim_n A_n/n\).
   On rational channels this gives uniform lower semicomputability.
2. **[proved]** Let \(Y=X\oplus B\), \(Z=X\oplus E\), where \(B,E\)
   are independent \(\operatorname{Bern}(p)\), \(0<p<1/2\).
   Put \(d=2p(1-p)\), \(a=p^2/(1-d)\) and
   \(x\star y=x+y-2xy\). The optimized Ahlswede–Cai lower bound is
   \[
      L(p)=\max_{0\le s\le1/2}
            \min\{1-h(p\star s),\
              h(d)+d+(1-d)h(a\star s)-h(p\star s)\}.
   \]
   The two terms have a unique crossing if \(1-h(p)>h(p)\),
   and the maximum is at \(s=0\) otherwise. Applying the same
   lower-bound theorem to \(n\)-letter nonadaptive product
   superchannels gives exactly \(n L(p)\) at every \(n\).
3. **[proved]** On these binary channels, a blockwise scheme using a
   publicly fixed reliability codebook in each block, whose complete
   codeword is decoded with vanishing average error from that block
   alone, has equivocation rate at most \(h(p)\). This includes the
   ciphertext code and balanced coloring step in Dai et al.,
   Appendix II-A. At \(p=1/32\), the published claimed achievable
   equivocation \(h(d)\) is strictly above this restricted converse.
   The exact optimized lower bound and universal upper bound obey
   \[
     0.305919<L(1/32)<0.305922,\qquad
     0.32961<h(d)<0.32962,
   \]
   while the restricted ceiling \(h(p)\) lies between \(0.20062\) and
   \(0.20063\). These claims leave unrestricted feedback open.

## Details

### Strategy channels and secrecy criteria

A letter of \(\mathcal T_n\) is a list of maps
\(t_i:\mathcal Y^{i-1}\to\mathcal X\). Its conditional output law is
exactly the product of \(W(y_i,z_i\mid t_i(y^{i-1}))\) over time,
as in the frozen probability mass function. A code with message
\(M\) and independent private randomness \(R\) chooses a random
letter of \(\mathcal T_n\) as a function of \((M,R)\).
Take \(V=M\). Reliability and weak secrecy yield
\[
 A_n\ge (1-\epsilon)\log_2 M-1-n\epsilon
\]
for the code's block error and normalized leakage at most
\(\epsilon\). Thus every achievable rate is bounded by
\(\sup_n A_n/n\).

Conversely fix \(n\) and use the ordinary strong-secrecy coding theorem
on the finite memoryless wiretap channel \(W^{[n]}\). Its secrecy
capacity is \(A_n\). The sender selects each strategy as its
super-symbol, starts it with a fresh feedback history and then
supplies Bob's feedback at the appropriate positions in that
block. This implements the product channel exactly. The stochastic
outer encoder can be represented by a finite private seed independent
of its message, for example by independently choosing one strategy
word according to the stochastic encoder for each message and using
the entry associated with the actual message. Bounded fixed padding
and strict rate slack achieve the all-sufficiently-large convention.
For exact floor sizes, let \(Q_Z\) denote the output law of an
original code with a uniform message. A uniform random subset of a
prescribed smaller size has the same expected average error and
the same expected mean \(D(P_{Z|M}\|Q_Z)\) as the original code.
The actual mutual information within the subset is bounded by
this mean. Choosing a subset with error plus leakage at most
their original sum preserves both limits. The padding's outputs
are independent of the past.

Independent choices of \((V,T)\) in two consecutive strategy blocks
give \(A_{n+m}\ge A_n+A_m\), so Fekete's lemma gives the limit.
For each \(n\) the standard support argument bounds
\(|\mathcal V|\) by \(|\mathcal T_n|+1\): keep the marginal
\(P_T\) and one scalar average of \(H(Y^n|V)-H(Z^n|V)\).
The alphabet and all transition probabilities are effective for
rational \(W\). Enumerating rational priors and evaluating finite
entropies with certified intervals therefore gives strict lower
capacity tests. This regularization leaves upper approximation and
the proposed universal single-letter equality unresolved.

### Optimizing and tensorizing the lower bound

Ahlswede and Cai's Theorem 1 gives the lower expression
\[
  \max_{V-X-(Y,Z)}
    \min\{I(V;Y),\
       [I(V;Y)-I(V;Z)]_++H(Y|V,Z)\}.
\]
For the two equal-marginal BSCs the difference is zero.
Condition on \(V=v\) and write \(s_v=P(X=1\mid v)\).
The difference \(D=Y\oplus Z\) is independent of \(X\) and
has law \(\operatorname{Bern}(d)\). Conditional on \(D=1\),
\(Y\) is fair. Conditional on \(D=0\), \(Y\) is the output
of \(\mathrm{BSC}(a)\) applied to the input. Consequently
\[
 H(Y,Z|V=v)=h(d)+d+(1-d)h(a\star s_v),\qquad
 H(Z|V=v)=H(Y|V=v)=h(p\star s_v).
\]

Define \(t=(p-a)/(1-2a)\), which belongs to \((0,1/2)\)
and gives \(p=a\star t\).
For \(u\in[h(p),1]\) let
\(G^{-1}(u)\) be the inverse of
\(G(w)=h(t\star h^{-1}(w))\) on \(w\in[h(a),1]\),
where the binary entropy inverse lies in \([0,1/2]\).
Mrs. Gerber's lemma makes \(G\) convex, and it is strictly
increasing. Hence \(G^{-1}\) is concave and
\[
   J(u)=h(d)+d+(1-d)G^{-1}(u)-u
\]
is concave. With \(u=H(Y|V)\), Jensen's inequality
gives \(H(Y|V,Z)\le J(u)\), while \(I(V;Y)\le1-u\).
Both bounds are equalities by taking \(V\) fair with
conditional input biases \(s\) and \(1-s\).
This proves the scalar formula.

Conditional entropy \(H(Y|Z)\) is concave in the input
bias and symmetric around \(1/2\), so the second term
in the minimum is nondecreasing for \(s\in[0,1/2]\).
It is strictly increasing here: for each \(z\), the law of
\(Y\) given \(Z=z\) depends injectively on \(s\),
using full support of the BSC and the channel
\(Y-X-Z\). Strict concavity follows by mixing the
conditional laws. Since \(1-h(p\star s)\) is strictly
decreasing, the endpoint values give the stated crossing.

Now allow an arbitrary auxiliary and correlated input
\(X^n\) to the nonadaptive product channel. The Bob and Eve
marginal block channels are identical, so again the
positive-part difference is zero. Put
\(u=H(Y^n|V)/n\). By the chain rule and conditioning,
\[
 H(Y^n|V,Z^n)\le\sum_{i=1}^n H(Y_i|V,Y^{i-1},Z_i)
    \le n J(u),
\]
where the scalar conditional bound applies to the auxiliary
\((V,Y^{i-1})\) at time \(i\), and concavity of \(J\) gives
the last inequality. Also \(I(V;Y^n)\le n(1-u)\).
Independent uses of the scalar optimizing law attain both
bounds per use. This proves tensorization for the stated
lower expression. When within-block feedback is allowed,
the equal-marginal block-channel identity used here can fail,
so this is not an upper bound on the strategy regularization.

### A converse for public blockwise reliability codes

For an arbitrary feedback code of total length \(N\) on the
equal-crossover channel,
\[
 H(Y^N|Z^N)\le H(X^N|Z^N)+Nh(p).
\]
Indeed conditioning on \((X^N,Z^N)\) identifies \(E^N\),
and translating \(Y^N\) gives \(B^N\). Then
\(H(B^N|X^N,Z^N)\le H(B^N|E^N)=Nh(p)\), including
when \(X^N\) depends on past Bob noise.

Suppose the transmitter chooses the word of each block \(j\)
before that block begins, using a public reliability codebook
with \(M_j\) words and index \(C_j\). Let \(\epsilon_j\)
be the probability of incorrectly decoding \(C_j\) from
that block of Bob's output using the public decoder alone.
Eve's conditional channel given the chosen word is
identical to Bob's for this block. Thus applying that
same decoder to \(Z_j\) gives error \(\epsilon_j\), and
\[
 H(X^N|Z^N)\le \sum_j H(C_j|Z_j)
       \le\sum_j[h(\epsilon_j)+\epsilon_j\log_2 M_j].
\]
These arguments do not require the successive ciphertext
indices to be independent. A further extension allows
codebook choices indexed by a variable \(S_j\) known to
the decoder before the block: condition on \(S_j\) in the
same proof and add \(H(S_1,\ldots,S_B)\) to the right
side, where \(B\) is the number of blocks. The ceiling
persists if this extra charge and the Fano terms are \(o(N)\).
For reliable payload delivery,
\(H(M|Z^N)\le H(Y^N|Z^N)+H(M|Y^N)\),
which bounds equivocation per symbol even if the payload
is larger than the secret part.

In Dai et al.'s Appendix II-A the channel input of every
block is selected from a single fixed ordinary reliability
codebook by XORing the data component with a feedback key.
For uniform messages the ciphertext index is uniform,
and the joint-typicality decoder recovers that index on
the isolated block, without needing the key until after
decoding. Thus the restricted converse applies to the
proposed construction when \(p=q\). Their Eq. (A5) lower
bounds the entropy of a coloring of \(Y_j\) conditional
on \(Z_j\) by essentially \(nH(Y|Z)\). But for the fixed
public codebook this entropy is at most
\(H(Y_j|Z_j)\le n h(p)+o(n)\).
Counting the conditional typical outputs does not establish
that they are equiprobable given the public codebook and
the observed \(Z_j\). At \(p=1/32\), \(h(d)>h(p)\) and
\(h(d)<1-h(p)\). Therefore the claimed equivocation
is incompatible with the written construction. This does
not exclude a different causal feedback code.

## Verification

The \(p=1/32\) example is certified by the following 160-bit
Arb calculation. The scalar objective's crossing is bracketed
by rational biases, and monotonicity gives the displayed
rate interval. The calculation is not a capacity evaluation.

~~~python
from flint import arb, ctx, fmpq

ctx.prec = 160
Q = lambda n, d=1: arb(fmpq(n, d))
h = lambda x: -(x*x.log() + (1-x)*(1-x).log()) / Q(2).log()
p = Q(1, 32)
d = 2*p*(1-p)
a = p*p/(1-d)
comm = lambda s: 1-h(p+(1-2*p)*s)
key = lambda s: h(d)+d+(1-d)*h(a+(1-2*a)*s)-h(p+(1-2*p)*s)
lo, hi = Q(16559, 100000), Q(16560, 100000)
assert comm(lo) > key(lo) and comm(hi) < key(hi)
assert key(lo) > Q(305919, 1000000)
assert key(hi) < Q(305922, 1000000)
assert Q(32961, 100000) < h(d) < Q(32962, 100000)
assert Q(20062, 100000) < h(p) < Q(20063, 100000)
assert h(d) < 1-h(p)
~~~

I read the published Ahlswede–Cai Theorem 1, the original
upper bound, the published Dai et al. Theorems 1–3 and
Appendix II-A, and Bloch–Laneman's discrete memoryless
specialization of Corollary 2. The strategy law matches
the product in the frozen definition. None of the
claims is an unconditional Lean resolution.

## Dead ends

A direct attempt to identify the general capacity with
the scalar expression fails when feedback makes the
block marginal channels unequal. The same channel noise
marginals at every time do not imply equality of
\(I(V;Y^n)\) and \(I(V;Z^n)\) when future inputs use Bob's
past outputs. The public-codebook converse also loses
force when prior Bob outputs specify a high-entropy
codebook or when inputs adapt inside a block.
Numerical two-slot tests were used only to look for
directions and are not evidence of an upper bound.

## References and novelty check

- [2026-12-02-codex-open-quantum.md](2026-12-02-codex-open-quantum.md),
  the block feedback key scheme on additive channels.
- R. Ahlswede and N. Cai, “Transmission, identification and common
  randomness capacities for wire-tap channels with secure feedback
  from the decoder,” LNCS 4123, 258–275, 2006. [Published chapter](https://www.math.uni-bielefeld.de/ahlswede/homepage/public/199.pdf)
- B. Dai, A. J. H. Vinck, Y. Luo and Z. Ma, “Capacity-equivocation
  region of a special case of wiretap channel with noiseless
  feedback,” *J. Commun. Netw.*, 17(1), 21–28, 2015.
  [Published paper](https://www.uni-due.de/imperia/md/content/dc/bin_dai_wiretap_feedback.pdf)
- M. R. Bloch and J. N. Laneman, “Strong secrecy from channel
  resolvability,” *IEEE Trans. Inf. Theory*, 59(12), 8077–8098, 2013.
  [Author version](https://arxiv.org/abs/1105.5419)
- A. D. Wyner and J. Ziv, “A theorem on the entropy of certain
  binary sequences and applications: Part I,” *IEEE Trans. Inf.
  Theory*, 19(6), 769–772, 1973.
  [Publication record](https://cris.technion.ac.il/en/publications/a-theorem-on-the-entropy-of-certain-binary-sequences-and-applicat/)

Searches included “equal crossover independent BSC wiretap
noiseless feedback”, “Ahlswede Cai lower bound binary symmetric
conditional entropy”, and “wiretap feedback finite block Shannon
strategies strong secrecy regularization.” The first claim is a
strategy-channel reformulation using standard coding theorems.
I did not find the scalar tensorization result or the public
codebook obstruction in the primary sources examined.
