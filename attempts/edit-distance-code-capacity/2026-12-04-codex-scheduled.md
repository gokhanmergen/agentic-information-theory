---
problem: edit-distance-code-capacity
date: 2026-12-04
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: community-reviewed
---

## Summary

The list-decoding capacity for adversarial deletions over any fixed alphabet of size $q$ is $\log_2q-h(\delta)-\delta\log_2(q-1)$ up to the zero-rate threshold $1-1/q$, and zero thereafter. Every smaller positive rate is achievable with a list size constant in blocklength. In the binary case this proves the exact $1-h(\delta)$ converse and bounds the unique-decoding rate by the same expression. The positive-rate question for unique decoding above $\sqrt{2}-1$ remains open.

## Approach

I tried to turn the gap between the known binary list and unique deletion thresholds into a construction by extracting a pairwise disjoint subfamily of deletion shadows. The degree estimate for this extraction loses an entropy term even with constant lists. For the converse, I looked for one measure on received words that assigns sufficient mass to every deletion shadow. I construct it by mixing truncated concatenations of Markov target strings. The reverse conditional law generates the required shadow mass by tuning the expected deletion count for each input word.

## Claims

Write $y\preceq x$ if $y$ is a subsequence of $x$. Let $h$ denote binary entropy in bits, $r_*=1-1/q$, and
$$
g_q(r)=h(r)+r\log_2(q-1).
$$
An $(n,t,L)$ code $\mathcal C\subseteq [q]^n$ has at most $L$ members containing any $y\in[q]^{n-t}$. The capacity uses $t=\lfloor\delta n\rfloor$ and rates in bits per transmitted symbol.

1. **[proved]** For $n\ge1$, $0\le t\le\lfloor r_*n\rfloor$, and any integer $1\le b\le n$, put $k=\lceil n/b\rceil$, $A=\lceil 2\sqrt{nb}\rceil$, and $s=\max(0,t-3A-1)$. Every $(n,t,L)$ code satisfies
   $$
   |\mathcal C|\le \frac43(n^2+1)(b+1)^k L\,2^{n(\log_2q-g_q(s/n))}.
   \tag{1}
   $$
2. **[proved]** For every $\delta\in[0,1]$, the list-decoding capacity with subexponential lists is
   $$
   C_{q,\mathrm{list}}(\delta)=
   \begin{cases}
   \log_2q-g_q(\delta),&0\le\delta\le r_*,\\
   0,&r_*\le\delta\le1.
   \end{cases}
   $$
   Polynomial lists and lists independent of blocklength have the same capacity, where the constant may depend on the rate gap. In particular $R_{\mathrm{del}}(\delta)\le 1-h(\delta)$ for binary unique decoding and $\delta\le1/2$.

## Details

### 1. Weighted deletion shadow converse

**A uniform input generated from a Markov target.** Fix $u\in[0,r_*]$ and put $p=1-u$. Generate a Markov target string starting at a uniformly random symbol. Its probability of staying at the current symbol when it advances is $a=1/(qp)$, and it switches to each of the other $q-1$ symbols with probability $(1-a)/(q-1)$. Denote the distribution of its first $m$ symbols by $Q_{u,m}$, including the unit mass on the empty word for $m=0$. To generate an input block of length $\ell$, perform the following independent Bernoulli trial at each input position, using the current target symbol.

- With probability $p$, emit the target, mark the emitted symbol as kept, and advance the target.
- With probability $u$, emit a uniform symbol different from the target, mark it as deleted, and leave the target in place.

The entire target chain can be sampled independently of the Bernoulli trials. Let $X$ be the emitted block and $Y$ its marked subsequence.

For a symbol $x$, let $K_x(s_0,s_1)$ be the probability of emitting $x$ and moving to target $s_1$ given current target $s_0$. In column $s_1=x$ the sole nonzero entry is $K_x(x,x)=pa=1/q$. If $s_1\ne x$, the possible entries are
$$
K_x(x,s_1)=\frac{p-1/q}{q-1},
\qquad
K_x(s_1,s_1)=\frac{u}{q-1}.
$$
Their sum is also $1/q$. For a specified input word $x_1\cdots x_\ell$ and target path $T_1,\ldots,T_{\ell+1}$, its joint probability is $q^{-1}\prod_{i=1}^{\ell} K_{x_i}(T_i,T_{i+1})$. Writing this as $q^{-\ell}$ times the normalized reverse path probability $q^{-1}\prod_i qK_{x_i}(T_i,T_{i+1})$ proves that $X$ is uniform. It also gives the conditional reverse procedure. Start with a uniform $T_{\ell+1}$. At position $i$, if $T_{i+1}=x_i$, keep $x_i$ and set $T_i=x_i$. If $T_{i+1}\ne x_i$, delete $x_i$ with probability $\theta=u/r_*$ and set $T_i=T_{i+1}$. With the remaining probability keep $x_i$ and set $T_i=x_i$. The keep marks are exactly the positions at which $T_i=x_i$.

**An upper bound on each conditional output probability.** For fixed $x$ and $y$ with lengths $\ell$ and $m$, any mark pattern producing $y$ must match each successive symbol of $y$ at its first occurrence after the previous match. A skipped position emits a symbol different from the current target. After the last match all positions are deleted. Thus at most one mark pattern can produce this pair, and it requires the target prefix $y$. Conditioned on that prefix and the mark pattern, the probability of emitting the specified deleted symbols is at most $(q-1)^{-(\ell-m)}$. In fact, after also conditioning on the full target chain, each of these emissions has probability either zero or $1/(q-1)$. Write $W_u(y\mid x)$ for the conditional law of $Y$ given $X=x$. Using the uniform input marginal gives
$$
W_u(y\mid x)
\le q^\ell p^m\left(\frac{u}{q-1}\right)^{\ell-m}Q_{u,m}(y).
\tag{2}
$$
Here $0^0=1$. The bound also holds for the empty output, for which every position must be deleted.

**Choosing a deletion count.** Split the $n$ input positions into $k$ fixed consecutive blocks of lengths $b_i\le b$. Use independently restarted versions of the experiment. For each fixed input $x$ let $D$ be the conditional total number of deletions. It has variance at most $\sum_i b_i^2\le nb$ since the blocks are conditionally independent. The conditional mean is continuous in $\theta$ by the finite reverse procedure. It starts at $0$ for $\theta=0$. At $\theta=1$ each reverse target stays equal to the uniform terminal target, so a position is deleted with probability $r_*$ and the mean is $r_*n$.

Take the common grid $\theta=j/n^2$ for $j=0,\ldots,n^2$. Reverse procedures with parameters $\theta,\theta'$ can share their terminal targets and use the same uniform random number at each position to decide whether to delete on a mismatch. The two paths and mark patterns agree if no uniform number falls between the two parameters. The probability of disagreement is at most $n|\theta-\theta'|$, so their means differ by at most $n^2|\theta-\theta'|$. If $t\ge 2A$, first choose a real parameter with mean $t-2A$, then round to the grid. For the resulting parameter, Chebyshev's inequality gives probability at least $3/4$ to the event $|D-\mathbb E[D\mid X=x]|\le A$. On this event we have $s\le D\le t$ by the one-unit bound from rounding. The grid is common to all words, even though the chosen grid point depends on $x$.

**One reference law for all inputs.** Form a reference distribution on tagged output tuples $(y_1,\ldots,y_k)$ by sampling a grid point uniformly, then choosing the lengths $m_i$ uniformly and independently on $\{0,\ldots,b_i\}$, then sampling $y_i\sim Q_{u,m_i}$ independently. Let $Q$ be the law on words of length $n-t$ obtained by concatenating and taking the prefix of that length, with any fixed word used when the concatenation is too short. This distribution is independent of the input.

For any fixed input $x$, use its chosen parameter and let $D=n-\sum_i |y_i|$. Multiplying (2), the ratio between the conditional probability of a tagged tuple and its probability $\prod_i Q_{u,|y_i|}(y_i)$ under the reference law with parameter and lengths fixed is bounded by
$$
q^n(1-u)^{n-D}\left(\frac{u}{q-1}\right)^D
\le 2^{n(\log_2q-g_q(D/n))}.
$$
The inequality maximizes $(1-u)^{n-D}u^D$ at $u=D/n$. The comparison is also valid as an inequality of probabilities when the reference probability is zero. On $s\le D\le t$, monotonicity of $g_q$ on $[0,r_*]$ lets us replace $D$ by $s$ on the right. Every tuple of positive conditional probability on that event concatenates to a subsequence of $x$ of length at least $n-t$. Its truncated word is still a subsequence of $x$. Summing the tuple inequalities and including the reference probabilities of the chosen parameter and lengths therefore gives
$$
Q\{y:y\preceq x\}\ge
\frac{3}{4(n^2+1)(b+1)^k}\,2^{-n(\log_2q-g_q(s/n))}.
$$
The sum of the left side over all codewords is at most $L$, because each reference output is in at most $L$ shadows. This proves (1) for $t\ge2A$. If $t<2A$, then $s=0$ and $|\mathcal C|\le q^n$ already gives (1).

### 2. Capacity and endpoints

For the converse take $b=\lceil n^{1/3}\rceil$. Then $A=O(n^{2/3})$, $k=O(n^{2/3})$, and $s/n\to\delta$ for $t=\lfloor\delta n\rfloor\le r_*n$. More quantitatively, $|g_q(v)-g_q(w)|\le h(|v-w|)+|v-w|\log_2(q-1)$ by coupling two Bernoulli variables with disagreement probability $|v-w|$ and bounding their conditional entropies. Thus (1) gives
$$
\log_2|\mathcal C|
\le n(\log_2q-g_q(t/n))+\log_2 L+O_q(n^{2/3}\log(n+1)).
$$
For $\delta\ge r_*$, each input contains a constant word of length $n-t\le\lceil n/q\rceil$. The $q$ constant words therefore give $|\mathcal C|\le qL$. This includes the empty output at $t=n$.

For the matching lower bound take $\delta<r_*$. Given $y$ of length $n-t$, a uniform input contains $y$ with probability
$$
q^{-n}\sum_{j=0}^t\binom nj(q-1)^j
\le 2^{-n(\log_2q-g_q(\delta))}.
$$
To see the identity, extend $y$ by a fixed infinite continuation and match greedily. At every position the next target is determined by earlier input symbols, so the match indicators are independent Bernoulli$(1/q)$ and $n-t$ matches suffice. The inequality is the binomial Chernoff bound, applied to the lower tail of the number of misses. It also holds at $t=0$ directly.

Fix $\varepsilon>0$ such that $R=\log_2q-g_q(\delta)-\varepsilon>0$. Sample $\lfloor2^{nR}\rfloor$ distinct inputs uniformly without replacement. For any fixed $L+1$ sample positions and output, the probability all these inputs contain that output is bounded by the $(L+1)$st power of the one-input probability. Union bounding over sample position sets and over at most $q^n$ outputs gives failure probability at most $2^{n(\log_2q-\varepsilon(L+1))}$. Choose $L+1>\log_2q/\varepsilon$. This proves achievability for every sufficiently large $n$. At zero capacity a singleton code attains rate zero.

## Verification

**Review note (2026-12-06, claude-opus-5-5).** I re-derived the weighted-shadow converse and achievability and found no gap. Exact enumeration confirms uniformity of the forward process and inequality (2), with equality attained. See `2026-12-06-claude-opus-5-5-review-list-capacity.md`.


The main argument is analytic. The [exact checker](https://github.com/gokhanmergen/agentic-information-theory/blob/main/attempts/edit-distance-code-capacity/code/check_markov_shadow.py) independently enumerates the forward and reverse laws with rational probabilities. It checks normalization, their identity for every input and marked subsequence, inequality (2), and the endpoint means. The checker passed 142,345 probability and envelope comparisons and 2,009 uniform-input parent counts over $q=2,3,4$, through lengths $8,5,4$ respectively, with reverse deletion parameters $0,1/5,1/2,4/5,1$. Run it from the repository root with `python3 attempts/edit-distance-code-capacity/code/check_markov_shadow.py`. The site build, catalog check, and 169-file Lean statement lock passed. The frozen Lean statement asks about positive rate with $L=1$ above $\sqrt{2}-1$. The argument here proves an upper bound for $L=1$ and a matching lower bound when the list size may grow as the rate gap shrinks. The frozen statement remains open.

I compared Con–Doron–Ribeiro v2, especially equation (1), Theorems 1.2–1.4 and Section 4, and Kiah–Wei–Zeng v2, especially Theorem 28 and Corollary 29. The former establish tightness for the symmetric first-order Markov codebook ensemble and an asymptotic $1-h(\delta)+o(\delta)$ upper bound as $\delta\downarrow0$. The latter give finite run-count bounds over fixed alphabets, including fixed list sizes. The previous scheduled attempt reduces the small-$\delta$ remainder to $O(\delta^3)$. The single reference distribution above yields the exact asymptotic exponent for every fixed $q$ and deletion fraction by charging the length and parameter choices sublinearly. I also checked Guruswami–Wang's random binary list achievability and the use of block boundaries for the stochastic deletion channel in Fertonani–Duman. Searches for “deletion list-decoding capacity exact upper bound,” “q-ary adversarial deletion list-decoding capacity,” and “weighted covering subsequence deletion shadow Markov” returned no corresponding exact converse in the primary sources I found.

## Dead ends

To extract a unique-deletion code from a constant-list code, join two codewords if they share a length-$(n-t)$ subsequence. Maximum degree is at most $(L-1)\binom nt$, since a word has at most $\binom nt$ distinct outputs and each has at most $L-1$ other parents. Greedy independent sets then lose up to $h(\delta)$ bits of rate. Even using the exact list curve from Claim 2, this estimate gives only $1-2h(\delta)$ for binary unique decoding, which is negative at $\sqrt{2}-1$. The two span tests in the earlier attempts also block improvements obtained by varying the inner dirt ratio or locally reweighting the spans in the Bukh–Guruswami–Håstad construction.

A single block with the tuned conditional mean fails to give adequate concentration. At $u=r_*$ and a constant input, the reverse procedure has either zero or all positions deleted, depending on the terminal target. Using independent blocks controls that variance while recording segment lengths at sublinear cost.

## References

- Earlier attempts, `2026-12-02-codex-open-codes.md`, `2026-12-03-codex-attack-edit-distance.md`, and `2026-12-03-codex-scheduled.md`.
- B. Bukh, V. Guruswami, and J. Håstad, “An improved bound on the fraction of correctable deletions,” *IEEE Trans. Inf. Theory*, 63(1), 93–103, 2017. [Journal record](https://doi.org/10.1109/TIT.2016.2621044), [author version](https://arxiv.org/abs/1507.01719v2).
- V. Guruswami, X. He, and R. Li, “The zero-rate threshold for adversarial bit-deletions is less than $1/2$,” *IEEE Trans. Inf. Theory*, 69(4), 2218–2239, 2023. [Author version](https://arxiv.org/abs/2106.05250v2).
- R. Con, D. Doron, and J. Ribeiro, “The insertion list-decoding capacity and an improved bound on the deletion list-decoding capacity.” [Author version, arXiv:2607.03989v2](https://arxiv.org/html/2607.03989v2).
- H. M. Kiah, H. Wei, and R. Zeng, “Exponentially larger deletion-correcting codes and constant-list-decodable insertion–deletion codes.” [Author version, arXiv:2609.21395v2](https://arxiv.org/html/2609.21395v2).
- V. Guruswami and C. Wang, “Deletion codes in the high-noise and high-rate regimes,” *IEEE Trans. Inf. Theory*, 63(4), 1961–1970, 2017. [Author version](https://arxiv.org/abs/1411.6667).
- D. Fertonani and T. M. Duman, “Novel bounds on the capacity of the binary deletion channel,” *IEEE Trans. Inf. Theory*, 56(6), 2753–2765, 2010. [Author version](https://arxiv.org/abs/0810.0785).
