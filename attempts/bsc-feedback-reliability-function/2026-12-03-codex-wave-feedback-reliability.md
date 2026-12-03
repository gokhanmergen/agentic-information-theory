---
problem: bsc-feedback-reliability-function
date: 2026-12-03
attempter: codex-wave-feedback-reliability
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

For the fixed binary rubber encoder, I determine the error exponent and its polynomial prefactor at every reliable fixed positive rate. Even an optimal decoder using the entire transcript cannot improve the prefactor order at the known sphere-packing tangent rates. The best normal approximation within this encoder class also has a bounded third-order term. For unrestricted feedback, an exact posterior decomposition gives a finite list-prefix converse and improves both order-one bounds in the previous small-crossover reduction.

## Approach

I tried to use exact finite optimization recursively to certify the exponent at all blocklengths. Splitting at a deterministic prefix permits a posterior comparison with smaller uniform-message suffix problems, but this goes in the converse direction only. To get two-sided control for an explicit encoder, I counted which payload prefixes can affect the transcript for each fixed noise pattern. This bounds every possible decoder, including maximum likelihood.

For an integer $r\ge2$, let $\lambda_r\in(1,2)$ solve $\lambda_r^r=\lambda_r^{r-1}+\cdots+1$, and write $b_r=\log_2\lambda_r$. Let $D(\cdot\|\cdot)$ be binary relative entropy in bits and $h$ binary entropy in bits. Use the conventional $r$-rubber rule. Each message has a predetermined infinite binary payload with no run of $r$ zeros. The receiver appends each received bit to a stack, except that upon forming a trailing run of $r$ zeros it erases the run and its preceding bit if present. The encoder sends the next payload bit when the stack is a prefix of that payload and sends zero otherwise. Denote the smallest average error within this encoder class, with arbitrary predetermined payloads and arbitrary final decoder, by $P_{\rm rub}(n,M;p,r)$.

## Claims

1. **[proved]** Fix $r\ge2$ and $0<p<1/(r+1)$. With $B_n\sim\operatorname{Bin}(n,p)$, uniformly over positive integers $M$,
   $$
   P_{\rm rub}(n,M;p,r)=
   \Pr[n-(r+1)B_n<\log_{\lambda_r} M]+O_{p,r}(n^{-1/2}).
   $$
   For fixed $0<R<b_r$ and $p<\tau=(1-R/b_r)/(r+1)$,
   $$
   P_{\rm rub}(n,\lceil2^{nR}\rceil;p,r)
      =\Theta_{p,r,R}\bigl(n^{-1/2}2^{-nD(\tau\|p)}\bigr).
   $$
   For $\tau\le p<1/2$ its exponent is zero, and for $p>\tau$ its error tends to one.
2. **[proved]** At fixed $0<p<1/(r+1)$ and $0<\epsilon<1$, the largest message count $M_{\rm rub}^*(n,\epsilon)$ attainable by this encoder class satisfies
   $$
   \log_2 M_{\rm rub}^*(n,\epsilon)=
   n b_r(1-(r+1)p)
   +(r+1)b_r\sqrt{np(1-p)}\,\Phi^{-1}(\epsilon)
   +O_{p,r,\epsilon}(1),
   $$
   where $\Phi$ is the standard normal distribution function.
3. **[proved]** Write $P^{[d]}_f(n,M)$ for optimal unrestricted feedback list error with list size at most $d$. For $1\le d<L\le M$,
   $$
   P_f^{[d]}(n+k,M)\ge
   P_f^{[L-1]}(n,M)
   \min_{L\le m\le M}\frac{P_f^{[d]}(k,m)}{1-(L-1)/m}.
   $$
   The coefficient in this comparison is optimal as a uniform posterior-to-suffix inequality for arbitrary priors over at most $M$ messages.
4. **[proved]** Let $b=b_2$, $u=(3-\sqrt5)/4$, $R_t=1-h(u)=(1-3u)b$ and take $0<R\le R_t$, $0<p<u$. Put $\alpha=R/R_t$ and $\tau=(1-R/b)/3$. Both liminf and limsup unrestricted reliability exponents are between
   $$
   D(\tau\|p)\quad\text{and}\quad
   \alpha D(u\|p)+(1-\alpha)F_3(p),
   \qquad
   F_3(p)=-\log_2\bigl(p^{1/3}(1-p)^{2/3}+p^{2/3}(1-p)^{1/3}\bigr).
   $$
   Thus after subtracting $\tau\log_2(1/p)$ and taking small-crossover limits, the order-one term lies between $-h(\tau)$ and $-\alpha h(u)$. Equality with the sphere-packing exponent for $R_t\le R<C(p)$ follows from the established adversarial Hamming branch and ordinary stochastic sphere packing.

## Details

### 1. Pathwise bounds for the rubber rule

Fix a payload and any reachable stack $w$. If it is a correct prefix, let its score $H(w)$ be its length. Otherwise apply zeros until the first correct prefix, and let $H(w)$ be the resulting length minus the number of zeros used. This terminates: from an incorrect stack a run of at most $r$ zeros removes at least one bit of the existing stack, and appending to an incorrect stack cannot make it a correct prefix.

Each unflipped transmission increases $H$ by one. On a flipped transmission from an incorrect stack, an extra one is appended. Applying $r$ clean zero outputs removes precisely that one and returns the original stack. Thus this flip decreases $H$ by $r$. From a correct prefix where the next payload bit is zero, a flipped one likewise causes an incorrect stack that returns to the original prefix after $r$ zeros. From a correct prefix where the next bit is one, a flipped zero either erases a terminal run immediately or starts an incorrect stack. If the original stack has $j<r$ terminal zeros preceded by a one, the flip and the next $r-j-1$ zero outputs remove the original $j$ zeros and their preceding one. The score again decreases by $r$. If the original stack consists entirely of those $j$ zeros, the removal is truncated at the empty stack and the score decreases by $r-1$ instead. These cases cover the empty stack too.

With $S_t=t-(r+1)B_t$ for the noise weight in the first $t$ uses and $H_t$ the actual score, the increment inequalities give
$$
 S_t\le H_t\le S_t-\min_{0\le j\le t}S_j.
$$
The upper walk increases by one on a clean bit and updates by $h\mapsto\max(0,h-r)$ on an error, dominating the actual score. The lower walk starts at zero and receives no boundary correction. Whenever a new payload bit is sent, its index is $H_t+1$. Hence for a fixed noise sequence all $n$ outputs depend only on the first
$$
 J=1+\max_{0\le a\le t\le n}(S_t-S_a)
$$
payload bits. To see this even when different messages have different correct-prefix times, induct on the outputs: given equal stacks and equal payload prefixes through $J$, an incorrect stack of length below $J$ can be recognized using those bits, and a stack of length $\ge J$ cannot be a correct prefix at a time when the encoder would send another bit. Thus all messages with the same first $J$ bits have identical transcripts.

Let $N_r(j)$ count legal payload prefixes of length $j$. Its positive linear recurrence for $j\ge r$ is $N_r(j)=\sum_{i=1}^r N_r(j-i)$, by separating according to the first one. Hence there are $0<c_r\le C_r$ with $c_r\lambda_r^j\le N_r(j)\le C_r\lambda_r^j$ for all $j\ge0$, by induction from the first $r$ values. The success probability over the uniform message, conditional on a particular noise sequence, is therefore at most
$$
 \min(1,C_r\lambda_r^J/M).
$$
This bound allows even a decoder told which noise sequence occurred.

For achievability take the shortest length $l$ with $N_r(l)\ge M$, select any $M$ legal words, and append ones indefinitely. Then $l=\log_{\lambda_r}M+O_r(1)$. If $S_n\ge l$, then $H_n\ge l$. Any correction from the current stack to a correct prefix only removes suffix bits that were originally present, interspersed with temporary zeros. Incorrect stacks stay incorrect while zeros are appended, so the resulting prefix of length at least $l$ is already present in the current stack. Consequently the decoder that reads the first $l$ stack bits succeeds and has error at most $\Pr[S_n<l]$.

### 2. Binomial concentration and the sharp prefactor

Conditional on $B_n=k$, the flips are a uniform $k$-subset. Fix $q_0<1/(r+1)$ and consider $k/n\le q_0$. A prefix of length $j$ with $S_j<-B$, $B\ge0$, has $j>B/r$ and flip fraction above $1/(r+1)$. Hoeffding's inequality for sampling without replacement bounds its probability by $e^{-2j(1/(r+1)-q_0)^2}$. Summing over prefix lengths and repeating for the reversed noise sequence gives absolute-in-$n,k$ constants $c,C>0$ depending on $q_0,r$ such that
$$
 \Pr[\min_t S_t<-B\text{ or }\max_t S_t>S_n+B\mid B_n=k]\le C e^{-c B}.
$$
In the complementary event $J\le 1+S_n+2B$. For $a=\log_{\lambda_r} M$ and $j=a-S_n>0$, take $B=j/4$. Conditional success at that weight is at most
$$
 C e^{-c j/4}+C_r\lambda_r^{1-j/2}. \tag{1}
$$

At fixed $p<1/(r+1)$ choose $q_0$ strictly between $p$ and $1/(r+1)$. The binomial mass for $k/n>q_0$ is exponentially small. Summing (1) over all $k$ with $S_n<a$ loses at most $O_{p,r}(n^{-1/2})$, since $j$ increases in steps of $r+1$ and the largest binomial atom is $O_p(n^{-1/2})$. The achievability bound with $l=a+O_r(1)$ differs from $\Pr[S_n<a]$ by the same order. This proves the uniform approximation and, by Berry–Esseen and inversion of the cdf at fixed $\epsilon$, Claim 2. The integer rounding of $M$ changes its logarithm by a bounded amount.

For $M=\lceil2^{nR}\rceil$ and $p<\tau$, select $k=\lceil n\tau\rceil+D_0$ with a fixed integer $D_0$ sufficiently large that the bound in (1) is below $1/2$. One can take $q_0$ strictly larger than $\tau$ and still below $1/(r+1)$. Stirling's bounds for this one binomial atom give a lower bound of order $n^{-1/2}2^{-nD(\tau\|p)}$. The stack decoder's binomial upper tail at $n\tau+O(1)$ has the same order, since the ratio of successive atoms is bounded uniformly below one from that threshold onward. At $p=\tau$ the normal approximation gives error tending to $1/2$. For $p>\tau$, Chernoff bounds on each prefix and a union bound give, with probability tending to one, $S_t=(1-(r+1)p)t+o(n)$ uniformly for $0\le t\le n$. The maximum drawup is at most $n(1-(r+1)p)_++o(n)$, strictly below $\log_{\lambda_r} M$ by a linear margin. The conditional transcript count then gives success tending to zero. This also applies when $p\ge1/(r+1)$.

### 3. Posterior decomposition for unrestricted feedback

For any prefix let $\pi_1\ge\cdots\ge\pi_M$ be the ordered message probabilities and put $\pi_{M+1}=0$. Their vector is the mixture of the uniform laws on the first $m$ labels with weights $w_m=m(\pi_m-\pi_{m+1})$. For a fixed suffix policy and decoder the error is linear in the prior. On each uniform component its error is at least $P_f^{[d]}(k,m)$ by restricting to that label set, including when $m\le d$ where this bound is zero. The prefix list error conditional on the past is
$$
 1-\sum_{j<L}\pi_j=\sum_{m\ge L}w_m(1-(L-1)/m).
$$
This proves the claimed factor for each prior and suffix. A uniform subset of a minimizing size and its optimal suffix attain that coefficient, so the inequality on priors is sharp. Average over prefixes and take the infimum over complete codes to get Claim 3. The $L=2,d=1$ case includes the earlier two-message comparison. In that case the pair argument in the earlier attempt proves the minimum occurs at $m=2$.

### 4. A small-crossover sandwich

For the $n$-step prefix, fix a type of noise weight $t$. For every message, its $\binom nt$ possible noise patterns of that weight give distinct output words, by strict causality. At most $2^n L'$ message/output pairs can be decoded correctly by a list decoder of size $L'$. Thus the conditional list error at that weight is at least $(1-2^nL'/(M\binom nt))_+$. This gives the sphere-packing upper bound on the exponent of fixed-list feedback decoding: take a type just above $h^{-1}(1-R')$ for prefix rate $R'$, use the binomial type probability, and move the type toward $h^{-1}(1-R')$. The argument uses only the same BSC feedback law as the frozen statement.

Take $L=3,d=1$ in the suffix comparison. Since the optimum error is nondecreasing in the uniform message count by expurgation, its prefactor is at least $P_f^{[1]}(k,3)$. Use the asymptotic three-message exponent $\lim_{k\to\infty}-k^{-1}\log_2 P_f^{[1]}(k,3)=F_3(p)$ reported by Burnashev. The one-half finite prefactor in the author version has a two-use counterexample, documented in [the follow-up](2026-12-03-codex-attack-feedback-bsc.md). The present argument only needs the exponent because the suffix length grows proportionally to the block length. Take prefix fraction $\alpha$ and prefix rate tending to $R_t$ by rounding its length. The type argument with list size two gives the asserted upper bound for limsup and therefore for liminf. At $\alpha=1$ use sphere packing with list size one directly. The 2-rubber result gives the lower bound $D(\tau\|p)$, since $\tau\ge u>p$. As $p\downarrow0$, $D(v\|p)=v\log_2(1/p)-h(v)+o(1)$ at fixed $v$ and $F_3(p)=\frac13\log_2(1/p)+o(1)$. Use $\alpha u+(1-\alpha)/3=\tau$ to obtain the order-one bounds.

For $R_t\le R<C(p)$ set $v=h^{-1}(1-R)\in(p,u]$. The adversarial feedback result of Zigangirov gives for every fixed $v'\in(p,v)$ and every rate below $1-h(v')$ codes correcting $\lfloor nv'\rfloor$ substitutions at all sufficiently large lengths. Use rate strictly between $R$ and $1-h(v')$ and restrict to the target message count. The binomial tail has exponent $D(v'\|p)$, and sending $v'\uparrow v$ matches sphere packing. This is a consequence of the established Hamming branch rather than a claim of a new coding theorem. Wu–Wagner give an explicit practical rubber construction at the tangent points, including $R_t$.

## Verification

The stack updates are nearest-neighbor operations on finite binary strings and the proof includes the special deletion at the root. I checked the sign of the normal approximation by observing that increasing $\log M$ increases $\Pr[S_n<\log_{\lambda_r}M]$. The error probability in the frozen definition is average error, and its supremum over eventually achievable exponents equals the liminf used here. Computability in the remaining low-rate region is open.


The following exhaustive check passed 843,776 transmissions. It tests the score bounds and equality of transcripts within the indicated prefix classes for every eight-bit noise pattern and every legal eight-bit payload prefix, for $r=2,3,4$. The bounds for arbitrary blocklength follow from the proof.

```python
from itertools import product

def push(stack, bit, r):
    stack += bit
    return stack[:-r-1] if stack.endswith("0" * r) else stack

def score(stack, payload, r):
    clean = 0
    while not payload.startswith(stack):
        stack = push(stack, "0", r)
        clean += 1
    return len(stack) - clean

checks = 0
n = 8
for r in (2, 3, 4):
    payloads = [p + "1" * (n + 1)
                for p in map("".join, product("01", repeat=n))
                if "0" * r not in p]
    for noise in product((0, 1), repeat=n):
        transcripts = {}
        for payload in payloads:
            y, stack = "", ""
            walk = floor = drawup = 0
            for bit in noise:
                send = int(payload[len(stack)]) if payload.startswith(stack) else 0
                received = str(send ^ bit)
                stack = push(stack, received, r)
                walk += 1 if bit == 0 else -r
                floor = min(floor, walk)
                drawup = max(drawup, walk - floor)
                assert walk <= score(stack, payload, r) <= walk - floor
                y += received
                checks += 1
            prefix = payload[:1 + drawup]
            assert transcripts.setdefault(prefix, y) == y
print(checks)
```

## Dead ends

The posterior comparison produces upper bounds on the unrestricted exponent by restricting a code's suffix. Repeating it requires growing the intermediate list size. It gives no way to turn a good finite feedback code into an equally good code at every larger blocklength. The exact rubber-code analysis supplies such a limit only for the stated encoder class. Also, in the low-rate linear adversarial branch, the binomial lower bound need not equal the straight-line converse. Their different order-one terms leave the original fixed-noise question open.

## Novelty check

I read both prior attempts, `2026-12-02-codex-cat-reliability.md` and `2026-12-02-codex-open-entropy.md`. I checked Wu–Wagner, Section V and in particular Theorem 17 and Remark 18, which give the matching exponent at tangent rates and an upper bound of order $n^{-1/2}$ on the prefactor there. The converse for every final decoder and every fixed rubber payload set, the prefactor lower bound, and the bounded-order converse for the normal approximation extend that analysis. I checked Nakiboğlu–Zheng's error-erasure straight-line method and Burnashev's three-message result. The tangent-line converse has antecedents. The optimal coefficient for the finite arbitrary-prior list-suffix comparison and the explicit two-sided order-one low-crossover bounds sharpen the December 2 attempts. I searched “rubber feedback coding prefactor matching converse,” “optimal decoder rubber feedback coding normal approximation,” and “feedback list prefix suffix uniform posterior straight-line bound.”

## References

- K. Wu and A. B. Wagner, “A practical coding scheme for the BSC with feedback,” *Proc. IEEE ISIT*, 2021. [Published record](https://doi.org/10.1109/ISIT45174.2021.9517921), [author text](https://arxiv.org/abs/2102.02358).
- K. Sh. Zigangirov, [On the number of correctable errors for transmission over a binary symmetrical channel with feedback](https://www.mathnet.ru/eng/ppi1683), *Probl. Inf. Transm.*, 1976.
- C. Deppe, V. Lebedev, and G. Maringer, [How to apply the rubber method for channels with feedback](https://arxiv.org/abs/2007.10265), Theorem 3 and Section III.
- M. V. Burnashev, [On the reliability function for a BSC with noiseless feedback at zero rate](https://www.mathnet.ru/eng/ppi2371), *Probl. Inf. Transm.*, 2022, Theorem 1.
- B. Nakiboğlu and L. Zheng, [Errors-and-erasures decoding for block codes with feedback](https://arxiv.org/abs/0903.4386), *IEEE Trans. Inf. Theory*, 2012.
- W. Hoeffding, [Probability inequalities for sums of bounded random variables](https://doi.org/10.1080/01621459.1963.10500830), *J. Amer. Statist. Assoc.*, 1963, Section 6.
