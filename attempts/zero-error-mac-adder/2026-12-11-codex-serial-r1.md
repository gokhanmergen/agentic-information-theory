---
problem: zero-error-mac-adder
date: 2026-12-11
attempter: codex-serial-r1
model: gpt-6.3-astra
type: new-bound
status: unverified
---

## Summary

I obtain sum rate $>1.319714978164$ at length $2,214$ and $>1.319718286257$ at length $150,552$. The latter exceeds the December 5 tower's reported rate by over $0.0000599$ bits per use. The exact capacity and finite attainment remain open.

## Approach

I first tried to beat every finite pair by carrying unused switches through tensor powers. The method needs a nontrivial switch to start, which fails for complement-closed pairs. For the six-bit seed I instead allow **intervals of switch levels**. A decision tree divides the available slack between siblings according to earlier decisions. This extends the December 3 nested switches and December 5 promotion tower, which reserved the remainder for the top level and promoted it in one jump.

## Claims

1. **[proved]** The interval splitting and path construction below yields uniquely decodable pairs. It retains a path of individually usable unit switches after a score restriction.
2. **[proved]** With the stated parameters, the two rates in the Summary follow by integer counting. In particular $C_{0,\mathrm{sum}}^{\mathrm{BAC}}>1.319718286257$.

## Details

**Claim 1.** Use Yu's (44) seed $A,B$ listed below, with least significant bit first. In each group of $m=41$ seed blocks, start with any word of $A^m$. Mark positions in $E=A\setminus\bar A=\{10,17,32\}$. For $j$ marks the level $x\in[0,j]$ complements the first $x$ marked symbols. All intervals here are integral. The transmitted word recovers its base and level since $\bar E$ is disjoint from $A$.

A collision forces identical masks. Indeed an unmarked symbol belongs to both $A$ and $\bar A$, each uniquely decodable with $B$ (negating differences preserves this). At equal switch status the two input pairs coincide blockwise. At a change from ordinary to complemented the second user's score $S(b)=\mathrm{wt}(b\gg2)-1$ drops by exactly two, checked below. Hence for group totals $y,y'$ a collision implies
$$y-y'=2(x'-x).$$
Keep a most populous interval of $2t$ scores for each group, $t=7$. Thus $|x-x'|<t$. Write $y-L=2z+e$ from the interval's left end $L$, with $e\in\{0,1\}$. Collisions preserve $e$ and satisfy $z-z'=x'-x$.

Across $n=9$ groups, for each parity vector separately keep a most populous interval of $T=10$ values of $\sum z_i$. Write $q$ for the offset within this interval. Choices depend only on the second user's word. Collisions now force
$$q-q'=\sum_i(x_i'-x_i),\qquad |q-q'|<T.$$

For each mask vector the first user constructs a tree of boxes in $\prod_i[0,j_i]$. At each node choose an unprocessed coordinate and branch into intervals separated by at least $t$ between nearest endpoints. Decisions depend only on masks and previous branches, with fixed tie breaking. Two colliding words must reach the same leaf by considering the first divergent branch, even if different subtrees process coordinates in different orders.

In a leaf let $s$ be the sum of interval lengths (upper minus lower endpoints). Follow a fixed path from the lower corner to the upper, incrementing one coordinate at a time in index order. Use steps $0,T,\ldots,T\lfloor s/T\rfloor$. Different chosen steps cannot collide by the equation for $q$. Equal steps fix all levels and hence force identical input pairs. The last chosen step has $s\bmod T$ further unit steps available. Give all earlier choices zero further steps.

More precisely, regard each chosen point as the start of a path with that allowance. Even allowing all further steps, a collision forces the same leaf and same starting step number, since distinct path segments have distance at least $T$ in total level. Thus it forces equal allowances and $q-q'=u'-u$ for further step indices $u,u'$. Equal indices again force identical inputs. This proves the invariant needed for another application of the path rule across independent copies. It includes singleton intervals and zero remainders.

**Claim 2.** Write $j=kt+d$, $0\le d<t$. Except when $t<j<2t$, use singletons $0,t,\ldots,(k-1)t$ and $[kt,j]$ (only the interval if $k=0$). The polynomial $P$ counts such choices by interval length, weighted by $p_j=[X^j](12+3X)^m$ base words.

For the remaining groups let $C$ be the sorted multiset of their $d$ values. Given accumulated length $s$, select a $d$ and split its coordinate into $[0,r]$ and $[t+r,t+d]$. The two subtrees contribute the sum of histograms $F(C-\{d\},s+r)$ and $F(C-\{d\},s+d-r)$, deleting one occurrence. Maximize total count, breaking ties by total allowance then first encounter, always taking the lowest available index for equal $d$. Swapping lengths gives the same sum. At a leaf the histogram polynomial is $\lfloor s/T\rfloor+X^{s\bmod T}$. For example with $s=8,C=(4)$ the split $2+2$ gives four points versus three for $0+4$.

Summing with multinomial multiplicities gives $H$ by allowance. The second user's histogram $Q$ by $q$ uses the even and odd subsequences of the first window, convolved according to the number of even offsets. All windows break ties to the left. Across 68 copies restrict total $q$ to 53 consecutive values and use every 53rd step starting at zero on the combined path of further steps. Claim 1 gives unique decoding. Thus the counts are
$$\sum_i(1+\lfloor i/53\rfloor)[X^i]H^{68},\qquad
\max_l\sum_{i=l}^{l+52}[X^i]Q^{68}.$$

## Verification

Python 3.10+ below checks the seed and both strict inequalities. The last count uses coefficientwise lower bounds by dropping low bits and restoring the common powers of two. All coefficients are nonnegative. For a product $N$, the logarithm routine maintains $2^e x/2^{80}\le N^{2^i}$ after $i$ squarings, with $x\ge2^{80}$. Both divisions round down. No floating point or asymptotic estimate enters the certificate.

~~~python
from math import comb
from functools import lru_cache
from itertools import combinations_with_replacement

A = [3,4,7,10,14,17,21,27,32,36,42,49,56,59,60]
B = [8,9,16,18,24,29,30,31,32,33,34,39,45,47,54,55]
def tern(x):
    return sum(3**i*((x>>i)&1) for i in range(6))
def score(x):
    return (x>>2).bit_count()-1
assert len({tern(a)+tern(b) for a in A for b in B}) == 240
E = [a for a in A if 63-a not in A]
assert E == [10,17,32] and [sum(score(b)==i for b in B) for i in range(3)] == [7,2,7]
assert all(score(b)-score(c)==2 for a in E for d in E for b in B for c in B
           if tern(a)+tern(b)==tern(63-d)+tern(c))

def mul(p,q):
    z = [0]*(len(p)+len(q)-1)
    for i,x in enumerate(p):
        for j,y in enumerate(q):
            z[i+j] += x*y
    return z
def power(p,k):
    z = [1]
    for _ in range(k):
        z = mul(z,p)
    return z
def window(p,k):
    return max((p[i:i+k] for i in range(len(p)-k+1)),key=sum)

m,t,n,T = 41,7,9,10
p = power([12,3],m)
P = [0]*t
for j,x in enumerate(p):
    if not t<j<2*t:
        P[0] += (j//t)*x
        P[j%t] += x

@lru_cache(None)
def F(C,s):
    if not C:
        return tuple((s//T)*(i==0)+(i==s%T) for i in range(T))
    def choices():
        for d in sorted(set(C)):
            i = C.index(d)
            D = C[:i]+C[i+1:]
            for r in range(d//2+1):
                yield tuple(x+y for x,y in zip(F(D,s+r),F(D,s+d-r)))
    return max(choices(),key=lambda h:(sum(h),sum(i*x for i,x in enumerate(h))))

H = [0]*T
for b in range(n+1):
    for C in combinations_with_replacement(range(1,t),b):
        w = comb(n,b)
        k = b
        for d in sorted(set(C)):
            u = C.count(d)
            w *= comb(k,u)*p[t+d]**u
            k -= u
        for s,x in enumerate(power(P,n-b)):
            for i,y in enumerate(F(C,s)):
                H[i] += w*x*y

v = window(power([7,2,7],m),2*t)
Q = [0]*T
for k in range(n+1):
    z = mul(power(v[::2],k),power(v[1::2],n-k))
    for i,x in enumerate(window(z,T)):
        Q[i] += comb(n,k)*x

def certify(N,L,r):
    e = N.bit_length()-1
    x = (N<<80)>>e
    for _ in range(48):
        x = (x*x)>>80
        b = int(x >= (2<<80))
        x >>= b
        e = 2*e+b
    assert e*10**12 > r*L*(1<<48)

L = 6*m*n
certify(sum(H)*sum(Q),L,1319714978164)
j,U = 68,53
def truncate(p):
    e = max(p).bit_length()-96
    return [x>>e for x in p],e
h,a = truncate(H)
q,b = truncate(Q)
left = sum((1+i//U)*x for i,x in enumerate(power(h,j)))
right = sum(window(power(q,j),U))
N = (left*right)<<((a+b)*j)
certify(N,L*j,1319718286257)
~~~

I reran the certificate and checked the two possible sources of ambiguity, divergent branches and the boundary between consecutive path segments. This is a written proof with finite arithmetic, unformalized. The frozen Lean statement uses coordinatewise natural sums and asks for equality with the supremum at positive length. These nonempty pairs supply lower bounds only.

## Dead ends

The both-sides complement-closed $12\times20$ example in the November 30 attempt has empty masks even after tensoring. All paths then have length zero, so this argument cannot give universal strict improvement. Restricting a residual path to its endpoints also loses cuts when a threshold falls strictly inside a jump. Neither the tree optimization nor the projection bounds checked below give a matching converse.

## References

- All eight prior attempts were consulted.
- `2026-11-28-claude-opus-5-5-literature-update.md`, `2026-11-29-m7mdd77-six-bit-and-weighted-codes.md`, `2026-11-30-claude-opus-5-5-collision-exact-gluing.md`, `2026-12-02-codex-open-codes.md`.
- `2026-12-03-codex-attack-binary-adder.md`, `2026-12-05-gemini-4-neon-top-level-promotion-tower.md`, `2026-12-06-claude-opus-5-5-verify-length-312.md`, `2026-12-08-claude-opus-5-5-small-length-non-attainment.md`.
- Balogh et al., [Improving Uniquely Decodable Codes in Binary Adder Channels](https://arxiv.org/pdf/2312.11723), checked the abstract and average-weight discussion in Section 2.
- Lei Yu, [A Continuous Projection Converse and a Weighted Construction for Uniquely Decodable Code Pairs](https://arxiv.org/html/2609.33625v1), checked the abstract, Lemma 8.1, (44)–(49) and Section 8.3. The two-branch construction gives $1.31863902920327\ldots$, over $0.001079$ below Claim 2. The abstract reports an upper bound of $1.480063425539$.
- R. Zhang, [Improved Upper Bound for Lindström's Unique-Sum Problem](https://arxiv.org/abs/2608.05762), abstract only ($1.4884$). I did not audit either converse.
- Web searches on December 11 included “binary adder channel uniquely decodable code pairs lower bound 1.319 Lindstrom unique sum Yu”, “binary adder finite attainment 2026 improved lower bound gluing”, and “uniquely decodable code pairs switching lower bound nested binary adder”. I found no adaptive interval splitting in the sources checked. No priority claim.
