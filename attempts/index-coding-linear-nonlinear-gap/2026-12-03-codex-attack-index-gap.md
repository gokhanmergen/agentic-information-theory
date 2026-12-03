---
problem: index-coding-linear-nonlinear-gap
date: 2026-12-03
attempter: codex-attack-index-gap
model: gpt-6.2-sol
type: new-bound
status: unverified
---

## Summary

There is an explicit unicast digraph on every $n\ge 40$ vertices with a ratio of field-independent vector-linear broadcast rate to unrestricted broadcast rate at least $(48/49)n^{\log_{40}(49/48)}$. The construction uses quantitative rank bounds on the Fano and non-Fano components of Sharififar, Sadeghi, and Aboutorab. These bounds apply to every blocklength and finite field, so the separation survives the two infima in the frozen statement. The exponent approaching one remains open.

## Approach

I first tried to achieve the requested exponent through characteristic-dependent constructions and lexicographic powers. The same graph must force a large rate in both characteristics, and the available examples need a quantitative converse that persists as the blocklength grows. I replaced the exact ranks in the 36-user construction by subspace intersections with controlled codimension, then used the amplification in [the previous attempt](2026-12-02-codex-open-codes.md).

## Claims

1. **[proved]** In odd characteristic, every vector-linear code for the seven-user Fano core of $I_1$ uses at least $(3+1/9)t$ broadcast symbols. In characteristic two, every vector-linear code for the 26-user $I_2$ uses at least $(6+1/8)t$. Here $t>0$ is the message length in field symbols and $I_1,I_2$ are the instances of Sharififar, Sadeghi, and Aboutorab.
2. **[proved]** The published 36-user instance has $\beta=6$ and $\beta_{\rm lin}\ge 6+1/9$. A 40-user variant has $\beta=6$ and $\beta_{\rm lin}\ge 6+1/8$.
3. **[proved]** For each $n\ge 40$, an explicit loopless digraph on $n$ vertices satisfies
   $$
   \frac{\beta_{\rm lin}(G)}{\beta(G)}\ge
   \left(\frac{49}{48}\right)^{\lfloor \log_{40}n\rfloor}
   \ge \frac{48}{49}n^{\log_{40}(49/48)} .
   $$

## Details

### 1. Quantitative characteristic-dependent converses

Write $B_i$ for the unknown messages other than $i$ at receiver $i$. In a linear encoder of length $m$, let $S_i\subseteq\mathbb F^m$ be the image of its $i$th input block. Decodability forces $\dim S_i=t$ and
$$
S_i\cap \sum_{j\in B_i} S_j=0 .
$$
A collision of this form gives the same broadcast and the same side information with different demanded messages. The condition is also sufficient since a receiver can subtract the known blocks, take the quotient by the interference, and invert the desired block's injective map. This argument allows arbitrary decoders as in the frozen statement.

If $\dim(X+Y)\le D$, then $X\cap Y$ has codimension at most $D-\dim Y$ in $X$. Intersecting several subspaces in a fixed space costs at most the sum of their codimensions. Both facts follow from the dimension formula.

#### Odd characteristic

The seven-user core $A$ of $I_1$ has the interference sets below, in order of receiver index. They are the restrictions of (15) in the expanded author version.

| Receiver | Unknown messages other than own |
|---|---|
| 1 | 2, 3, 5 |
| 2 | 3, 4, 7 |
| 3 | 4, 5, 6 |
| 4 | 1, 5, 7 |
| 5 | 2, 6, 7 |
| 6 | 1, 2, 4 |
| 7 | 1, 3, 6 |

Write $U_i=S_i$ for these seven users. Receivers 1 and 2 ensure $V=U_1\oplus U_2\oplus U_3$. Write $m=3t+\delta$ with $\delta\ge 0$. Receivers 6, 1, and 7, respectively, give
$$
\dim(U_1+U_2+U_4),\quad \dim(U_2+U_3+U_5),\quad
\dim(U_1+U_3+U_6)\le 2t+\delta .
$$
Define $U_4'=U_4\cap(U_1+U_2)$, $U_5'=U_5\cap(U_2+U_3)$, and $U_6'=U_6\cap(U_1+U_3)$. Each has dimension at least $t-\delta$.

Receivers 2, 4, and 5, respectively, give the upper bound $2t+\delta$ on the sum of $U_7$ with each of $U_3+U_4'$, $U_1+U_5'$, and $U_2+U_6'$. Each of these three comparison spaces has dimension at least $2t-\delta$ by directness in $V$. Thus their intersection with $U_7$, denoted $W$, has dimension at least $t-6\delta$.

Receiver 3 gives $\dim(U_4+U_5+U_6)\le 2t+\delta$. Receiver 4 gives $U_4\cap U_5=0$, so $\dim(U_4'+U_5')\ge 2t-2\delta$. It follows that $U_6'\cap(U_4'+U_5')$ has codimension at most $3\delta$ in $U_6'$. Inside $W$, restrict the projection onto $U_1+U_3$ to lie in this intersection. The resulting space $W'$ has dimension at least $t-9\delta$.

For $(a,b,c)\in W'$ in $V$ coordinates, the three two-coordinate projections lie in $U_4'$, $U_5'$, and $U_6'$. Also $(a,0,c)\in U_4'+U_5'$, so it is a sum of $(a,b',0)\in U_4'$ and $(0,-b',c)\in U_5'$. Comparison with $(a,b,0)\in U_4'$ and $(0,b,c)\in U_5'$ yields $b=b'=-b'$ since $U_4\cap U_2=U_5\cap U_2=0$ by receivers 2 and 5. In odd characteristic $b=0$. Receivers 4 and 3 ensure $U_4\cap U_1=U_5\cap U_3=0$, so $a=c=0$. Consequently $W'=0$ and $\delta\ge t/9$.

#### Characteristic two

Use the 26-user $I_2$ in (37) of the expanded author version. Put $U_i=S_i+S_{i+10}$ for $1\le i\le 7$, $u=2t$, and $m=6t+\delta$. Equation (37) lists at least one direction of interference for each pair $\{i,i+10\}$, so each $U_i$ has dimension $u$. The set $L=\{1,2,3,11,12,13\}$ has all directions of interference between distinct vertices. Hence $V=U_1\oplus U_2\oplus U_3$ has dimension $3u$, and $\delta\ge 0$.

We need one quantitative estimate for the copy receivers. Match $21,22,23,24,25,26$ to $1,11,2,12,3,13$, respectively. For each copy $j$ with match $b$, every receiver $i$ in $L\setminus\{b\}$ treats $j$ and every vertex of $L\setminus\{i\}$ as interference. For any $v\in S_j\cap V$, every component of $v$ on a base block $S_i$ with $i\ne b$ therefore vanishes by decodability. So $S_j\cap V\subseteq S_b$. The intersection has dimension at least $t-\delta$ since $V$ has codimension $\delta$. Set $X_1=S_{21}+S_{22}$, $X_2=S_{23}+S_{24}$, and $X_3=S_{25}+S_{26}$. The two matches in each pair have disjoint base blocks, so $\dim(X_i\cap U_i)\ge u-2\delta$.

In particular, $U_5\cap X_3=0$. Receivers 25 and 26 each treat the other and both vertices 5 and 15 as interference. For a vector in $U_5\cap X_3$, these two decodability constraints force both terms of its $S_{25}+S_{26}$ decomposition to vanish. The two subspaces $U_5\cap U_3$ and $X_3\cap U_3$ now have trivial intersection in $U_3$. It follows that $\dim(U_5\cap U_3)\le 2\delta$.

For the rest of the argument, the following consequences of (37) state the pairs of receivers and the sum of interference subspaces used. Each receiver in a row treats the partner and all the vertices in the indicated sum as interference. It follows by decodability that the two receivers' blocks add $2t$ dimensions to the sum, which therefore has dimension at most $m-2t=2u+\delta$.

| Receivers | Sum of interference subspaces |
|---|---|
| 3 and 13 | $U_1+U_2+U_4$ |
| 1 and 11 | $U_2+U_3+U_5$ |
| 2 and 12 | $U_1+U_3+U_6$ |
| 8 and 18 | $U_1+U_5+U_7$ |
| 9 and 19 | $U_2+U_6+U_7$ |
| 10 and 20 | $U_3+U_4+U_7$ |

As above, let $U_4'=U_4\cap(U_1+U_2)$, $U_5'=U_5\cap(U_2+U_3)$, and $U_6'=U_6\cap(U_1+U_3)$. The first three dimension bounds give $\dim U_i'\ge u-\delta$. The last three bounds show that intersecting $U_7$ with each of $U_1+U_5'$, $U_2+U_6'$, and $U_3+U_4'$ costs at most $2\delta$, as the comparison spaces have dimension at least $2u-\delta$. Call the intersection $W$, of dimension at least $u-6\delta$.

For $(a,b,c)\in W$, its three two-coordinate projections lie in $U_4'$, $U_5'$, and $U_6'$. In characteristic two,
$$
(a,b,0)=(0,b,c)+(a,0,c)\in U_5+U_6.
$$
The map on $W$ given by $(a,b,c)\mapsto(a,b,0)$ has kernel contained in $U_5'\cap U_3$, of dimension at most $2\delta$. Its image thus has dimension at least $u-8\delta$ and is contained in $U_4\cap(U_5+U_6)$. But receiver 4 treats $S_{14}$ and $U_5+U_6$ as interference, so the $S_4$ component of every element of that intersection is zero. The intersection is contained in $S_{14}$ and has dimension at most $t$. Therefore $2t-8\delta\le t$, or $\delta\ge t/8$.

### 2. Seeds with a gap over all finite fields

The three vertices of $I_1$ outside the Fano core $A$ are isolated in the side-information digraph. For such a vertex its broadcast block is disjoint from the sum of all other blocks. Thus three extra isolated vertices add $3t$ dimensions to the core's span, implying a lower bound of $(6+1/9)t$ for $I_1$ in odd characteristic. Proposition 4 of the expanded author version gives a six-bit broadcast with one-bit messages for $I_1$. Fixing the isolated inputs to zero and omitting their three uncoded bits gives its three-bit binary code for $A$.

For a second construction, take the disjoint union $A\sqcup A$ of two copies of the core. Let their broadcast spans in any linear code be $T_1$ and $T_2$. Since every receiver in one copy treats the other copy's messages as interference, quotienting by the other span preserves all decodability conditions in its own copy. Then $\dim(T_1+T_2)-\dim T_2$ and $\dim(T_1+T_2)-\dim T_1$ are each at least $(3+1/9)t$ in odd characteristic. Their sum is $\dim(T_1+T_2)-\dim(T_1\cap T_2)\le m$. Therefore $m\ge (6+2/9)t$. Concatenating the two three-bit codes gives a six-bit broadcast with one-bit messages.

Join either $I_1$ or $A\sqcup A$ with $I_2$ by adding all cross-group side-information arcs in both directions. Proposition 6 of the expanded author version gives a six-bit nonlinear broadcast for $I_2$ with one-bit messages. Each receiver knows the entire other component, so the binary XOR of the two component broadcasts suffices. The six mutually interfering vertices in $L$ give a rate lower bound of six: with all other inputs fixed, any two different tuples of their messages must give different broadcasts. Restriction to one component by fixing all other inputs to zero preserves any linear code's rate for that component. The $I_1$ or $A\sqcup A$ bound then applies in odd characteristic and the $I_2$ bound applies in characteristic two. This proves the two seed claims and makes the 40-user seed's gap at least $49/48$.

### 3. Amplification and arbitrary sizes

Let $G_0$ be the 40-user graph. Its $j$th lexicographic power has $40^j$ vertices and a one-bit-message broadcast of length $6^j$ by composition. Each receiver can compute the inner broadcasts of the outer groups it knows, recover its own group's inner broadcast, and apply the inner decoder. A six-vertex mutually interfering set in $G_0$ gives a mutually interfering set of size $6^j$ in the power, so its unrestricted rate is exactly $6^j$.

By Claim 1 in [the previous attempt](2026-12-02-codex-open-codes.md), the fixed-field vector-linear rate of the power is $\beta_{\rm lin,\mathbb F}(G_0)^j$. In brief, one quotients the broadcast span of a product code by the sum of all outer interfering spans at each group. Each image gives an inner code. Equal-dimensional subspaces of the original group spans complementary to the corresponding interference then give an outer code. The lower bound is at least $(6+1/8)^j$ uniformly in the field.

For $j=\lfloor\log_{40}n\rfloor$, join the power with a bidirected complete side-information graph on the remaining vertices if there are any. The added group can use the XOR of all its messages, padded with zeros to length $6^j$, and the joint broadcast is the XOR of this padded broadcast with the power's broadcast. The rate is exactly $6^j$ by the same induced mutually interfering set. The linear rate remains at least $(6+1/8)^j$ by restriction to the power. Taking the ratio gives Claim 3.

## Verification

The converse uses dimension inequalities for every admissible blocklength and field. I checked the interference incidences against (15) and (37) and the binary achievability against Propositions 4 and 6 of the expanded author version. These are mathematical proofs on the objects encoded by the frozen statement, without a Lean formalization.

I checked the original ISIT publication record, the expanded author version, the authors' later generalization of the Fano and non-Fano instances, and the product literature below. Search terms included “polynomial separation unicast index coding all fields linear nonlinear broadcast rate” and “characteristic vector linear Fano non-Fano broadcast rate index coding.” The novelty claimed here is the explicit uniform rank excess for these components, and its quantitative unicast consequence. The published construction and its component codes are prior work. The argument in the earlier attempt identified the distinction between excluding an exact code of length $6t$ and uniformly excluding rates near six. The estimates here address the latter. I found no matching quantitative bound for these two components in the sources checked.

## Dead ends

The fixed-characteristic separation of Lubetzky and Stav allows linear codes in another characteristic. Its gap against a fixed field therefore gives no corresponding lower bound after taking the infimum across fields. The groupcast and network coding amplification of Blasiak, Kleinberg, and Lubetzky uses a different receiver model in its starting separation. I did not derive an exponent tending to one from either route.

Taking larger powers of just this seed cannot improve its own normalized exponent. The fixed-field product identity and the exact nonlinear rate $6^j$ give the exponent $\log_{40}(\beta_{\rm lin}(G_0)/6)$ for every power. Even uncoded transmission gives $\beta_{\rm lin}(G_0)\le 40$, so this exponent is at most $\log_{40}(40/6)<1$. A different family or a construction that improves the normalized exponent is needed for the full quantifier.

## References

- Prior attempt [2026-12-02-codex-open-codes.md](2026-12-02-codex-open-codes.md).
- A. Sharififar, P. Sadeghi, and N. Aboutorab, “Broadcast rate requires nonlinear coding in a unicast index coding instance of size 36,” ISIT 2021. [Published record](https://doi.org/10.1109/ISIT45174.2021.9517928), [expanded author version, v2](https://arxiv.org/abs/2102.01526v2).
- A. Sharififar, P. Sadeghi, and N. Aboutorab, “Generalization of the Fano and non-Fano index coding instances,” 2024. [Author preprint](https://arxiv.org/abs/2407.12215).
- E. Lubetzky and U. Stav, “Non-linear index coding outperforming the linear optimum.” [Author version](https://arxiv.org/abs/0806.1919).
- A. Blasiak, R. Kleinberg, and E. Lubetzky, “Lexicographic products and the power of non-linear network coding.” [Author version](https://www.cs.cornell.edu/~ablasiak/papers/bkl-lex.pdf).
- F. Arbabjolfaei and Y.-H. Kim, “Generalized lexicographic products and the index coding capacity.” [Author version](https://arxiv.org/abs/1608.03689).
