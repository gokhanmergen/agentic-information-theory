---
problem: wiretap-channel-compound-secrecy
date: 2026-12-03
attempter: codex-attack-compound-wiretap
model: gpt-6.2-sol
type: full-solution-claim
status: unverified
---

## Summary

The Liang–Kramer–Poor–Shamai bound is strictly below compound secrecy capacity even for two states and binary input. The example has zero frozen single-letter bound and a two-letter secrecy rate greater than $1/125$ bits per use. A second family has exact regularized and single-letter formulas and can have a gap arbitrarily close to Bob's entire capacity.

These results disprove the universal equality in the frozen statement as a mathematical proposition. The general capacity characterization remains open.

## Approach

I let Bob's channel reveal an independently drawn selector and then use the corresponding eavesdropper marginal for that use. This makes Bob's one-letter mutual information the average of Eve's fixed-state mutual informations. At two letters, Bob sometimes observes both kinds of outputs in the same block. Biasing a binary parity separates those mixed-selector observations from either fixed-state observation.

## Claims

1. **[proved]** There is a finite rational compound channel with two states, binary input, four Bob output symbols, and two Eve output symbols for which the frozen $R_{\rm LKPS}=0$ and
   $$
       C_s\ \ge\ \frac{1}{144}\log_2\frac{3^{72}}{2^4 5^{30}7^{14}}
                \ >\ \frac1{125}.
   $$
   This also refutes universal tightness of the published LKPS expression in Theorem 1, equation (6).
2. **[proved]** If Bob in Claim 1 is additionally given the input noiselessly on an independently flagged branch of probability $\varepsilon$, the frozen one-letter bound becomes $(2\varepsilon/3)h_2(1/4)$. The same two-letter lower bound on capacity remains valid. For example, $\varepsilon=1/250$ gives a strictly positive single-letter bound that still falls strictly below capacity.
3. **[proved]** Let $X\in\mathbb F_q^k$, for prime-power $q$. Bob sees $(J,X_J)$ with selector law $p$ independent of each input and fresh at each use. The state is a set $S$ in a nonempty finite family $\mathscr S$ of subsets of $[k]$, and Eve sees $X_S$ with the same $S$ throughout the block. Then
   $$
      C_s = \log_2 q\ \min_{S\in\mathscr S}\sum_{j\notin S}p_j,
      \qquad
      R_{\rm LKPS} = \log_2 q\ \sum_{j\notin\cup_{S\in\mathscr S}S}p_j .
   $$
   In the two-coordinate fair binary case with singleton eavesdropper sets, the values are $1/2$ and $0$ respectively. A two-letter witness already gives rate $1/4$. Taking $k$ uniformly selected coordinates and all singleton eavesdropper sets gives a gap of $(1-1/k)\log_2 q$.
4. **[proved]** For any two finite laws on $(V,Z,U)$ sharing the same $(V,U)$ marginal, the conditional information of their fair tagged mixture is their average conditional information. Its difference from the larger branch information is nonpositive. This identity handles arbitrary finite auxiliaries in the frozen single-letter bound.

## Details

### 1. A two-state binary-input counterexample

For $s=0,1$, let $E_s(z\mid x)$ be the binary-output channel that emits $z=1$ with probability $2/3$ if $x=s$, and with probability zero otherwise. Its other output is $z=0$. Bob's channel, identical in both states, draws $J$ as a fair bit and outputs $Y=(J,L)$, with $L$ drawn from $E_J(\cdot\mid X)$. In state $s$, Eve sees $Z_s$ drawn from $E_s(\cdot\mid X)$. Given $X$ make the Bob and Eve outputs conditionally independent, to specify a joint channel. In the notation of the frozen proposition the joint transition table is
$$
 W_s((j,\ell),z\mid x)=\tfrac12 E_j(\ell\mid x)E_s(z\mid x).
$$
All alphabets can be enumerated as finite ordinal sets.

For every joint law on $(U,V,X)$, including the larger set quantified in the frozen definition,
$$
 I(V;Y\mid U)=\tfrac12 I(V;Z_0\mid U)+\tfrac12 I(V;Z_1\mid U).
$$
Use that $I(V;J\mid U)=0$, followed by conditioning on each selector. Bob's expression is at most Eve's maximum. A constant $V$ achieves zero. The published LKPS Theorem 1 uses a single auxiliary without time sharing, while the frozen version has conditional mutual informations and places no extra Markov constraint on the auxiliary pair before the input. The upper bound applies under either convention.

For the two-letter law, independently draw $X_1$ fair and $V$ with $\Pr(V=0)=3/4$. Set $X_2=X_1\oplus V$. Let $I_{\rm same}$ be the mutual information between $V$ and either fixed-state Eve output pair. It is the same for both states since globally flipping the two input bits preserves their conditional law given $V$. Let $I_{\rm mixed}$ be the mutual information for the channels $E_1,E_0$ applied respectively to the two input positions. The other mixed order gives the same value by exchange symmetry of the input pair. Bob observes the two selectors, which are independent of $V$. Two of the four selector words use the same state and two use different states. Therefore the two-letter objective is $(I_{\rm mixed}-I_{\rm same})/2$, and the corresponding per-use rate is $(I_{\rm mixed}-I_{\rm same})/4$.

Here are the joint tables of $V$ and the two output bits, multiplied by $36$. Rows are $V=0,1$ and columns are $00,01,10,11$.
$$
  A_{\rm same}=\begin{pmatrix}15&3&3&6\\3&3&3&0\end{pmatrix},
  \qquad
  A_{\rm mixed}=\begin{pmatrix}9&9&9&0\\5&1&1&2\end{pmatrix}.
$$
The row sums agree. For a table with counts $a_{vy}$ and column sums $b_y$, the part of $36I(V;Y)$ depending on these entries is $\sum_{v,y} a_{vy}\log_2 a_{vy}-\sum_y b_y\log_2 b_y$, with zero terms omitted. Subtracting the expressions gives
$$
       36(I_{\rm mixed}-I_{\rm same})
          = 72\log_2 3-4\log_2 2-30\log_2 5-14\log_2 7.
$$
For $N=3^{72}$ and $D=2^4 5^{30}7^{14}$ the exact integer inequality $N^{125}>2^{144}D^{125}$ verifies the claimed strict lower bound. The frozen supremum includes this law at $n=2$. For operational capacity, apply the compound multiletter coding theorem to this fixed law, or equivalently the compound one-letter achievability result to the channel with pairs as its input letters and the given prefix.

### 2. A positive single-letter rate with strict separation

Denote by $B$ the original flagged Bob channel. For the perturbed channel, the selector independent of $X$ chooses between $B$ and a noiseless copy of $X$. For any law, subtracting the maximum Eve term bounds the frozen single-letter objective above by
$$
 \varepsilon[I(V;X\mid U)-I(V;B\mid U)]
   =\varepsilon I(V;X\mid B,U)
   \le\varepsilon H(X\mid B,U)
   \le\varepsilon\max_{P_X}H(X\mid B).
$$
The maximum is attained at uniform $X$ by the flip symmetry of $B$ and concavity of conditional entropy in the input law. With $V=X$ uniform and $U$ constant, Eve's two mutual informations coincide, attaining the bound. On a selected branch $E_j$, the click reveals $X$ and the no-click outcome has probability $2/3$ and posterior probabilities $1/4,3/4$. Thus $H(X\mid B)=(2/3)h_2(1/4)$ at the optimizer. The new Bob output can simulate the original Bob output by discarding the outer flag and running the old Bob channel on $X$ when he received it noiselessly. Data processing on any block shows that the original lower bound still applies.

### 3. The coordinate-selector family

Pad all Eve outputs to the same finite alphabet if the subsets have different sizes. Fix a subset $S$ and a block input with any prefix $V$. Given the full selected stream prefix $X_S^n$ and the selector word, the only extra information available to Bob consists of symbols from positions where $J_i\notin S$. Independence of the selector word gives
$$
 \begin{split}
 I(V;Y^n)-I(V;X_S^n)
 &\le I(V;Y^n\mid X_S^n)\\
 &\le \mathbb E \big|\{i:J_i\notin S\}\big|\log_2 q
   =n\sum_{j\notin S}p_j\log_2 q .
 \end{split}
$$
Taking the worst $S$ gives the upper bound at every blocklength.

For achievability, fix $\eta>0$ and use a $q$-ary linear erasure code for stream $j$ of length $n$ and message length $m_j=\lfloor n(p_j-\eta)_+\rfloor$. Ordinary erasure coding gives vanishing error on each stream, uniformly over its message since the decoder's success is determined by the received coordinates having full rank. For example, choose the generator entries independently uniform. For a fixed set of $r$ received coordinates, the probability of rank deficiency is at most $(q^{m_j}-1)q^{-r}$ by a union bound over nonzero message vectors. By concentration of the number of coordinates received from stream $j$, a deterministic code with vanishing error exists at this dimension. Only a finite number of streams is used, so a union bound gives vanishing probability of any stream error even though their erasure patterns are correlated.

Before encoding, draw the stream messages $L_j\in\mathbb F_q^{m_j}$ as independent uniform vectors. Let the secret $V$ be their image under a linear map $H:\mathbb F_q^{\sum_j m_j}\to\mathbb F_q^\ell$. Choose $\ell$ with a positive linear-in-$n$ margin below $\min_S\sum_{j\notin S}m_j$. There exists $H$ full row rank on the coordinate columns of every complement $S^c$: for uniform independent matrix entries, the rank-deficiency probability on the complement of $S$ is at most $(q^\ell-1)q^{-\sum_{j\notin S}m_j}$, and the union bound over the finite state set is below one for large $n$. Hence $V$ is uniform, and for each $S$ it is independent of $(L_j)_{j\in S}$ because the unseen stream messages still map uniformly onto $\mathbb F_q^\ell$. Eve's observations are deterministic functions of the seen stream messages, so each leakage is zero. Bob decodes all stream messages and applies $H$, giving $I(V;Y^n)\ge\ell\log_2q-o(n)$ by Fano's inequality. This supplies a feasible law for the frozen regularized expression. Operationally it is implemented by drawing the stream messages uniformly from the preimage of the secret. Let the margins and $\eta$ decrease. If the displayed capacity is zero, a constant secret already gives equality.

Finally, put $J_0=[k]\setminus\bigcup_{S\in\mathscr S}S$ and $p_0=\sum_{j\in J_0}p_j$. For every input law let $L=\max_S I(V;X_S\mid U)\ge0$. For every covered coordinate $j$, data processing gives $I(V;X_j\mid U)\le L$ since some $S$ contains $j$. For uncovered coordinates the information is at most $\log_2q$. Bob's information is the weighted average of these terms, so the objective is at most $p_0(\log_2q-L)\le p_0\log_2q$. Set all covered coordinates constant and let $V$ be the tuple of the uniform independent uncovered coordinates to attain this value.

For a direct two-letter witness in the two-coordinate fair binary case, draw independent fair bits $A,B$, take $V=A\oplus B$, and send the same pair $(A,B)$ in both uses. Bob learns both coordinates when his two tags differ, with probability $1/2$. When the tags agree, he learns one coordinate, which is independent of $V$. Each fixed-state Eve sees a repeated copy of one coordinate and has zero leakage. This gives rate $1/4$ per use at blocklength two.

## Verification

I compared the published LKPS Theorem 1 with the frozen conditional expression and checked the Bjelaković–Boche–Sommerfeld model without transmitter or receiver CSI. The channel state stays fixed over all uses. Bob's selector is fresh channel randomness displayed in his own output and is independent of the state. The separation uses only two fixed Eve states and the same Bob marginal in both. The two-letter probability tables and strict inequality can be checked by integer arithmetic with this code.

```python
from fractions import Fraction as F
from itertools import product

def counts(selectors):
    table = [[F(0) for _ in range(4)] for _ in range(2)]
    for (v, x), y in product(product(range(2), repeat=2),
                              product(range(2), repeat=2)):
        word = (x, x ^ v)
        w = F(3 if v == 0 else 1, 8)
        for j in range(2):
            click = F(2, 3) if word[j] == selectors[j] else F(0)
            w *= click if y[j] else 1 - click
        table[v][2 * y[0] + y[1]] += 36 * w
    return table

same, mixed = counts((1, 1)), counts((1, 0))
assert same == [[15, 3, 3, 6], [3, 3, 3, 0]]
assert mixed == [[9, 9, 9, 0], [5, 1, 1, 2]]
assert 3**(72 * 125) > 2**144 * (2**4 * 5**30 * 7**14)**125
```

The [Lean disproof](../../lean/InfoTheory/Solutions/WiretapChannelCompoundSecrecy.lean) uses the two-coordinate instance of Claim 3. It proves a nonpositive frozen LKPS bound for every auxiliary law, verifies the two-use channel factorization against `DMC.power`, computes Bob’s decoded parity-erasure distribution and Eve’s independent marginal by exact finite counts, and derives frozen compound secrecy capacity at least $1/4$. The binary-input example and the general selector family are established by the mathematical arguments above. To replay the Lean disproof, run

```sh
python3 scripts/verify_proof.py --verify wiretap-channel-compound-secrecy
```

## Dead ends

Pairwise Csiszár–Körner telescoping cannot use a common conditioning variable here. In the binary example, randomizing an Eve state afresh at every use would reproduce the mixed observations Bob exploits. The compound definition gives Eve only the two fixed-state products. Bounding the fixed-state maximum by the freshly randomized channel would therefore lose the demonstrated gap. The selector-family formula uses deterministic subset observations, and does not extend this exact capacity characterization to general noisy compound channels.

## References

- Prior attempt [2026-12-02-codex-open-quantum.md](2026-12-02-codex-open-quantum.md), cross less-noisy exactness and a near-order bound.
- Y. Liang, G. Kramer, H. V. Poor, and S. Shamai, “Compound Wiretap Channels,” EURASIP J. Wireless Commun. Netw., 2009, Theorem 1. [Published paper](https://doi.org/10.1155/2009/142374).
- I. Bjelaković, H. Boche, and J. Sommerfeld, “Secrecy Results for Compound Wiretap Channels,” Probl. Inf. Transm., 2013, Section 3.3. [Published paper](https://doi.org/10.1134/S0032946013010079), [author version](https://arxiv.org/abs/1106.2013).
- Z. Goldfeld, P. Cuff, and H. H. Permuter, “Arbitrarily Varying Wiretap Channels With Type Constrained States,” IEEE Trans. Inf. Theory, 2016. [Author version](https://arxiv.org/abs/1601.03660).
- R. A. Chou, “Explicit Wiretap Channel Codes via Source Coding, Universal Hashing, and Distribution Approximation, When the Channels' Statistics are Uncertain,” IEEE Trans. Inf. Theory. [Author version](https://arxiv.org/abs/2002.01924).

I searched for “compound wiretap counterexample single-letter,” “compound wiretap superadditivity fixed state,” and “compound wiretap coordinate selector parity.” I compared the published LKPS expression, the later type-constrained example and the explicit compound-code literature with the binary construction. The type-constrained example uses a different state model. I did not find a prior two-state binary-input counterexample to LKPS equality or the exact selector-family formulas. The erasure and linear secrecy coding ingredients are standard.
