---
problem: cascade-rate-distortion-side-info
date: 2026-12-03
attempter: codex-attack-cascade
model: gpt-6.2-sol
type: full-solution-claim
status: unverified
---

## Summary

A fair binary source with erasure side information at the relay and Hamming distortion gives a direct finite-alphabet disproof of the frozen outer-bound tightness statement. The first-link Wyner–Ziv equality forces reconstructions under independent erasure masks to agree on their overlap, in normalized Hamming distance. This rigidity gives a strict operational gap for arbitrary deterministic cascade codes. The full rate region remains open.

## Approach

Earlier Gaussian counterexamples pass through continuous entropy and quantization. The erasure setting permits a discrete argument. Starting from the posterior divergence at the first-link corner, reveal extra coordinates shared by two decoder histories. The divergence chain rule gives a common posterior against which both reconstructions can be compared. The relay output is then close to a source-dependent word patched with the true source on the unerased coordinates. Conditional on the source, patching costs positive entropy.

## Claims

Let the alphabet size be $q\ge2$, let $X$ be uniform, and let $Y=X$ with probability $1-e$ and $Y=*$ with probability $e$, independently of $X$, with $0<e<1$. Use Hamming distortion, and set $D=e\delta$ for $0<\delta<1-1/q$. Write $H_q(t)=h_2(t)+t\log_2(q-1)$ and $F_q(t)=H_q(\min\{t,1-1/q\})$ for $t\ge0$. All entropies use bits.

1. **[proved]** At the minimum first-link rate $r_*=e(\log_2q-H_q(\delta))$, an operationally achievable second-link rate satisfies
   $$
   R_2\ge \log_2 q-H_q(e\delta)+\delta h_2(e).
   $$
   The single-letter outer region contains $(r_*,\log_2q-eH_q(\delta))$. The gap between the two second-link expressions is strictly positive for the stated parameters. In particular, $q=2$, $e=1/2$ and $\delta=1/4$ disprove the frozen proposition.
2. **[proved]** For any deterministic block code with first rate at most $r_*+\eta$, second rate at most $R_2$, and distortion at most $e\delta+\epsilon$, where $\eta,\epsilon\ge0$, let
   $$
   \Lambda=\log_2\frac{(q-1)(1-\delta)}{\delta},\qquad
   \kappa=1-\frac{q\delta}{q-1},\qquad
   \xi=\eta+\Lambda\epsilon,\qquad
   p_E=\frac{2\ln2}{e\kappa^2}\xi .
   $$
   Then
   $$
   R_2 \ge \log_2 q-F_q(e\delta+\epsilon)
       +h_2(e)\left(\delta-\frac{\eta/\Lambda+p_E}{e}\right)
       -F_q(p_E+\xi/\Lambda).
   $$
   This also separates the same second-link rate from the operational region for sufficiently small positive first-link slack.

## Details

### Posterior divergence and extra reveals

Let $E\subseteq[n]$ be the independent Bernoulli-$e$ erasure set, and write $X_K$ for the tuple of source coordinates in $K$, using their original order. Set $M=\mathrm{enc}_1(X^n)$, $T_E=(M,E,X_{E^c})$, and write $Z^E=z(T_E)$ for the final decoder word induced by the second message. The second message takes at most $2^{nR_2}$ values, so $H(Z^E)\le nR_2$. Let $Q_a$ be the mass $1-\delta$ at $a$ and $\delta/(q-1)$ at each other symbol. Use $b=n^{-1}\mathbb E\sum_{i\in E}\mathbf1\{X_i\ne Z_i^E\}$ and $\ell=n^{-1}\mathbb E\sum_{i\notin E}\mathbf1\{X_i\ne Z_i^E\}$, so $b+\ell\le e\delta+\epsilon$.

Compare the posterior of the erased coordinates with the product of the symmetric posteriors centered at the decoder symbols. Its averaged divergence is
$$
K=\mathbb E D_2\!\left(P_{X_E\mid T_E}\;\middle\Vert\;
                              \prod_{i\in E}Q_{Z_i^E}\right)
  =neH_q(\delta)-H(X_E\mid T_E)+n\Lambda(b-e\delta).
$$
The conditional entropy of a variable-length tuple here is the expectation of its conditional entropy for the given history, whose mask fixes the tuple's length. The identity follows by taking the logarithm of the product reference density. Uniformity and mask independence give $H(X_E\mid E,X_{E^c})=ne\log_2q$. Adding $M$ reduces this entropy by at most $H(M)\le n(r_*+\eta)$. Hence
$$
0\le K/n\le \eta+\Lambda(b-e\delta)\le \xi-\Lambda\ell.
\tag{1}
$$
In particular, $b\ge e\delta-\eta/\Lambda$ and $\ell\le\xi/\Lambda$.

Take a second independent erasure set $F$, with the same law as $E$ and independent of $(X^n,E)$. Use the same code to form $Z^F$. Write $J=E\cap F$ and use the common refined history $L=(M,E,F,X_{J^c})$. Conditioning the posterior in $K$ first on $F$ has no effect because $F$ is independent of $(X^n,T_E)$. For fixed original history and $F$, split $X_E$ into $X_{E\setminus F}$ and $X_J$. In the product reference, conditioning on the first tuple leaves the same product reference on $J$. The chain rule for relative entropy, discarding the nonnegative divergence on $E\setminus F$, gives
$$
\mathbb E D_2\!\left(P_{X_J\mid L}\;\middle\Vert\;
                             \prod_{i\in J}Q_{Z_i^E}\right)\le K.
\tag{2}
$$
The same bound holds for $F$. These bounds compare to the identical posterior $P_{X_J\mid L}$ because the two histories expose all coordinates in $J^c$ when combined. For a product reference, subadditivity of entropy makes each joint divergence at least the sum of the corresponding one-coordinate divergences. For distinct centers $a,a'$ the total variation distance between $Q_a$ and $Q_{a'}$ is $\kappa$. The triangle inequality and Pinsker's inequality in bits give, for any distribution $P_0$,
$$
\kappa^2\mathbf1\{a\ne a'\}\le
  2\!\left(\|P_0-Q_a\|_{\rm TV}^2+\|P_0-Q_{a'}\|_{\rm TV}^2\right)
  \le \ln 2\big[D_2(P_0\Vert Q_a)+D_2(P_0\Vert Q_{a'})\big].
$$
On each $i\in J$, apply this with $P_0=P_{X_i\mid L}$ and the two centers $Z_i^E,Z_i^F$. Both centers are determined by $L$. Summing and using (2) gives
$$
\mathbb E\sum_{i\in E\cap F}\mathbf1\{Z_i^E\ne Z_i^F\}
     \le 2\ln2\,n\xi/\kappa^2 .
\tag{3}
$$

### A source-dependent reconstruction and its entropy cost

For fixed $x^n$ and coordinate $i$, let $A_i(x^n)$ be a mode of $Z_i^E$ conditional on $X^n=x^n$ and $i\in E$, with any fixed deterministic tie rule. Conditional on $x^n$ and $i\in E\cap F$, the two decoder symbols are independent draws from that law, because the block code is deterministic and the erasure masks remain independent after conditioning on their respective $i$th bits. For a law with masses $s_a$, its mode error $1-\max_a s_a$ is at most its independent-pair disagreement $1-\sum_a s_a^2$. Thus (3), after dividing by $e$ since $\mathbb P(i\in E\cap F)=e^2$ and $\mathbb P(i\in E)=e$, gives
$$
n^{-1}\mathbb E\sum_{i\in E}\mathbf1\{Z_i^E\ne A_i(X^n)\}\le p_E.
\tag{4}
$$
Let $\widetilde Z_i=A_i(X^n)$ for $i\in E$ and $\widetilde Z_i=X_i$ otherwise. Its average disagreement with $Z^E$ is at most $p_E+\xi/\Lambda$. Write $a=n^{-1}\sum_i\mathbb P(A_i(X^n)\ne X_i)$. Independence of $E$ and $X^n$, the triangle inequality on the erased coordinates and (1) imply
$$
ea\ge b-p_E\ge e\delta-\eta/\Lambda-p_E.
$$
Conditional on $X^n=x^n$, the patching operations of $\widetilde Z$ are independent. Each coordinate has entropy $h_2(e)$ if its two possible symbols differ, and zero otherwise. Consequently $H(\widetilde Z\mid X^n)=na h_2(e)$.

For any two words on a $q$-symbol alphabet with expected normalized Hamming distance bounded by $p$, the conditional entropy of either word given the other is at most $n F_q(p)$. To see this, use subadditivity, scalar Fano's inequality, and concavity and monotonicity of $F_q$. In particular,
$$
H(Z^E\mid X^n)
\ge H(\widetilde Z\mid X^n)-H(\widetilde Z\mid Z^E,X^n)
\ge n\left[a h_2(e)-F_q(p_E+\xi/\Lambda)\right].
$$
Also $I(X^n;Z^E)\ge n[\log_2q-F_q(e\delta+\epsilon)]$. Adding these inequalities proves Claim 2. The bound applies uniformly in block length. For the frozen operational definition, the message counts at rate plus positive slack are bounded by the corresponding exponential since rates are nonnegative. Apply Claim 2 at $\eta=\epsilon$ equal to the definition's common slack for a point with first-link rate $r_*$. Letting the slack decrease to zero proves the operational inequality in Claim 1. The first-link minimum follows from (1) and the classical Wyner–Ziv achievability with the symmetric test channel below, or the Cuff–Su–El Gamal inner region.

### Witness and strict gap

Let the auxiliary $U$ be the $q$-ary symmetric-channel output from $X$ with error probability $\delta$, independent of the erase coin given $X$. Let $\widehat X$ equal $U$ on erasures and $Y$ on known coordinates. Both Markov constraints in the frozen statement hold. The distortion is $e\delta$. The output $\widehat X$ is uniform, and
$$
I(X;U\mid Y)=e(\log_2q-H_q(\delta)),\qquad
I(X,Y;\widehat X)=\log_2q-eH_q(\delta).
$$
For an exact evaluation of the sign of the gap, take independent Bernoulli indicators $V,B$ of parameters $e,\delta$, respectively, and let $C=VB$. The $\log_2(q-1)$ terms cancel from the gap. Since $H(C\mid V)=e h_2(\delta)$ and $H(C\mid B)=\delta h_2(e)$, the chain rule gives
$$
e H_q(\delta)+\delta h_2(e)-H_q(e\delta)
=H(C\mid V)+H(C\mid B)-H(C)
=I(V;B\mid C)>0.
$$
Indeed, conditional on $C=0$, both $V=1$ and $B=1$ have positive conditional probability and their joint event has probability zero. For $q=2$, $e=1/2$, $\delta=1/4$, the outer point has $R_1\approx0.094361$, $R_2\approx0.594361$ at distortion $1/8$. The new operational lower bound on $R_2$ there is $1-h_2(1/8)+1/4\approx0.706436$.

## Verification

The disproof applies to the explicit $\mathrm{Fin}(2)$ source and reconstruction alphabets, $\mathrm{Fin}(3)$ relay alphabet, and deterministic block codes quantified by the frozen proposition. The strictness argument uses finite entropies and provides an analytic certificate for the binary witness. This proof has not been formalized in Lean.

## Dead ends

The single-letter posterior rigidity in the previous erasure attempt controls its hybrid inner-bound objective. It does not by itself produce a lower bound on the entropy of an arbitrary block reconstruction. Applying the divergence chain rule to two masks with a common refinement closes that gap for the patching entropy bound above. The resulting lower bound still leaves a gap to pure relaying, which at the displayed binary point has rate about $0.732246$. The exact operational corner is undetermined.

## References

- P. Cuff, H.-I. Su, and A. El Gamal, [Cascade Multiterminal Source Coding](https://isl.stanford.edu/~abbas/papers/Cascade%20Multiterminal%20Source%20Coding.pdf), IEEE ISIT 2009, Theorems 3.1 and 4.1. I checked the proceedings formulation in equations (3)–(4).
- R. Tandon, S. Mohajer, and H. V. Poor, [Cascade Source Coding with Erased Side Information](https://experts.arizona.edu/en/publications/cascade-source-coding-with-erased-side-information/), IEEE ISIT 2011, pp. 2944–2948. The public abstract reports exact characterizations for three side-information settings. I could not obtain the full proceedings paper through the publisher, author pages, or repository search, so priority relative to its full finite-alphabet results remains uncertain.
- I searched for work on the binary erasure cascade, Wyner–Ziv limits in the relay-only side-information setting, and the refined-mask posterior argument. The earlier repository counterexample and audit are `2026-11-26-gemini-4-neon.md` and `2026-11-28-claude-opus-5-5-review-of-gemini-disproof.md`. Their erasure discussion identifies the missing nonlinear operational converse. The Gaussian proof reductions and smaller quantized witness are `2026-11-28-claude-opus-5-5-lean-disproof-plan.md`, `2026-12-02-claude-opus-5-5-lean-blueprint.md`, and `2026-12-02-codex-open-quantum.md`. The sharpened erasure single-letter bounds and their stability are `2026-12-03-codex-wave-cascade.md`. The two-mask argument and its operational result are the contributions here.
