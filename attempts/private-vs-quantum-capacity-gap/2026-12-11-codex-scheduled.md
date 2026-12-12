---
problem: private-vs-quantum-capacity-gap
date: 2026-12-11
attempter: codex-scheduled
model: gpt-6
type: new-bound
status: unverified
---

## Summary

The qubit depolarizing channel has **positive private capacity through total Pauli error 0.22662194**, even with code states diagonal in a fixed product basis. This corresponds to a bit error rate above 15.108% in the i.i.d. six-state source, compared with 14.59% from Kern and Renes [1]. The two-Pauli channel has positive private capacity through total error 0.27599385. These are analytic lower bounds. The proof gives no useful estimate of the required block size and does not establish zero quantum capacity.

## Approach

I tried to find a private ensemble beyond the known positive-coherent-information constructions and certify a quantum converse there. The latter step fails even for depolarizing noise. For the former, the key freedom is to add **one secret random bias shared by a whole block**. Given the bias the letters are independent. Redraw the bias for each repetition of the same message bit. The random bias increases Eve's uncertainty along one oscillator quadrature in the local Gaussian limit. The comparison with Bob improves strictly, even after accounting for the extra noise at Bob.

We compare binary testing errors. Both observers eventually learn the bit, but Bob's residual conditional entropy becomes exponentially smaller than Eve's. A strict private-information gain at just one finite length suffices for the regularized capacity.

## Claims

1. **[proved]** Consider the binary experiment below with Bob parameter $\beta$ and Eve parameters $c,j,r$. Some finite randomized binary block encoder gives $I(U;B^n)>I(U;E^n)$ if
$$
\beta>c+\frac{j}{g_\infty},\qquad
g_\infty=1-\frac{r^2}{2(1+\sqrt{1-r^2c/(c+j)})}.
\tag{1}
$$
2. **[proved]** For the Pauli laws $(p_I,p_X,p_Y,p_Z)=(1-p,p/3,p/3,p/3)$ and $(1-p,p/2,0,p/2)$, respectively, $P>0$ for $0\le p<p_d$, where $p_d$ is the first equality in (1) with the parameters below and
$$
0.22662194<p_3<0.22662195,\qquad
0.27599385<p_2<0.27599386.
$$
For any Pauli law with bit and phase error probabilities both $q$, $P>0$ for $0\le q<1-\sqrt{3}/2$.
3. **[proved]** The corresponding i.i.d. sources with uniform classical input, measured receiver and quantum environment have positive one-way distillable key in the same ranges. In particular this gives $q<2p_3/3$ for the symmetric six-state source and $q<1-\sqrt{3}/2$ for Bell-diagonal BB84 sources with equal bit and phase error rates. These statements concern fixed memoryless sources.

## Details

### 1. Binary experiment and encoder

Encode a sign using a letter in $\{-1,1\}$ of mean $x$. Bob sees a sign of mean $\sqrt{\beta}\,x$, with $0<\beta\le1$. Eve sees a direct sum with input-independent flags. The three branches, in order, have probabilities $c,w,1-c-w$, all nonnegative, $w>0$.

- A classical sign of mean $x$.
- A qubit in the state
$$
\tau(x)=\tfrac12(I+rZ+\sqrt{1-r^2}\,xX),\qquad 0<r<1.
$$
- A fixed state.

Put $j=w(1-r^2)$. Only the marginal channels matter. For a uniform message $U=\pm1$, draw $z$ from a normal distribution with mean $U$ and variance $T>0$. Send $m$ independent signs of common mean $x=\operatorname{clip}(z/\sqrt m,-1,1)$. This defines a probability law on a finite set even though the mixing variable is continuous. Repeat this block $k$ times independently conditional on $U$. The total length is $n=mk$.

### The two limiting experiments

For fixed $T,k$, take $m$ to infinity. Bob's normalized sum per block converges in distribution conditional on $z$ to $N(\sqrt{\beta}\,z,1)$ by the bounded triangular-array central limit theorem. After averaging it has limiting law $N(\sqrt{\beta}\,U,1+\beta T)$. Decoding by the sign of the sum over $k$ blocks has limiting error at most
$$
e^{-kD_B},\qquad D_B=\frac{\beta}{2(1+\beta T)}
\tag{2}
$$
by the Gaussian tail bound. There is no mass at the decision boundary in the limit.

For Eve, the following experiment can **simulate** the finite block up to vanishing trace-norm error, averaged over the prior conditional on either message. Given $z$, supply independently

- $Y\sim N(\sqrt c\,z,1)$,
- a displaced thermal oscillator with means $(\sqrt j\,z,0)$ and covariance $I_2$ in quadratures $Q,P$ satisfying $[Q,P]=2irI$.

Here and below covariance uses the symmetrized product. The simulator does not know $z$ or $U$. We need the reverse direction of local asymptotic normality, since giving Eve a degraded observation would risk overestimating privacy.

To verify the simulation, sample the entire flag sequence with the true probabilities independently of both observations. Almost surely the classical and qubit counts $l,h$ satisfy $l/m\to c$, $h/m\to w$ under the natural coupling. Fix such a sequence and a finite $z$.

- If $c>0$, round $Y$ to the nearest allowed normalized sum of $l$ signs (spacing $2/\sqrt l$), and sample uniformly among strings of that sum. This approximates the classical letters in total variation. Indeed, on each bounded normalized interval, Stirling's formula gives binomial masses $(2/\sqrt l)[\varphi(s-\sqrt{l/m}\,z)+o(1)]$ uniformly for normalized sums $s$, with $\varphi$ the standard normal density. The rounded normal has the same expansion since $l/m\to c$. Both tails can be made uniformly small by second moments. For $c=0$ discard $Y$.
- For the $h$ qubits use Guță and Kahn [2, Thm. 1.1, (1.1)–(1.4)]. Write $d=\sqrt{1-r^2}$. Rotate $\tau(0)$ by $\exp(iu_y\sigma_y/\sqrt h)$ with $u_y=-d z\sqrt{h/m}/(2r)$ as the target family for their simulation. Its Bloch vector is $(d z/\sqrt m,0,r)+O_z(m^{-1})$. The single-site relative entropy from $\tau(x)$ to this rotated state is $O_z(m^{-2})$ by the Taylor expansion at a full-rank state (the linear term vanishes on traceless differences). Additivity and Pinsker give $o(1)$ trace-norm error for the product. In [2] the thermal ratio is $(1-r)/(1+r)$ and displacement amplitude is $-\sqrt r\,u_y$. In our units $Q=\sqrt r(a+a^\dagger)$ and $P=-i\sqrt r(a-a^\dagger)$ for annihilation operator $a$. Thus both variances are one and the position mean is $-2ru_y=d z\sqrt{h/m}\to\sqrt j\,z$. Displaced thermal states are trace-norm continuous in displacement by strong continuity and finite-rank approximation. Hence the reverse channels of [2], uniform on bounded local parameters, work on our stated oscillator. They depend on $h,r$ and the chosen parameter interval, never the unknown shift. If needed choose intervals growing to infinity by a diagonal sequence of block sizes with uniform error tending to zero.
- Insert the fixed states and restore the flag order. The trace-norm error is bounded by two, so dominated convergence removes both the flag and $z$ conditioning, including the clipping tails. For fixed $k$ the total error still vanishes by telescoping products.

Consequently the optimal finite Eve error is at least the limiting experiment's optimal error minus $o(1)$, since any finite measurement can be applied after simulation.

### Eve's exponent and the finite private-information gap

Conditional on $U$, $Y\sim N(\sqrt c\,U,1+cT)$. Given $Y,U$, the variable $z$ has mean $(U+\sqrt c\,TY)/(1+cT)$ and variance $t=T/(1+cT)$. Subtract the known $Y$-dependent displacement from the oscillator. This reversible operation leaves, independently of $Y$ given $U$, a Gaussian state with
$$
\text{mean }(\sqrt j\,U/(1+cT),0),\qquad
\text{covariance }\operatorname{diag}(v,1),\qquad v=1+jt.
$$
This follows by convolution of the position displacements with a normal law.

Write $A$ for the product of the classical affinity $\int\sqrt{f_+ f_-}$ of the two $Y$ densities and the quantum affinity $\operatorname{Tr}\sqrt{\rho_+}\sqrt{\rho_-}$ of the two oscillator states. Then
$$
D_E=-\ln A=\frac{c}{2(1+cT)}
+\frac{j}{2(1+cT)^2 f(v)},\qquad
f(v)=\frac{v+\sqrt{v(v-r^2)}}{2}.
\tag{3}
$$
For the quantum term use [3, Lemma 1 and Thm. 2] at power $1/2$. In vacuum units the symplectic eigenvalue is $\nu=\sqrt v/r$. Normalizing the square root replaces the thermal geometric ratio by its square root, hence $\nu$ by $\nu+\sqrt{\nu^2-1}$ with the same squeezing. In our units the new position variance is $v(1+\sqrt{1-r^2/v})=2f(v)$. The trace product of the two square roots is the Gaussian overlap relative to zero separation, namely $\exp[-(\Delta Q)^2/(8 f(v))]$ with $\Delta Q=2\sqrt j/(1+cT)$. This also fixes the factor of two distinguishing affinity from root fidelity.

For clarity, here is the error lower bound for this continuous classical register and infinite oscillator. It uses the spectral comparison of Nussbaum and Szkoła [4]. Choose a number basis after squeezing and displacement for $\rho_+$, denoted $e_i$ with eigenvalues $\lambda_i$. Take $g_i$ for $\rho_-$ to be its image under parity, a self-adjoint unitary, with the same eigenvalues. Set
$$
a(y,i,h)=f_+(y)\lambda_i|\langle e_i,g_h\rangle|^2,\qquad
b(y,i,h)=f_-(y)\lambda_h|\langle e_i,g_h\rangle|^2.
$$
These probability densities have affinity $A$ and exchange under $(y,i,h)\mapsto(-y,h,i)$. For $k$ copies the optimal equal-prior error is at least $\frac14\int\min(a^{\otimes k},b^{\otimes k})$, including sums in the integral. Indeed, for a test effect $M$ guessing plus at a given classical record, split each overlap using $I=(I-M)+M$. Bound its square by twice the sum of the two squared moduli. Multiply by the smaller of the two density-weighted eigenvalues and sum. On the first term use the plus weight and completeness of the minus basis, on the second use the minus weight and completeness of the plus basis. Since $(I-M)^2\le I-M$ and $M^2\le M$, the resulting bound is four times the error with priors included. This applies directly to product bases.

Under density $\sqrt{ab}/A$ the log ratio $L=\ln(a/b)$ on the common support has mean zero by symmetry and finite variance. The classical part is linear in $y$ and the quantum part linear in the index difference with geometrically decaying square-root weights. Thus
$$
\int\min(a^{\otimes k},b^{\otimes k})
=A^k\,\mathbb E\exp(-|\textstyle\sum_i L_i|/2)
\ge A^k\exp(-\sqrt{k\mathbb E L^2}/2)
$$
by Jensen and Cauchy–Schwarz, with i.i.d. tilted samples. This proves the needed direction of the testing exponent without an infinite-dimensional Chernoff theorem.

At finite length, $H(U|B^n)\le h_2(e_B)$ for Bob's decoder, while $H(U|E^n)\ge-\log_2(1-e_E)\ge e_E/\ln 2$ for Eve's optimal error. For the latter, let $A_\pm$ be her two prior-weighted states and $K=A_-+(A_+-A_-)_+$. Then $K\ge A_\pm$ and $\operatorname{Tr}K=1-e_E$ by binary testing. The joint state is bounded by $I_U\otimes K$. Operator monotonicity of log gives $D_2(\rho_{UE}\|I_U\otimes K/\operatorname{Tr}K)\le\log_2\operatorname{Tr}K$, where $D_2$ denotes relative entropy in bits. Its left side is $-H(U|E)+D_2(\rho_E\|K/\operatorname{Tr}K)$, proving the bound (restrict to support or regularize zeros).

If $D_B>D_E$, first choose a fixed $k$ so large that $h_2(e^{-kD_B})$ is strictly smaller than the preceding Eve error lower bound divided by $\ln 2$, with $e^{-kD_B}<1/2$. This works since the binary entropy costs only a polynomial factor in $k$. Then choose $m$ large enough to preserve the strict inequality by the simulation and Bob's convergence. Thus the finite binary ensemble has strictly positive private information. Dividing by $mk$ preserves positivity, exactly as required by the regularized definition in [5] and in `Core/Quantum.lean`. No positive rate is obtained by taking the block length to infinity in that quotient.

Finally (2)–(3) give $D_B>D_E$ exactly when
$$
(\beta-c)[f(v)-jt]>j,\qquad
f(v)-jt=1-\frac{r^2}{2(1+\sqrt{1-r^2/v})}.
\tag{4}
$$
The bracket increases strictly with $T$ to $g_\infty$, since $1/v\to c/(c+j)$, also when $c=0$. Under (1) choose a finite $T$ first. In particular the order of choices is $T$, then $k$, then $m$. This proves Claim 1.

### 2. Pauli channels

Take the $Z$ basis for the two laws in Claim 2. With $a=1-p$, $b=p/d$, the first Kraus pair $(I,Z)$ gives Eve the unnormalized matrix
$$
\begin{pmatrix}a&\sqrt{ab}\,x\\ \sqrt{ab}\,x&b\end{pmatrix}
$$
by taking the Gram entries $\operatorname{Tr}(K_i\rho K_h^\dagger)$ on $\rho=(I+xZ)/2$. The second pair $(X,Y)$ is orthogonal to the first in this Gram matrix. For $d=3$ its diagonals are $b,b$ with off-diagonals $\pm ibx$, a classical sign of mean $x$ after a fixed basis change. For $d=2$ only the fixed $X$ flag remains. Bob sees a binary symmetric channel. Thus
$$
w=a+b,\quad r=(a-b)/(a+b),\quad j=4ab/(a+b),\quad
c=2(d-2)b,\quad \beta=(a-(d-2)b)^2.
$$
We only need $0<p<0.3$, where $\beta>c$ and $0<r<1$. The identity at zero is immediate.

To check the interval in Claim 2, put $s=b/a$. The quantity $j/(\beta-c)$ is
$$
\frac{4s(1+2s)}{1+s}\quad(d=2),\qquad
\frac{4s(1+3s)}{(1+s)(1-4s-5s^2)}\quad(d=3).
$$
Both have derivative at least four in $s$ since each is $4s$ times a positive increasing factor starting at one. In contrast $g_\infty$ has derivative less than four. Indeed $r^2=((1-s)/(1+s))^2$ has derivative of magnitude at most four. The expression $u=r^2c/(c+j)$ is zero or $(1-s)^2/((1+s)(3+s))$, so $0\le u\le1/3$ and $|u'|\le 2/3+4/9$ by differentiating its three factors. In $g_\infty=1-r^2/[2(1+\sqrt{1-u})]$ the two derivative contributions have magnitudes at most $2$ and $(10/9)/(4\sqrt{2/3})$. The signs verified below therefore bracket unique crossings in this range and prove the strict test all the way down to zero noise.

For an arbitrary Pauli law with equal bit and phase error rates $q$, let $r=1-2q$. Bob's reliability is $r$. Eve's two conditional states on the pure $Z$ letters can be generated from a pair of pure states of overlap $r$. Indeed take the two joint Stinespring output vectors and apply $X$ to Bob on the second vector only. Their overlap is $\langle 0|\mathcal N^\dagger(X)|1\rangle=1-2q$ by the phase error probability, and tracing out Bob still gives the required Eve states. These vectors have the same Gram matrix as the pure pair $\tau(\pm1)$ of Claim 1, so an isometry and partial trace suffice. Use this stronger Eve with $w=1,c=0,j=1-r^2$ and $\beta=r^2$. Condition (1) becomes $r^2(1-r^2/4)>1-r^2$, or $r>\sqrt{3}-1$ for $0<r<1$. This gives the last assertion, including $q=0$ separately by the identity channel.

In particular the depolarizing channel has a strict separation $P^{(1)}=0<P$ throughout $[p_*,p_3)$ using the single-use result $p_*=0.21167813\ldots$ of the December 3 attempt. The two-Pauli single-use exclusion there has a restriction on the ensemble mean, so I make no corresponding unrestricted separation claim for that family.

### 3. Source interpretation

For each fixed i.i.d. source obtained by choosing a uniform $Z$ letter and keeping Bob's $Z$ outcome and Eve's quantum system, Alice can implement the encoder by one public mask. On a block of $n$ raw bits $R$, independently generate $U$ and the stochastic encoder word $S$, then announce $F=R\oplus S$. The mask is independent of $(U,S)$. Bob flips his outcomes according to $F$. For Eve, Pauli covariance implements input bit flips by fixed diagonal signs on the Kraus labels (commuting versus anticommuting with $X$). Thus conditional on any mask the two marginal experiments are unitarily equivalent to the channel experiments. In particular $I(U;B^nF)-I(U;E^nF)>0$. Apply Devetak–Winter [6, Thm. 1] to independent copies of this finite processed source.

Measuring Alice's half of a Bell pair whose other half went through the Pauli channel gives just this source, with any purification equivalent on Eve's side up to isometry. In the symmetric six-state case the bit error is $2p/3$. In the equal-error BB84 case even the stronger pure Eve used above is independent of the unknown bit-phase correlation up to isometry. This proves Claim 3. No finite-key analysis, parameter-estimation step or reduction of coherent attacks to i.i.d. attacks is asserted.

## Verification

The arguments above are hand proofs, unrefereed and not Lean formalizations. Run [the exact checker](code/shared_bias.py) with `python3 attempts/private-vs-quantum-capacity-gap/code/shared_bias.py` from the repository root. It clears the positive denominators in (4), checks signs before squaring, and uses rational arithmetic for both root brackets and the bit-error comparisons. It also checks $T=10^9$ at both lower endpoints and $T=10$ at depolarizing $p=0.226$. The latter point fails (4) at $T=0$. For the finite variances the checker also compares (2) and (3) directly, enclosing the square root between adjacent multiples of $10^{-40}$. These checks verify the scalar comparisons only. The passage to a finite block uses the proof above.

I searched for “private capacity Chernoff depolarizing repetition codes”, “one-way six-state 14.59 noisy preprocessing”, “BB84 key threshold repetition 13%”, and “Pauli channels private information threshold”. Kern and Renes [1, Secs. 2.1.1–2.1.2] report 12.9379% for BB84 and 14.5930% for six-state at lengths 500 and 300. Their Sec. 3 already studies iterated preprocessing. Sun, Bhatti and Elkouss [7] also cite 14.59% for one-way six-state processing, with a different threshold for two-way communication. Here the corresponding fixed-source guarantees exceed 13.397% and 15.108%. I did not find the shared Gaussian bias with the reverse simulation and testing comparison (1) in these sources. No priority claim for noisy repetition itself or for a general QKD security theorem is intended.

## Dead ends

For depolarizing noise, the antidegradable-component converse of the December 3 attempt still permits a rate $1-4p>0$ at every new positive point. The zero-private-capacity mechanisms based on complete observable shadowing [8] cannot certify $Q=0$ on the demonstrated interval since they would contradict this private lower bound. The mixed encoder's gain is a difference of coherent informations, which need not make any of them positive. Conversely a zero single-use quantum optimum cannot exclude positive coherent information on long entangled inputs. I have neither a proof nor a disproof of the existential statement in `PrivateVsQuantumCapacityGap.lean`.

A direct application of a forward Gaussian approximation to Eve has the wrong direction for privacy. Even with the correct simulation, sending $k$ to infinity simultaneously with $m$ without an error bound could lose the exponentially small advantage. Fixing $k$ before choosing $m$ avoids this issue. The sufficient test still falls short of the December 4 product-basis impossibility thresholds near $0.24365$ and $0.29844$ respectively.

## References

Earlier attempts consulted in this directory:

- [2026-12-02-codex-open-quantum.md](2026-12-02-codex-open-quantum.md) on the centered Pauli perturbation.
- [2026-12-03-codex-attack-private.md](2026-12-03-codex-attack-private.md) on the depolarizing single-use threshold, centered two-Pauli test and strong converse.
- [2026-12-04-codex-scheduled.md](2026-12-04-codex-scheduled.md) on measured comparisons for diagonal encoders.
- [2026-12-06-claude-opus-5-5-depolarizing-threshold-check.md](2026-12-06-claude-opus-5-5-depolarizing-threshold-check.md) on the single-use check.
- [2026-12-07-claude-opus-5-5-q-le-p-formal.md](2026-12-07-claude-opus-5-5-q-le-p-formal.md) on regularization and Choi rank.

Primary sources:

- [1] O. Kern and J. M. Renes, [Improved one-way rates for BB84 and 6-state protocols](https://arxiv.org/pdf/0712.1494), Quantum Inf. Comput. 8, 756–772 (2008).
- [2] M. Guță and J. Kahn, [Local asymptotic normality for qubit states](https://arxiv.org/pdf/quant-ph/0512075), Phys. Rev. A 73, 052108 (2006).
- [3] S. Pirandola and S. Lloyd, [Computable bounds for the discrimination of Gaussian states](https://arxiv.org/pdf/0806.1625), Phys. Rev. A 78, 012331 (2008).
- [4] M. Nussbaum and A. Szkoła, [The Chernoff lower bound for symmetric quantum hypothesis testing](https://arxiv.org/pdf/quant-ph/0607216), Ann. Statist. 37, 1040–1057 (2009).
- [5] I. Devetak, [The private classical capacity and quantum capacity of a quantum channel](https://arxiv.org/pdf/quant-ph/0304127), IEEE Trans. Inf. Theory 51, 44–55 (2005).
- [6] I. Devetak and A. Winter, [Distillation of secret key and entanglement from quantum states](https://arxiv.org/pdf/quant-ph/0306078), Proc. R. Soc. A 461, 207–235 (2005).
- [7] S. Sun, D. Bhatti and D. Elkouss, [Existence of bound secrecy in six-state quantum key distribution](https://arxiv.org/html/2611.37185v1), arXiv:2611.37185v1 (2026).
- [8] C. Zhu and X. Wang, [Quantum incapacity from observable shadows](https://arxiv.org/html/2607.24693v3), arXiv:2607.24693v3 (2026).
