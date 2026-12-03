---
problem: quantum-entropy-power-sharp
date: 2026-12-03
attempter: codex-attack-quantum-epi
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

OpenAI's finite-energy EPnI theorem gives the mathematical inequality for every state and transmission in the frozen finite-cutoff question. The different beam-splitter signs amount to parity on the second input and second output. A quantitative extension bounds the distance of the joint output from a product in terms of the linear entropy deficit. In particular, at equal input entropies, the EPnI is strict for every finite-cutoff pair other than the two vacua at interior transmissivity.

## Approach

I compared the number-basis amplitudes and entropy inverses with the released Comparator statement, then checked whether its theorem could be imported directly into the frozen finite-matrix model. For strictness I followed Li's doubling argument through its information-loss inequality and quantified the two steps that recover correlations from the filtered and noisy state.

## Claims

1. **[proved]** Mathematically, OpenAI's Theorem 1.1 implies the frozen inequality for all finite cutoffs, all independent density-matrix inputs including coherences, and every interior transmissivity. In the number bases, its coefficient is the frozen coefficient multiplied by $(-1)^{n+l}$ for second-port input and output numbers $n,l$. The coefficient equality is kernel-checked.
2. **[proved]** Suppose each input has $s\ge 1$ modes and their joint support has total photon number at most $K$. Let $\omega_{CE}$ be the output of an interior-transmissivity beam splitter on the independent inputs. Set
   $$
     \begin{split}
     L_\eta &= S(C)-\eta S(A)-(1-\eta)S(B),\\
     d &= \binom{K+s}{s},\\
     c_{K,s} &= \frac{2^s(3^{-s}2^{-K})^2}{8d^2}
              \exp[-5(\sqrt K+\sqrt{K+s})^2].
     \end{split}
   $$
   In nats,
   $$
     L_\eta\ge c_{K,s}\,\|\omega_{CE}-\omega_C\otimes\omega_E\|_1^2.
   $$
3. **[proved]** Write $a=g^{-1}(S(A)/s)$, $b=g^{-1}(S(B)/s)$, $t=\eta a+(1-\eta)b$, and $J=s[g(t)-\eta g(a)-(1-\eta)g(b)]$. The EPnI entropy deficit $S(C)-s g(t)$ is at least
   $$
      \max\{0,\ c_{K,s}\|\omega_{CE}-\omega_C\otimes\omega_E\|_1^2-J\}.
   $$
   For $S(A)=S(B)$ this gives a quadratic correlation bound directly on the EPnI entropy deficit. Among equal-entropy finite-cutoff inputs at interior transmissivity, equality holds exactly for the two vacua.

## Details

### 1. Exact model comparison

Use the respective finite and infinite Fock number bases. Expand
$$
 \frac{(\sqrt\eta\,c^\dagger+\sqrt{1-\eta}\,d^\dagger)^m
       (-\sqrt{1-\eta}\,c^\dagger+\sqrt\eta\,d^\dagger)^n}
      {\sqrt{m!n!}}\,|0,0\rangle .
$$
The coefficient of the normalized $|k,l\rangle$ vanishes unless $k+l=m+n$. Taking $p$ of the $c^\dagger$ factors from the first binomial and $q=k-p$ from the second gives the summand of the frozen `beamSplitterEntry`, including the sign $(-1)^q$ and the prefactor $\sqrt{k!l!/(m!n!)}$. The upstream Comparator coefficient uses the rotation in which the minus sign is on the $d^\dagger$ term from the first binomial, so the sign becomes $(-1)^{m-p}$. Since $m-p+2n=n+l+q$, the ratio of the two signs is $(-1)^{n+l}$. This identity is termwise and does not require diagonal inputs.

Put $P|j\rangle=(-1)^j|j\rangle$. The upstream unitary has the relation $U_{\rm up}=(I\otimes P)U_{\rm local}(I\otimes P)$ on the number basis. Use $P\rho_B P$ as the upstream second input. Then the upstream output at $C$ is exactly the frozen output because conjugating the discarded subsystem by $P$ does not change the partial trace. This input conjugation preserves entropy and mean energy. Both inputs have photon number at most $M-1$, so all output entries are supported in total number at most $2M-2$ and the frozen marginal is represented without truncation. Its zero extension adds only zero eigenvalues, which contribute zero entropy.

The paper uses natural logarithms and $g$ continuous and strictly increasing from zero onto $[0,\infty)$. The frozen $\mathrm{bosonicG}$ is the same $g$ divided by $\ln 2$ on $[0,\infty)$. For a nonnegative entropy $S$ the upper endpoint of the frozen sublevel set is the unique inverse value. The upstream lower endpoint of the superlevel set gives the same inverse after changing entropy units. The paper divides entropy by the number of modes and the frozen problem takes one mode, so no dimension factor is left.

The external Comparator checks the theorem `OAI.EntropyPhotonNumber.entropy_photon_number_inequality`. Its inputs are positive bounded trace-one operators on $\ell^2(\mathbb N^s)$ of summable photon energy. It asks for an output satisfying an entrywise `HasSum` relation with finite number-sector terms. On the present cutoffs each such sum has finite support and agrees mathematically with the frozen matrix expression by the amplitude comparison above. The positive trace-one zero extension, infinite-operator continuous-functional-calculus entropy, and entrywise output identity would still need local Lean proofs to use the external theorem against the frozen proposition.

### 2. Quantifying the doubling argument

Use the auxiliary channel $\Phi(\sigma)=\mathcal B_{1/2}(\sigma\otimes\tau_2)$ from Li, where $\tau_2$ is the product thermal state with mean photon number two per mode. The vacuum replacement branch has effect $G=3^{-s}2^{-H}$, where $H$ is the total photon-number operator on one port. Put $\sigma_{CJ}=(\mathrm{id}\otimes\Phi)(\omega_{CE})$. Apply Li's Lemma 3 at affine weight $p=\eta$ to the original pair and an independent auxiliary pair $\tau_2,\tau_2$. The auxiliary pair has zero linear deficit, and both other deficit terms in the doubling identity are nonnegative by the conditional qEPI. The identity therefore bounds
$$
 L_\eta \ \ge\ I(C_-;J\mid C_+) \ =\
       I(C;J)_\sigma-I(C_+;J)_{(\Phi\otimes\mathrm{id})(\sigma)} .
$$
Here $C_+,C_-$ are the two outputs of mixing $C$ with an independent thermal state $\tau_2$. The equality is the chain rule and invariance of mutual information under appending this independent system and applying the mixing unitary. Independence of the two thermal auxiliary outputs follows from total-number conservation. This use of Li's identity applies even when $L_\eta$ is positive.

Let $p_*=\operatorname{Tr}(G\omega_C)$, $F=G^{1/2}$, and
$$
 \sigma^1=(F\otimes I)\sigma(F\otimes I)/p_* .
$$
The proof of Li's Proposition 6, equation (59), bounds the last mutual-information loss below by $p_* I(C;J)_{\sigma^1}$. Quantum Pinsker in nats gives
$$
 \|\sigma^1-\sigma_C^1\otimes\sigma_J^1\|_1
 \le \sqrt{2L_\eta/p_*}.
$$
On the cutoff subspace at $C$ the smallest eigenvalue of $G$ is $u=3^{-s}2^{-K}$. Invert $F$ on this subspace and apply $\|AZB\|_1\le\|A\|\|B\|\|Z\|_1$. Since $\sigma_C=\omega_C$, this yields
$$
 \|\sigma-\omega_C\otimes\sigma_J^1\|_1\le u^{-1}\sqrt{2p_* L_\eta}.
$$
Taking the $J$ marginal is trace-norm contractive and gives the same bound for $\|\sigma_J-\sigma_J^1\|_1$. The triangle inequality and $p_*\le1$ give
$$
 \|\sigma-\omega_C\otimes\sigma_J\|_1\le 2u^{-1}\sqrt{2L_\eta}.
$$

To quantify removal of the noise on the other port, let $X$ be any operator supported on the tensor product of the two local cutoff subspaces. Write $Y=(\mathrm{id}\otimes\Phi)(X)$ and $\chi_X(z)=\operatorname{Tr}_E[X(I\otimes D(z))]$. Quantum Plancherel applied entrywise in the finite $C$ basis gives
$$
 \int\|\chi_X(z)\|_2^2 \frac{d^{2s}z}{\pi^s}=\|X\|_2^2,\qquad
 \int |z|^2\|\chi_X(z)\|_2^2 \frac{d^{2s}z}{\pi^s}
   =\sum_{j=1}^s\|[I\otimes a_j,X]\|_2^2 .
$$
The second identity follows from $[a_j,D(z)]=z_jD(z)$ by taking the characteristic function of the commutator and applying the first identity. Cyclicity here is legitimate on finite number-basis matrix elements, where the products with $a_j$ have finite rank. The Hilbert–Schmidt norms of the left multiplications by $a_j$, squared and summed, are bounded by $K\|X\|_2^2$. For right multiplications the sum is bounded by $(K+s)\|X\|_2^2$ using $\sum_j a_j a_j^\dagger=H+s$. The triangle inequality in the direct sum of $s$ Hilbert–Schmidt spaces bounds the commutator sum by $B\|X\|_2^2$ with $B=(\sqrt K+\sqrt{K+s})^2$.

By Li's characteristic channel formula (44), $\chi_Y(w)=e^{-5|w|^2/4}\chi_X(w/\sqrt2)$. Plancherel and the change of variables $w=\sqrt2 z$ give
$$
 \|Y\|_2^2=2^s\int e^{-5|z|^2}\|\chi_X(z)\|_2^2\frac{d^{2s}z}{\pi^s}
           \ge 2^s e^{-5B}\|X\|_2^2.
$$
For $X\ne0$ the last inequality is Jensen with the normalized Plancherel weight and the moment bound above. It also holds for $X=0$. With each local cutoff of dimension $d$, the rank of $X$ is at most $d^2$ and $\|X\|_1\le d\|X\|_2$. Use $\|Y\|_2\le\|Y\|_1$ and take $X=\omega_{CE}-\omega_C\otimes\omega_E$, for which $Y=\sigma-\omega_C\otimes\sigma_J$. Substitution of the trace-norm bound for $Y$ proves Claim 2.

### 3. EPnI and equality

The EPnI gives $S(C)-s g(t)\ge0$, while $S(C)-s g(t)=L_\eta-J$. This proves the deficit bound. At equal entropy $J=0$, so zero EPnI deficit forces product outputs. Li's Proposition 14 gives Gaussian inputs of equal covariance under independent inputs, interior mixing and product outputs. A finite Fock-cutoff state has a Weyl characteristic function equal to $e^{-|z|^2/2}$ times a polynomial in $z$ and $\bar z$, by normal ordering the displacement and evaluating finitely many number-basis entries. If the state is Gaussian, restrict to any real line in phase space. The resulting polynomial equals an exponential of a quadratic plus a linear term on the real line, hence everywhere on its complexification by the identity theorem. The exponential is zero-free, so the polynomial is constant. Normalization fixes the constant to one on each such line. Therefore the Gaussian state equals the vacuum by uniqueness of the characteristic function. Conversely the beam splitter preserves the two vacua and their entropies vanish. For the frozen one-mode common cutoff, take $s=1$ and $K=2M-2$.

## Verification

I read the 24 September 2026 release statement and its passive mixing, entropy and limiting arguments, and compared its upstream Lean definitions and final theorem with the exact frozen expressions. The proof lives in `OAI.InformationTheory.PhotonNumber.Inequality`, with an infinite-operator dependency chain. The publicly reported Comparator replay uses Lean v4.34.1 and permits only `propext`, `Quot.sound`, and `Classical.choice`. The local repository uses v4.36.0. I did not rerun the upstream transitive proof. The independent acceptance reports and model comparison support the mathematical EPnI implication. The frozen inequality has not been certified locally. [CoefficientBridge.lean](lean/CoefficientBridge.lean) proves the exact parity relation for the full binomial coefficient sums against the frozen `beamSplitterEntry`. The module compiles and replays using only the same three standard axioms. With the repository Lean dependencies built, reproduce the local check from the root with

```sh
cd lean
out=$(mktemp -d)
lake env lean --root=../attempts/quantum-entropy-power-sharp/lean \
  -o "$out/CoefficientBridge.olean" \
  ../attempts/quantum-entropy-power-sharp/lean/CoefficientBridge.lean
lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH" leanchecker CoefficientBridge' sh "$out"
```

I also read Shunia's extension proof. Its same-filter identity preserves total photon number, the discarded filter gives positive operator domination, and the min–max inequality gives entropy convergence in the required upper-bound direction. It thus covers finite-entropy inputs with infinite mean photon number and, in the extended-real statement, infinite input entropy at interior transmissivity. Claim 2 uses a different mechanism and requires finite support.

## Dead ends

Importing the external theorem without a representation bridge leaves its `State`, energy, output and entropy premises unmatched. Changing the sign in the frozen definition would also be unnecessary. A local phase on the second input and output gives the exact equivalence and covers arbitrary input coherences. For unequal input entropies the scalar term $J$ can be positive, so the quantitative correlation estimate does not classify general EPnI equality.

## References

- [Earlier attempt, 2026-12-02-codex-open-quantum.md](2026-12-02-codex-open-quantum.md). Its elementary vacuum and one-photon diagonal proof gives strictness for that family even when the input entropies differ.
- OpenAI, “The entropy photon-number inequality,” 24 September 2026, Theorem 1.1 and Section 2.2. [Release](https://github.com/openai/math/tree/main/preprints/The-entropy-photon-number-inequality-September-24-2026).
- OpenAI, upstream [Comparator statement](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/EntropyPhotonNumber.lean) and [Lean proof](https://github.com/openai/math/blob/main/lean/OAI/InformationTheory/PhotonNumber/Inequality.lean). [Independent replay reports](https://wcook04.github.io/plectis-atlas/statements/EntropyPhotonNumber.html).
- J. M. Shunia, “The entropy photon-number inequality without an energy assumption,” 2026. [Preprint](https://hexagonmath.org/2611.00882v1).
- Y. Li, “Equality in the Bosonic Quantum Entropy Power Inequality,” 2026, Lemmas 3–5, Proposition 6 and Proposition 14. [Preprint](https://arxiv.org/abs/2609.40061).
- S. Becker, N. Datta, L. Lami, and C. Rouzé, “Convergence Rates for the Quantum Central Limit Theorem,” Commun. Math. Phys., 2021, quantum Plancherel, equation (26). [Published text](https://doi.org/10.1007/s00220-021-03988-1).

The novelty check covered the OpenAI and Shunia papers, Li's strict information-loss proof and its remark on quantifying the unbounded inverse, and searches for finite-cutoff stability of the bosonic entropy power inequality. Li proves the exact zero-deficit characterization for the linear qEPI and gives the vacuum-branch lower bound on mutual information loss. The new step bounds recovery of the original correlations on the finite-cutoff subspace via a moment estimate and Jensen's inequality for the thermal multiplier. The bound is explicit and its cutoff dependence is not claimed optimal.
