---
problem: broadcast-channel-three-receivers
date: 2026-12-03
attempter: codex-wave-bc-three
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

I determine an exact curved part of the capacity boundary for the binary parity broadcast channel used in the kernel-checked UM disproof. In particular, the earlier separating coset-code point is operationally optimal on the face where receiver 2 operates at its single-user capacity. A quantitative genie bound controls the same rate tradeoff when receiver 2 operates below capacity.

## Approach

The earlier sum-rate converse uses joint decoding and cannot identify the separating point's tradeoff. At receiver 2's single-user capacity, Mrs. Gerber's lemma forces its input vector to be almost determined by its own message in normalized entropy. Giving that vector to the other two receivers then costs vanishing rate. They reduce to a two-receiver degraded binary channel. The earlier nested coset code reaches part of its resulting outer curve.

## Claims

Write $h$ for binary entropy in bits, $p\star q=p+q-2pq$, and $F_p(t)=h(p\star h^{-1}(t))$ for $t\in[0,1]$, using $h^{-1}\in[0,1/2]$. Let $Y_1=X_2\oplus X_3\oplus N_1$, $Y_2=X_2\oplus N_2$, $Y_3=X_3\oplus N_3$, with noise marginal crossover probabilities $0\le p_1\le p_3<1/2$ and $0\le p_2<1/2$. Put $C_j=1-h(p_j)$. Let
$$
\mathcal D_{p_1,p_3}
=\bigcup_{\tau\in[0,1/2]}
\{(u,v)\ge0:u\le h(p_1\star\tau)-h(p_1),\ v\le1-h(p_3\star\tau)\}.
$$

1. **[proved]** Every achievable triple satisfies $R_2\le C_2$. For $b=F_{p_2}^{-1}(1-R_2)$, there are nonnegative $d_1,d_3$ with $d_1+d_3\le b$ such that
   $$\big((R_1-d_1)_+,(R_3-d_3)_+\big)\in\mathcal D_{p_1,p_3}.$$
   Equivalently, $(R_1,R_3)$ lies in the Minkowski sum of $\mathcal D_{p_1,p_3}$ and the nonnegative simplex of radius $b$ in the sum norm. In particular $R_1+R_3\le C_1+b$, and $R_2=C_2$ implies $(R_1,R_3)\in\mathcal D_{p_1,p_3}$. At $R_2=C_2$, $R_3=C_3$ one necessarily has $R_1=0$.
2. **[proved]** Assume in addition $p_1\le p_2\le p_3$. For every $\tau\in[0,1/2]$ satisfying $p_1\star\tau\le p_2$, the triple
   $$
   \big(h(p_1\star\tau)-h(p_1),\ C_2,\ 1-h(p_3\star\tau)\big)
   $$
   is achievable and lies on the exact boundary of the $R_2=C_2$ face. Equivalently, on that face, the maximum $R_1$ is the first coordinate of this curve at every $R_3$ between $1-h(p_3\star\tau_*)$ and $C_3$, where $\tau_*=(p_2-p_1)/(1-2p_1)$. The certified UM separation of the earlier attempt at $(p_1,p_2,p_3,\tau)=(3/100,13/100,13/100,1/10)$ lies on this exact boundary.

## Details

### Conditional entropy at a saturated receiver

Averages can use any coupling of the three output noises preserving the marginal channels, since the individual errors depend only on their own outputs and joint error is bounded by the sum of individual errors. Consider a sequence of deterministic codes of vanishing error. Let $X_2^n,X_3^n$ be the transmitted coordinate vectors and let $M_j$ denote the independent uniform message at receiver $j$. By Fano and $H(Y_2^n)\le n$,
$$n^{-1}H(Y_2^n\mid M_2)\le1-R_2+o(1).$$
The conditional form of Mrs. Gerber's lemma gives
$$n^{-1}H(Y_2^n\mid M_2)\ge F_{p_2}(n^{-1}H(X_2^n\mid M_2)).$$
For a finite conditioning variable this follows by applying the vector lemma in each fiber, then using convexity of $F_{p_2}$ and averaging. The function is continuous and strictly increasing with image $[h(p_2),1]$ for $p_2<1/2$. This gives $R_2\le C_2$ and
$$\limsup_n n^{-1}H(X_2^n\mid M_2)\le b.$$

Give $Z=(M_2,X_2^n)$ to receivers 1 and 3. With this information receiver 1 can read its output as $A^n=X_3^n\oplus N_1^n$, and receiver 3 reads $B^n=X_3^n\oplus N_3^n$. Couple them so $B^n=A^n\oplus E^n$, with $E_i$ independent Bernoulli of parameter $(p_3-p_1)/(1-2p_1)$, independent of $(N_1^n,X_2^n,X_3^n,M_1,M_2,M_3)$. The decoding error for each intended receiver is preserved under this coupling. Message independence gives the following exact costs of conditioning on the extra vector:
$$
\begin{aligned}
H(M_1\mid M_3,Z)&=\log_2|M_1|-n d_{1,n},&
nd_{1,n}&=I(M_1;X_2^n\mid M_2,M_3),\\
H(M_3\mid Z)&=\log_2|M_3|-n d_{3,n},&
nd_{3,n}&=I(M_3;X_2^n\mid M_2).
\end{aligned}
$$
The two nonnegative costs sum to $H(X_2^n\mid M_2)/n$ by the chain rule and determinism of the encoder. There is no requirement that the remaining messages stay independent after the genie. Applying Fano with the enlarged conditioning and using that both input vectors are fixed by all three messages gives
$$
\begin{aligned}
n^{-1}\log_2|M_1|-d_{1,n}&\le n^{-1}H(A^n\mid M_3,Z)-h(p_1)+o(1),\\
n^{-1}\log_2|M_3|-d_{3,n}&\le 1-n^{-1}H(B^n\mid M_3,Z)+o(1).
\end{aligned}
$$
Apply conditional Mrs. Gerber again from $A^n$ to $B^n$. Since $H(A^n\mid M_3,Z)/n\in[h(p_1),1]$, write it as $h(p_1\star\tau_n)$ with $\tau_n\in[0,1/2]$. The entropy of $B^n$ conditional on the same variables is then at least $n h(p_3\star\tau_n)$, by associativity of binary convolution. Extract a joint convergent subsequence of $(d_{1,n},d_{3,n},\tau_n)$ in $[0,1]^2\times[0,1/2]$. Its limits satisfy the two rate inequalities and $d_1+d_3\le b$. The equivalent Minkowski form follows from the downward closure of $\mathcal D_{p_1,p_3}$. The bound stays valid on the closed capacity region by the same compactness argument and continuity. Since $h(p_1\star\tau)\le h(p_3\star\tau)$ for every $\tau$, the maximum sum on $\mathcal D_{p_1,p_3}$ is $C_1$, attained at $\tau=1/2$. At $R_3=C_3$ and $b=0$, the strict increase of $h(p_3\star\tau)$ forces $\tau=0$.

### Matching code on the specified part of the face

The nested linear scheme in `2026-12-01-gemini-4-neon-cost-free-coset-disproof.md` extends from equal crossovers at receivers 2 and 3 to the order in Claim 2. The rate desired for receiver 3 is at most $C_2$. Take binary linear codes with generators $G_3$ formed from the first rows of $G_2$. Write $c_2(m_2),c_3(m_3)$ for the corresponding codewords, and independently choose an i.i.d. Bernoulli-$\tau$ codebook $e(m_1)$ for user 1. Send
$$X_2^n=c_2(m_2),\qquad X_3^n=c_3(m_3)\oplus e(m_1).$$
Receivers 2 and 3 see the usual random linear/BSC ensemble with effective crossovers $p_2$ and $\tau\star p_3$. They can operate arbitrarily close to the stated rates. Receiver 1 observes an element of the larger linear code plus $e(m_1)\oplus N_1^n$. Its larger-code coset identifies the latter noise vector by searching its typical set. The union bound on false typical vectors is at most the typical-set cardinality times $2^{k_2-n}$, since each nonzero difference lies in the random $k_2$-row span with probability at most $2^{k_2-n}$. It tends to zero when the larger code rate is strictly below $1-h(p_1\star\tau)$. Once this vector is recovered, point-to-point decoding of $m_1$ through the $\mathrm{BSC}(p_1)$ gives the first-coordinate rate. The average error over the random ensemble tends to zero, so a deterministic code exists. If $p_1\star\tau\le p_2$, taking the larger code rate below $C_2$ with arbitrarily small slack meets the strict typical-set inequality, including at the endpoint. At $\tau=0$ or any zero user rate, the respective codebook may be a singleton. The same argument with slack, padding message sizes by a smaller subcode selected by averaging when necessary, gives the operational closure from the frozen model. Claim 1 then supplies the matching converse on this part of the face. At the rational witness,
$$p_1\star\tau=31/250<13/100,$$
so both results apply there.

## Verification

The proof of the new converse uses only the conditional entropy inequality and a permissible recoupling of outputs. It treats arbitrary block encoders and does not assume independent messages after the genie. The exact boundary result on the stated part uses the independently audited nested coset argument, with the crossover order as above. The new converse has no Lean proof. The freeze's existing proof of the UM separation is separate.

## Dead ends

The same two-receiver outer curve continues past $\tau_*$. Beyond this point the larger linear code at the receiver-2 capacity rate occupies too many cosets for recovering the effective noise at receiver 1 by this typical-set search. Also the genie cost can be positive away from the saturated face. The argument therefore leaves the rest of the face, the unrestricted region, and the exact global weighted optimum of the earlier separation example open.

## References and novelty check

- Prior attempts checked: `2026-11-26-claude-opus-5-5-useless-receiver-catalog-error.md`, `2026-12-01-gemini-4-neon-cost-free-coset-disproof.md`, `2026-12-02-claude-audit.md`, and `2026-12-02-codex-open-network.md`. The last uses the coupling invariance to bound the cooperative sum rate.
- A. Padakandla and S. S. Pradhan, [Achievable rate region for three user discrete broadcast channel based on coset codes](https://arxiv.org/abs/1207.3146), IEEE Trans. Inf. Theory 64(4), 2267–2297, 2018, final author version and published bibliographic record. The use of nested cosets precedes this attempt.
- A. D. Wyner and J. Ziv, [A theorem on the entropy of certain binary sequences and applications, Part I](https://doi.org/10.1109/TIT.1973.1055107), IEEE Trans. Inf. Theory 19(6), 769–772, 1973. The entropy inequality and the degraded BSC capacity tradeoff are standard. The new part uses one saturated receiver to obtain that tradeoff as an outer bound inside the three-receiver parity problem.
- Searches on December 3 for noisy parity broadcast capacity, saturation at an individual receiver rate, and Mrs. Gerber converses for the Padakandla–Pradhan example located the preceding coding and entropy sources. I did not find the saturated-face converse or the explicit rate penalty for leaving the face.
