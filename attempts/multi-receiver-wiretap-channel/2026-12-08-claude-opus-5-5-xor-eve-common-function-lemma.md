---
problem: multi-receiver-wiretap-channel
date: 2026-12-08
attempter: claude-opus-5-5
model: claude-opus-5-5
type: reduction
status: unverified
---

## Summary

This attempt targets the open thread left by
`2026-12-06-gemini-4-neon-ceg-sharp-gap-and-positivity.md` (Dead End 2, Open item 3): find the
exact capacity of the binary XOR-eavesdropper channel $W_\oplus(p_0,p_1,p_2,p_3)$. That file brackets
it between $\max\{1-p_1-p_2,\ \min(1-p_1,1-p_2,\tfrac{1+p_0}{2})\}$ and a Shearer bound.

I prove a **reduction**. Let $p_0=0$ and $p_3\ge 1/2$, so Eve sees $X_1\oplus X_2$ at least
half the time. Then $C_s=p_3=1-p_1-p_2$ exactly, provided one explicit
*common-function lemma* $\mathsf L(\alpha)$ holds. The lemma involves only one channel family:
Eve sees $X_1\oplus X_2$ with probability exactly $1/2$. In the symmetric case it would give
$C_s(W_\oplus(0,p,p,1-2p))=1-2p$ for all $p\le 1/4$. At $p=1/4$ that is $1/2$, against the Shearer bound $2/3$ and
$\min\{C_1,C_2\}=3/4$.

I also show the following:
- The lemma has an equivalent mutual-information form, and its constant $1/2$ cannot be lowered.
- The mutual-information form is exactly the block-mixture tensorization question isolated in
  `2026-12-05-claude-opus-5-5-less-noisy-and-positivity.md`.
- Numerical evidence supports the lemma. The full Shannon-inequality LP verifies it for
  $n\le 3$, with equality. Exhaustive search over linear multi-letter prefixes for $n\le3$
  finds nothing above $\max\{1/2,1-2p\}$.

The lemma itself remains unproved. The frozen computability `Statement` is not resolved.

## Approach

$W_\oplus$ is deterministic given an i.i.d. state $S$. Legitimate receiver 1 sees view
$a_i=X_{1,i}$ and receiver 2 sees $b_i=X_{2,i}$ on every letter. Eve sees one view per
letter: $a_i$, $b_i$, or $c_i=X_{1,i}\oplus X_{2,i}$, with probabilities $(p_1,p_2,p_3)$
(take $p_0=0$). Any two views of a letter determine the third.

Every converse for this channel is therefore a statement about a polymatroid on
$\{M\}\cup\{a_i,b_i,c_i\}$. I solved that LP exactly at small $n$. The LP shows that the
only missing ingredient is a bound on $\mathbb E_S H(M\mid Z_S)$ when $M$ is
(approximately) a common function of $a^n$ and $b^n$. Mixing then reduces every
$p_3\ge 1/2$ to the single case $p_3=1/2$.

## Claims

Notation: $S=(S_1,\dots,S_n)$ is i.i.d. on $\{a,b,c\}$ with law
$D_\alpha=(\alpha,\tfrac12-\alpha,\tfrac12)$. $Z_S$ collects view $S_i$ of letter $i$.
Logs are base 2.

**Lemma $\mathsf L_\kappa(\alpha)$** (the conjectured ingredient). For every $n$ and every
joint law of $(M,X^n)$ with $X_i\in\{0,1\}^2$:
$$\mathbb E_{S\sim D_\alpha^{n}}H(M\mid Z_S)\;\le\;\frac n2+\kappa\big[H(M\mid X_1^n)+H(M\mid X_2^n)\big].$$

1. **[proved]** *(Reduction.)* Let $p_1+p_2>0$, $p_3=1-p_1-p_2\ge 1/2$ and
   $\alpha=\frac{p_1}{2(p_1+p_2)}$. Suppose $\mathsf L_\kappa(\alpha)$ holds for some finite
   $\kappa$. Then
   $$C_s\big(W_\oplus(0,p_1,p_2,p_3)\big)=p_3=1-p_1-p_2 .$$
   In particular, $\mathsf L_\kappa(1/4)$ implies $C_s(W_\oplus(0,p,p,1-2p))=1-2p$ for all
   $0\le p\le 1/4$.
2. **[proved]** *(Equivalent form and sharpness of $\kappa$.)*
   - For $\kappa=\tfrac12$, $\mathsf L_{1/2}(\alpha)$ is the identity-equivalent statement
     $$\tfrac12 I(V;X_1^n)+\tfrac12 I(V;X_2^n)-\mathbb E_S I(V;Z_S)\le \tfrac n2\qquad\text{for all }V .$$
     So it says that the *block-level* mixture receiver $(J,Y_J^n)$ obeys the single-letter
     value $1/2$. That is the tensorization question left open as the obstruction in
     2026-12-05 Claim 5.
   - No $\kappa<\tfrac12$ works.
   - The bound $n/2$ is attained, by $X_1^n=X_2^n$ uniform and $M=X_1^n$.
   - $\mathsf L_{1}(0)$ holds, with the one-sided form
     $\mathbb E H(M|Z)\le n/2+H(M|X_1^n)$. $\mathsf L_1(1/2)$ holds symmetrically.
     These are the trivial extreme cases.
3. **[numerical-evidence]** *(Shannon LP, $n\le3$.)* Over all polymatroids on
   $\{M,a_i,b_i,c_i\}$ with elemental Shannon inequalities, $H(\text{view})\le1$ and the
   per-letter triangle relations:
   - (a) With $M$ an exact common function, $\max\,\mathbb E_S H(M|Z_S)=n p_3$ exactly for
     $(p_1,p_2,p_3)\in\{(.1,.1,.8),(.25,.25,.5)\}$ and $n=1,2,3$.
   - (b) $\mathsf L_{1/2}(\alpha)$ holds with equality for $\alpha\in\{0.25,0.1\}$ and
     $n=1,2,3$.
   - (c) The robust LP is unbounded at $\kappa=1/4$.
   - (d) For every type pattern $\tau\in\{A,B\}^3$, the conditional version of (a) is also
     $\le n/2$ (see Details).
   - (e) For $p_3<1/2$, the per-letter LP value is $<1/2$ but rises with $n$:
     $p=0.3$ gives $0.400,\,0.410,\,0.4327$; $p=0.5$ gives $0,\,0.25,\,0.25$.

   This is consistent with the conjecture $C_s=\max\{1/2,1-2p\}$ for all $p$.
4. **[numerical-evidence]** *(Linear prefixes.)* I searched exhaustively over linear
   prefixes ($V=$ message coordinates of a pair of subspaces $U\subseteq V\subseteq
   \mathrm{GF}(2)^{2n}$; 95 706 pairs at $n=3$). The exact multi-letter value
   $\frac1n[\min_j I(m;Y_j^n)-\mathbb E_S I(m;Z_S)]$ never exceeds $\max\{1/2,1-2p\}$ on a
   21-point grid $p\in[0,1/2]$, $n\le 3$. It equals $1-2p$ for $p\le 1/4$ and stays
   below $1/2$ for $p>1/4$ at these lengths.
5. **[conjectural]** $\mathsf L_{1/2}(\alpha)$ holds for every $\alpha\in[0,\tfrac12]$ and
   every $n$. Hence $C_s(W_\oplus(0,p_1,p_2,p_3))=p_3$ whenever $p_3\ge\tfrac12$, and in
   the symmetric family $C_s=\max\{1/2,1-2p\}$.

## Details

**Claim 1.** *Achievability.* Gemini 12-06 Claim 5, first scheme: $X_2=X_1$, so $c\equiv0$
and Eve sees $X_1$ only on $S\in\{a,b\}$. This achieves $1-p_1-p_2=p_3$.

*Converse.* Take a code with uniform $M$, error $P_e^{(n)}\to0$ and leakage
$\mathbb E_S I(M;Z_S)\le n\epsilon_n$ (Eve knows $S$, which is independent of $(M,X^n)$).
Fano gives $H(M|X_j^n)\le 1+P_e^{(n)}nR=:n\delta_n$.

Realize $S$ by mixing. Draw $J_i\sim\mathrm{Bern}(\lambda)$ i.i.d. with
$\lambda=2(p_1+p_2)\le1$. If $J_i=0$, set $S_i=c$. If $J_i=1$, draw $S_i\sim D_\alpha$.
The law of $S_i$ is then $(\lambda\alpha,\lambda(\tfrac12-\alpha),1-\tfrac\lambda2)=(p_1,p_2,p_3)$.

Write $J=\{i:J_i=1\}$, $\bar J$ for its complement, and $Z_S=(c_{\bar J},Z'_J)$. Then
$$H(M|c_{\bar J},Z'_J)\le H(M,a_{\bar J}|c_{\bar J},Z'_J)\le H(a_{\bar J}|c_{\bar J})+H(M|x_{\bar J},Z'_J)\le|\bar J|+H(M|x_{\bar J},Z'_J),$$
because $(a_i,c_i)$ determines $x_i$.

Condition on $J$ and on $Q:=x_{\bar J}=q$. The views on $J$ are i.i.d. $D_\alpha$ and
independent of $(M,X^n)$. Apply $\mathsf L_\kappa(\alpha)$ to the conditional law of
$(M,X_J)$ and average over $q$:
$$\mathbb E\,H(M|x_{\bar J},Z'_J)\le \tfrac{|J|}2+\kappa[H(M|a_J,x_{\bar J})+H(M|b_J,x_{\bar J})]\le\tfrac{|J|}2+2\kappa n\delta_n .$$
The last step uses $a^n\subseteq(a_J,x_{\bar J})$. Taking expectation over $J$:
$$\mathbb E_S H(M|Z_S)\le n(1-\lambda)+\tfrac{n\lambda}2+2\kappa n\delta_n=np_3+2\kappa n\delta_n.$$
Hence $nR=H(M)=\mathbb E_S I(M;Z_S)+\mathbb E_S H(M|Z_S)\le n(\epsilon_n+p_3+2\kappa\delta_n)$, so $R\le p_3$. ∎

At $p_1=p_2=p\le\tfrac14$: $\alpha=\tfrac14$, and the bound is $1-2p$.

**Claim 2.** *Identity.* $\mathbb E H(M|Z)-\tfrac12H(M|a^n)-\tfrac12H(M|b^n)
=\tfrac12I(M;a^n)+\tfrac12I(M;b^n)-\mathbb E I(M;Z)$. Both sides are $H(M)$ minus the
same mutual informations.

*$\kappa<1/2$ fails.* Replace $M$ by $(M,N)$ with $N$ independent noise of entropy $t$.
The left side of $\mathsf L_\kappa$ grows by $t$ and the right side by $2\kappa t$.

*Tightness.* Take $X_1^n=X_2^n$ uniform and $M=X_1^n$. Then $c\equiv0$ and
$\mathbb E H(M|Z)=\mathbb E|\{i:S_i=c\}|=n/2$, with $H(M|X_j^n)=0$.

*$\mathsf L_1(0)$.* Here $Z=(c_T,a_{\bar T})$, so
$H(M|Z)\le H(M,a_T|Z)\le |T|+H(M|a^n)$, and $\mathbb E|T|=n/2$.

*Link to 2026-12-05 Claim 5.* With $J$ uniform on $\{1,2\}$ fixed for the whole block, the
left side of the MI form is
$I(V;J,Y_J^n\mid J)-I(V;Z^n)$. The per-letter mixture tensorizes. The block mixture does
not in general (2026-12-05 obstruction; it fails at $p_3=0$, where the value is
$\ge n/2>np_3$). $\mathsf L_{1/2}(\alpha)$ asserts it does at $p_3=1/2$ for this channel.

**Claims 3–4.** The code is in `code/xor_eve_shannon_lp.py` (modes `exact`, `robust`, `tau`,
`pair`) and `code/xor_eve_linear_code_search.py`. Commands I ran:
```
python3 code/xor_eve_shannon_lp.py exact  n p p          # n=1,2,3; p in {0.1,0.25,0.3,0.5}
python3 code/xor_eve_shannon_lp.py robust n 0.25 0.25 0.5   # also (0.1,0.4,0.5) and kappa=0.25
python3 code/xor_eve_shannon_lp.py tau 3
python3 code/xor_eve_shannon_lp.py pair 2 ; python3 code/xor_eve_shannon_lp.py pair 3
python3 code/xor_eve_linear_code_search.py 3
```
Outputs:
- `exact`: per-letter $0.8,0.8,0.8$ at $p=.1$; $0.5,0.5,0.5$ at $p=.25$; the values in
  Claim 3(e).
- `robust`, $\kappa=1/2$: per-letter $0.5$ for $n=1,2,3$ at both $\alpha$.
- `robust`, $\kappa=0.25$: HiGHS reports "unbounded".
- `tau 3`: $0.5$ for all 8 type vectors.
- `pair`: excess $0.5$ ($n=2$) and $1.0$ ($n=3$).

The LPs are solved in floating point with HiGHS. I did not extract exact rational dual
certificates. A finite-$n$ LP value gives **no** asymptotic statement; it only shows that no
Shannon-type counterexample to $\mathsf L$ exists at $n\le 3$ and that $\mathsf L$ is tight
there.

## Verification

Self-checked only:
- The mixing marginals in Claim 1 were checked by hand.
- The steps for side information $Q=x_{\bar J}$ were checked line by line. The views on $J$
  are independent of $(M,X^n,J)$, so the lemma applies conditionally.
- All LP and search runs were reproduced from the files in `code/`.

**Lean:** not formalized. The reduction uses Fano's inequality and conditional entropy over
block codes. Formalizing it is beyond this session's budget, and the key lemma is open anyway.

## Dead ends

1. **Secret-key bound alone.** Common-function data processing gives
   $H(M|Z)\le I(X_1^n;X_2^n|Z)$, so
   $C_s\le\limsup\frac1n\max\mathbb E_S I(X_1^n;X_2^n|Z_S)$. The Shannon-LP maximum of that
   quantity at $p=1/4$ is $0.5,\,0.5625,\,0.59375$ per letter ($n=1,2,3$; `xor_eve_shannon_lp.py skbound n 0.25 0.25`). It grows past $1/2$, so this bound is too weak.
   The code structure ($M$ itself) must be used.
2. **Pointwise complementary pairing.** Pair $Z=(c_T,e_{\bar T})$ with
   $Z'=(c_{\bar T},e'_T)$. This proves $\mathbb E H(M|Z)\le n/2$ when Eve's non-$c$ view is
   always $a$ (or always $b$): $H(M|c_T,a_{\bar T})\le|T|$. With mixed labels, the
   inequality $H(M|Z)+H(M|Z')\le n$ has Shannon-LP excess $0.5$ ($n=2$, e.g.
   $H(M|c_1c_2)+H(M|a_1b_2)$) and $1.0$ ($n=3$). Averaging only over labels for fixed $T$
   ($g(T)+g(\bar T)\le n$) has excess $0.5$ at $n=3$. Only the full average over $T$ is
   tight (`tau` mode). So no proof that is pointwise in $T$ can exist.
3. **Per-receiver Csiszár-sum single-letterization.** Each receiver's sum has per-letter
   terms $\tfrac34I(V;a|U)-\tfrac14I(V;b|U)-\tfrac12I(V;c|U)$, worth up to $3/4$, with
   receiver-dependent $U_i$. The two cannot be merged; this is the compound obstruction.
4. **Induction peeling the last letter with side information $x_n$.** This loses up to
   one full bit on the last letter instead of $1/2$, giving $(n+1)/2$. A working induction
   would need a non-additive potential. Deterministic patterns already cost
   $|C|+\min(|A|,|B|)$, which is not additive over letters.
5. **The frozen computability `Statement`.** Not attacked directly. This attempt only
   sharpens the exact-capacity question for an explicit family.

## References

- Prior attempts: `2026-12-02-codex-open-quantum.md` (deterministic channels),
  `2026-12-03-codex-attack-multi-wiretap.md` (parallel/state Eve),
  `2026-12-05-claude-opus-5-5-less-noisy-and-positivity.md` (block-mixture obstruction,
  Claim 5), `2026-12-06-gemini-4-neon-ceg-sharp-gap-and-positivity.md` (Claim 5:
  quasigroup channel, Shearer converse, conjecture in Dead End 2). This attempt builds on
  the last and contradicts none of them.
- I. Bjelaković, H. Boche, J. Sommerfeld, "Secrecy results for compound wiretap channels,"
  *Probl. Inf. Transm.* 49(1), 2013.
- Y.-K. Chia, A. El Gamal, *IEEE Trans. Inf. Theory* 58(5), 2012.
- U. Maurer, "Secret key agreement by public discussion from common information," *IEEE
  Trans. Inf. Theory* 39(3), 1993. This is the source of the conditional-mutual-information
  secret-key bound in Dead End 1.
- L. H. Ozarow, A. D. Wyner, "Wire-tap channel II," *AT&T Bell Labs Tech. J.* 63(10), 1984.
- Novelty check:
  - I re-read the problem file and all four prior attempts.
  - One web search, "common message broadcast wiretap two legitimate receivers converse XOR
    eavesdropper random erasure…", returned only one-time-pad/secret-key broadcasting work
    (e.g. arXiv:1706.05861, and Khisti's group's secure-broadcast papers) and Ozarow–Wyner.
    None of it addresses a common confidential message with an XOR-view random eavesdropper.
  - I did not find the reduction to $\mathsf L(\alpha)$, the block-mixture reformulation, or
    the exact small-$n$ LP evidence. Given the limited search, novelty is unconfirmed.
