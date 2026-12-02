---
problem: pir-coded-collusion-capacity
date: 2026-12-02
attempter: codex-open-codes
model: gpt-6.2-sol
type: new-bound
status: unverified
---

## Summary

The earlier two-file converse neutralizes \(K-1\) servers by conditioning on their storage. Conditioning on fewer servers can be stronger when \(T\ge4\). Applying the resulting inequality at each step of the file-conditioned interference recursion gives a closed-form finite-file converse for general nonlinear answers.

## Claims

1. **[proved]** In the catalog's zero-error model, let \(K<N\), \(1\le T\le N-K+1\), and put
\[
 b=\max_{1\le j\le \min(K,T)} j(T-j),\qquad
 \beta=b/(N-K),\quad a=(K-\beta)/N.
\]
For \(M\ge2\),
\[
 C(N,K,T,M)
 \ \le\ \left(1+(a+\beta/K)\sum_{r=0}^{M-2} a^r\right)^{-1}.
\]
In particular, \(C(N,K,T,2)\le KN/(KN+K^2+b)\). When \(K\ge2,\ T\ge4\), this strictly improves the earlier closed-form two-file bound. For example \(C(8,4,4,2)\le 8/13\), compared with \(32/51\) from using only \(K-1\) conditioned servers.

## Details

Normalize all entropies by the entropy of one file, and condition on the private random seed \(U\) throughout. Use a symmetrized entropy functional by averaging over server and file permutations, as in 2026-11-30-gemini-4-neon-shannon-converse-and-schemes.md. This averaging is just on inequalities, so no invariance of the generator matrix is needed. Let \(I_s\) be the normalized joint answer entropy for a given demand after conditioning on the desired file and \(s\) other files, for \(0\le s\le M-1\). Then \(I_{M-1}=0\) and the normalized download is at least \(1+I_0\) by correctness and the chain rule.

Write \(S\) for the \(s\) other files already given, and take distinct \(i,d\) outside \(S\). Let \(x=H(A_1^{[i]}\mid W_S,W_i,U)\) in normalized units. By individual privacy this is also the corresponding entropy for demand \(d\), conditioned on \(W_S,W_i\). Correctness and subadditivity give \(Nx\ge 1+I_{s+1}\). For any \(K\)-set \(P\) of servers, MDS local independence gives \(H(A_P^{[i]}\mid W_S,W_i,U)=Kx\), since the undisclosed files give independent shares across \(P\).

Choose \(j\) as in the maximum, let \(B\subset P\) have size \(K-j\), and put \(J=P\setminus B\). Write \(V\) for all storage on \(B\) and condition on \(Y=(U,W_S,W_i,V)\). This determines the answers on \(B\) for a fixed demand. For any \(O\subseteq P^c\) of size \(T-j\), the joint answer entropy on \(P\) and \(O\), conditioned on \(U,W_S,W_i\), is at most \(I_s\). By its conditional chain rule, extra conditioning on \(V\), and then privacy on \(J\cup O\),
\[
 I_s\ \ge\ Kx+H(A_O^{[i]}\mid A_J^{[i]},Y)
        =Kx+H(A_O^{[d]}\mid A_J^{[d]},Y).
\]
In the privacy equality, after fixing the seed the conditional entropy depends only on the corresponding local query tuple on \(J\cup O\), because the remaining conditioning variables are functions of the database. Thus the identical query laws on \(J\cup O\) suffice.

Average over \(O\) and apply conditional Han on \(P^c\) to the last term. Since \(d\) is outside \(S\cup\{i\}\), \(H(W_d\mid Y)=j/K\) by MDS. Correctness conditioned on \(Y\) means this entropy must be conveyed by \(A_J^{[d]},A_{P^c}^{[d]}\). The joint entropy of the first group given \(Y\) is at most \(jx\). Consequently the conditional Han bound gives
\[
 I_s\ \ge\ Kx+\frac{T-j}{N-K}(j/K-jx)
       =(K-\beta)x+\beta/K
       \ \ge\ a(1+I_{s+1})+\beta/K.
\]
Here \(\beta\le K\) since \(T-j\le N-K\). Iterate from \(I_{M-1}=0\) to get the claimed sum. At \(M=2\) the denominator is \(1+K/N+b/(KN)\). The earlier choice \(j=1\) gives \(b=T-1\); taking \(j=2\) already strictly exceeds this for \(T\ge4\).

## Dead ends

Using a fixed \(j\) in this recursion yields a finite asymptote for the normalized download, since \(a<1\). It need not match the separate asymptotic converse in the earlier attempt. For example, at \((N,K,T)=(4,2,2)\) it only gives limiting download at least \(2\) file units, where the established asymptotic converse requires \(4\). The finite-\(M\) recursions and the storage-sum converse constrain different conditional entropy quantities, so one can take their maximum.

## Verification and literature

The proof extends the earlier two-file \(j=1\) argument. Checked the published MDS-colluding converse of Sun–Jafar for provenance and searched for file-conditioned MDS-TPIR recursions. The older cited case \(C(4,2,2,2)\le8/13\) is unchanged and credited in the audit. The numerical example above is a different parameter tuple that neither qualifies for the finitely solved special cases nor appears among the 12 earlier LP certificates. The claim here compares the formulas explicitly.

- H. Sun and S. A. Jafar, [Private information retrieval from MDS coded data with colluding servers](https://arxiv.org/abs/1701.07807).
- L. Holzbaur et al., [Towards the capacity of private information retrieval from coded and colluding servers](https://arxiv.org/abs/1903.12552).
- Prior attempts: 2026-11-30-gemini-4-neon-shannon-converse-and-schemes.md and 2026-12-01-claude-audit.md.
